"""The shell mock's requeue protocol, without opening loopback sockets."""
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shlex
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]


class MirrorRequeueMock(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.site = Path(self.tmp.name)
        with patch.dict(os.environ, {"MOCK_SITE": str(self.site), "MOCK_PORT_FILE": ""}), \
             patch.object(sys, "argv", ["mock_site.py", "0"]), \
             patch("http.server.HTTPServer") as server:
            self.handler = runpy.run_path(str(ROOT / "tests/mock_site.py"))["H"]
            server.return_value.serve_forever.assert_called_once()
        self.identity = dict(seq=1, claim="claim-a", hzKeyId="key-a", hzSeq=47, acceptedAt="2026-12-23T00:00:00Z")
        self.publish(self.identity)

    def publish(self, identity):
        (self.site / "mirror_pending.json").write_text(json.dumps([dict(seq=1, acceptance=identity)]))

    def post(self, body):
        request = object.__new__(self.handler)
        request.path = "/api/queue"
        raw = json.dumps({"oidc": "test-oidc", **body}).encode()
        request.headers = {"Content-Length": str(len(raw))}
        request.rfile = io.BytesIO(raw)
        result = []
        request.send = lambda status, value: result.extend((status, value))
        request.do_POST()
        return result

    def report(self, identity=None):
        return self.post(dict(action="mirror_requeue", seqs=[1], acceptances=[identity or self.identity],
                              reason="already_proved:twin beta is on main"))

    def row(self, seq, *, acceptance=None, sig="signature"):
        content = "fixture bytes"
        sha = hashlib.sha256(content.encode()).hexdigest()
        blob = hashlib.sha1(f"blob {len(content)}\0{content}".encode()).hexdigest()
        record = dict(seq=seq, path=f"proofs/p{seq}.lean", key_id="key-a", verdict="accepted",
                      sha256=sha, git_blob=blob, env_commit="a" * 40, prereqs=[])
        return dict(seq=seq, path=record["path"], content=content, sha256=sha, gitBlob=blob,
                    acceptedAt=self.identity["acceptedAt"],
                    acceptance=acceptance if acceptance is not None else {**self.identity, "seq": seq, "hzSeq": seq},
                    receipt=dict(record=json.dumps(record), sig=sig, key_id="key-a"))

    def run_rows(self, rows, *, credit_final=1):
        """Run production row validation/report construction, then replay requests through the real mock handler."""
        (self.site / "mirror.rows").write_text("".join(json.dumps(r) + "\n" for r in rows))
        (self.site / "mirror_pending.json").write_text(json.dumps(rows))
        repo = self.site / "repo"
        subprocess.run(["git", "init", "-q", str(repo)], check=True)
        source = (ROOT / "tools/accept_mirror.sh").read_text()
        functions = source[source.index("round_rows() {"):source.index("# Recover reports across")]
        functions += source[source.index("report_already_proved() {"):source.index("# Same lint/length rules")]
        functions += source[source.index("drop_done() {"):source.index("landed() {")]
        script = f"""set -euo pipefail
BC={shlex.quote(str(self.site))}; G=(git -C {shlex.quote(str(repo))})
GOT={len(rows)}; MORE=0; REPORT_FAILED=0; KILL_STOP=0; CREDIT_FINAL={credit_final}
SUB_RE='^(proofs|reductions|statements)/[A-Za-z0-9_.-]+[.]lean$'
SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); SENV=(); PREREQS=(); ACC=(); ACCEPTANCE=(); EXPIRES=(); CREDITED=(); HELD=(); ADD=(); ALREADY=(); CONFLICT=()
declare -A SKIP_ID=() ROW_HOLD=() RECOVERED=() RECOVERY_UNKNOWN=() REQUEUED=()
log() {{ printf '%s\\n' "$*" >&2; }}
# This test covers the queue contract; signature verification has its own shell cases.
sig_ok() {{ jq -e '.sig != ""' <<< "$1" >/dev/null; }}
queue_api() {{ printf '%s\\n' "$1" >> "$BC/reports.jsonl"; }}
# Empty local main has no earlier landings in this protocol-only fixture.
mirror() {{ receipt_holds; drop_done; (( ${{#SEQ[@]}} == 0 )) || printf '%s\\n' "${{SEQ[@]}}"; }}
"""
        result = subprocess.run(["bash"], input=script + functions + "\nround_rows\n", text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        reports = self.site / "reports.jsonl"
        bodies = [json.loads(line) for line in reports.read_text().splitlines()] if reports.exists() else []
        for body in bodies:
            self.assertEqual(self.post(body), [200, dict(ok=True, updated=1)], body)
        return result, bodies

    def test_mismatched_row_identity_is_held_while_other_rows_continue(self):
        wrong = self.row(6, acceptance=self.row(5)["acceptance"])
        result, bodies = self.run_rows([wrong, self.row(7, sig=""), self.row(1)])
        self.assertEqual(result.stdout.strip(), "1")
        self.assertIn("receipt 6 (proofs/p6.lean): MISMATCH", result.stderr)
        self.assertIn("receipt 7 (proofs/p7.lean): MISMATCH", result.stderr)
        self.assertIn("signature not verified under a pinned key", result.stderr)
        self.assertEqual(bodies, [dict(action="mirror_requeue", seqs=[7], acceptances=[self.row(7)["acceptance"]],
                                     reason="receipt_mismatch")])

    def test_invalid_identity_fields_are_held_without_reports(self):
        changes = [{"seq": True}, {"seq": "1"}, {"seq": 1.5}, {"claim": []}, {"claim": "x" * 129},
                   {"hzKeyId": 1}, {"hzKeyId": "x" * 129}, {"hzSeq": True}, {"hzSeq": 1.5},
                   {"hzSeq": 9007199254740992}, {"acceptedAt": None}, {"acceptedAt": ""},
                   {"acceptedAt": "x" * 41}]
        rows = [self.row(n, acceptance={**self.row(n)["acceptance"], **change})
                for n, change in enumerate(changes, start=10)]
        for field in self.identity:
            row = self.row(10 + len(rows))
            del row["acceptance"][field]
            rows.append(row)
        result, bodies = self.run_rows([*rows, self.row(1)])
        self.assertEqual(result.stdout.strip(), "1")
        self.assertEqual(bodies, [])
        self.assertEqual(result.stderr.count("MISMATCH"), len(rows))

    def test_nullable_identity_fields_are_echoed_for_requeue(self):
        row = self.row(1, acceptance={**self.identity, "claim": None, "hzKeyId": None, "hzSeq": None}, sig="")
        result, bodies = self.run_rows([row])
        self.assertEqual(result.stdout, "")
        self.assertEqual(bodies[0]["acceptances"], [row["acceptance"]])

    def test_tristate_credited_keeps_provisional_rows_requeueing_when_credit_final_is_off(self):
        prov = {**self.row(1, sig=""), "credited": False}
        cred = {**self.row(2, sig=""), "credited": True}
        absent = self.row(3, sig="")
        result, bodies = self.run_rows([prov, cred, absent], credit_final=0)
        self.assertEqual(result.stdout, "")
        self.assertEqual(bodies, [dict(action="mirror_requeue", seqs=[1], acceptances=[prov["acceptance"]],
                                     reason="receipt_mismatch")])
        self.assertIn("receipt 2 (proofs/p2.lean): receipt_mismatch: left pending", result.stderr)
        self.assertIn("receipt 3 (proofs/p3.lean): receipt_mismatch: left pending", result.stderr)

    def test_requeue_identity_replay_and_new_acceptance(self):
        for field in ({"claim": "other"}, {"hzKeyId": "other"}, {"hzSeq": 48}, {"acceptedAt": "later"}):
            self.assertEqual(self.report({**self.identity, **field}), [200, dict(ok=True, updated=0)])
        self.assertEqual(self.report(), [200, dict(ok=True, updated=1)])
        self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])
        self.assertEqual(self.post(dict(action="mirror_pending", limit=10))[1]["files"], [])
        entries = [json.loads(line) for line in (self.site / "mirror_requeued.log").read_text().splitlines()]
        self.assertEqual(entries[-2]["queueReason"], "already proved: twin beta is on main")
        newer = {**self.identity, "claim": "claim-b", "hzSeq": 48}
        self.publish(newer)
        self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])
        self.assertEqual(len(self.post(dict(action="mirror_pending", limit=10))[1]["files"]), 1)
        self.assertEqual(self.report(newer), [200, dict(ok=True, updated=1)])

    def test_failed_report_stays_pending_then_retries(self):
        (self.site / "mirror_requeue_fail").touch()
        self.assertEqual(self.report()[0], 503)
        self.assertEqual(len(self.post(dict(action="mirror_pending", limit=10))[1]["files"]), 1)
        (self.site / "mirror_requeue_fail").unlink()
        self.assertEqual(self.report(), [200, dict(ok=True, updated=1)])

    def test_reason_length_limit(self):
        for reason in ("", " ", "x" * 241):
            self.assertEqual(self.post(dict(action="mirror_requeue", seqs=[1], acceptances=[self.identity],
                                            reason=reason)), [400, dict(error="bad_request")])
        self.assertEqual(len(self.post(dict(action="mirror_pending", limit=10))[1]["files"]), 1)
        self.assertEqual(self.post(dict(action="mirror_requeue", seqs=[1], acceptances=[self.identity],
                                       reason="x" * 240)), [200, dict(ok=True, updated=1)])

    def test_switches_invalid_identity_and_completed_mirror(self):
        self.assertEqual(self.post(dict(action="mirror_requeue", seqs=[1], reason="test"))[0], 400)
        for marker, code in (("mirror_off", 404), ("mirror_kill", 409)):
            (self.site / marker).touch()
            self.assertEqual(self.report()[0], code)
            (self.site / marker).unlink()
        self.assertEqual(self.post(dict(action="mirrored", seqs=[1], acceptances=[self.identity], mirror_sha="a" * 40, mergedAt="2026-12-23T00:00:01Z"))[0], 200)
        self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])

    def test_body_unreadable_blocked_and_parking(self):
        id2 = {**self.identity, "seq": 2, "hzSeq": 48}
        (self.site / "mirror_pending.json").write_text(json.dumps([
            dict(seq=1, acceptance=self.identity),
            dict(seq=2, acceptance=id2),
        ]))
        (self.site / "mirror_unreadable").write_text("1\n")
        st, p = self.post(dict(action="mirror_pending", limit=10))
        self.assertEqual((st, p["files"], p.get("more"), p.get("parked"), p.get("blocked")),
                         (200, [], True, 0, dict(seq=1, acceptance=self.identity, reason="missing")))   # (the site names the miss)
        self.assertEqual(self.post(dict(action="mirror_body_unreadable", seqs=[1], acceptances=[{**self.identity, "claim": "other"}])),
                         [200, dict(ok=True, tries=0, parked=False)])
        for n in (1, 2):
            self.assertEqual(self.post(dict(action="mirror_body_unreadable", seqs=[1], acceptances=[self.identity], park_after=3)),
                             [200, dict(ok=True, tries=n, parked=False)])
        self.assertEqual(self.post(dict(action="mirror_body_unreadable", seqs=[1], acceptances=[self.identity], park_after=3)),
                         [200, dict(ok=True, tries=3, parked=True)])
        # Idempotent once parked; mirror_pending now skips seq 1 and returns seq 2 with parked=1.
        self.assertEqual(self.post(dict(action="mirror_body_unreadable", seqs=[1], acceptances=[self.identity], park_after=3)),
                         [200, dict(ok=True, tries=3, parked=True)])
        st, p = self.post(dict(action="mirror_pending", limit=10))
        self.assertEqual((st, [r["seq"] for r in p["files"]], p.get("more"), p.get("parked"), p.get("blocked")),
                         (200, [2], None, 1, None))

    def test_mirror_timestamp_bounds_and_original_report_time(self):
        body = dict(action="mirrored", seqs=[1], acceptances=[self.identity], mirror_sha="a" * 40)
        for stamp in (None, "bad", "2026-12-22T23:59:59Z", "2999-01-01T00:00:00Z"):
            self.assertEqual(self.post({**body, "mergedAt": stamp})[0], 400)
            self.assertFalse((self.site / "mirrored.done").exists())
        stamp = "2026-12-23T00:00:01Z"
        self.assertEqual(self.post({**body, "mergedAt": stamp}), [200, dict(ok=True, updated=1)])
        report = json.loads((self.site / "mirrored.log").read_text())
        self.assertEqual(report["mergedAt"], stamp)

    def test_requeue_preserves_legacy_settled_credit(self):
        for credit in ("ok", "refused"):
            (self.site / "mirror_pending.json").write_text(json.dumps([
                dict(seq=1, acceptance=self.identity, credit=credit)]))
            self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])
            self.assertEqual(len(self.post(dict(action="mirror_pending", limit=10))[1]["files"]), 1)

    def test_github_history_pages_and_later_rate_limit(self):
        fixtures = {"a" * 40: dict(body=[dict(sha="a" * 40, parents=[dict(sha="b" * 40)])]),
                    "b" * 40: dict(status=429, body=dict(message="rate limited"), headers={"Retry-After": "600"})}
        (self.site / "github_commits_by_sha.json").write_text(json.dumps(fixtures))
        for sha, expected in fixtures.items():
            request = object.__new__(self.handler)
            request.path = f"/repos/fixture/repo/commits?sha={sha}&per_page=100"
            result = []
            request.send = lambda status, value, headers: result.extend((status, value, headers))
            request.do_GET()
            self.assertEqual(result, [expected.get("status", 200), expected["body"], expected.get("headers", {})])

    def test_mirrored_identity_and_finality_are_latched(self):
        body = dict(action="mirrored", seqs=[1], acceptances=[self.identity], mirror_sha="a" * 40, mergedAt="2026-12-23T00:00:01Z")
        self.assertEqual(self.post({**body, "acceptances": []})[0], 400)
        for change in ({"claim": "new"}, {"hzKeyId": "new"}, {"hzSeq": 99}, {"acceptedAt": "2026-12-22T00:00:00Z"}):
            self.assertEqual(self.post({**body, "acceptances": [{**self.identity, **change}]}),
                             [200, dict(ok=True, updated=0)])
        self.assertEqual(self.post(body), [200, dict(ok=True, updated=1)])
        self.assertEqual(self.post({**body, "mirror_sha": "b" * 40}), [200, dict(ok=True, updated=0)])
        self.assertEqual(self.report(), [200, dict(ok=True, updated=0)])
        newer = {**self.identity, "claim": "new", "hzSeq": 99}
        self.publish(newer)
        self.assertEqual(self.post({**body, "acceptances": [newer]}), [200, dict(ok=True, updated=0)])
        self.assertEqual(self.report(newer), [200, dict(ok=True, updated=0)])


if __name__ == "__main__":
    unittest.main()
