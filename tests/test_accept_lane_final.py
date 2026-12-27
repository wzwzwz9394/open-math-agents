"""Accept-client contract checks without sockets or a checking server."""
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from datetime import datetime
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("accept_lane", ROOT / "tools/accept_lane.py")
lane = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lane)


class Counter:
    def count(self, *_):
        return 0

    def add(self, *_):
        pass


class AcceptClientFinal(unittest.TestCase):
    def test_mock_mirror_probe_without_limit_reaches_auth(self):
        with tempfile.TemporaryDirectory() as tmp, \
             patch.dict(os.environ, {"MOCK_SITE": tmp, "MOCK_SITE_LANE_TOKEN": "test-lane-key"}), \
             patch("sys.argv", ["mock_site.py", "0"]), \
             patch("http.server.HTTPServer"), patch("http.server.ThreadingHTTPServer"):
            spec = importlib.util.spec_from_file_location("mock_site", ROOT / "tests/mock_site.py")
            site = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(site)
            for body, authorization, expected in (
                ({"action": "mirror_pending"}, "Bearer test-lane-key", 403),
                ({"action": "mirror_pending", "oidc": "test-oidc"}, None, 200),
            ):
                with self.subTest(authorization=authorization):
                    raw = json.dumps(body).encode()
                    handler = site.H.__new__(site.H)
                    handler.path = "/api/queue"
                    handler.headers = {"Content-Length": str(len(raw)), "Authorization": authorization}
                    handler.rfile = io.BytesIO(raw)
                    replies = []
                    handler.send = lambda status, result: replies.append((status, result))
                    handler.do_POST()
                    self.assertEqual(replies[0][0], expected)
            requests = [json.loads(line) for line in Path(tmp, "requests.log").read_text().splitlines()]
            self.assertEqual([request["limit"] for request in requests], [None, None])
            def post(body):
                raw = json.dumps({"oidc": "test-oidc", **body}).encode()
                handler = site.H.__new__(site.H)
                handler.path = "/api/queue"
                handler.headers = {"Content-Length": str(len(raw))}
                handler.rfile = io.BytesIO(raw)
                replies = []
                handler.send = lambda status, result: replies.append((status, result))
                handler.do_POST()
                return replies[0]
            # Persisted acceptance times are ISO timestamps; keep identity/replay checks realistic.
            a = dict(seq=40, claim="claim0001", hzKeyId="production", hzSeq=1712, acceptedAt="2026-12-19T00:00:00.000Z")
            b = {**a, "claim": "claim0002", "hzSeq": 1713}
            pending_file = Path(tmp, "mirror_pending.json")
            pending_file.write_text(json.dumps([{"seq": 40, "acceptance": a}]))
            report = dict(action="mirror_requeue", seqs=[40], acceptances=[a], reason="basis_changed")
            for invalid in ({"acceptances": []}, {"acceptances": [{**a, "seq": 41}]},
                            {"acceptances": [{**a, "hzSeq": "1712"}]}, {"reason": " "}):
                self.assertEqual(post({**report, **invalid})[0], 400)
            self.assertEqual(post(report), (200, {"ok": True, "updated": 1}))
            pending_file.write_text(json.dumps([{"seq": 40, "acceptance": b}]))
            self.assertEqual(post(report), (200, {"ok": True, "updated": 0}))
            self.assertEqual(post({**report, "action": "mirrored", "mirror_sha": "a"*40}), (200, {"ok": True, "updated": 0}))
            self.assertEqual(post({"action": "mirror_pending"})[1]["files"][0]["acceptance"], b)
            newer = {**report, "action": "mirrored", "acceptances": [b], "mirror_sha": "b"*40}
            for invalid_time in (None, "", "not-a-date", "2026-12-18T23:59:59Z", "2999-01-01T00:00:00Z"):
                self.assertEqual(post({**newer, "mergedAt": invalid_time})[0], 400)
            before = time.time()
            self.assertEqual(post(newer), (200, {"ok": True, "updated": 1}))
            saved = json.loads(Path(tmp, "mirrored.log").read_text().splitlines()[-1])
            landed_at = datetime.fromisoformat(saved["mergedAt"].replace("Z", "+00:00")).timestamp()
            self.assertGreaterEqual(landed_at, before - .001)
            self.assertLessEqual(landed_at, time.time())

    def test_workflow_turnover_drains_saved_report_or_push_without_yaml_or_sockets(self):
        text = (ROOT / ".github/workflows/batch-pr.yml").read_text()
        step = text.split("      - name: Mirror the accepted files\n", 1)[1].split("      - name:", 1)[0]
        body = step.split("        run: |\n", 1)[1]
        body = "\n".join(line[10:] for line in body.splitlines())
        clock = 'clock=1000000000; date() { echo "$clock"; }; sleep() { echo sleep >> "$WFLOG"; clock=$((clock+$1)); }\n'
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "tools").mkdir()
            (work / "tools/accept_mirror.sh").write_text('echo "call:${ACCEPT_MIRROR_REPORT_ONLY:-0}" >> "$WFLOG"; exit 5\n')
            pending_dir = work / "rt/mirror/bc"
            pending_dir.mkdir(parents=True)
            log = work / "log"
            for pending_names in ((), ("report",), ("push",), ("report", "push")):
                with self.subTest(pending=pending_names):
                    log.unlink(missing_ok=True)
                    for kind in ("report", "push"):
                        pending = pending_dir / f"mirror.{kind}-pending.json"
                        pending.unlink(missing_ok=True)
                        if kind in pending_names:
                            pending.write_text("{}")
                    result = subprocess.run(["bash", "-eo", "pipefail"], input=clock + body, text=True,
                                            capture_output=True, cwd=work, env={**os.environ, "WFLOG": str(log),
                                            "MIRROR_T0": "1000000000", "RUNNER_TEMP": str(work / "rt")})
                    self.assertEqual(result.returncode, 0, result.stderr)
                    lines = log.read_text().splitlines()
                    self.assertEqual(lines[-1], "call:1" if pending_names else "sleep")
                    self.assertEqual(lines.count("call:1"), int(bool(pending_names)))
                    self.assertEqual(lines.count("call:0"), lines.count("sleep"))

    def run_claim(self, result, shadow=False):
        lane.STOP.clear()
        cfg = SimpleNamespace(max_checks=3, shadow_max_checks=1, max_syncs=3,
                              checks=Counter(), syncs=Counter(), try_timeout=30,
                              lease=300, renew_s=60, wait_max=5, keys={}, reject="auto",
                              accept_chunk=10000, status_file=None, retry_s=60,
                              order_last=True, key_mode=False, loop=False)
        calls = []

        class Site:
            def post(self, body, **_):
                calls.append(body)
                if body["action"] == "accept":
                    return 200, {"shadow": shadow, "results": [{"seq": 1, "wouldCredit": True, **result}]}
                return 200, {"results": [{"seq": x["seq"], "ok": True} for x in body["results"]]}

        def call(method, _path, *_args, **_kwargs):
            if method == "POST":
                return {"status": 202, "body": {"batch_id": "batch-1"}}
            return {"status": 200, "body": {"events": [{"id": "s1", "verdict": "accepted"}], "batch_done": True}}

        lf = SimpleNamespace(call=call, _result=lambda x: x)
        stats = {"credited": 0, "given_back": 0, "rejected": 0}  # (the lane's counters and log lines are main's, byte for byte)
        output = io.StringIO()
        files = [{"seq": 1, "path": "statements/example.lean", "content": "test", "gitBlob": lane.git_blob(b"test")}]
        with patch.object(lane, "LF", lf, create=True), \
             patch.object(lane, "verify_receipt", return_value=(True, "", {})), \
             patch("sys.stdout", output):
            lane.check_claim(cfg, Site(), 1, "claim-1", "a" * 40, files, stats, "shadow" if shadow else "live")
        return calls, stats, output.getvalue()

    def test_pending_accept_is_done_for_the_lane_and_not_given_back(self):
        calls, stats, log = self.run_claim({"accepted": True, "credited": False})
        self.assertEqual([x["action"] for x in calls], ["accept"])
        self.assertEqual(stats["credited"], 1)
        self.assertEqual(stats["given_back"], 0)
        self.assertIn("1 of 1 credited", log)

    def test_shadow_returns_file_without_counting_an_accept(self):
        calls, stats, _ = self.run_claim({"credited": False}, shadow=True)
        self.assertEqual([x["action"] for x in calls], ["accept", "report"])
        self.assertEqual(calls[1]["results"][0]["outcome"], "defer")
        self.assertEqual(stats["credited"], 0)
        self.assertEqual(stats["given_back"], 1)

    def test_old_site_response_still_releases_client_ownership(self):
        calls, stats, _ = self.run_claim({"credited": True})
        self.assertEqual([x["action"] for x in calls], ["accept"])
        self.assertEqual(stats["credited"], 1)

    def test_oidc_client_hands_pending_accept_to_mirror(self):
        source = (ROOT / "tools/site_batch.sh").read_text()
        start = source.index("accept_send() {\n")
        fn = source[start:source.index("\n}", start) + 2]
        script = fn + r'''
log() { echo "$*" >&2; }
curl() {
  local target
  while (( $# )); do
    if [[ $1 == -o ]]; then target=$2; shift; fi
    shift
  done
  cat >/dev/null
  printf '%s' "$MOCK_RESPONSE" > "$target"
  printf 200
}
oidc=test; CLAIM=claim; SITE=https://site.invalid
files='[{"seq":1},{"seq":2}]'; ks=(0 1); SEQ=(1 2)
PATHS=(proofs/a.lean proofs/b.lean); VERDICT=(accepted accepted)
REASON=('' ''); REPORTED=(0 0)
accept_send 1
printf '%s|%s|%s\n' "${VERDICT[0]}" "${REASON[0]}" "${REPORTED[0]}"
printf '%s|%s\n' "${VERDICT[1]}" "${REPORTED[1]}"
'''
        response = {"results": [{"seq": 1, "accepted": True, "credited": False, "wouldCredit": True},
                                 {"seq": 2, "credited": False, "wouldCredit": False}]}
        with tempfile.TemporaryDirectory() as tmp:
            result = subprocess.run(["bash"], input=script, text=True, capture_output=True,
                                    env={**os.environ, "BC": tmp, "MOCK_RESPONSE": json.dumps(response)}, check=True)
        self.assertEqual(result.stdout.splitlines(), ["mirror_pending|checked, waiting to land|1", "accepted|0"])
        self.assertNotIn("credited", result.stderr)

    def test_mirror_handoff_counts_as_split_progress(self):
        source = (ROOT / "tools/site_split.sh").read_text()
        start = source.index("split_progress() {\n")
        fn = source[start:source.index("\n}", start) + 2]
        script = fn + r'''
split_out() { echo "$*"; }
N=1; declare -A RBAT=([0]=batch) SPLIT_HERE=() LANDED_AT=()
VERDICT=(mirror_pending)
split_progress
VERDICT=(defer)
split_progress
'''
        result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True)
        self.assertEqual(result.stdout, "progress=1\n")

    def test_final_mirror_sweep_credits_new_path_at_its_mirror_commit(self):
        source = (ROOT / "tools/site_batch.sh").read_text()
        start = source.index("    if [[ $qs == accepted ]]; then")
        branch = source[start:source.index("    # (a landing commit not on main", start)]
        script = r'''
main_contains() { return 0; }
on_tree() { echo 'unexpected parent lookup' >&2; return 0; }
credit_one() { printf '%s' "$4"; }
G=(main_contains); seq=1; p=proofs/a.lean; c=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa; qs=accepted; ab=mirror
for _ in once; do
''' + branch + '\ndone\ncat "$BC/credits"\n'
        with tempfile.TemporaryDirectory() as tmp:
            result = subprocess.run(["bash"], input=script, text=True, capture_output=True,
                                    env={**os.environ, "BC": tmp}, check=True)
        self.assertEqual(result.stdout, "1 added\n")
        self.assertEqual(result.stderr, "")
        for ab in ("env", ""):
            for ot, want, err_sub in ((0, "1 modified\n", ""), (1, "1 added\n", ""), (2, "1 owed\n", "could not be read")):
                with self.subTest(ab=ab, ot=ot):
                    env_script = f'''
main_contains() {{ return 0; }}
log() {{ echo "$*" >&2; }}
on_tree() {{ [[ $1 == "$c" && $2 == "$p" ]] || {{ echo "bad args: $*" >&2; return 2; }}; return {ot}; }}
credit_one() {{ printf '%s' "$4"; }}
G=(main_contains); seq=1; p=proofs/a.lean; c=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa; qs=accepted; ab={ab}
for _ in once; do
''' + branch + '\ndone\ncat "$BC/credits"\n'
                    with tempfile.TemporaryDirectory() as tmp:
                        result = subprocess.run(["bash"], input=env_script, text=True, capture_output=True,
                                                env={**os.environ, "BC": tmp}, check=True)
                    self.assertEqual(result.stdout, want)
                    if err_sub:
                        self.assertIn(err_sub, result.stderr)
                    else:
                        self.assertEqual(result.stderr, "")

    def shell_function(self, file, name):
        source = (ROOT / file).read_text()
        start = source.index(name + "() {")
        return source[start:source.index("\n}", start) + 2] + "\n"

    def test_same_submission_prerequisite_recognizes_verified_mirror_landing(self):
        import hashlib
        helper = self.shell_function("tools/site_batch.sh", "mirror_prereq_same")
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            bot = {**os.environ, "GIT_AUTHOR_NAME": "mirror-bot", "GIT_AUTHOR_EMAIL": "bot@example.test",
                   "GIT_COMMITTER_NAME": "mirror-bot", "GIT_COMMITTER_EMAIL": "bot@example.test"}
            def git(*args):
                return subprocess.check_output(["git", "-C", tmp, *args], text=True, env=bot).strip()
            git("init", "-q", "-b", "main")
            Path(repo, "base").write_text("base")
            git("add", "."); git("commit", "-qm", "base")
            Path(repo, "statements").mkdir()
            Path(repo, "statements/example.lean").write_text("example")
            sha = hashlib.sha256(b"example").hexdigest()
            git("add", ".")
            git("commit", "-qm", f"[site] 1 files (claim m123)\n\nMirrored: 40 statements/example.lean {sha}")
            landing = git("rev-parse", "HEAD")
            script = helper + r'''
G=(git -C "$REPO"); BOT_NAME=mirror-bot; BOT_EMAIL=bot@example.test
GROUP=(" 40 "); mirror_prereq_same 0 statements/example.lean "$LANDING"; echo $?
GROUP=(" 41 "); mirror_prereq_same 0 statements/example.lean "$LANDING"; echo $?
GROUP=(" 40 "); mirror_prereq_same 0 statements/other.lean "$LANDING"; echo $?
'''
            env = {**bot, "REPO": tmp, "LANDING": landing}
            result = subprocess.run(["bash", "-o", "pipefail"], input=script, text=True,
                                    capture_output=True, check=True, env=env)
            self.assertEqual(result.stdout.splitlines(), ["0", "1", "1"])
            # Matching trailers alone cannot exempt unrelated authors, subjects, or mismatched bytes.
            for subject, who, trailer_sha in (
                ("[site] 1 files (claim m124)", "other-bot", sha),
                ("unrelated", "mirror-bot", sha),
                ("[site] 1 files (claim m125)", "mirror-bot", "0" * 64),
            ):
                git("commit", "--allow-empty", "-qm", f"{subject}\n\nMirrored: 40 statements/example.lean {trailer_sha}",
                    "--author", f"{who} <bot@example.test>")
                rejected = subprocess.run(["bash", "-o", "pipefail"], input=script, text=True,
                                          capture_output=True, check=True,
                                          env={**env, "LANDING": git("rev-parse", "HEAD")})
                self.assertEqual(rejected.stdout.splitlines(), ["1", "1", "1"])

    def test_pending_batch_and_single_pr_wait_without_credit_wording(self):
        source = (ROOT / "tools/batch_pr.sh").read_text()
        start = source.index('    if [[ $r_seq =~ ^[0-9]+$ ]]; then')
        branch = source[start:source.index("    read -r r_seq r_at", start)]
        script = 'i=0; r_seq=40; r_acc=accepted_pending; VERDICT=(); REASON=(); for _ in once; do\n' + branch + '\ndone\nprintf "%s|%s" "${VERDICT[0]}" "${REASON[0]}"'
        result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True)
        self.assertTrue(result.stdout.startswith("defer|"))
        self.assertIn("checked, waiting to land", result.stdout)
        self.assertNotRegex(result.stdout, r"credited|final")
        script_base = 'i=0; r_seq=40; r_acc=accepted; VERDICT=(); REASON=(); for _ in once; do\n' + branch + '\ndone\nprintf "%s|%s" "${VERDICT[0]}" "${REASON[0]}"'
        result_base = subprocess.run(["bash"], input=script_base, text=True, capture_output=True, check=True)
        self.assertTrue(result_base.stdout.startswith("rejected|"))
        for file, start_text, end_text in (
            ("tools/batch_pr.sh", "    elif (( PUSH_FAILED && RESERVE_HELD )); then", "    elif (( PUSH_FAILED )); then"),
            ("tools/verdict_one.sh", "      elif [[ $SITE_RECEIPT == accepted", "      elif [[ $SITE_RECEIPT == earlier"),
        ):
            source = (ROOT / file).read_text()
            branch = source[source.index(start_text):source.index(end_text, source.index(start_text))]
            self.assertIn("checked, waiting to land", branch)
            self.assertNotRegex(branch, r"credited|final")

    def test_mirror_dispatch_startup_failure_is_retried_without_sockets(self):
        with tempfile.TemporaryDirectory() as tmp:
            gh = Path(tmp, "gh")
            gh.write_text('#!/bin/bash\nif [[ $1 == run ]]; then printf "1\\tcompleted\\tstartup_failure\\tbatch-pr site lane mirror\\n"; else echo "$*" > "$DISPATCH_LOG"; fi\n')
            gh.chmod(0o755)
            import time
            subprocess.run(["bash", str(ROOT / "tools/lane_dispatch.sh"), "check", "mirror", str(int(time.time())), "-f", "lane=mirror"],
                           check=True, capture_output=True, text=True, env={**os.environ, "PATH": tmp + os.pathsep + os.environ["PATH"],
                           "REPO": "o/r", "LANE_DISPATCH_CHECK_SECONDS": "0", "DISPATCH_LOG": str(Path(tmp, "dispatch"))})
            self.assertIn("--ref main -f lane=mirror", Path(tmp, "dispatch").read_text())


if __name__ == "__main__":
    unittest.main()
