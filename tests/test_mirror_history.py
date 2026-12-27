"""Bounded first-parent metadata parsing, without network or Git history fetches."""

import copy
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
LIVE, PARENT, BRANCH, ROOT_SHA = (c * 40 for c in "abcd")


def commit(key, parents=(), message="fixture", date="2026-12-23T00:00:00Z"):
    return {"sha": key, "parents": [{"sha": p} for p in parents],
            "commit": {"message": message, "committer": {"date": date}}}


class MirrorHistory(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.input = Path(self.tmp.name, "page.json")

    def run_helper(self, page, live=LIVE, raw=False, previous=None):
        self.input.write_text(page if raw else json.dumps(page), encoding="utf-8")
        extra = []
        if previous is not None:
            old = Path(self.tmp.name, "previous.json")
            old.write_text(json.dumps(previous))
            extra = [str(old)]
        return subprocess.run([sys.executable, "-I", str(ROOT / "tools/mirror_history.py"), live,
                               str(self.input), *extra], capture_output=True, text=True)

    def parsed(self, page, live=LIVE):
        result = self.run_helper(page, live)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def test_first_parent_order_ignores_merge_branch_order(self):
        page = [commit(BRANCH, [ROOT_SHA], "Prove something (#91)"),
                commit(LIVE, [PARENT], "[site] 1 files (claim m1)\n\nMirrored: 1 proofs/demo.lean abc"),
                commit(ROOT_SHA), commit(PARENT, [ROOT_SHA, BRANCH], "Merge something (#77)")]
        result = self.parsed(page)
        self.assertTrue(result["complete"])
        self.assertEqual([c["sha"] for c in result["commits"]], [LIVE, PARENT, ROOT_SHA])
        self.assertEqual(result["commits"][1]["parents"], [ROOT_SHA, BRANCH])
        self.assertEqual(result["commits"][0]["message"], page[1]["commit"]["message"])
        self.assertEqual(result["commits"][0]["time"], 1797984000)

    def test_page_boundary_is_not_proof_of_absence(self):
        result = self.parsed([commit(LIVE, [PARENT]), commit(BRANCH)])
        self.assertFalse(result["complete"])
        self.assertEqual([c["sha"] for c in result["commits"]], [LIVE])

    def test_new_tip_splices_old_chain_and_preserves_cursor_and_complete(self):
        for complete in (False, True):
            old = self.parsed([commit(PARENT, [ROOT_SHA])] + ([commit(ROOT_SHA)] if complete else []), PARENT)
            # The API need only return the new commit: its explicit parent joins
            # the cached old tip. No old page is fetched again, even at a boundary.
            result = self.run_helper([commit(LIVE, [PARENT])], previous=old)
            self.assertEqual(result.returncode, 0, result.stderr)
            joined = json.loads(result.stdout)
            self.assertEqual(joined["commits"][1:], old["commits"])
            self.assertEqual(joined["complete"], complete)
            self.assertEqual(joined["commits"][-1], old["commits"][-1])

    def test_old_tip_on_side_branch_is_not_spliced(self):
        old = self.parsed([commit(BRANCH, [ROOT_SHA])], BRANCH)
        page = [commit(LIVE, [PARENT, BRANCH]), commit(PARENT), commit(BRANCH, [ROOT_SHA])]
        result = self.run_helper(page, previous=old)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([c["sha"] for c in json.loads(result.stdout)["commits"]], [LIVE, PARENT])

    def test_partial_prefix_keeps_pending_anchor_across_new_tips(self):
        old = self.parsed([commit(ROOT_SHA)], ROOT_SHA)
        partial = self.run_helper([commit(PARENT, [BRANCH])], live=PARENT, previous=old)
        self.assertEqual(partial.returncode, 0, partial.stderr)
        prefix = json.loads(partial.stdout)
        self.assertEqual(prefix["pending"], ROOT_SHA)
        newer = self.run_helper([commit(LIVE, [PARENT])], previous=prefix)
        self.assertEqual(newer.returncode, 0, newer.stderr)
        joined = json.loads(newer.stdout)
        self.assertEqual([c["sha"] for c in joined["commits"]], [LIVE, PARENT])
        self.assertEqual(joined["pending"], ROOT_SHA)
        self.assertFalse(joined["complete"])
        tail = self.run_helper([commit(BRANCH, [ROOT_SHA])], live=BRANCH, previous=old)
        self.assertEqual(tail.returncode, 0, tail.stderr)
        tail = json.loads(tail.stdout)
        self.assertEqual([c["sha"] for c in tail["commits"]], [BRANCH, ROOT_SHA])
        self.assertTrue(tail["complete"])
        self.assertNotIn("pending", tail)

    def test_cached_cycle_is_rejected(self):
        old = self.parsed([commit(PARENT, [LIVE]), commit(LIVE, [ROOT_SHA])], PARENT)
        result = self.run_helper([commit(LIVE, [PARENT])], previous=old)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")

    def test_continuation_extends_only_the_missing_first_parent(self):
        prior = self.parsed([commit(LIVE, [PARENT, BRANCH]), commit(BRANCH)])
        result = self.run_helper([commit(BRANCH), commit(PARENT, [ROOT_SHA]), commit(ROOT_SHA)], previous=prior)
        self.assertEqual(result.returncode, 0, result.stderr)
        combined = json.loads(result.stdout)
        self.assertTrue(combined["complete"])
        self.assertEqual([c["sha"] for c in combined["commits"]], [LIVE, PARENT, ROOT_SHA])
        for page in ([commit(BRANCH)], [commit(PARENT, [LIVE]), commit(LIVE, [PARENT])],
                     [commit(PARENT, [LIVE])]):
            result = self.run_helper(page, previous=prior)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
        self.assertNotEqual(self.run_helper([commit(PARENT)], live=BRANCH, previous=prior).returncode, 0)

    def cadence(self, parsed, *, now=1797984000, yielding=600, waits=0):
        history = Path(self.tmp.name, "mirror.history", LIVE + ".json")
        history.parent.mkdir(exist_ok=True)
        history.write_text(json.dumps(parsed))
        script = (ROOT / "tools/accept_mirror.sh").read_text()
        functions = script[script.index("merger_group() {"):script.index("# A lost push")]
        cap = next(line for line in script.splitlines() if line.startswith("yield_capped()"))
        return subprocess.run(["bash", "-c", '''
source "$1/tools/batch_lib.sh"
BC=$2; LIVE=$3; HISTORY_FILE=$BC/mirror.history/$LIVE.json
BATCH_PUSH_GAP=10; BATCH_MERGER_YIELD=$5; BATCH_MERGER_IDLE=1800
waits=$6; yield_t0=0; YCAP=600; now=$4
date() { echo "$now"; }
''' + cap + "\n" + functions + "\nmerger_history_ok", "cadence", str(ROOT),
                               self.tmp.name, LIVE, str(now), str(yielding), str(waits)],
                              capture_output=True, text=True)

    def test_branch_crowded_full_page_ages_out_for_cadence_only(self):
        # Ninety-eight side-branch commits displace main's older first parents.
        branches = [f"{i:040x}" for i in range(1, 99)]
        page = [commit(LIVE, [PARENT, branches[0]], "[batch] 98 files"),
                commit(PARENT, [ROOT_SHA])]
        page += [commit(key) for key in branches]
        parsed = self.parsed(page)
        self.assertEqual(len(parsed["commits"]), 2)
        self.assertFalse(parsed["complete"])
        self.assertEqual(self.cadence(parsed).returncode, 1)
        self.assertEqual(self.cadence(parsed, now=1797985799).returncode, 1)
        self.assertEqual(self.cadence(parsed, now=1797985800).returncode, 0)
        # Cadence expiry never turns the partial walk into recovery/absence evidence.
        self.assertFalse(parsed["complete"])
        self.assertNotIn(ROOT_SHA, [c["sha"] for c in parsed["commits"]])
        self.assertEqual(self.cadence(parsed, yielding=0).returncode, 0)
        self.assertEqual(self.cadence(parsed, waits=90).returncode, 0)

    def test_cadence_accepts_complete_walk_or_found_merger(self):
        complete = self.parsed([commit(LIVE)])
        self.assertEqual(self.cadence(complete).returncode, 0)
        partial = self.parsed([commit(LIVE, [PARENT, BRANCH], "Prove something (#91)")])
        self.assertFalse(partial["complete"])
        self.assertEqual(self.cadence(partial).returncode, 0)

    def test_maximum_page_can_end_at_a_boundary(self):
        keys = [f"{i:040x}" for i in range(1, 102)]
        page = [commit(keys[i], [keys[i + 1]]) for i in range(100)]
        result = self.parsed(page, keys[0])
        self.assertEqual(len(result["commits"]), 100)
        self.assertFalse(result["complete"])
        page.append(commit(keys[-1]))
        self.assertNotEqual(self.run_helper(page, keys[0]).returncode, 0)

    def test_timezone_offsets_are_normalized(self):
        result = self.parsed([commit(LIVE, date="2026-12-22T16:00:00-08:00")])
        self.assertEqual(result["commits"][0]["time"], 1797984000)

    def test_empty_commit_message_is_valid(self):
        self.assertEqual(self.parsed([commit(LIVE, message="")])["commits"][0]["message"], "")

    def test_bad_pages_fail_without_partial_output(self):
        valid = commit(LIVE, [PARENT])
        cases = [None, {}, [], [commit(PARENT)], [None], [valid, valid],
                 [commit(LIVE, [LIVE])], [commit(LIVE, [PARENT]), commit(PARENT, [LIVE])],
                 [commit("A" * 40)], [commit(LIVE, ["bad"])],
                 [commit(LIVE, message=None)], [commit(LIVE, message="bad\0message")],
                 [commit(LIVE, date="2026-12-23")], [commit(LIVE, date="2026-99-99T00:00:00Z")],
                 [commit(LIVE, date="2026-12-23T00:00:00")]]
        for field, value in (("commit", None), ("parents", None), ("parents", [None]),
                             ("parents", [{"sha": None}])):
            item = copy.deepcopy(valid)
            item[field] = value
            cases.append([item])
        for page in cases:
            with self.subTest(page=page):
                result = self.run_helper(page)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.assertIn("mirror history:", result.stderr)

    def test_invalid_json_and_live_fail_without_partial_output(self):
        for raw in ("<html>unavailable</html>", "[]\n{}", "{bad}"):
            result = self.run_helper(raw, raw=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
        result = self.run_helper([commit(LIVE)], live="not-a-sha")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")


class MirrorCreditRecovery(unittest.TestCase):
    """Production recovery/report functions against local Git, without sockets."""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.repo = self.base / "repo"
        self.repo.mkdir()
        self.env = {**os.environ, "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
                    "GIT_AUTHOR_NAME": "github-actions[bot]", "GIT_COMMITTER_NAME": "github-actions[bot]",
                    "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
                    "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
                    "GIT_AUTHOR_DATE": "2026-12-23T00:00:01Z", "GIT_COMMITTER_DATE": "2026-12-23T00:00:01Z"}
        self.git("init", "-q")
        self.path = "proofs/example.lean"
        (self.repo / "proofs").mkdir()
        (self.repo / "base").write_text("base")
        self.git("add", "-A")
        self.git("commit", "-qm", "base")
        self.env_commit = self.git("rev-parse", "HEAD")
        self.content = "fixture signed bytes"
        self.sha = hashlib.sha256(self.content.encode()).hexdigest()
        self.blob = self.git("hash-object", "--stdin", input=self.content)
        self.source = (ROOT / "tools/accept_mirror.sh").read_text()
        self.identity = dict(seq=1, claim="claim0001", hzKeyId="production", hzSeq=1712, acceptedAt="2026-12-23T00:00:00Z")

    def git(self, *args, input=None):
        return subprocess.check_output(["git", "-C", str(self.repo), *args], env=self.env,
                                       input=input, text=True).strip()

    def make_landing(self, *, bot=True, change=True):
        (self.repo / self.path).parent.mkdir(exist_ok=True)
        (self.repo / self.path).write_text(self.content)
        self.git("add", "-A")
        if not change:
            self.git("commit", "-qm", "ordinary copy")
        message = f"[site] 1 files (claim m123)\n\nMirrored: 1 {self.path} {self.sha}\nLand-audit: leanfast {self.path} {self.env_commit}"
        env = self.env if bot else {**self.env, "GIT_AUTHOR_NAME": "contributor"}
        subprocess.run(["git", "-C", str(self.repo), "commit", "--allow-empty", "-qm", message],
                       env=env, check=True)
        return self.git("rev-parse", "HEAD")

    def history(self, *, complete=True, only_tip=False):
        commits = []
        for sha in self.git("rev-list", "--first-parent", "HEAD").splitlines():
            commits.append(dict(sha=sha, parents=self.git("show", "-s", "--format=%P", sha).split(),
                                message=self.git("show", "-s", "--format=%B", sha), time=1797984000))
        (self.base / "history.json").write_text(json.dumps(dict(complete=complete, commits=commits[:1] if only_tip else commits)))

    def run_shell(self, source, tail=""):
        q = shlex.quote
        header = f"""set -euo pipefail
WS={q(str(self.repo))}; BC={q(str(self.base))}; LIVE={q(self.git('rev-parse', 'HEAD'))}; G=(git -C {q(str(self.repo))})
ROOT={q(str(ROOT))}
BOT_NAME='github-actions[bot]'; BOT_EMAIL='41898282+github-actions[bot]@users.noreply.github.com'
SEQ=(1); PATHS=({q(self.path)}); SHA=({q(self.sha)}); BLOB=({q(self.blob)}); SENV=({q(self.env_commit)})
ENV=({q(self.env_commit)}); ACC=(1797984000); ACCEPTANCE=({q(json.dumps(self.identity))})
ADD=(); ALREADY=(); CONFLICT=(); HELD=(); PREREQS=('')
declare -A MB=() ROW_HOLD=() RECOVERED=() RECOVERY_UNKNOWN=() REQUEUED=()
REPORT_FAILED=0; KILL_STOP=0; CURSOR=99; MORE=0; C=''
# (these fixtures are final-credit rows: a site that says creditFinal; a site that says nothing is 0)
CREDIT_FINAL=1
HISTORY_FILE=$BC/history.json
mirror_history() {{ return 0; }}
basis_recover() {{ GIT_NO_LAZY_FETCH=1 git -C {q(str(self.repo))} cat-file -e "$1^{{tree}}"; }}
# History/planning unit fixtures stub the ON gates; full shell safety flows exercise them.
expiry_on_live() {{ :; }}; review_on_live() {{ :; }}
log() {{ :; }}
"""
        holds = self.source[self.source.index("receipt_holds() {"):self.source.index("# Recover reports across")]
        return subprocess.run(["bash"], input=header + holds + source + "\n" + tail, text=True,
                              capture_output=True, env=self.env)

    def recovered(self):
        source = self.source[self.source.index("declare -A RECOVERED="):self.source.index("# The files in ADD")]
        result = self.run_shell(source, 'recover_landings; printf "%s|%s" "${RECOVERED[0]:-}" "${RECOVERY_UNKNOWN[0]:-}"')
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def test_original_landing_survives_replacement_and_deletion(self):
        landing = self.make_landing()
        for deleted in (False, True):
            if deleted:
                (self.repo / self.path).unlink()
            else:
                (self.repo / self.path).write_text("later shorter bytes")
            (self.repo / "base").write_text("changed basis")
            self.git("add", "-A"); self.git("commit", "-qm", "later change")
            self.history()
            self.assertEqual(self.recovered(), landing + "|")

    def test_identical_copy_forged_identity_and_noop_trailer_are_not_landings(self):
        for mode in ("copy", "wrong_bot", "noop"):
            with self.subTest(mode=mode):
                self.git("reset", "--hard", self.env_commit)
                (self.repo / "proofs").mkdir(exist_ok=True)
                if mode == "copy":
                    (self.repo / self.path).write_text(self.content)
                    self.git("add", "-A"); self.git("commit", "-qm", "ordinary copy")
                else:
                    self.make_landing(bot=mode != "wrong_bot", change=mode != "noop")
                self.history()
                self.assertEqual(self.recovered(), "|")

    def test_incomplete_history_preserves_uncertainty_after_deletion(self):
        self.make_landing()
        (self.repo / self.path).unlink()
        self.git("add", "-A"); self.git("commit", "-qm", "removed later")
        self.history(complete=False, only_tip=True)
        self.assertEqual(self.recovered(), "|1")

    def test_saved_report_binds_2000_identities_without_one_large_argument(self):
        landing = self.make_landing()
        source = self.source[self.source.index("report_mirrored() {"):self.source.index("# the merger's turn, all of its waits")]
        tail = """
lag_of() { echo '{}'; }; save_cursor() { :; }; killed() { :; }
queue_api() { printf '%s' "$1" > "$BC/report.json"; return 1; }
REPORT_FAILED=0; KILL_STOP=0; CURSOR=99
indexes=(); for ((i=0; i<2000; i++)); do SEQ[$i]=$((i+1)); ACCEPTANCE[$i]='{"seq":1,"claim":"claim0001","hzKeyId":"production","hzSeq":1712,"acceptedAt":"2026-12-23T00:00:00.000Z"}'; indexes+=("$i"); done
report_mirrored "$LIVE" false "${indexes[@]}"
[[ $REPORT_FAILED == 1 && $CURSOR == 0 && -s $BC/mirror.report-pending.json ]]
"""
        result = self.run_shell(source, tail)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.base / "report.json").read_text())
        self.assertEqual(len(report["acceptances"]), 2000)
        self.assertEqual(report["seqs"], list(range(1, 2001)))
        self.assertEqual(report["mirror_sha"], landing)
        self.assertEqual(report["mergedAt"], self.git("show", "-s", "--format=%cI", landing))
        self.assertEqual(json.loads((self.base / "mirror.report-pending.json").read_text()), report)

    def test_skip_cache_is_bound_to_acceptance(self):
        source = self.source[self.source.index("declare -A SKIP_ID="):self.source.index("# One round's rows:")]
        result = self.run_shell(source, """
touch "$BC/mirror.skip"; SKIP_ID[1]=acceptance_a
skip_note 1 blob basis_changed
[[ $(skip_reason 1 blob) == basis_changed ]]
SKIP_ID[1]=acceptance_b
[[ -z $(skip_reason 1 blob) ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_independent_hz1_counter_requires_persisted_claim_binding(self):
        record = dict(seq=1712, client_batch_id="claim0001-r2-p3", key_id="production", path=self.path,
                      verdict="accepted", sha256=self.sha, git_blob=self.blob, env_commit=self.env_commit,
                      prereqs=[])
        row = dict(seq=1, path=self.path, sha256=self.sha, gitBlob=self.blob, content=self.content,
                   acceptedAt=self.identity["acceptedAt"], acceptance=self.identity,
                   receipt=dict(record=json.dumps(record), sig="signature", key_id="production"))
        source = self.source[self.source.index("round_rows() {"):self.source.index("# Recover reports across")]
        for batch, expected in (("claim0001-r2-p3", "mirrored"), ("otherclaim-p3", "receipt_mismatch")):
            with self.subTest(batch=batch):
                record["client_batch_id"] = batch
                row["receipt"]["record"] = json.dumps(record)
                (self.base / "mirror.rows").write_text(json.dumps(row) + "\n")
                result = self.run_shell(source, """
GOT=1; MORE=0; REPORT_FAILED=0; KILL_STOP=0; SUB_RE='^(proofs|reductions|statements)/[A-Za-z0-9_.-]+[.]lean$'
SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); SENV=(); PREREQS=(); ACC=(); ACCEPTANCE=(); HELD=()
declare -A SKIP_ID=()
sig_ok() { return 0; }
mirror() { receipt_holds; [[ ${#HELD[@]} != 0 ]] || echo mirrored; }
report_already_proved() { echo "$2"; }
report_requeue_identity() { echo "$5"; }
round_rows
""")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), expected)

    def test_planning_requeues_identical_pending_duplicate(self):
        source = self.source[self.source.index("plan_on_live() {"):self.source.index("# Return only the observed acceptance")]
        cache = self.source[self.source.index("declare -A SKIP_ID="):self.source.index("# One round's rows:")]
        result = self.run_shell(cache + source, """
SEQ+=(2); PATHS+=("${PATHS[0]}"); BLOB+=("${BLOB[0]}"); SHA+=("${SHA[0]}")
declare -A RECOVERED=() RECOVERY_UNKNOWN=()
KILL_STOP=0; REPORT_FAILED=0
SKIP_ID[1]=identity_a; SKIP_ID[2]=identity_b; touch "$BC/mirror.skip"
recover_landings() { :; }; basis_on_live() { :; }; recheck_on_live() { :; }; basis_batch() { :; }
message() { echo '[site] 1 files (claim m1)'; }
plan_on_live
[[ ${#ADD[@]} == 1 && ${ADD[0]} == 0 && ${#HELD[@]} == 1 && ${HELD[0]} == 1 && ${#ALREADY[@]} == 0 ]]
[[ $(skip_reason 2 "${BLOB[1]}") == pending_conflict ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_commit_time_uses_persisted_identity_when_display_date_is_missing(self):
        plan = self.section("plan_on_live() {", "# Return only the observed acceptance")
        self.git("hash-object", "-w", "--stdin", input=self.content)
        for accepted_at, expected in ((self.identity["acceptedAt"], "landed"),
                                      ("not-a-date", "held"), ("2999-01-01T00:00:00Z", "held")):
            with self.subTest(accepted_at=accepted_at):
                identity = {**self.identity, "acceptedAt": accepted_at}
                result = self.run_shell(plan, f"""
ACC=(''); ACCEPTANCE=({shlex.quote(json.dumps(identity))})
recover_landings() {{ :; }}; basis_on_live() {{ :; }}; recheck_on_live() {{ :; }}; basis_batch() {{ :; }}
skip_reason() {{ :; }}; message() {{ echo '[site] 1 files (claim m1)'; }}
plan_on_live
if [[ -n $C ]]; then
  [[ $(git -C "$WS" ls-tree "$C" -- "${{PATHS[0]}}") == "100644 blob ${{BLOB[0]}}"$'\\t'"${{PATHS[0]}}" ]]
  echo landed
else
  [[ $DEFERRED == 1 ]]; echo held
fi
""")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), expected)

    def test_recheck_report_kill_stops_plan_before_other_rows_are_classified(self):
        plan = self.source[self.source.index("plan_on_live() {"):self.source.index("# Return only the observed acceptance")]
        reports = self.source[self.source.index("report_already_proved() {"):self.source.index("# The signed env_commit")]
        cache = self.source[self.source.index("declare -A SKIP_ID="):self.source.index("# One round's rows:")]
        (self.base / "recheck-fixture.json").write_text(json.dumps([
            dict(index=0, held_by=None, reason="already_proved:fixture"),
            dict(index=1, held_by=None, reason=None)]))
        result = self.run_shell(cache + plan + reports, """
SEQ+=(2); PATHS+=(statements/other.lean); BLOB+=("${BLOB[0]}"); SHA+=("${SHA[0]}")
declare -A RECOVERED=() RECOVERY_UNKNOWN=() REQUEUED=()
SKIP_ID[1]=identity_a; SKIP_ID[2]=identity_b; touch "$BC/mirror.skip"
REPORT_FAILED=0; KILL_STOP=0; CURSOR=99; ROOT=unused
recover_landings() { :; }; basis_on_live() { :; }; basis_hold() { :; }
basis_batch() { echo wrong > "$BC/classified"; }
timeout() { cat "$BC/recheck-fixture.json"; }
queue_api() { printf '%s' "$1" > "$BC/requeue.json"; return 4; }
save_cursor() { :; }; killed() { echo accept_killed; }
plan_on_live
[[ $KILL_STOP == 1 && $REPORT_FAILED == 1 && -z $C && ! -e $BC/classified && ${#CONFLICT[@]} == 0 && ${#ADD[@]} == 0 ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads((self.base / "requeue.json").read_text())["acceptances"], [self.identity])

    def row(self, **record_changes):
        record = dict(seq=1712, client_batch_id="claim0001-p1", key_id="production", path=self.path,
                      verdict="accepted", sha256=self.sha, git_blob=self.blob, env_commit=self.env_commit,
                      prereqs=[])
        record.update(record_changes)
        row = dict(seq=1, path=self.path, sha256=self.sha, gitBlob=self.blob, content=self.content,
                   acceptedAt=self.identity["acceptedAt"], acceptance=self.identity,
                   receipt=dict(record=json.dumps(record), sig="AAAA", key_id="production"))
        (self.base / "mirror.rows").write_text(json.dumps(row) + "\n")
        return row

    def section(self, start, end):
        return self.source[self.source.index(start):self.source.index(end, self.source.index(start))]

    def row_setup(self):
        return """
GOT=1; MORE=0; SUB_RE='^(proofs|reductions|statements)/[A-Za-z0-9_.-]+[.]lean$'
SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); SENV=(); PREREQS=(); ACC=(); ACCEPTANCE=(); HELD=()
declare -A SKIP_ID=()
"""

    def test_unknown_key_is_distinct_from_a_bad_signature_under_a_known_key(self):
        keydir = self.base / "keys"
        keydir.mkdir()
        private = self.base / "fixture-key"
        subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(private)],
                       capture_output=True, check=True)
        subprocess.run(["openssl", "pkey", "-in", str(private), "-pubout", "-out", str(keydir / "production.pem")],
                       capture_output=True, check=True)
        row = self.row()
        (self.base / "receipt.json").write_text(json.dumps(row["receipt"]))
        source = self.section("sig_ok() {", "# --- the site")
        result = self.run_shell(source, """
KEYDIR=$BC/keys
rc=0; sig_ok "$(cat "$BC/receipt.json")" || rc=$?; [[ $rc == 1 ]]
mv "$KEYDIR/production.pem" "$KEYDIR/rotated.pem"
rc=0; sig_ok "$(cat "$BC/receipt.json")" || rc=$?; [[ $rc == 2 ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_local_hash_failure_leaves_pending_without_saved_requeue(self):
        self.row()
        source = self.section("round_rows() {", "# Recover reports across")
        result = self.run_shell(source, self.row_setup() + """
failing_git() { [[ $1 != hash-object ]] || return 1; command git -C "$WS" "$@"; }
G=(failing_git)
sig_ok() { return 0; }
mirror() { echo unexpected > "$BC/unexpected"; }
queue_api() { echo unexpected > "$BC/unexpected"; }
round_rows
[[ ${#SEQ[@]} == 0 && ! -e $BC/mirror.already-proved.jsonl && ! -e $BC/unexpected ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_non_string_content_is_skipped_before_hashing_or_requeue(self):
        source = self.section("round_rows() {", "# Recover reports across")
        for value in (None, False, 42, [], {}, "missing"):
            with self.subTest(content=value):
                row = self.row()
                if value == "missing":
                    del row["content"]
                else:
                    row["content"] = value
                (self.base / "mirror.rows").write_text(json.dumps(row) + "\n")
                result = self.run_shell(source, self.row_setup() + """
unexpected() { echo unexpected >> "$BC/unexpected"; return 1; }
G=(unexpected)
sig_ok() { unexpected; }; mirror() { unexpected; }; queue_api() { unexpected; }
round_rows
[[ ${#SEQ[@]} == 0 && ${#ROW_HOLD[@]} == 0 && ${#SKIP_ID[@]} == 0 ]]
[[ ! -e $BC/mirror.already-proved.jsonl && ! -e $BC/unexpected ]]
""")
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_mismatch_and_saved_mismatch_wait_for_recovery_before_requeue(self):
        source = self.section("round_rows() {", "# Recover reports across")
        source += self.section("report_already_proved() {", "# Same lint/length")
        source += self.section("plan_on_live() {", "# Return only the observed acceptance")
        source += self.section("declare -A SKIP_ID=", "# One round's rows:")
        for mismatch in ("signature", "blob", "saved"):
            saved = mismatch == "saved"
            for unknown in (False, True):
                with self.subTest(mismatch=mismatch, unknown=unknown):
                    self.row(**({"git_blob": "0" * 40} if mismatch == "blob" else {}))
                    audit = self.base / "mirror.already-proved.jsonl"
                    audit.unlink(missing_ok=True)
                    if saved:
                        audit.write_text(json.dumps(dict(seq=1, acceptance=self.identity, reason="receipt_mismatch")) + "\n")
                    (self.base / "ordering").unlink(missing_ok=True)
                    result = self.run_shell(source, self.row_setup() + f"""
touch "$BC/mirror.skip"
sig_ok() {{ return {1 if mismatch == 'signature' else 0}; }}
recover_landings() {{ echo recovered >> "$BC/ordering"; {'RECOVERY_UNKNOWN[0]=1;' if unknown else ':;'} }}
mirror() {{ [[ ! -e $BC/ordering ]]; plan_on_live; }}
basis_on_live() {{ :; }}; recheck_on_live() {{ :; }}; basis_batch() {{ :; }}
queue_api() {{ [[ $(cat "$BC/ordering") == recovered ]]; echo requeued >> "$BC/ordering"; printf '%s' "$1" > "$BC/requeue.json"; }}
round_rows
[[ ${{#HELD[@]}} == 1 ]]
""")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual((self.base / "ordering").read_text().splitlines(),
                                     ["recovered"] if unknown else ["recovered", "requeued"])
                    self.assertEqual(audit.exists(), saved or not unknown)
                    if not unknown:
                        self.assertEqual(json.loads((self.base / "requeue.json").read_text())["reason"], "receipt_mismatch")
                        self.assertEqual(len(audit.read_text().splitlines()), 1, "saved evidence is retried without duplicating it")

    def test_unknown_key_holds_unlanded_and_recovers_an_existing_landing(self):
        row_source = self.section("round_rows() {", "# Recover reports across")
        recovery = self.section("declare -A RECOVERED=", "# The files in ADD")
        plan = self.section("plan_on_live() {", "# Return only the observed acceptance")
        cache = self.section("declare -A SKIP_ID=", "# One round's rows:")
        reporting = self.section("report_mirrored() {", "# Preserve the candidate")
        for landed in (False, True):
            with self.subTest(landed=landed):
                landing = self.make_landing() if landed else None
                self.row(); self.history()
                result = self.run_shell(row_source + recovery + cache + plan + reporting, self.row_setup() + """
touch "$BC/mirror.skip"
sig_ok() { return 2; }; basis_on_live() { :; }; recheck_on_live() { :; }; basis_batch() { :; }
lag_of() { echo '{}'; }; save_cursor() { :; }
queue_api() { printf '%s' "$1" > "$BC/report.json"; }
mirror() {
  plan_on_live
  if [[ ${#ALREADY[@]} == 1 ]]; then report_mirrored "${RECOVERED[0]}" true 0;
  else [[ ${#HELD[@]} == 1 && ${#ADD[@]} == 0 && -z $C ]]; fi
}
round_rows
[[ ! -e $BC/mirror.already-proved.jsonl ]]
""")
                self.assertEqual(result.returncode, 0, result.stderr)
                if landed:
                    report = json.loads((self.base / "report.json").read_text())
                    self.assertEqual(report["mirror_sha"], landing)
                    self.assertEqual(report["mergedAt"], self.git("show", "-s", "--format=%cI", landing))
                    self.assertTrue(report["already"])
                else:
                    self.assertFalse((self.base / "report.json").exists())

    def test_pending_conflict_is_not_cached_while_history_is_unknown(self):
        cache = self.section("declare -A SKIP_ID=", "# One round's rows:")
        plan = self.section("plan_on_live() {", "# Return only the observed acceptance")
        recheck = self.section("recheck_on_live() {", "# The signed env_commit")
        for via_recheck in (False, True):
            with self.subTest(via_recheck=via_recheck):
                (self.base / "mirror.skip").write_text("")
                (self.base / "recheck-fixture.json").write_text(json.dumps([
                    dict(index=0, held_by=None, reason=None), dict(index=1, held_by=0, reason=None)]))
                source = cache + plan + (recheck if via_recheck else "")
                result = self.run_shell(source, """
SEQ+=(2); PATHS+=("${PATHS[0]}"); BLOB+=("${BLOB[0]}"); SHA+=("${SHA[0]}"); ACC+=("${ACC[0]}")
SKIP_ID[1]=identity_a; SKIP_ID[2]=identity_b
recover_landings() { RECOVERY_UNKNOWN[1]=1; }; basis_on_live() { :; }; basis_batch() { :; }; basis_hold() { :; }
message() { echo '[site] 1 files (claim m1)'; }
timeout() { cat "$BC/recheck-fixture.json"; }
report_already_proved() { echo unexpected > "$BC/unexpected"; }
""" + ("" if via_recheck else "recheck_on_live() { :; }\n") + """
plan_on_live
[[ ${#ADD[@]} == 1 && ${ADD[0]} == 0 && ${#HELD[@]} == 1 && ${HELD[0]} == 1 ]]
[[ ! -s $BC/mirror.skip && ! -e $BC/unexpected ]]
""")
                self.assertEqual(result.returncode, 0, result.stderr)

    def history_api(self, pages):
        """The real shell pager with a file-backed curl double: no socket or Git fetch."""
        (self.base / "api-pages.json").write_text(json.dumps(pages))
        (self.base / "api-calls").unlink(missing_ok=True)
        (self.base / "fake-curl.py").write_text(r"""
import json, pathlib, sys, urllib.parse
base = pathlib.Path(sys.argv[1]); args = sys.argv[2:]
url = next(x for x in args if x.startswith('https://'))
sha = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)['sha'][0]
with (base / 'api-calls').open('a') as out: out.write(sha + '\n')
pages = json.loads((base / 'api-pages.json').read_text())
reply = pages.get(sha, {'status': 500, 'body': {'unexpected': sha}})
if isinstance(reply, list): reply = {'status': 200, 'body': reply}
pathlib.Path(args[args.index('--output') + 1]).write_text(json.dumps(reply.get('body', {})))
pathlib.Path(args[args.index('--dump-header') + 1]).write_text(reply.get('headers', ''))
print(reply.get('status', 200), end='')
""")
        return self.section("mirror_history() {", "# The latest merger") + self.section("compare_paused() {", "compare_proven() {") + """
COMPARE_STOP=0; COMPARE_REPO=owner/repo; COMPARE_API=https://github.test; GH_TOKEN=fixture
BASIS_COMPARE_LEFT=90; BASIS_LEFT=1000; BASIS_ENV_S=1
basis_budget() { :; }; basis_cap() { BASIS_CAP=$1; }
timeout() { shift 3; "$@"; }
curl() { python3 -I "$BC/fake-curl.py" "$BC" "$@"; }
"""

    def api_calls(self):
        path = self.base / "api-calls"
        return path.read_text().splitlines() if path.exists() else []

    def test_history_jumps_over_branch_heavy_page_to_first_parent(self):
        branches = [f"{i:040x}" for i in range(1, 100)]
        pages = {LIVE: [commit(LIVE, [PARENT, branches[0]])] + [commit(b) for b in branches],
                 PARENT: [commit(PARENT, [ROOT_SHA]), commit(ROOT_SHA)]}
        result = self.run_shell(self.history_api(pages), f"""
LIVE={LIVE}; SENV=({ROOT_SHA}); ACC=(1797984000)
mirror_history
jq -e '.complete and ([.commits[].sha] == ["{LIVE}","{PARENT}","{ROOT_SHA}"])' "$HISTORY_FILE" >/dev/null
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.api_calls(), [LIVE, PARENT])

    def test_history_walks_past_one_hundred_linear_commits(self):
        keys = [f"{i:040x}" for i in range(1000, 1125)]
        pages = {keys[0]: [commit(keys[i], [keys[i + 1]]) for i in range(100)],
                 keys[100]: [commit(keys[i], [keys[i + 1]]) for i in range(100, 124)] + [commit(keys[-1])]}
        result = self.run_shell(self.history_api(pages), f"""
LIVE={keys[0]}; SENV=({keys[-1]}); ACC=(1797984000)
mirror_history
jq -e '.complete and (.commits | length == 125)' "$HISTORY_FILE" >/dev/null
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.api_calls(), [keys[0], keys[100]])

    def test_history_stops_at_pushed_parent_or_signed_environment(self):
        for stop in ("pushed", "parent", "env"):
            with self.subTest(stop=stop):
                (self.base / "mirror.history" / (LIVE + ".json")).unlink(missing_ok=True)
                pages = {LIVE: [commit(LIVE, [PARENT])], PARENT: [commit(PARENT, [ROOT_SHA])]}
                call = f"mirror_history --push {PARENT} {ROOT_SHA}" if stop == "pushed" else (
                       f"mirror_history --push {BRANCH} {PARENT}" if stop == "parent" else "mirror_history")
                result = self.run_shell(self.history_api(pages), f"""
LIVE={LIVE}; SENV=({PARENT if stop == 'env' else ROOT_SHA}); ACC=(1797984000)
{call}
jq -e '(.complete | not) and (.commits | length == 2)' "$HISTORY_FILE" >/dev/null
""")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(self.api_calls(), [LIVE, PARENT])

    def test_history_page_cap_preserves_cursor_for_a_later_pass(self):
        keys = [f"{i:040x}" for i in range(2000, 2023)]
        pages = {keys[i]: [commit(keys[i], [keys[i + 1]])] for i in range(22)}
        pages[keys[-1]] = [commit(keys[-1])]
        result = self.run_shell(self.history_api(pages), f"""
LIVE={keys[0]}; SENV=({keys[-1]}); ACC=(1797984000)
mirror_history
[[ $(wc -l < "$BC/api-calls" | tr -d ' ') == 10 ]]
jq -e '(.complete | not) and (.commits | length == 10)' "$HISTORY_FILE" >/dev/null
mirror_history
[[ $(wc -l < "$BC/api-calls" | tr -d ' ') == 20 ]]
jq -e '(.complete | not) and (.commits | length == 20)' "$HISTORY_FILE" >/dev/null
mirror_history
jq -e '.complete and (.commits | length == 23)' "$HISTORY_FILE" >/dev/null
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.api_calls(), keys, "later passes resume at parent[0], never repeats page one")

    def test_history_keeps_walking_until_all_signed_environments_are_reached(self):
        pages = {LIVE: [commit(LIVE, [PARENT])],
                 PARENT: [commit(PARENT, [ROOT_SHA], date="2026-12-22T23:59:59Z")],
                 ROOT_SHA: [commit(ROOT_SHA, [BRANCH], date="2026-12-22T23:59:57Z")]}
        result = self.run_shell(self.history_api(pages), f"""
LIVE={LIVE}; SEQ=(1 2); SENV=({PARENT} {ROOT_SHA}); ACC=(1797984000 1797983998)
mirror_history
jq -e '(.complete | not) and (.commits | length == 3)' "$HISTORY_FILE" >/dev/null
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.api_calls(), [LIVE, PARENT, ROOT_SHA])

    def test_nonmonotonic_date_at_page_boundary_never_requeues_a_landing(self):
        # Neon: M1 lands after acceptance, but its child M2 has an older clock.
        # Ninety-nine newer commits put M2 at the end of page one and M1 on page two.
        self.identity["acceptedAt"] = "2026-12-23T00:00:10Z"
        self.env["GIT_COMMITTER_DATE"] = "2026-12-23T00:00:11Z"
        landing = self.make_landing()
        tree = self.git("rev-parse", "HEAD^{tree}")
        self.env["GIT_COMMITTER_DATE"] = "2026-12-23T00:00:08Z"
        backwards = self.git("commit-tree", tree, "-p", landing, "-m", "M2 with an older clock")
        self.env["GIT_COMMITTER_DATE"] = "2026-12-23T00:00:12Z"
        tip = backwards
        for i in range(99):
            tip = self.git("commit-tree", tree, "-p", tip, "-m", f"later {i}")
        self.git("reset", "--hard", tip)
        chain = [commit(c, self.git("show", "-s", "--format=%P", c).split(),
                        self.git("show", "-s", "--format=%B", c), self.git("show", "-s", "--format=%cI", c))
                 for c in self.git("rev-list", "--first-parent", "HEAD").splitlines()]
        self.assertEqual([chain[99]["sha"], chain[100]["sha"]], [backwards, landing])
        source = self.section("declare -A RECOVERED=", "# The files in ADD")
        source += self.section("declare -A SKIP_ID=", "# One round's rows:")
        source += self.section("plan_on_live() {", "# Return only the observed acceptance")
        source += self.section("report_mirrored() {", "# Preserve the candidate")
        for available in (False, True):
            with self.subTest(second_page_available=available):
                (self.base / "mirror.history" / (tip + ".json")).unlink(missing_ok=True)
                pages = {tip: chain[:100], landing: chain[100:] if available else dict(status=503)}
                result = self.run_shell(source + self.history_api(pages), """
ACC=(1797984010); touch "$BC/mirror.skip"
basis_on_live() { :; }; recheck_on_live() { :; }; basis_batch() { :; }; basis_hold() { :; }
lag_of() { echo '{}'; }; save_cursor() { :; }
queue_api() { printf '%s' "$1" > "$BC/report.json"; }
plan_on_live
[[ ${#CONFLICT[@]} == 0 && ${#ADD[@]} == 0 && ! -s $BC/mirror.skip && ! -e $BC/mirror.already-proved.jsonl ]]
""" + (f"""
[[ ${{RECOVERED[0]}} == {landing} && -z ${{RECOVERY_UNKNOWN[0]:-}} && ${{ALREADY[*]}} == 0 && ${{#HELD[@]}} == 0 ]]
report_mirrored "${{RECOVERED[0]}}" true 0
""" if available else """
[[ -z ${RECOVERED[0]:-} && ${RECOVERY_UNKNOWN[0]} == 1 && ${HELD[*]} == 0 && ${#ALREADY[@]} == 0 ]]
[[ ! -e $BC/report.json ]]
"""))
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(self.api_calls(), [tip, landing])
                if available:
                    report = json.loads((self.base / "report.json").read_text())
                    self.assertEqual(report["mirror_sha"], landing)
                    self.assertEqual(report["acceptances"], [self.identity])
                    self.assertTrue(report["already"])

    def test_incomplete_history_marks_only_unrecovered_unreached_environments_unknown(self):
        pages = {LIVE: [commit(LIVE, [PARENT, BRANCH]), commit(BRANCH),
                        commit(PARENT, [ROOT_SHA], date="2026-12-22T23:59:59Z")]}
        source = self.section("declare -A RECOVERED=", "# The files in ADD")
        result = self.run_shell(source + self.history_api(pages), f"""
LIVE={LIVE}; SEQ=(1 2 3 4); SENV=({LIVE} {PARENT} {BRANCH} {ROOT_SHA}); ACC=(1797984000 1797984000 1797984000 '')
recover_landings
[[ ${{#RECOVERED[@]}} == 0 && ${{#RECOVERY_UNKNOWN[@]}} == 2 ]]
[[ -z ${{RECOVERY_UNKNOWN[0]:-}} && -z ${{RECOVERY_UNKNOWN[1]:-}} && ${{RECOVERY_UNKNOWN[2]}} == 1 && ${{RECOVERY_UNKNOWN[3]}} == 1 ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.api_calls(), [LIVE, ROOT_SHA])

    def test_later_history_rate_limit_keeps_evidence_and_honors_retry_after(self):
        for status, header, expected in ((403, "Retry-After: 120\r\n", 1797984120),
                (429, "Retry-After: Wed, 23 Dec 2026 00:03:00 GMT\r\n", 1797984180)):
            with self.subTest(status=status):
                (self.base / "mirror.history" / (LIVE + ".json")).unlink(missing_ok=True)
                (self.base / "mirror.api-until").unlink(missing_ok=True)
                pages = {LIVE: [commit(LIVE, [PARENT])], PARENT: dict(status=status, headers=header)}
                result = self.run_shell(self.history_api(pages), f"""
LIVE={LIVE}; SENV=({ROOT_SHA}); ACC=(1797984000); now=1797984000
date() {{ echo "$now"; }}
mirror_history
[[ $COMPARE_STOP == 1 && $(cat "$BC/mirror.api-until") == {expected} ]]
jq -e '(.complete | not) and (.commits | length == 1)' "$HISTORY_FILE" >/dev/null
COMPARE_STOP=0; mirror_history
[[ $(wc -l < "$BC/api-calls" | tr -d ' ') == 2 ]]
now={expected}
jq --arg p "{PARENT}" '.[$p] = [{{sha:$p, parents:[], commit:{{message:"root",committer:{{date:"2026-12-23T00:00:00Z"}}}}}}]' "$BC/api-pages.json" > "$BC/api-pages.tmp"
mv "$BC/api-pages.tmp" "$BC/api-pages.json"
mirror_history
jq -e '.complete and (.commits | length == 2)' "$HISTORY_FILE" >/dev/null
""")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(self.api_calls(), [LIVE, PARENT, PARENT], "after Retry-After only the missing page is fetched")

    def test_saved_push_survives_unknown_recovery_then_reports_original_landing(self):
        landing = self.make_landing()
        (self.repo / self.path).write_text("later replacement")
        self.git("add", "-A"); self.git("commit", "-qm", "replacement")
        self.history(complete=False, only_tip=True)
        pending = self.section("save_push_pending() {", "# the merger's turn")
        recovery = self.section("recover_pushed() {", "# .github/publisher-lanes")
        reporting = self.section("report_mirrored() {", "# Preserve the candidate")
        landed = self.section("landed() {", 'REPORT_FAILED=0; PUSHED=""; KILL_STOP=0; C=""')
        source = pending + recovery + reporting + landed
        result = self.run_shell(source, f"""
C={landing}; MID=m123; ADD=(0)
save_push_pending
cp "$BC/mirror.push-pending.json" "$BC/original-pending.json"
SEQ=(999); ACCEPTANCE=('{{"seq":999}}')
fetch_main() {{ :; }}
rc=0; resume_push_pending || rc=$?
[[ $rc == 2 && -f $BC/mirror.push-pending.json && ! -e $BC/mirror.report-pending.json ]]
cmp "$BC/original-pending.json" "$BC/mirror.push-pending.json"
[[ $PUSHED == {landing} && $MID == m123 && ${{SEQ[0]}} == 1 ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        evidence = json.loads((self.base / "mirror.push-pending.json").read_text())
        self.assertEqual(evidence["pushed"], landing)
        self.assertEqual(evidence["mergedAt"], self.git("show", "-s", "--format=%cI", landing))
        self.assertEqual(evidence["rows"][0]["acceptance"], self.identity)
        self.history()
        result = self.run_shell(source, """
fetch_main() { :; }; lag_of() { echo '{}'; }; save_cursor() { :; }
queue_api() { printf '%s' "$1" > "$BC/recovered-report.json"; }
resume_push_pending
[[ ! -e $BC/mirror.push-pending.json && ! -e $BC/mirror.report-pending.json && -z $PUSHED ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.base / "recovered-report.json").read_text())
        self.assertEqual(report["mirror_sha"], landing)
        self.assertEqual(report["mergedAt"], self.git("show", "-s", "--format=%cI", landing))
        self.assertEqual(report["acceptances"], [self.identity])

    def test_saved_push_recovers_after_depth_one_fetch_grafts_its_parent(self):
        landing = self.make_landing()
        # A large batch message must not break the raw-header pipe under pipefail.
        message = self.git("show", "-s", "--format=%B", landing) + "\n" + "audit detail\n" * 20000
        self.git("commit", "--amend", "-q", "-F", "-", input=message)
        landing = self.git("rev-parse", "HEAD")
        self.history()
        origin = self.base / "origin.git"
        subprocess.run(["git", "clone", "-q", "--bare", str(self.repo), str(origin)], check=True, env=self.env)
        self.git("remote", "add", "origin", origin.as_uri())
        self.git("push", "-q", "origin", f"{landing}:refs/heads/main")
        source = self.section("fetch_main() {", "# Bounded first-parent pages")
        source += self.section("save_push_pending() {", "# the merger's turn")
        source += self.section("recover_pushed() {", "# .github/publisher-lanes")
        source += self.section("report_mirrored() {", "# Preserve the candidate")
        source += self.section("landed() {", 'REPORT_FAILED=0; PUSHED=""; KILL_STOP=0; C=""')
        source += "\ntime_left() { :; }; lag_of() { echo '{}'; }; save_cursor() { :; }\n"
        result = self.run_shell(source, f"""
C={landing}; MID=m123; ADD=(0)
save_push_pending
cp "$BC/mirror.push-pending.json" "$BC/original-pending.json"
fetch_main
[[ $LIVE == {landing} ]]
grep -qxF '{landing}' "$WS/.git/shallow"
if GIT_NO_LAZY_FETCH=1 "${{G[@]}}" rev-parse --verify "$C^" >/dev/null 2>&1; then exit 1; fi
queue_api() {{ printf '%s' "$1" > "$BC/tip-report.json"; }}
resume_push_pending
[[ ! -e $BC/mirror.push-pending.json && ! -e $BC/mirror.report-pending.json && -z $PUSHED ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        # Once main advances, the old landing remains in shallow; another pass
        # must still recover the original identities and timestamp, not the new tip.
        tree = self.git("rev-parse", "HEAD^{tree}")
        descendant = subprocess.check_output(["git", "--git-dir", str(origin), "commit-tree", tree,
                                              "-p", landing, "-m", "later main"], text=True, env=self.env).strip()
        subprocess.run(["git", "--git-dir", str(origin), "update-ref", "refs/heads/main", descendant],
                       check=True, env=self.env)
        history = json.loads((self.base / "history.json").read_text())
        history["commits"].insert(0, dict(sha=descendant, parents=[landing], message="later main", time=1797984001))
        (self.base / "history.json").write_text(json.dumps(history))
        result = self.run_shell(source, f"""
cp "$BC/original-pending.json" "$BC/mirror.push-pending.json"
queue_api() {{ printf '%s' "$1" > "$BC/descendant-report.json"; }}
resume_push_pending
[[ $LIVE == {descendant} && ! -e $BC/mirror.push-pending.json && ! -e $BC/mirror.report-pending.json && -z $PUSHED ]]
grep -qxF '{landing}' "$WS/.git/shallow"
if GIT_NO_LAZY_FETCH=1 "${{G[@]}}" rev-parse --verify '{landing}^' >/dev/null 2>&1; then exit 1; fi
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        for name in ("tip-report.json", "descendant-report.json"):
            report = json.loads((self.base / name).read_text())
            self.assertEqual(report["mirror_sha"], landing)
            self.assertEqual(report["mergedAt"], self.git("show", "-s", "--format=%cI", landing))
            self.assertEqual(report["acceptances"], [self.identity])

    def test_saved_candidate_never_landed_is_not_reported(self):
        candidate = self.make_landing()
        self.git("reset", "--hard", self.env_commit)
        source = self.section("save_push_pending() {", "# the merger's turn")
        source += self.section("recover_pushed() {", "# .github/publisher-lanes")
        result = self.run_shell(source, f"""
C={candidate}; MID=m123; ADD=(0)
save_push_pending
fetch_main() {{ :; }}
landed() {{ echo unexpected > "$BC/unexpected"; }}
resume_push_pending
[[ ! -e $BC/mirror.push-pending.json && ! -e $BC/unexpected && -z $PUSHED ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_old_report_file_is_upgraded_with_commit_time_before_retry(self):
        landing = self.make_landing()
        report = dict(action="mirrored", seqs=[1], acceptances=[self.identity], mirror_sha=landing)
        (self.base / "mirror.report-pending.json").write_text(json.dumps(report))
        block = self.section('REPORT_FAILED=0; PUSHED=""; KILL_STOP=0; C=""', 'log "rounds of at most')
        result = self.run_shell("", """
ACCEPT_MIRROR_REPORT_ONLY=1
save_cursor() { :; }
queue_api() { printf '%s' "$1" > "$BC/upgraded-report.json"; return 1; }
""" + block)
        self.assertEqual(result.returncode, 5, result.stderr)
        report["mergedAt"] = self.git("show", "-s", "--format=%cI", landing)
        self.assertEqual(json.loads((self.base / "upgraded-report.json").read_text()), report)
        self.assertEqual(json.loads((self.base / "mirror.report-pending.json").read_text()), report)

    def test_report_only_drain_retries_exact_report_without_new_rows(self):
        start = self.source.index('REPORT_FAILED=0; PUSHED=""; KILL_STOP=0; C=""')
        end = self.source.index('log "rounds of at most', start)
        block = self.source[start:end]
        saved = self.base / "mirror.report-pending.json"
        landing = self.make_landing()
        report = dict(action="mirrored", seqs=[1], acceptances=[self.identity], mirror_sha=landing,
                      mergedAt=self.git("show", "-s", "--format=%cI", landing))
        for code in (1, 0):
            with self.subTest(code=code):
                saved.write_text(json.dumps(report))
                result = self.run_shell("", f"""
ACCEPT_MIRROR_REPORT_ONLY=1; CURSOR=99
save_cursor() {{ :; }}
queue_api() {{ printf '%s' "$1" > "$BC/drained.json"; return {code}; }}
""" + block)
                self.assertEqual(result.returncode, 5 if code else 0, result.stderr)
                self.assertEqual(saved.exists(), bool(code))
                self.assertEqual(json.loads((self.base / "drained.json").read_text()), report)


if __name__ == "__main__":
    unittest.main()
