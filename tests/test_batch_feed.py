#!/usr/bin/env python3
"""The batch checker's feeder (.github/batch_feed.py): which answered heads a round takes again, and when none.
Run: python3 tests/test_batch_feed.py"""
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stderr

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".github"))
sys.path.insert(1, str(ROOT / "tools"))
import batch_feed  # noqa: E402

NOW = 1_800_000_000


def head(n):
    return f"{n:02d}" + "b" * 38


def merge(n):
    return f"{n:02d}" + "c" * 38


class Feed(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.out = Path(self.dir.name)
        for name in ("BATCH_FEED_QUEUE", "BATCH_FEED_STALE"):
            os.environ.pop(name, None)
        os.environ["BATCH_FEED_MAX"] = "10"
        self.write("green-queue.tsv", f"{NOW - 60}\n")
        for name in ("done.tsv", "rej.tsv", "reviewed.tsv", "recheck.tsv"):
            self.write(name, "")
        self.main = {"statements/A.lean", "statements/B.lean", "statements/C.lean", "proofs/Done.lean",
                     "statements/Done.lean", "statements/P1.lean", "statements/P2.lean", "statements/P3.lean"}
        self.now = NOW
        self.not_taken = set()

    def write(self, name, text):
        (self.out / name).write_text(text)

    def add(self, name, *rows):
        with open(self.out / name, "a") as f:
            for r in rows:
                f.write("\t".join(map(str, r)) + "\n")

    def paths(self, **by_number):
        self.add("feed-paths.tsv", *[(n[1:], head(int(n[1:])), p) for n, p in by_number.items()])

    def seed_seen(self, at, **extra):
        """main-seen.tsv as if the feeder had run before: every file of main seen at `at`, some at other times."""
        seen = {n: at for n in self.main}
        seen.update(extra)
        self.write("main-seen.tsv", "".join(f"{n}\t{t}\n" for n, t in sorted(seen.items())))

    def run_select(self, open_numbers, hold="", flags=frozenset()):
        open_heads = {(str(n), head(n)): merge(n) for n in open_numbers}
        err = io.StringIO()
        with redirect_stderr(err):
            picked = batch_feed.select(self.out, self.out / "repo", open_heads, self.main, hold, self.now, set(flags))
            batch_feed.listed(self.out, picked)
            took = {key for key, _, _ in picked if int(key[0]) not in self.not_taken}
            batch_feed.taken(self.out, picked, took, self.main, self.now)
        self.log = err.getvalue()
        return sorted(int(k[0]) for k in took)

    def test_first_round_gives_each_old_failure_one_recheck(self):
        self.paths(p1="proofs/A.lean", p2="proofs/B.lean")
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"))
        self.add("rej.tsv", (2, head(2), "2026-01-15T00:00:00Z"))
        self.assertEqual(self.run_select([1, 2]), [1, 2])       # (no main-seen.tsv yet: every file "new" now)
        recheck = (self.out / "recheck.tsv").read_text().splitlines()
        self.assertEqual(sorted(r.split("\t")[0] for r in recheck), ["1", "2"])
        self.assertIn("fed 2 of 2 picked (batch-failed 1, check-failed 1)", self.log)
        self.write("recheck.tsv", "")
        self.now += 3 * 86400
        self.write("green-queue.tsv", f"{self.now}\n")
        self.assertEqual(self.run_select([1, 2]), [])           # (nothing new on main since: not again)
        self.assertIn("fed 0 of 0 picked", self.log)

    def test_failed_only_after_a_prerequisite_lands(self):
        self.paths(p1="proofs/A.lean", p2="proofs/B.lean", p3="reductions/C.R1.lean")
        self.seed_seen(NOW - 99999, **{"statements/B.lean": NOW - 100})
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"), (2, head(2), NOW - 30000, "failed"),
                 (3, head(3), NOW - 30000, "failed"))
        # 1: statement older than the answer; 2: statement landed after it; 3: statement there long before
        self.assertEqual(self.run_select([1, 2, 3]), [2])
        self.write("recheck.tsv", "")
        self.seed_seen(NOW - 99999, **{"statements/B.lean": NOW - 100, "statements/C.lean": NOW - 50})
        self.assertEqual(self.run_select([1, 3]), [3])           # (C landed after 3's answer now)

    def test_new_files_are_dated_by_the_round_that_first_sees_them(self):
        self.paths(p1="proofs/Late.lean")
        self.seed_seen(NOW - 99999)
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"))
        self.assertEqual(self.run_select([1]), [])               # (its statement not on main yet)
        self.main.add("statements/Late.lean")
        self.now += 600
        self.write("green-queue.tsv", f"{self.now}\n")
        self.assertEqual(self.run_select([1]), [1])              # (it landed after the answer)
        seen = dict(line.split("\t") for line in (self.out / "main-seen.tsv").read_text().splitlines())
        self.assertEqual(seen["statements/Late.lean"], str(self.now))
        self.assertEqual(seen["statements/A.lean"], str(NOW - 99999))

    def test_a_pick_the_round_does_not_take_keeps_its_turn(self):
        self.paths(p1="proofs/A.lean")
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"))
        self.not_taken = {1}
        self.assertEqual(self.run_select([1]), [])
        self.assertEqual((self.out / "recheck.tsv").read_text(), "")          # (listed, then taken out again)
        self.assertFalse((self.out / "feed.tsv").exists() and (self.out / "feed.tsv").read_text())
        self.not_taken = set()
        self.assertEqual(self.run_select([1]), [1])                           # (its turn kept)
        self.assertEqual(len((self.out / "recheck.tsv").read_text().splitlines()), 1)

    def test_an_answer_of_the_last_six_hours_is_left_alone(self):
        self.paths(p1="proofs/A.lean", p2="proofs/B.lean")
        self.add("done.tsv", (1, head(1), NOW - 3600, "failed"), (2, head(2), NOW - 7 * 3600, "failed"))
        self.assertEqual(self.run_select([1, 2]), [2])

    def test_rejection_time_counts(self):
        import datetime
        self.paths(p2="proofs/B.lean", p3="proofs/C.lean")
        self.now = int(datetime.datetime(2027, 1, 15, 20, 0, tzinfo=datetime.timezone.utc).timestamp())
        self.write("green-queue.tsv", f"{self.now}\n")
        self.seed_seen(self.now - 99999, **{"statements/C.lean": self.now - 3600})
        self.add("rej.tsv", (2, head(2), "2027-01-15T07:00:00Z"), (3, head(3), "2027-01-15T07:00:00Z"))
        # 2: its statement was on main long before the rejection; 3: C landed after it
        self.assertEqual(self.run_select([2, 3]), [3])

    def test_dotted_and_chained_ids_are_flagged(self):
        self.main |= {"statements/Deep.a.lean", "statements/R.lean", "reductions/R.R1.lean", "statements/R.R1.H2.lean"}
        self.paths(p1="reductions/Deep.a.R1.lean", p2="proofs/R.R1.H2.lean", p3="proofs/A.lean")
        self.add("done.tsv", *[(n, head(n), NOW - 30000, "failed") for n in (1, 2, 3)])
        self.assertEqual(self.run_select([1, 2, 3], flags={"Deep.a", "R"}), [3])
        self.assertEqual(batch_feed.problems("proofs/R.R1.H2.lean"), {"R.R1.H2", "R.R1", "R"})
        self.assertEqual(batch_feed.problems("reductions/Deep.a.R1.lean"), {"Deep.a.R1", "Deep.a"})

    def test_heads_set_aside_by_the_round_are_never_fed(self):
        repo = self.out / "repo" / ".github"
        repo.mkdir(parents=True)
        self.paths(p1="proofs/A.lean", p2="proofs/B.lean", p3="proofs/C.lean", p4="proofs/P1.lean")
        self.add("done.tsv", *[(n, head(n), NOW - 30000, "failed") for n in (1, 2, 3, 4)])
        self.add("memory.tsv", (1, head(1), 1, NOW - 100))
        (repo / "batch-check-large.tsv").write_text(f"2\t{head(2)}\n")
        self.add("tried.tsv", (3, head(3), 3, NOW - 100))
        self.assertEqual(self.run_select([1, 2, 3, 4]), [4])

    def test_order_real_landing_then_faults_then_unknown_dates(self):
        self.main |= {"statements/Old.lean", "statements/New.lean"}
        self.seed_seen(batch_feed.UNKNOWN, **{"statements/New.lean": NOW - 100})
        self.paths(p1="proofs/Old.lean", p2="proofs/A.lean", p5="proofs/New.lean")
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"), (2, head(2), NOW - 90000, "fault"),
                 (5, head(5), NOW - 30000, "failed"))
        os.environ["BATCH_FEED_MAX"] = "1"
        self.assertEqual(self.run_select([1, 2, 5]), [5])
        self.assertIn("3 eligible (1 whose prerequisite landed after the answer, 1 faults, 1 with prerequisites of "
                      "unknown date)", self.log)
        self.write("recheck.tsv", "")
        self.assertEqual(self.run_select([1, 2, 5]), [2])
        self.write("recheck.tsv", "")
        self.assertEqual(self.run_select([1, 2, 5]), [1])
        self.write("recheck.tsv", "")
        self.assertEqual(self.run_select([1, 2, 5]), [])        # (each once)

    def test_first_round_dates_files_already_on_main_as_unknown(self):
        self.paths(p1="proofs/A.lean")
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"))
        self.run_select([1])
        seen = dict(line.split("\t") for line in (self.out / "main-seen.tsv").read_text().splitlines())
        self.assertEqual(seen["statements/A.lean"], str(batch_feed.UNKNOWN))

    def test_statement_still_missing_means_no_feed(self):
        self.paths(p1="proofs/Missing.lean")
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"))
        self.assertEqual(self.run_select([1]), [])

    def test_fault_once_a_day(self):
        self.paths(p1="proofs/A.lean")
        self.seed_seen(NOW - 99999)
        self.add("done.tsv", (1, head(1), NOW - 30000, "fault"))
        self.assertEqual(self.run_select([1]), [])               # (a fault of 8 h ago: not yet a day)
        self.write("done.tsv", "")
        self.add("done.tsv", (1, head(1), NOW - 90000, "fault"))
        self.assertEqual(self.run_select([1]), [1])
        self.write("recheck.tsv", "")
        self.now += 3600
        self.write("green-queue.tsv", f"{self.now}\n")
        self.assertEqual(self.run_select([1]), [])
        self.now += 86400
        self.write("green-queue.tsv", f"{self.now}\n")
        self.assertEqual(self.run_select([1]), [1])

    def test_never_on_main_green_reviewed_queued_flagged_held(self):
        self.paths(p1="proofs/Done.lean", p2="proofs/A.lean", p3="proofs/B.lean", p4="proofs/C.lean",
                   p6="proofs/P1.lean", p7="reductions/B.R1.lean", p8="proofs/P2.lean")
        self.add("done.tsv", *[(n, head(n), NOW - 30000, "failed") for n in (1, 2, 3, 4, 7, 8)])
        self.add("rej.tsv", (6, head(6), "2026-01-15T00:00:00Z", "green"))
        self.add("reviewed.tsv", (2, head(2)))
        self.add("green-queue.tsv", (8, head(8)))
        got = self.run_select(range(1, 9), hold=f"|3@{head(3)}|", flags={"C", "B"})
        # 1 on main, 2 reviewed, 3 held, 4 flagged, 6 green, 7 a reduction of a flagged problem, 8 in the ready queue
        self.assertEqual(got, [])

    def test_earliest_open_pull_request_per_path(self):
        self.paths(p3="proofs/A.lean", p5="proofs/A.lean", p9="proofs/B.lean")
        self.add("done.tsv", (5, head(5), NOW - 30000, "failed"), (9, head(9), NOW - 30000, "failed"))
        self.assertEqual(self.run_select([3, 5, 9]), [9])       # (3 open and earlier, no answer: 5 waits for it)
        self.write("recheck.tsv", "")
        (self.out / "main-seen.tsv").unlink()                    # (as on a first round again)
        self.assertEqual(self.run_select([5]), [5])              # (3 closed: 5 is the earliest open one)

    def test_paths_from_census_routes_and_conflicts(self):
        self.add("routes.tsv", (merge(1), head(1), "proofs/A.lean"), (merge(2), head(2), "proofs/B.lean"),
                 (merge(7), head(3), "proofs/C.lean"))            # (3's head under another merge: not its route)
        self.add("head-routes.tsv", (4, head(4), "proofs/C.lean"))
        self.paths(p2="proofs/P1.lean")                          # (disagrees with routes.tsv: no path)
        self.add("done.tsv", *[(n, head(n), NOW - 30000, "failed") for n in (1, 2, 3, 4)])
        self.assertEqual(self.run_select([1, 2, 3, 4]), [1, 4])

    def test_at_most_max(self):
        self.paths(**{f"p{n}": f"proofs/P{n}.lean" for n in range(1, 4)})
        self.add("done.tsv", *[(n, head(n), NOW - 30000, "failed") for n in range(1, 4)])
        os.environ["BATCH_FEED_MAX"] = "2"
        self.assertEqual(self.run_select(range(1, 4)), [1, 2])
        self.write("recheck.tsv", "")
        self.assertEqual(self.run_select(range(1, 4)), [3])

    def test_queue_full_stale_unreadable_or_flags_unreadable_feeds_none(self):
        self.paths(p1="proofs/A.lean")
        self.add("done.tsv", (1, head(1), NOW - 30000, "failed"))
        self.add("green-queue.tsv", *[(n + 100, head(n)) for n in range(200)])
        self.assertEqual(self.run_select([1]), [])
        self.assertIn("queue 200 (feeds below 200): fed 0", self.log)
        self.write("green-queue.tsv", f"{NOW - 901}\n")
        self.assertEqual(self.run_select([1]), [])
        self.assertIn("unreadable or stale", self.log)
        (self.out / "green-queue.tsv").unlink()
        self.assertEqual(self.run_select([1]), [])
        self.write("green-queue.tsv", f"{NOW}\n")
        open_heads = {("1", head(1)): merge(1)}
        with redirect_stderr(io.StringIO()):
            self.assertEqual(batch_feed.select(self.out, self.out, open_heads, self.main, "", NOW, None), [])
        self.assertEqual(self.run_select([1]), [1])

    def test_off_by_default(self):
        base = Path(self.dir.name) / "repo"
        (base / ".github").mkdir(parents=True)
        os.environ.pop("BATCH_FEED_MAX", None)
        self.assertFalse(batch_feed.enabled(base))
        os.environ["BATCH_FEED_MAX"] = "5"
        self.assertFalse(batch_feed.enabled(base))
        (base / ".github/batch-check-feed").write_text("on\n")
        self.assertTrue(batch_feed.enabled(base))
        os.environ["BATCH_FEED_MAX"] = "0"
        self.assertFalse(batch_feed.enabled(base))

    def test_record_paths_keeps_first_seen_and_valid_files(self):
        batch_feed.record_paths(self.out, [("1", head(1), "proofs/A.lean"), ("2", head(2), "-"),
                                           ("3", head(3), "../x")])
        batch_feed.record_paths(self.out, [("1", head(1), "proofs/A.lean"), ("4", head(4), "statements/Z.lean")])
        self.assertEqual(batch_feed.known_paths(self.out),
                         {("1", head(1)): "proofs/A.lean", ("4", head(4)): "statements/Z.lean"})

    def test_prerequisites_match_proof_checkout(self):
        import proof_checkout
        for path in ("proofs/A.lean", "reductions/A.R1.lean", "reductions/A.R1.H2.R3.lean", "statements/A.lean",
                     "proofs/A.R1.H2.lean"):
            self.assertEqual(batch_feed.prerequisites(path), proof_checkout.lint_prerequisites(path), path)

    def test_flags(self):
        files = {"content/open_review.json": json.dumps({"flagged": {"A": 1}}),
                 "content/community_review.json": json.dumps({"flagged": {"B": 1}})}
        self.assertEqual(batch_feed.flagged(files.__getitem__), {"A", "B"})
        self.assertIsNone(batch_feed.flagged(lambda name: (_ for _ in ()).throw(OSError())))
        files["content/open_review.json"] = json.dumps({"flagged": []})
        self.assertIsNone(batch_feed.flagged(files.__getitem__))

    def test_landed_count(self):
        self.paths(p1="proofs/Done.lean")
        self.add("feed.tsv", (1, head(1), NOW - 3600, "batch-failed"))
        self.run_select([])
        self.assertIn("1 paths fed in the last 7 days are on main now", self.log)


if __name__ == "__main__":
    unittest.main()
