#!/usr/bin/env python3
"""The batch checker's feeder: answered pull requests whose answer can change, checked again while the merger runs dry.

Off unless .github/batch-check-feed exists AND BATCH_FEED_MAX (default 0) is above 0. Read by .github/batch_round.py,
once a round. When the merger's ready queue (green-queue.tsv of the census: PR/head pairs with a green check waiting for
the merger; its checkpoint at most BATCH_FEED_STALE, 900 s, old) holds fewer than BATCH_FEED_QUEUE (200) rows, the round
takes up to BATCH_FEED_MAX of these first, lowest numbers first:

  - an open head (merge ref listed) whose path is known (the census's routes.tsv and head-routes.tsv, else feed-paths.tsv
    from earlier rounds) and NOT on main: a path on main is answered for good ("already on main"), never fed;
  - never an answer of the last 6 hours (it may still reach the merger: the census's recovery window), nor one with no
    time;
  - answered "fault" by the batch checker (done.tsv): a day after the fault, and a day after its last feed;
  - answered "failed" (done.tsv) or rejected by check-proof (rej.tsv, not green): only when one of its prerequisites
    (tools/proof_checkout.py lint_prerequisites) reached main after that answer AND after this head was last fed, and
    every .lean prerequisite is on main now. Old reasons cannot be read (the reason lives in the job's verdict.json), so
    landing dates stand in for them: main-seen.tsv keeps when the feeder first saw each prerequisite file on main (its
    first round records every file at that round's time, so each old answer gets one re-check);
  - never a head the merger disposed of (reviewed.tsv), already listed again (recheck.tsv), in the ready queue, set
    aside by the round (memory.tsv, batch-check-heavy/large.tsv, taken 3 times with no verdict in the last day), held for
    a flagged statement (BATCH_HF_HOLD), or standing on a problem flagged in review (its id or any id up its .R/.H chain;
    content/*_review.json at main; unreadable: no feeding);
  - one pull request per path: the lowest number among the open heads known to carry it; the others wait for its answer.

The picks go to recheck.tsv before the round chooses (so it counts them as without a verdict; tools/batch_verdicts.sh
gives a new verdict an id of its own) and right after those whose turn it is, whatever the resume point. After the
round, a pick it did not take leaves recheck.tsv again and keeps its turn; one it took goes to feed.tsv (number, head,
when fed, kind; 7 days kept). An error in the feeder leaves the round as without it. Log lines: the queue and the picks,
then fed per kind and how many paths fed in the last 7 days are now on main.
"""
import os
import re
import sys
import time
from pathlib import Path

DAY = 86400
UNKNOWN = 1                  # main-seen.tsv: on main before the feeder's first round, date unknown
RECENT = 6 * 3600             # an answer this recent may still reach the merger (the census's recovery window)
WEEK = 7 * DAY
MOST = 480                   # .github/batch_round.py MOST
PATHS_KEPT = 200_000         # feed-paths.tsv rows kept, newest last
FILE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
NUMBER, HEAD = re.compile(r"[1-9]\d{0,9}"), re.compile(r"[0-9a-f]{40}")


def log(text):
    print(f"feed: {text}", file=sys.stderr, flush=True)


def setting(name, default, top):
    raw = os.environ.get(name, "")
    value = int(raw) if re.fullmatch(r"\d{1,6}", raw) else default
    return max(0, min(top, value))


def enabled(base):
    return (Path(base) / ".github/batch-check-feed").is_file() and setting("BATCH_FEED_MAX", 0, MOST) > 0


def rows(path, width):
    """Rows of a TSV whose first two fields are a number and a head; a missing file is empty."""
    try:
        text = Path(path).read_text("utf-8", "surrogateescape")
    except OSError:
        return []
    out = []
    for line in text.splitlines():
        r = line.split("\t")
        if len(r) >= width and NUMBER.fullmatch(r[0]) and HEAD.fullmatch(r[1]):
            out.append(r)
    return out


def known_paths(out, open_heads=None):
    """{(number, head): path}: the census's routes.tsv (merge, head, path: the shards' newest artifacts) matched by merge
    commit and head, head-routes.tsv (number, head, path: pull requests with no merge ref), then feed-paths.tsv (number,
    head, path: rounds' round.tsv, kept because a head can drop out of the shards' routes). A head given two different
    paths has none."""
    out = Path(out)
    found = {}

    def put(key, path):
        if FILE.fullmatch(path):
            found[key] = path if found.get(key, path) == path else None
    for r in rows(out / "feed-paths.tsv", 3):
        put((r[0], r[1]), r[2])
    for r in rows(out / "head-routes.tsv", 3):
        put((r[0], r[1]), r[2])
    for r in rows(out / "done.tsv", 4):
        if r[3].startswith("proofs/"):
            put((r[0], r[1]), r[3])
    if open_heads:
        by_revision = {(merge, key[1]): key for key, merge in open_heads.items()}
        try:
            text = (out / "routes.tsv").read_text("utf-8", "surrogateescape")
        except OSError:
            text = ""
        for line in text.splitlines():
            r = line.split("\t")
            if len(r) == 3 and (r[0], r[1]) in by_revision:
                put(by_revision[r[0], r[1]], r[2])
    return {key: path for key, path in found.items() if path}


def record_paths(out, taken):
    """Adds (number, head, path) of a round's rows (round.tsv order) to feed-paths.tsv, at most PATHS_KEPT rows."""
    old = rows(Path(out) / "feed-paths.tsv", 3)
    seen = {(r[0], r[1]) for r in old}
    new = [[n, h, p] for n, h, p in taken if FILE.fullmatch(p or "") and (n, h) not in seen]
    if not new:
        return
    kept = (old + new)[-PATHS_KEPT:]
    tmp = Path(out) / "feed-paths.tsv.tmp"
    tmp.write_text("".join("\t".join(r[:3]) + "\n" for r in kept), "utf-8", "surrogateescape")
    tmp.replace(Path(out) / "feed-paths.tsv")


def queue_size(out, now):
    """Rows of green-queue.tsv, or None when it cannot be read or its checkpoint (first line, epoch seconds) is more than
    BATCH_FEED_STALE (900) seconds old: a stale count says nothing of the merger now."""
    try:
        lines = (Path(out) / "green-queue.tsv").read_text().splitlines()
    except OSError:
        return None
    stale = setting("BATCH_FEED_STALE", 900, 86400)
    if not lines or not re.fullmatch(r"\d{1,12}", lines[0].strip()) or not 0 <= now - int(lines[0]) <= stale:
        return None
    return sum(1 for line in lines[1:] if len(line.split("\t")) >= 2)


def flagged(read):
    """Problems flagged in review (content/open_review.json and community_review.json "flagged", as the census's flag
    hold reads them); `read(name)` gives a file's text at the round's main. None when one cannot be read: no feeding."""
    import json
    out = set()
    for name in ("content/open_review.json", "content/community_review.json"):
        try:
            flags = json.loads(read(name)).get("flagged", {})
        except Exception:
            return None
        if not isinstance(flags, dict):
            return None
        out.update(flags)
    return out


def problems(path):
    """Every problem id a submission's check stands on: its own and those up its .R<k>.H<j> chain (the ids the review
    flags name), e.g. proofs/A.R1.H2.lean -> A.R1.H2, A.R1, A; reductions/Deep.a.R1.lean -> Deep.a.R1, Deep.a."""
    m = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]+)\.lean", path)
    if not m:
        return set()
    target = m[2]
    ids = {target}
    if m[1] == "reductions" and (r := re.fullmatch(r"(.+)\.R[0-9]{1,2}", target)):
        target = r[1]
        ids.add(target)
    while step := re.fullmatch(r"(.+)\.(R[0-9]{1,2})\.H[1-4]", target):
        ids.add(f"{step[1]}.{step[2]}")
        target = step[1]
        ids.add(target)
    return ids


def prerequisites(path):
    """The files a submission's check needs on main (tools/proof_checkout.py lint_prerequisites, the same rule)."""
    m = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]+)\.lean", path)
    if not m:
        return []
    kind, target = m.groups()
    if kind == "statements":
        return [f"content/proposals/{target}.json", f"content/physics/problems/{target}.json"]
    if kind == "reductions":
        reduction = re.fullmatch(r"(.+)\.R[0-9]{1,2}", target)
        if not reduction:
            return []
        target = reduction[1]
    paths = [f"statements/{target}.lean"]
    while step := re.fullmatch(r"(.+)\.(R[0-9]{1,2})\.H[1-4]", target):
        target, reduction = step.groups()
        paths.extend((f"reductions/{target}.{reduction}.lean", f"statements/{target}.lean"))
    paths.extend((f"content/proposals/{target}.json", f"content/physics/problems/{target}.json"))
    return paths


PREREQ_DIRS = ("statements/", "reductions/", "content/proposals/", "content/physics/problems/")


def seen_on_main(out, names, now):
    """{path: first time the feeder saw it on main} for the prerequisite kinds, kept in main-seen.tsv (path, time).
    The first round that finds no main-seen.tsv records every file already there as UNKNOWN (1): its landing date is
    not known, so it can give an old failure one re-check, after every head whose prerequisite has a real date."""
    path = Path(out) / "main-seen.tsv"
    seen = {}
    try:
        for line in path.read_text("utf-8", "surrogateescape").splitlines():
            name, _, when = line.partition("\t")
            if re.fullmatch(r"\d{1,12}", when):
                seen[name] = int(when)
    except OSError:
        pass
    current = {n for n in names if n.startswith(PREREQ_DIRS)}
    first = not path.exists()
    changed = first or seen.keys() != current
    seen = {n: seen.get(n, UNKNOWN if first else now) for n in current}      # (a file gone from main is forgotten)
    if changed:
        tmp = path.with_suffix(".tmp")
        tmp.write_text("".join(f"{n}\t{t}\n" for n, t in sorted(seen.items())), "utf-8", "surrogateescape")
        tmp.replace(path)
    return seen


def iso_time(text):
    """Epoch seconds of check-proof's run time in rej.tsv (2026-12-27T03:00:00Z), else 0."""
    from datetime import datetime
    try:
        return int(datetime.fromisoformat(text.replace("Z", "+00:00")).timestamp())
    except (ValueError, OverflowError, OSError):
        return 0


def held_aside(out, base, now):
    """Heads the round itself sets aside, which the feeder never takes: run out of memory or large (memory.tsv,
    .github/batch-check-heavy.tsv, -large.tsv), and those taken TIMES (3) times with no verdict in the last day."""
    keys = set()
    for path in (Path(out) / "memory.tsv", Path(base) / ".github/batch-check-heavy.tsv",
                 Path(base) / ".github/batch-check-large.tsv"):
        keys.update((r[0], r[1]) for r in rows(path, 2))
    for r in rows(Path(out) / "tried.tsv", 4):
        if re.fullmatch(r"\d{1,6}", r[2]) and re.fullmatch(r"\d{1,12}", r[3]) and int(r[2]) >= 3 \
                and now - int(r[3]) < DAY:
            keys.add((r[0], r[1]))
    return keys


def select(out, base, open_heads, main_names, hold, now, flags):
    """[(number, head), kind, answer time] the feeder would take this round, in order, at most BATCH_FEED_MAX. Writes
    nothing but main-seen.tsv: the caller lists them (listed), and records the ones a round really took (taken).
    open_heads: {(number, head): merge commit}; main_names: every file path on the round's main."""
    out = Path(out)
    most, below = setting("BATCH_FEED_MAX", 0, MOST), setting("BATCH_FEED_QUEUE", 200, 100_000)
    seen = seen_on_main(out, main_names, now)       # (every round, fed or not: landing times stay exact)
    queue = queue_size(out, now)
    fed_at = {}
    for r in rows(out / "feed.tsv", 4):
        if re.fullmatch(r"\d{1,12}", r[2]):
            fed_at[r[0], r[1]] = max(fed_at.get((r[0], r[1]), 0), int(r[2]))
    paths = known_paths(out, open_heads)
    if flags is None:
        log("review flags unreadable: fed 0")
        return []
    if queue is None or queue >= below:
        log(f"queue {'unreadable or stale' if queue is None else queue} (feeds below {below}): fed 0")
        return []
    done = {(r[0], r[1]): r[2:] for r in rows(out / "done.tsv", 3)}
    rejected = {(r[0], r[1]): iso_time(r[2]) for r in rows(out / "rej.tsv", 3) if r[3:4] != ["green"]}
    skip = ({(r[0], r[1]) for r in rows(out / "reviewed.tsv", 2)}
            | {(r[0], r[1]) for r in rows(out / "recheck.tsv", 2)}
            | {(r[0], r[1]) for r in rows(out / "green-queue.tsv", 2)}
            | held_aside(out, base, now))
    # the lowest open number per path, among the heads whose path is known
    first_of = {}
    for key in open_heads:
        path = paths.get(key)
        if path and (path not in first_of or int(key[0]) < int(first_of[path][0])):
            first_of[path] = key
    eligible = []
    for key in sorted(open_heads, key=lambda k: int(k[0])):
        path = paths.get(key)
        if not path or key in skip or f"|{key[0]}@{key[1]}|" in hold or problems(path) & flags:
            continue
        if path in main_names or first_of.get(path) != key:
            continue
        last_fed = fed_at.get(key, 0)
        answer = done.get(key)
        mark = "".join(answer[1:]) if answer else None
        when = int(answer[0]) if answer and re.fullmatch(r"\d{1,12}", answer[0]) else 0
        if mark is None and key in rejected:
            when = rejected[key]
        if not when or now - when < RECENT:
            continue                    # (an answer of the last 6 h may still reach the merger, or carry no time)
        if mark == "fault":
            if now - max(when, last_fed) < DAY:
                continue
            kind = "fault"
            order = 1
        elif mark == "failed" or (mark is None and key in rejected):
            # (an old reason cannot be read: only a prerequisite that reached main after the answer, and after this
            # head was last fed, can change it; one there before the feeder's first round, date unknown, counts once)
            needs = prerequisites(path)
            if not all(n in main_names for n in needs if n.endswith(".lean")):
                continue                # (a statement or reduction it needs is still not on main: the same answer)
            dates = [seen[n] for n in needs if n in seen]
            landed_at = max(dates, default=0)
            if landed_at > max(when, last_fed):
                order = 0               # (a prerequisite landed after the answer: the likeliest to pass now)
            elif dates and landed_at == UNKNOWN and not last_fed:
                order = 2               # (its prerequisites predate the feeder: one re-check, last)
            else:
                continue
            kind = "batch-failed" if mark == "failed" else "check-failed"
        else:
            continue                    # (no answer, green, a held path: the round's own rules take those)
        eligible.append((order, int(key[0]), key, kind, when))
    eligible.sort(key=lambda e: e[:2])
    picked = [(key, kind, when) for _, _, key, kind, when in eligible[:most]]
    by_order = [sum(1 for e in eligible if e[0] == o) for o in (0, 1, 2)]
    log(f"queue {queue} (feeds below {below}): {len(eligible)} eligible ({by_order[0]} whose prerequisite landed after "
        f"the answer, {by_order[1]} faults, {by_order[2]} with prerequisites of unknown date); {len(picked)} to feed, "
        f"at most {most}")
    return picked


def listed(out, picked):
    """Adds the picked heads to recheck.tsv, so that choose() counts them as without a verdict (whole file replaced:
    never a cut-off line)."""
    if picked:
        path = Path(out) / "recheck.tsv"
        text = path.read_text("utf-8", "surrogateescape") if path.exists() else ""
        if text and not text.endswith("\n"):
            text += "\n"
        tmp = path.with_name("recheck.tsv.tmp")
        tmp.write_text(text + "".join(f"{key[0]}\t{key[1]}\t{when}\n" for key, _, when in picked), "utf-8", "surrogateescape")
        tmp.replace(path)


def taken(out, picked, round_keys, main_names, now):
    """After the round: the picked heads it did not take leave recheck.tsv again (they keep their turn for a later
    round); those it took go to feed.tsv. feed.tsv keeps 7 days. Logs the round's line."""
    out = Path(out)
    took = [(key, kind) for key, kind, _ in picked if key in round_keys]
    dropped = {key for key, _, _ in picked if key not in round_keys}
    if dropped:
        lines = (out / "recheck.tsv").read_text("utf-8", "surrogateescape").splitlines()
        kept = [line for line in lines if tuple(line.split("\t")[:2]) not in dropped]
        tmp = out / "recheck.tsv.tmp"
        tmp.write_text("".join(f"{line}\n" for line in kept), "utf-8", "surrogateescape")
        tmp.replace(out / "recheck.tsv")
    old = [r for r in rows(out / "feed.tsv", 4) if re.fullmatch(r"\d{1,12}", r[2]) and now - int(r[2]) < WEEK]
    new = old + [[*key, str(now), kind] for key, kind in took]
    if took or len(old) != len(rows(out / "feed.tsv", 4)):
        tmp = out / "feed.tsv.tmp"
        tmp.write_text("".join("\t".join(r[:4]) + "\n" for r in new), "utf-8", "surrogateescape")
        tmp.replace(out / "feed.tsv")
    paths = known_paths(out)
    landed = len({paths.get((r[0], r[1])) for r in new} & set(main_names))
    kinds = {}
    for _, kind in took:
        kinds[kind] = kinds.get(kind, 0) + 1
    log(f"fed {len(took)} of {len(picked)} picked ({', '.join(f'{k} {v}' for k, v in sorted(kinds.items())) or 'none'}); "
        f"{landed} paths fed in the last 7 days are on main now")


if __name__ == "__main__":
    sys.exit(".github/batch_feed.py is read by .github/batch_round.py")
