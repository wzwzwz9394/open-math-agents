#!/usr/bin/env bash
# .github/merger-batch-yield (#220974): a single pull request is held behind an older open batch of another author whose
# head (the batch jobs' map of heads, not the list's paths) has had its file since before the single was opened
# (tools/verdict_one.sh one_file_batch_order, BATCH_ONLY=1; seen.json kept by refresh_map); anything not known goes on;
# "shadow" logs and holds nothing; the longest wait ("on <minutes>") ends a hold; merger_loop.sh batch_hold_save keeps the
# growing wait and the first hold's time in batchhold/.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); fail=0; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
check() { if eval "[[ $1 ]]"; then echo "ok: $2"; else echo "FAIL: $2"; fail=1; fi; }
sed -n '/^one_file_batch_order() {/,/^}/p' "$here/tools/verdict_one.sh" > "$T/f.sh"
NOW=$(date -u +%s)
# mk <seen offset s, or "none"> <path> [list paths too: 1]: lists and map 60 s old, the pull request opened an hour ago
mk() {
  rm -rf "$T/ws"; mkdir -p "$T/ws/open-batches"
  python3 - "$T/ws/open-batches" "$1" "$2" "${3:-0}" "$T" "$NOW" <<'PY'
import json, sys, time
d, seen, path, listed, t, now = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4] == "1", sys.argv[5], int(sys.argv[6]); at = now - 60
opened = now - 3600
heads = {"proofs/x.lean": [100], "proofs/o.lean": [400], "proofs/d.lean": [300], "proofs/n.lean": [600]}
json.dump({"by": {"100": "bob", "300": "dan", "400": "alice", "600": "erin"}, "held": {"proofs/l.lean": [100]} if listed else {}}, open(f"{d}/{at}.json", "w"))
json.dump({"known": [100, 400, 600], "dead": [300], "held": heads | {"proofs/r.lean": [100]}, "heads": heads}, open(f"{d}/map-{at}.json", "w"))
if seen != "none":
    json.dump({f"{n}\t{p}": opened + int(seen) for p, ns in heads.items() for n in ns} | {"100\tproofs/l.lean": opened - 600, "100\tproofs/r.lean": opened - 600}, open(f"{d}-seen.json", "w"))
open(f"{d}/read", "w").close()
json.dump({"user": {"login": "alice"}, "created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(opened))}, open(f"{t}/pr.json", "w"))
json.dump([{"filename": path}], open(f"{t}/files.json", "w"))
PY
}
order() {  # $1 pr [$2 BATCH_ONLY]; prints "rc text"
  local out rc=0
  out=$(cd "$T" && PR=$1 GITHUB_WORKSPACE=$T/ws REPO=x/y BATCH_ONLY=${2:-1} OMA_SITE=http://127.0.0.1:9 PATH="$T/nogh:$PATH" bash -c 'source ./f.sh; one_file_batch_order' 2>/dev/null) || rc=$?
  echo "$rc $out"
}
mkdir -p "$T/nogh"; printf '#!/bin/sh\nexit 1\n' > "$T/nogh/gh"; chmod +x "$T/nogh/gh"   # (no GitHub read in these cases)
H='1 filing order: the older batch #100 of another author has this file'
mk -600 proofs/x.lean; r=$(order 500); check "\"$r\" == '$H'" "the batch's head had the file before the single was opened: held"
mk 600 proofs/x.lean; r=$(order 500); check "\"$r\" == '0 '" "the head got the file after the single was opened: goes on"
mk none proofs/x.lean; r=$(order 500); check "\"$r\" == '0 '" "no history of the file in that head: goes on"
mk -600 proofs/l.lean 1; r=$(order 500); check "\"$r\" == '0 '" "a file only in the list's paths (not in the head): goes on"
mk -600 proofs/r.lean; r=$(order 500); check "\"$r\" == '0 '" "a file the batch's head lacks (a REST-read addition only): goes on"
mk -600 proofs/d.lean; r=$(order 500); check "\"$r\" == '0 '" "a dead batch holds nothing"
mk -600 proofs/o.lean; r=$(order 500); check "\"$r\" == '0 '" "its own author's batch holds nothing"
mk -600 proofs/n.lean; r=$(order 500); check "\"$r\" == '0 '" "a batch with a higher number (opened after) holds nothing"
mk -600 proofs/z.lean; r=$(order 500); check "\"$r\" == '0 '" "no batch has it: goes on"
mk -600 proofs/l.lean 1; r=$(order 500 0); check "\"$r\" == '$H'" "without BATCH_ONLY (one-file batches): as before, the list's paths count"
# --- refresh_map's seen.json: a stubbed gh serves list and map tags at three times
mkdir -p "$T/gh"; cat > "$T/gh/gh" <<'SH'
#!/usr/bin/env python3
import hashlib, json, os, sys
state = json.load(open(os.environ["GHSTATE"]))
url = next(a for a in sys.argv[1:] if a.startswith("repos/"))
at, files, by = state["at"], state["files"], state["by"]
blobs = {"meta": f"map at {at} read {len(by)} nohead 0 files {len(files)}\n", "read": "".join(f"{n} h\n" for n in by),
         "nohead": "", "files": "".join(f"{n}\t{p}\n" for n, p in files),
         "lmeta": f"at {at} count {len(by)}\n", "queue": "".join(f"{n} bob 0\n" for n in by), "paths": ""}
sha = lambda k: hashlib.sha1(b"blob %d\0" % len(blobs[k].encode()) + blobs[k].encode()).hexdigest()
if url.endswith("matching-refs/tags/oma-open-batches"):
    print(json.dumps([{"ref": f"refs/tags/oma-open-batches/list/{at}", "object": {"type": "commit", "sha": "l" * 40}},
                      {"ref": f"refs/tags/oma-open-batches/map/{at}", "object": {"type": "commit", "sha": "m" * 40}}]))
elif "/git/commits/" in url:
    print(json.dumps({"tree": {"sha": url[-40:]}}))
elif "/git/trees/" in url:
    keys = ["meta", "read", "nohead", "files"] if url.endswith("m" * 40) else ["lmeta", "queue", "paths"]
    print(json.dumps({"tree": [{"path": k[1:] if k == "lmeta" else k, "sha": sha(k), "type": "blob"} for k in keys]}))
elif "/git/blobs/" in url:
    s = url.rsplit("/", 1)[1]
    sys.stdout.write(next(v for k, v in blobs.items() if sha(k) == s))
else:
    sys.exit(1)
SH
chmod +x "$T/gh/gh"
seen_of() {  # $1 at, $2 files json: one refresh at that time; prints seen.json's value for 100\tproofs/x.lean
  printf '{"at": %s, "by": [100], "files": %s}' "$1" "$2" > "$T/ghstate.json"
  rm -f "$T/ws/open-batches/read"
  (cd "$T" && PR=500 GITHUB_WORKSPACE=$T/ws REPO=x/y BATCH_ONLY=1 GHSTATE=$T/ghstate.json PATH="$T/gh:$PATH" bash -c 'source ./f.sh; one_file_batch_order' >/dev/null 2>&1)
  python3 -c 'import json,sys; print(json.load(open(sys.argv[1])).get("100\tproofs/x.lean", "none"))' "$T/ws/open-batches-seen.json" 2>/dev/null || echo nofile
}
mk none proofs/x.lean; rm -f "$T/ws/open-batches"/*.json
t1=$(( NOW - 300 )); t2=$(( NOW - 200 )); t3=$(( NOW - 100 ))
r=$(seen_of $t1 '[[100, "proofs/x.lean"]]'); check "\"$r\" == $t1" "first seen: the map's time"
r=$(seen_of $t2 '[[100, "proofs/x.lean"], [100, "proofs/q.lean"]]'); check "\"$r\" == $t1" "seen again: kept"
r=$(seen_of $t3 '[[100, "proofs/q.lean"]]'); check "\"$r\" == none" "dropped from the head: forgotten"
r=$(seen_of $NOW '[[100, "proofs/x.lean"]]'); check "\"$r\" == $NOW" "sent again: seen from then"
# --- the hold in verdict_one.sh's accepted arm: on, shadow, the longest wait
blk=$(awk '/^    BATCH_YIELD="" BATCH_YIELD_MAX=""$/{p=1} p{print} p&&/^    fi$/{exit}' "$here/tools/verdict_one.sh")
[[ -n $blk ]] || { echo "FAIL: the hold block was not found"; fail=1; }
hold() {  # $1 control line ("" for none), $2 first hold epoch or ""; prints "<held 0/1> <last line>"
  rm -rf "$T/hw"; mkdir -p "$T/hw/base/.github" "$T/hw/batchhold"
  [[ -n $1 ]] && printf '%s\n' "$1" > "$T/hw/base/.github/merger-batch-yield"
  [[ -n $2 ]] && echo "7 1 $(( NOW + 600 )) $2" > "$T/hw/batchhold/abc"
  (cd "$T/hw" && GITHUB_WORKSPACE=$T/hw HEAD_SHA=abc PR=7 FPATH=proofs/x.lean ONE_FILE_BATCH="" bash -c '
    tick() { echo "tick $1" >> ticks; }; site_receipt_comment_once() { :; }
    one_file_batch_order() { echo "filing order: the older batch #100 of another author has this file"; return 1; }
    '"$blk"'
    echo "went on"' > out 2>&1)
  echo "$([[ -e $T/hw/order_hold.flag ]] && echo 1 || echo 0) $(tail -n 1 "$T/hw/out")"
}
r=$(hold "" ""); check "\"$r\" == '0 went on'" "no switch: nothing asked"
r=$(hold "on" ""); check "\"${r%% *}\" == 1 && \"$r\" == *'held: older batch #100'*" "on: held"
r=$(hold "shadow" ""); check "\"${r%% *}\" == 0 && \"$r\" == *'went on'*" "shadow: not held"
check "\$(grep -c 'would hold' $T/hw/out) == 1 && \$(grep -c batchyieldwould $T/hw/ticks) == 1" "shadow: logged and counted"
r=$(hold "on" "$(( NOW - 21700 ))"); check "\"${r%% *}\" == 0" "on: held over 360 minutes since the first hold: goes on"
r=$(hold "on 60" "$(( NOW - 3000 ))"); check "\"${r%% *}\" == 1" "on 60: 50 minutes in: still held"
r=$(hold "on 60" "$(( NOW - 3700 ))"); check "\"${r%% *}\" == 0" "on 60: over an hour: goes on"
r=$(hold "on 5" "$(( NOW - 3700 ))"); check "\"${r%% *}\" == 1" "a longest wait out of range (5): the default 360 minutes"
r=$(hold "off" ""); check "\"$r\" == '0 went on'" "off: nothing asked"
# --- merger_loop.sh batch_hold_save / batch_yield_on
eval "$(sed -n '/^batch_yield_max_s() {/,/^}/p; /^batch_hold_save() {/,/^}/p; /^batch_yield_on() /p' "$here/tools/merger_loop.sh")"
ROOT=$T/root; W=$T/w; mkdir -p "$ROOT" "$W"
touch "$W/order_hold.flag"; echo 'held: older batch #4242 of another author has proofs/x.lean (filing order)' > "$W/log.txt"
batch_hold_save 7 abc "$W"; now=$(date -u +%s); read -r p n t f1 < "$ROOT/batchhold/abc" 2>/dev/null || p=""
check "\"$p\" == 7 && \"$n\" == 1 && $t -ge $(( now + 590 )) && $t -le $(( now + 610 )) && $f1 -ge $(( now - 2 ))" "first hold waits 600 s, its time kept"
sleep 1; batch_hold_save 7 abc "$W"; read -r p n t f2 < "$ROOT/batchhold/abc"
check "$n == 2 && $t -ge $(( now + 1190 )) && $f2 == $f1" "a second hold of the same head doubles, the first hold's time stays"
check "! -e $ROOT/sitehold/abc" "not a site hold"
echo 'held: site receipt 12 (t) has proofs/x.lean before this pull request' > "$W/log.txt"; batch_hold_save 7 abc "$W"
read -r p n t f3 < "$ROOT/batchhold/abc"
check "$n == 2 && $t == 0 && $f3 == $f1" "another outcome ends the wait but keeps the first hold's time"
rm -f "$W/order_hold.flag"; echo 'FAULT x' > "$W/log.txt"; batch_hold_save 7 abc "$W"; read -r p n t f3 < "$ROOT/batchhold/abc"
check "$t == 0 && $f3 == $f1" "a failed worker: the same"
touch "$W/order_hold.flag"; echo 'held: older batch #4242 of another author has proofs/x.lean (filing order)' > "$W/log.txt"
batch_hold_save 7 abc "$W"; read -r p n t f3 < "$ROOT/batchhold/abc"
check "$n == 3 && $f3 == $f1 && $t -gt $(date -u +%s)" "held again: the first hold's time still the first"
mkdir -p "$ROOT/base/.github"; echo "on 30" > "$ROOT/base/.github/merger-batch-yield"
echo "7 5 0 $(( $(date -u +%s) - 1700 ))" > "$ROOT/batchhold/cl"; batch_hold_save 7 cl "$W"; read -r p n t f3 < "$ROOT/batchhold/cl"
check "$t -le $(( $(date -u +%s) + 101 ))" "the recheck never goes past the first hold plus the longest wait (on 30)"
check "\$(batch_yield_max_s $ROOT/base/.github/merger-batch-yield) == 1800" "longest wait read from the switch"
echo on > "$ROOT/base/.github/merger-batch-yield"; check "\$(batch_yield_max_s $ROOT/base/.github/merger-batch-yield) == 21600" "longest wait: default 360 minutes"
echo "on 20" > "$ROOT/base/.github/merger-batch-yield"; check "\$(batch_yield_max_s $ROOT/base/.github/merger-batch-yield) == 21600" "longest wait out of range: default"
echo on > "$T/sw"; batch_yield_on "$T/sw"; check "$? == 0" "switch on"
echo "on 120" > "$T/sw"; batch_yield_on "$T/sw"; check "$? == 0" "switch on with a longest wait"
echo shadow > "$T/sw"; batch_yield_on "$T/sw"; check "$? != 0" "shadow: no merger-side hold"
echo off > "$T/sw"; batch_yield_on "$T/sw"; check "$? != 0" "switch off"
batch_yield_on "$T/none"; check "$? != 0" "no switch: off"
exit $fail
