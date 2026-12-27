#!/usr/bin/env bash
# tools/site_batch.sh land_recheck (.github/site-land-recheck "on", 26 Dec): right before a push, the already-proved rules
# (tools/landing_recheck.py, the accept mirror's gate) on the exact main pushed onto. A step under a proof already on that
# main is refused; anything unreadable holds every file (never a pass), and SITE_LAND_RECHECK_FAILS failures in a row stop
# the lane; the switch absent or another word: nothing is run. Run: bash tests/test_site_land_recheck.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); fail=0; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
check() { if eval "[[ $1 ]]"; then echo "ok: $2"; else echo "FAIL: $2"; fail=1; fi; }
eval "$(sed -n '/^LAND_RECHECK_ON=/p; /^land_recheck_on() {/,/^}/p; /^land_recheck() {/,/^}/p; /^lr_failed() {/,/^}/p; /^lu_cap() {/,/^}/p' "$here/tools/site_batch.sh")"
deadline=0; land_until=0; LAND_WAIT_T0=0; land_wait_max=0
declare -F land_recheck >/dev/null || { echo "FAIL: land_recheck not found"; exit 1; }
WS=$T/ws; ROOT=$here; BC=$T/bc; mkdir -p "$WS" "$BC"; G=(git -C "$WS")
git -C "$WS" init -q; git -C "$WS" config user.email t@t; git -C "$WS" config user.name t
mkdir -p "$WS/tools" "$WS/data" "$WS/proofs" "$WS/.github"
cp "$here/tools/lint.py" "$here/tools/landing_recheck.py" "$here/tools/prooflen.py" "$WS/tools/"; cp "$here/data/twins.json" "$WS/data/"
T0=Erdos3.erdos_3.variants.gowers
echo "theorem OMA.solution : True := trivial" > "$WS/proofs/$T0.lean"
git -C "$WS" add -A; git -C "$WS" commit -qm base; OFF=$(git -C "$WS" rev-parse HEAD)
printf 'on\n' > "$WS/.github/site-land-recheck"; git -C "$WS" add -A; git -C "$WS" commit -qm on; ON=$(git -C "$WS" rev-parse HEAD)
check "\"$(git -C "$WS" rev-parse HEAD:.github/site-land-recheck)\" == $LAND_RECHECK_ON" "the switch's blob is \"on\" and a newline"
blob() { printf '%s\n' "$1" | git -C "$WS" hash-object -w --stdin; }
keep_place() { VERDICT[$1]=defer; REASON[$1]=$2; KEEP_S[$1]=${3:-900}; }
log() { echo "$*" >> "$T/log"; }
reset() { PATHS=("$@"); SEQ=(); BLOB=(); VERDICT=(); REASON=(); LANDED=(); KEEP_S=(); local i; for i in "${!PATHS[@]}"; do SEQ[$i]=$(( 100 + i )); BLOB[$i]=$(blob "x $i ${PATHS[$i]}"); VERDICT[$i]=accepted; LANDED+=("$i"); done; LR_FAILS=0; LR_REJ=0; : > "$T/log"; }
STEP=proofs/$T0.R1.H1.lean OTHER=proofs/Other.thing.R1.H1.lean
reset "$STEP" "$OTHER"; LIVE=$OFF; rc=0; land_recheck || rc=$?
check "$rc == 0 && ${VERDICT[0]} == accepted && ! -s $T/log" "switch absent: nothing run, the push goes"
reset "$STEP" "$OTHER"; LIVE=$ON; rc=0; land_recheck || rc=$?
check "$rc == 1 && ${VERDICT[0]} == rejected && \"${REASON[0]}\" == 'already proved at the push: '*\"proofs/$T0.lean is on main\"* && $LR_REJ == 1" "a step under a proof on the main pushed onto: refused (already proved at the push)"
check "${VERDICT[1]} == accepted" "the other file of the push: unchanged, planned again without the refused one"
reset "$OTHER"; LIVE=$ON; rc=0; land_recheck || rc=$?
check "$rc == 0 && ${VERDICT[0]} == accepted" "nothing on main settles it: the push goes"
# a main without the gate's files: held, never a pass; 3 in a row: the lane stops
git -C "$WS" rm -q tools/prooflen.py; git -C "$WS" commit -qm broken; BAD=$(git -C "$WS" rev-parse HEAD)
reset "$STEP" "$OTHER"; LIVE=$BAD; rcs=""
for k in 1 2 3; do rc=0; land_recheck || rc=$?; rcs+="$rc"; done
check "\"$rcs\" == 112 && ${VERDICT[0]} == accepted && ${VERDICT[1]} == accepted" "the gate's base files missing: held, nothing deferred (planned again, 1), the third failure in a row stops the lane (2)"
grep -q 'could not run on' "$T/log"; check "$? == 0" "the hold's reason is logged"
LIVE=$ON; reset "$OTHER"; rc=0; land_recheck || rc=$?; check "$rc == 0 && $LR_FAILS == 0" "a recheck that runs again resets the count"
# an answer not understood (the gate's output replaced): held
mkdir -p "$T/fake/tools"; printf '#!/usr/bin/env python3\nprint("[]")\n' > "$T/fake/tools/landing_recheck.py"
reset "$STEP"; LIVE=$ON; ROOT=$T/fake; rc=0; land_recheck || rc=$?; ROOT=$here
check "$rc == 1 && ${VERDICT[0]} == accepted && $LR_FAILS == 1" "an answer that does not name every file asked about: a failure, never a pass"
fake() { printf '#!/usr/bin/env python3\nprint(%s)\n' "$1" > "$T/fake/tools/landing_recheck.py"; reset "$STEP"; LIVE=$ON; ROOT=$T/fake; rc=0; land_recheck || rc=$?; ROOT=$here; }
fake "'[{\"index\": 0, \"held_by\": null}]'"; check "$rc == 1 && ${VERDICT[0]} == accepted && $LR_FAILS == 1" "an answer without its reason key: a failure, never a pass (r1 P1)"
fake "'[{\"index\": 0.0, \"reason\": \"already_proved:x\", \"held_by\": null}]'"; check "$rc == 1 && ${VERDICT[0]} == accepted && $LR_FAILS == 1" "a float index (0.0): a failure, never a pass (r1 P1)"
fake "'[{\"index\": -0.0, \"reason\": null, \"held_by\": null}]'"; check "$rc == 1 && $LR_FAILS == 1" "a -0 index: a failure (r2 P1)"
reset "$STEP"; LIVE=$ON; ROOT=$T/fake; rcs=""; for k in 1 2 3; do rc=0; land_recheck || rc=$?; rcs+=$rc; done; ROOT=$here
check "\"$rcs\" == 112" "a bad answer three times in a row: the lane stops (r2 P1: every failure counted)"
fake "'[{\"index\": 0, \"reason\": null, \"held_by\": null, \"verdict\": \"rejected\"}]'"; check "$rc == 1 && $LR_FAILS == 1" "an answer with a key the gate never writes: a failure (r1 P1)"
# held_by: a step and the proof of its own problem in the same push: the step keeps its place (900 s, as every keep)
R2=Other2.thing; reset "proofs/$R2.lean" "proofs/$R2.R1.H1.lean"; LIVE=$ON; rc=0; land_recheck || rc=$?
check "$rc == 1 && ${VERDICT[0]} == accepted && ${VERDICT[1]} == defer && ${KEEP_S[1]} == 900" "two files of one push that settle each other: the later keeps its place for 900 s (r1 P2)"
# time: the run's deadline 60 s away: no recheck, rc 3 (the caller stops as at every cut step), no failure counted
reset "$STEP"; LIVE=$ON; deadline=$(( $(date +%s) + 70 )); rc=0; land_recheck || rc=$?; deadline=0
check "$rc == 3 && $LR_FAILS == 0 && ${VERDICT[0]} == accepted" "the run's deadline too near: no time (3), not a failure (r1 P1)"
reset "$STEP"; LIVE=$ON; land_until=$(( $(date +%s) + 10 )); rc=0; land_recheck || rc=$?; land_until=0
check "$rc == 3" "land_until too near: no time (3)"
# the switch: "on" without its newline too; any other word: off
printf 'on' > "$WS/.github/site-land-recheck"; git -C "$WS" add -A; git -C "$WS" commit -qm on2; ON2=$(git -C "$WS" rev-parse HEAD)
printf 'yes\n' > "$WS/.github/site-land-recheck"; git -C "$WS" add -A; git -C "$WS" commit -qm other; OTHER_W=$(git -C "$WS" rev-parse HEAD)
land_recheck_on "$ON2"; check "$? == 0" "\"on\" without its newline: on"
land_recheck_on "$OTHER_W"; check "$? == 1" "another word: off"
land_recheck_on 0000000000000000000000000000000000000000; check "$? == 1" "ls-tree failing: off"
exit $fail
