#!/usr/bin/env bash
# .github/merger-step-wait "own" (26 Dec): a step filed before its reduction was on main waits, instead of being filed
# early, only when its own author had already opened the pull request that brings that reduction
# (tools/verdict_one.sh step_own_parent / step_wait); the merger holds the row until the file is on its main
# (tools/merger_loop.sh step_hold_save and the check in verdict()). Off (absent, or any other word): as before.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); fail=0; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
check() { if eval "[[ $1 ]]"; then echo "ok: $2"; else echo "FAIL: $2"; fail=1; fi; }
sed -n '/^step_wait_on() {/,/^}/p; /^step_own_parent() {/,/^}/p; /^step_wait() {/,/^}/p; /^prerequisite_of() {/,/^}/p' "$here/tools/verdict_one.sh" > "$T/f.sh"
grep -q '^step_wait() {' "$T/f.sh" && grep -q '^step_own_parent() {' "$T/f.sh" || { echo "FAIL: functions not found"; exit 1; }
mkdir -p "$T/bin"; : > "$T/rerun.json"
# the stub gh: answers from $T/gh.<key> files; every call is logged
cat > "$T/bin/gh" <<'SH'
#!/usr/bin/env bash
echo "$*" >> "$STUB/calls"
case "$*" in
  *search/issues*) f=search ;; *"/pulls/90/files"*) f=files90 ;; *"/pulls/91/files"*) f=files91 ;;
  *"commits?sha=main"*) f=history ;; *"/pulls?per_page=100"*) f=pulls ;; *"/rerun"*) f=rerun ;; *) exit 1 ;;
esac
[[ -e $STUB/fail.$f ]] && exit 1
q=""; prev=""; for a in "$@"; do [[ $prev == --jq ]] && q=$a; prev=$a; done
if [[ -n $q ]]; then jq -r "$q" "$STUB/$f.json"; else cat "$STUB/$f.json" 2>/dev/null; fi
SH
chmod +x "$T/bin/gh"
# run <reached: absent | at> <attempt> <fn: own | wait> : in a fresh work dir, the step PR 500 by alice opened 10:00Z
run() {
  rm -rf "$T/w" "$T/ws"; mkdir -p "$T/w/base/.github" "$T/ws/base/.github"
  # (the switch is read from the workspace's base, main's, never the slot's own copy)
  [[ -n ${SWITCH:-} ]] && echo "$SWITCH" > "$T/ws/base/.github/merger-step-wait"; echo own > "$T/w/base/.github/merger-step-wait"
  echo '{"user": {"login": "Alice"}, "created_at": "2026-12-26T10:00:00Z"}' > "$T/w/pr.json"
  (cd "$T/w" && GITHUB_WORKSPACE=$T/ws STUB=$T PATH="$T/bin:$PATH" PR=500 PID=${PIDX:-erdos-1.R2.H1} REPO=o/r RUN_ID=${RID:-77} RUN_ATTEMPT=$2 REACHED=$1 bash -c '
    source "'"$T"'/f.sh"
    prerequisite_reached() { [[ $REACHED == fail ]] && return 1; [[ $REACHED == absent ]] && echo absent || echo "at 2026-12-26T11:00:00Z abc"; }
    tick() { echo "tick $1" >> ticks; }; intake_live() { :; }
    site_receipt_comment_once() { echo "$2" > comment; }
    case '"$3"' in own) step_own_parent ;; on) step_wait_on && echo on || echo off ;;
      wait) SW=$(step_own_parent) && step_wait "$SW"; echo "returned" ;; esac' 2>&1)
}
: > "$T/calls"
echo '{"items": [{"number": 90, "created_at": "2026-12-26T09:00:00Z"}, {"number": 91, "created_at": "2026-12-26T09:30:00Z"}]}' > "$T/search.json"
echo '[{"filename": "proofs/erdos-1.lean", "status": "added"}]' > "$T/files90.json"
python3 -c 'import json; print(json.dumps([{"filename": f"proofs/f{i}.lean", "status": "added"} for i in range(99)] + [{"filename": "reductions/erdos-1.R2.lean", "status": "added"}]))' > "$T/files91.json"   # (100 files: a pipe into grep -q would break under pipefail)
r=$(run absent 1 own); check "\"$r\" == 'open 91'" "reduction not on main, in the author's own open pull request opened first: open"
grep -q 'is:open base:main author:Alice "erdos-1.R2" in:title' "$T/calls"; check "$? == 0" "search: the author's open pull requests to main naming the parent"
grep -q 'sort=created' "$T/calls"; check "$? == 0" "search: oldest first"
echo '{"items": [{"number": 91, "created_at": "2026-12-26T10:30:00Z"}]}' > "$T/search.json"
r=$(run absent 1 own); check "-z \"$r\"" "the parent opened after the step: no wait"
echo '{"items": [{"number": 90, "created_at": "2026-12-26T09:00:00Z"}]}' > "$T/search.json"
r=$(run absent 1 own); check "-z \"$r\"" "an open pull request without the reduction file: no wait"
echo '{"items": [{"number": 500, "created_at": "2026-12-26T09:00:00Z"}]}' > "$T/search.json"
r=$(run absent 1 own); check "-z \"$r\"" "the step's own pull request is not its parent"
touch "$T/fail.search"; r=$(run absent 1 own); check "-z \"$r\"" "search fails: no wait"; rm -f "$T/fail.search"
r=$(PIDX=erdos-1 run absent 1 own); check "-z \"$r\"" "not a step (a proof of a statement): no wait"
r=$(run fail 1 own); check "-z \"$r\"" "main's history unreadable: no wait"
echo '[{"sha": "'$(printf 'b%.0s' {1..40})'"}, {"sha": "'$(printf 'c%.0s' {1..40})'"}]' > "$T/history.json"
echo '[{"number": 91, "merged_at": "2026-12-26T11:00:00Z", "base": {"ref": "main"}, "user": {"login": "alice"}, "created_at": "2026-12-26T09:30:00Z"}]' > "$T/pulls.json"
: > "$T/calls"; r=$(run at 1 own); check "\"$r\" == 'landed 91'" "reduction landed from the author's own pull request opened first: landed"
grep -q "commits/$(printf 'c%.0s' {1..40})/pulls" "$T/calls"; check "$? == 0" "the pull request of the reduction's first commit"
echo '[{"number": 91, "merged_at": "2026-12-26T11:00:00Z", "base": {"ref": "main"}, "user": {"login": "bob"}, "created_at": "2026-12-26T09:30:00Z"}]' > "$T/pulls.json"
r=$(run at 1 own); check "-z \"$r\"" "landed from another author's pull request: no wait"
echo '[{"number": 91, "merged_at": "2026-12-26T11:00:00Z", "base": {"ref": "main"}, "user": {"login": "alice"}, "created_at": "2026-12-26T10:20:00Z"}]' > "$T/pulls.json"
r=$(run at 1 own); check "-z \"$r\"" "landed from the author's pull request opened after the step: no wait"
echo '[{"number": 91, "merged_at": null, "base": {"ref": "main"}, "user": {"login": "alice"}, "created_at": "2026-12-26T09:30:00Z"}]' > "$T/pulls.json"
r=$(run at 1 own); check "-z \"$r\"" "no merged pull request for that commit: no wait"
echo '[{"number": 91, "merged_at": "2026-12-26T11:00:00Z", "base": {"ref": "dev"}, "user": {"login": "alice"}, "created_at": "2026-12-26T09:30:00Z"}]' > "$T/pulls.json"
r=$(run at 1 own); check "-z \"$r\"" "merged into another branch: no wait"
# step_wait
echo '{"items": [{"number": 91, "created_at": "2026-12-26T09:30:00Z"}]}' > "$T/search.json"
r=$(run absent 1 wait)
check "-e $T/w/order_hold.flag && \"\$(cat $T/w/stepwait.path)\" == reductions/erdos-1.R2.lean" "open parent: held, the reduction's path noted"
check "\"$r\" == *'held: step waits for its reduction reductions/erdos-1.R2.lean'* && \"$r\" != *returned*" "held: the run ends there"
check "\"\$(cat $T/w/comment)\" == *'#91'*" "one waiting comment naming the parent"
echo '[{"number": 91, "merged_at": "2026-12-26T11:00:00Z", "base": {"ref": "main"}, "user": {"login": "alice"}, "created_at": "2026-12-26T09:30:00Z"}]' > "$T/pulls.json"
: > "$T/calls"; r=$(run at 1 wait)
check "! -e $T/w/order_hold.flag && \$r == *'asked again'* && \$r != *returned*" "landed: the check is run again, no verdict, the run ends"
grep -q 'actions/runs/77/rerun' "$T/calls"; check "$? == 0" "the re-run is asked for this check-proof run"
check "-e $T/w/rerun.flag" "the re-run is flagged (rerun.flag): the merger watches the run, no settlement"
: > "$T/calls"; r=$(RID=b12-abc run at 3 wait)
check "-e $T/w/proof-fault.flag && ! -e $T/w/order_hold.flag && \$r == *'left unjudged'* && \$r != *returned*" "a batch checker's row: left unjudged, never filed early"
grep -q rerun "$T/calls"; check "$? != 0" "a batch row asks for no re-run"
: > "$T/calls"; r=$(run at 3 wait)
check "\"$r\" == returned && ! -e $T/w/order_hold.flag" "third attempt: no more re-runs, filed early as before"
touch "$T/fail.rerun"; r=$(run at 1 wait)
check "-e $T/w/order_hold.flag && \"$r\" == *'re-run was refused'* && ! -e $T/w/stepwait.path" "a refused re-run: held, asked again later (no wait for a file already on main)"; rm -f "$T/fail.rerun"
# the switch
r=$(run absent 1 on); check "\"$r\" == off" "no switch: off"
r=$(SWITCH=all run absent 1 on); check "\"$r\" == off" "\"all\" is not offered: off"
r=$(SWITCH="own" run absent 1 on); check "\"$r\" == on" "own: on"
r=$(SWITCH="own off" run absent 1 on); check "\"$r\" == off" "\"own off\": off (exactly own)"
r=$(SWITCH=off run absent 1 on); check "\"$r\" == off" "main's switch off: off, whatever the slot's own copy says"
# where verdict_one.sh asks: only for a step's missing-reduction rejection already filed early, and at the merge turn
grep -A3 'PREFILED=1$' "$here/tools/verdict_one.sh" | grep -q 'step_wait_on; then STEP_WAIT=ask' ; check "$? == 0" "noted only after the filed-early decision (rejected path)"
grep -A3 '^prepath_disarm ' "$here/tools/verdict_one.sh" | grep -q 'STEP_WAIT:-} == ask' ; check "$? == 0" "the wait comes after the order path is published and the watchdog disarmed"
grep -B1 'step_wait_on && SW=$(step_own_parent) && \[\[ $SW == landed' "$here/tools/verdict_one.sh" | grep -q 'filed_before_prerequisite accepted'
check "$? == 0" "at the merge turn: a pass is not filed early only when the parent landed from the author's own pull request"
# merger_loop.sh step_hold_save
eval "$(sed -n '/^step_hold_save() {/,/^}/p; /^step_wait_switch_on() /p' "$here/tools/merger_loop.sh")"
ROOT=$T/root; W=$T/mw; mkdir -p "$ROOT" "$W"
touch "$W/order_hold.flag"; echo 'held: step waits for its reduction reductions/erdos-1.R2.lean in the author'"'"'s own open #91' > "$W/log.txt"
echo reductions/erdos-1.R2.lean > "$W/stepwait.path"
step_hold_save 500 abc "$W"; read -r p f t < "$ROOT/stephold/abc"; now=$(date -u +%s)
check "$p == 500 && $f == reductions/erdos-1.R2.lean && $t -ge $(( now + 1790 )) && $t -le $(( now + 1810 ))" "held: path and a 30-minute recheck saved"
echo 'reductions/../x' > "$W/stepwait.path"; step_hold_save 500 abc "$W"
check "! -e $ROOT/stephold/abc" "an odd path: nothing kept"
echo reductions/erdos-1.R2.lean > "$W/stepwait.path"; step_hold_save 500 abc "$W"; rm -f "$W/order_hold.flag"; step_hold_save 500 abc "$W"
check "! -e $ROOT/stephold/abc" "any other outcome forgets it"
echo own > "$T/sw"; step_wait_switch_on "$T/sw"; check "$? == 0" "merger switch: own"
echo "own x" > "$T/sw"; step_wait_switch_on "$T/sw"; check "$? != 0" "merger switch: exactly own"
echo off > "$T/sw"; step_wait_switch_on "$T/sw"; check "$? != 0" "merger switch: off"
# verdict()'s skip: the file on base's main ends the wait at once
G="git -C $ROOT/base"; mkdir -p "$ROOT/base"; $G init -q; $G -c user.name=t -c user.email=t@t commit -q --allow-empty -m 0
skip() { git -C "$ROOT/base" cat-file -e "HEAD:$1" 2>/dev/null && echo ask || echo skip; }
check "\$(skip reductions/erdos-1.R2.lean) == skip" "reduction not on base's main: skipped"
mkdir -p "$ROOT/base/reductions"; echo x > "$ROOT/base/reductions/erdos-1.R2.lean"; $G add -A; $G -c user.name=t -c user.email=t@t commit -q -m 1
check "\$(skip reductions/erdos-1.R2.lean) == ask" "on base's main: asked again"
grep -q 'cat-file -e "HEAD:$STF"' "$here/tools/merger_loop.sh"; check "$? == 0" "verdict() uses that local test"
exit $fail
