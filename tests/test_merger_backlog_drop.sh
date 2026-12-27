#!/usr/bin/env bash
# .github/merger-backlog-drop (tools/merger_loop.sh backlog_copy_drop): the backlog pass's copy of main is removed once
# its pass has ended, never while one runs (recorded, this poller's own BPID, or any backlog_pass.sh from that copy),
# never while base.lock is held (the pass's own start copies under it), and only with the switch. Also: slow_poll calls
# it before each start check, and the run's start calls it before the slots are counted (both cut from the loop).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
loop="$repo/tools/merger_loop.sh"
ROOT=$(mktemp -d); export ROOT
PASS=""
cleanup() { [[ $PASS =~ ^[1-9][0-9]*$ ]] && kill -KILL "$PASS" 2>/dev/null; rm -rf "$ROOT"; }
trap cleanup EXIT
ok=0; bad=0
check() { if eval "$2"; then ok=$((ok + 1)); else echo "FAIL: $1" >&2; bad=$((bad + 1)); fi; }
# the loop's own code: the restart helpers (proc_start_token, backlog_pass_pid ...) and the two new functions
sed -n '/^restart_log() {/,/^iso() {/{ /^iso() {/!p; }' "$loop" > "$ROOT/restart.sh"
source "$ROOT/restart.sh"
declare -F backlog_copy_drop > /dev/null && declare -F backlog_copy_idle > /dev/null || { echo "FAIL: functions not found" >&2; exit 1; }
copy() { mkdir -p "$ROOT/backlog/base/tools"; echo x > "$ROOT/backlog/base/big"; }
mkdir -p "$ROOT/base/.github"; : > "$ROOT/merger_out.txt"

# off: nothing removed
copy; BPID=""; backlog_copy_drop
check "off: the copy stays" '[[ -f $ROOT/backlog/base/big ]]'
touch "$ROOT/base/.github/merger-backlog-drop"

# on, no pass: removed, logged, no leftover
backlog_copy_drop
check "on, idle: removed" '[[ ! -e $ROOT/backlog ]]'
check "on, idle: no drop dir left" '! compgen -G "$ROOT/backlog.drop.*" > /dev/null'
check "on, idle: logged" 'grep -q "backlog: its copy of main removed (its pass ended)" "$ROOT/merger_out.txt"'

# a pass running from the copy (not recorded): kept
copy
cat > "$ROOT/backlog/base/tools/backlog_pass.sh" <<'P'
while :; do sleep 0.2; done
P
bash "$ROOT/backlog/base/tools/backlog_pass.sh" & PASS=$!
sleep 0.3
backlog_copy_drop
check "a pass runs from the copy: kept" '[[ -f $ROOT/backlog/base/big ]]'
kill -KILL "$PASS"; wait "$PASS" 2>/dev/null || :; PASS=""

# a stale BPID (an unrelated live process) no longer holds the copy (review r1)
sleep 30 & BPID=$!
backlog_copy_drop
check "unrelated BPID alive: removed" '[[ ! -e $ROOT/backlog ]]'
kill -KILL "$BPID"; wait "$BPID" 2>/dev/null || :; BPID=""; copy

# a recorded pass alive (backlog_pass_pid): kept
sleep 30 & REC=$!
backlog_pass_record "$REC"
BPID=""
backlog_copy_drop
check "recorded pass alive: kept" '[[ -f $ROOT/backlog/base/big ]]'
kill -KILL "$REC"; wait "$REC" 2>/dev/null || :
check "recorded pass gone: not believed" '! backlog_pass_pid > /dev/null'

# base.lock held (a pass starting, or a slot copy): not waited for, kept
( flock 7; sleep 2 ) 7> "$ROOT/base.lock" & LK=$!
sleep 0.3
t0=$(date +%s)
backlog_copy_drop
check "base.lock held: kept" '[[ -f $ROOT/backlog/base/big ]]'
check "base.lock held: no wait" '(( $(date +%s) - t0 <= 1 ))'
wait "$LK"
backlog_copy_drop "before counting the slots"
check "lock free again: removed" '[[ ! -e $ROOT/backlog ]]'
check "the reason logged" 'grep -q "removed (before counting the slots)" "$ROOT/merger_out.txt"'

# a drop dir left by a killed run: removed at the next call
mkdir -p "$ROOT/backlog.drop.1.1/base"; backlog_copy_drop
check "leftover drop dir removed" '! compgen -G "$ROOT/backlog.drop.*" > /dev/null'

# --bg: returns at once, the delete runs in the background and finishes
copy
backlog_copy_drop --bg
for _ in $(seq 50); do compgen -G "$ROOT/backlog.drop.*" > /dev/null || break; sleep 0.1; done
check "--bg: the copy is deleted in the background" '[[ ! -e $ROOT/backlog ]] && ! compgen -G "$ROOT/backlog.drop.*" > /dev/null'
check "ionice -t (a refused priority still deletes)" 'grep -q "ionice -t -c 3 nice -n 19 rm -rf" "$loop"'

# the start's call waits for a deleter still running (one left across a restart in place), then deletes
mkdir -p "$ROOT/backlog.drop.2.2/base"
( flock 9; sleep 1.5 ) 9> "$ROOT/backlog-drop.lock" & HOLD=$!
sleep 0.3
backlog_copy_drop "before counting the slots"
check "the start's call waited for the deleter and deleted" '! compgen -G "$ROOT/backlog.drop.*" > /dev/null'
wait "$HOLD" 2>/dev/null || :
# switch off: a leftover renamed copy is still deleted (only the switch makes them), the live copy is not touched
rm -f "$ROOT/base/.github/merger-backlog-drop"; copy; mkdir -p "$ROOT/backlog.drop.3.3/base"
backlog_copy_drop
check "off: leftover deleted" '! compgen -G "$ROOT/backlog.drop.*" > /dev/null'
check "off: the live copy stays" '[[ -f $ROOT/backlog/base/big ]]'
touch "$ROOT/base/.github/merger-backlog-drop"

# where the loop calls it: before slow_poll's start check, and before the slots are counted
check "slow_poll calls it, in the background, before backlog_ready" 'grep -B1 "^    if backlog_ready; then$" "$loop" | grep -q "^    backlog_copy_drop --bg"'
check "the start calls it before SZ" 'awk "/^backlog_copy_drop \"before counting the slots\"/{a=NR} /^SZ=\\\$\\(du -sm/{b=NR} END{exit !(a && b && a < b)}" "$loop"'
echo "test_merger_backlog_drop: $ok ok, $bad failed"
(( bad == 0 ))
