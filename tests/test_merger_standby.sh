#!/usr/bin/env bash
# Standby slot copies (tools/merger_standby.sh): off without the switch; on, sparse copies of base/ in slots 1..count,
# packs linked, kept under the disk floor; the merger's own copy (copy_review_checkout) over one gives the same tree
# as a first copy; a stop at the takeover leaves no half-made copy.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf "$ROOT"' EXIT
command -v rsync >/dev/null || { echo "standby copies: rsync missing, skipped"; exit 0; }
mkdir -p "$ROOT/base/tools" "$ROOT/base/.github" "$ROOT/base/proofs" "$ROOT/base/statements" "$ROOT/bin"
cp "$repo/tools/merger_workers.sh" "$repo/tools/merger_standby.sh" "$ROOT/base/tools/"
for i in $(seq 1 40); do echo "proof $i" > "$ROOT/base/proofs/p$i.lean"; echo "st $i" > "$ROOT/base/statements/s$i.lean"; done
# the control files and tools stay untracked (as if on main; ignored here so the copies read as clean)
git -C "$ROOT/base" init -q && printf '/.github/\n/tools/\n' >> "$ROOT/base/.git/info/exclude" && git -C "$ROOT/base" add -A &&
  git -C "$ROOT/base" -c user.name=t -c user.email=t@t commit -qm base && git -C "$ROOT/base" gc -q
NOW=$(date -u +%s)
echo "use 54 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-sparse-slots"
echo "use 54 $(( NOW + 3600 )) budget" > "$ROOT/base/.github/merger-pack-slots"
# df is stubbed: FREE_MIB free on the work disk
cat > "$ROOT/bin/df" <<'EOF'
#!/usr/bin/env bash
printf 'Filesystem 1M-blocks Used Available Capacity Mounted\nstub 100000 0 %s 1%% /\n' "${FREE_MIB:-100000}"
EOF
chmod +x "$ROOT/bin/df"; export PATH="$ROOT/bin:$PATH" FREE_MIB=100000
source "$ROOT/base/tools/merger_standby.sh"
fail() { echo "standby copies: $*" >&2; exit 1; }
run() { STANDBY_PID=""; standby_prebuild_start "$ROOT" "$NOW" > /dev/null; [[ -z ${STANDBY_PID:-} ]] || wait "$STANDBY_PID"; STANDBY_PID=""; }

# off: no file, malformed, expired, out of range
run; [[ ! -e $ROOT/base_1 ]] || fail "copied with no switch"
for line in "use 3" "use 3 $(( NOW + 60 )) x" "use 3 $(( NOW - 1 ))" "use 0 $(( NOW + 60 ))" "use 57 $(( NOW + 60 ))" "off 3 $(( NOW + 60 ))"; do
  echo "$line" > "$ROOT/base/.github/merger-standby-copies"; run
  [[ ! -e $ROOT/base_1 ]] || fail "copied with '$line'"
done

# on: three sparse copies, packs linked, nothing else
echo "use 3 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-standby-copies"; run
for s in 1 2 3; do
  [[ -f $ROOT/base_$s/statements/s7.lean && ! -e $ROOT/base_$s/proofs ]] || fail "slot $s is not a sparse copy"
  [[ $(git -C "$ROOT/base_$s" config --bool core.sparseCheckout) == true ]] || fail "slot $s sparse checkout not set"
  [[ -z $(git -C "$ROOT/base_$s" status --porcelain) ]] || fail "slot $s not clean"
  pack=$(ls "$ROOT/base_$s"/.git/objects/pack/pack-*.pack); [[ $(stat -c %h "$pack") -gt 1 ]] || fail "slot $s pack not linked"
done
[[ ! -e $ROOT/base_4 ]] && ! ls -d "$ROOT"/standby_copy_* >/dev/null 2>&1 || fail "more than three copies or a leftover"
grep -q "standby copies: 3 made" "$ROOT/merger_out.txt" || fail "no log line"
[[ $(tr '\n' ' ' < "$ROOT/standby-made") == "1 2 3 " ]] || fail "standby-made lists '$(cat "$ROOT/standby-made")'"
# resyncing_slots: a standby copy not yet copied again by the merger is not a slot refreshing; once copied, it is as any other
( source "$ROOT/base/tools/merger_workers.sh"
  declare -A SPID=() SYNC_PIDS=() SYNCED=() STANDBY_MADE=([1]=1 [2]=1 [3]=1); HIGH_SLOT=3; TOOLS_REV=r1
  [[ $(resyncing_slots) == 0 ]] || fail "unstamped standby copies counted as refreshing"
  SYNC_PIDS[1]=$$; [[ $(resyncing_slots) == 1 ]] || fail "a standby copy being copied again not counted"
  unset 'SYNC_PIDS[1]'; SYNCED[1]=r0; resyncing_slots > /dev/null
  [[ -z ${STANDBY_MADE[1]:-} && $(resyncing_slots) == 1 ]] || fail "a stamped standby copy not treated as any other"
  [[ $(sort "$ROOT/standby-made" | tr '\n' ' ') == "2 3 " ]] || fail "standby-made not rewritten: '$(cat "$ROOT/standby-made")'"
  unset 'STANDBY_MADE[2]' 'STANDBY_MADE[3]'; standby_marks_save; [[ ! -e $ROOT/standby-made ]] || fail "empty standby-made kept" )
rm -f "$ROOT/standby-made"
# (a stamped copy loses its mark busy or idle: a restart in place soon after the takeover counts it as a slot, review 26 Dec)
( source "$ROOT/base/tools/merger_workers.sh"
  sleep 30 & busy=$!
  declare -A SPID=([1]=$busy [2]=$busy) SYNC_PIDS=() SYNCED=([1]=r1) STANDBY_MADE=([1]=1 [2]=1); HIGH_SLOT=2; TOOLS_REV=r1
  resyncing_slots > /dev/null; kill "$busy" 2>/dev/null || :
  [[ -z ${STANDBY_MADE[1]:-} && -n ${STANDBY_MADE[2]:-} ]] || fail "a busy stamped standby copy kept its mark (or an unstamped one lost it)"
  [[ $(cat "$ROOT/standby-made") == 2 ]] || fail "standby-made after a busy stamped slot: '$(cat "$ROOT/standby-made")'" )
rm -f "$ROOT/standby-made"
# merger_loop.sh at startup: standby copies are not counted at a full copy (HAVE), and copies past MAXS are removed
startup=$(sed -n '/^declare -A STANDBY_MADE=()$/,/^fi$/p' "$repo/tools/merger_loop.sh")
reclaim=$(sed -n '/^if (( ${#STANDBY_MADE\[@\]} )); then$/,/^fi$/p' "$repo/tools/merger_loop.sh")
[[ -n $startup && -n $reclaim ]] || fail "merger_loop.sh standby blocks not found"
( source "$ROOT/base/tools/merger_workers.sh"
  mkdir -p "$ROOT/base_1" "$ROOT/base_2" "$ROOT/base_5" "$ROOT/base_7"; printf '1\n5\n7\n9\nx\n' > "$ROOT/standby-made"
  HAVE=4; eval "$startup" > /dev/null
  (( HAVE == 1 )) || fail "HAVE $HAVE: standby copies (1, 5, 7; 9 has no directory) not left out"
  MAXS=5; eval "$reclaim" > /dev/null
  [[ -d $ROOT/base_1 && -d $ROOT/base_2 && -d $ROOT/base_5 && ! -e $ROOT/base_7 ]] || fail "copies past MAXS not removed (or others removed)"
  [[ $(sort "$ROOT/standby-made" | tr '\n' ' ') == "1 5 " ]] || fail "standby-made after the reclaim: '$(cat "$ROOT/standby-made")'" )
rm -rf "$ROOT"/base_* "$ROOT/standby-made"
# merger_loop.sh's hooks and the review tools' exempt list
grep -q 'source base/tools/merger_standby.sh' "$repo/tools/merger_loop.sh" &&
  grep -q 'standby_prebuild_start "$ROOT" "$(date -u +%s)"' "$repo/tools/merger_loop.sh" || fail "standby start hook missing"
[[ $(grep -c 'standby_prebuild_stop "$ROOT"' "$repo/tools/merger_loop.sh") -ge 2 ]] || fail "a standby stop hook is missing"
grep -B3 'echo "merger: another merger is running' "$repo/tools/merger_loop.sh" | grep -q standby_prebuild_stop || fail "no stop before leaving"
( source "$ROOT/base/tools/merger_workers.sh"; tr -s ' \n' '\n\n' <<< "$REVIEW_TOOLS_EXEMPT" | grep -qx merger_standby.sh ) ||
  fail "merger_standby.sh not exempt from the tools revision"

# the merger's own copy over a standby copy gives the same tree as a first copy, after main moved on
# (a second later: rsync, here as in the merger's own refreshes, skips a file of the same size and modification time)
sleep 1.1; echo "st new" > "$ROOT/base/statements/new.lean"; rm "$ROOT/base/statements/s3.lean"; echo "p new" > "$ROOT/base/proofs/new.lean"
git -C "$ROOT/base" add -A && git -C "$ROOT/base" -c user.name=t -c user.email=t@t commit -qm next
( source "$ROOT/base/tools/merger_workers.sh"; SZ=100000
  copy_review_checkout 1 "$SZ" >/dev/null; rm -rf "$ROOT/base_9"; copy_review_checkout 9 "$SZ" >/dev/null )
diff -r -x index "$ROOT/base_1" "$ROOT/base_9" > /dev/null || fail "refreshed standby copy differs from a first copy"
[[ -f $ROOT/base_1/statements/new.lean && ! -e $ROOT/base_1/statements/s3.lean && ! -e $ROOT/base_1/proofs ]] || fail "refresh missed a change"
[[ $(git -C "$ROOT/base_1" rev-parse HEAD) == $(git -C "$ROOT/base" rev-parse HEAD) && -z $(git -C "$ROOT/base_1" status --porcelain) ]] ||
  fail "refreshed copy not at main"
rm -rf "$ROOT"/base_*

# present copies are kept; the disk floor stops new ones (3,100 MiB is under the 3,072 MiB reserve plus a full copy)
mkdir -p "$ROOT/base_1"; echo keep > "$ROOT/base_1/marker"
FREE_MIB=3100 run
[[ -f $ROOT/base_1/marker && ! -e $ROOT/base_2 ]] || fail "floor or present copy not respected"
grep -q "standby copies: 0 made" "$ROOT/merger_out.txt" || fail "no log line for 0 made"
rm -rf "$ROOT"/base_*

# the disk floor, term by term: the reserve, a full copy, base's packs again and three refreshing copies, plus this copy
( source "$ROOT/base/tools/merger_workers.sh"
  sparse=$(du -sm --exclude="$ROOT/base/proofs" "$ROOT/base" | cut -f1); full=$(du -sm "$ROOT/base" | cut -f1)
  packs=$(du -sm "$ROOT/base/.git/objects/pack" | cut -f1); need=$(( (sparse + 20) * 5 / 4 ))
  echo $(( 3072 + full + 20 + packs + 3 * need + need )) ) > "$ROOT/edge"
edge=$(cat "$ROOT/edge"); echo "use 1 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-standby-copies"
: > "$ROOT/merger_out.txt"; FREE_MIB=$(( edge - 1 )) run; [[ ! -e $ROOT/base_1 ]] || fail "copied with 1 MiB less than the floor plus a copy ($edge)"
grep -q "standby copies: 0 made (disk:" "$ROOT/merger_out.txt" || fail "1 MiB under the floor: not stopped by the floor itself"
FREE_MIB=$edge run; [[ -d $ROOT/base_1 ]] || fail "not copied with exactly the floor plus a copy ($edge)"
rm -rf "$ROOT"/base_*
# never more copies than the merger will use: its worker target (SLOTS here, merger-workers when on)
echo "use 3 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-standby-copies"
SLOTS=2 run; [[ -d $ROOT/base_2 && ! -e $ROOT/base_3 ]] || fail "copied past the merger's worker target (2)"
grep -q "capped: merger's target 2" "$ROOT/merger_out.txt" || fail "no capped log line"
rm -rf "$ROOT"/base_*
echo "use 12 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-workers"
SLOTS=2 run; [[ -d $ROOT/base_3 && ! -e $ROOT/base_4 ]] || fail "merger-workers 12 should allow all 3 copies"
rm -f "$ROOT/base/.github/merger-workers"; rm -rf "$ROOT"/base_*
# and no more than its disk budget holds (review_slot_budget at the takeover)
( source "$ROOT/base/tools/merger_workers.sh"; full=$(du -sm "$ROOT/base" | cut -f1)
  review_slot_budget "$ROOT/base" 3200 "$(( full + 20 ))" ) > "$ROOT/budget" || echo 0 > "$ROOT/budget"
b=$(cat "$ROOT/budget"); echo "use 20 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-standby-copies"
SLOTS=20 FREE_MIB=3200 run; n=$(ls -d "$ROOT"/base_* 2>/dev/null | wc -l)
(( n <= b )) || fail "$n copies past the disk budget ($b)"
rm -rf "$ROOT"/base_*

# a slot past merger-sparse-slots' limit stops the copies
echo "use 2 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-sparse-slots"; run
[[ -d $ROOT/base_2 && ! -e $ROOT/base_3 ]] || fail "copied past the sparse limit"
rm -rf "$ROOT"/base_*; echo "use 54 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-sparse-slots"

# stop at the takeover: returns at once, the unfinished copy is removed, finished ones stay
cat > "$ROOT/bin/rsync" <<'EOF'
#!/usr/bin/env bash
[[ ${!#} == *standby_copy_2/ ]] && { mkdir -p "${!#}x"; exec -a "rsync-stub ${!#}" sleep 30; }
for r in $(type -aP rsync); do [[ $r == "$0" ]] || exec "$r" "$@"; done; exit 127
EOF
chmod +x "$ROOT/bin/rsync"
echo "use 3 $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-standby-copies"
STANDBY_PID=""; standby_prebuild_start "$ROOT" "$NOW" > /dev/null
for (( t = 0; t < 100; t++ )); do [[ -d $ROOT/standby_copy_2 ]] && break; sleep 0.1; done
[[ -d $ROOT/standby_copy_2 ]] || fail "test setup: slot 2 copy never started"
start=$SECONDS; standby_prebuild_stop "$ROOT"
(( SECONDS - start <= 6 )) || fail "stop took $(( SECONDS - start )) s"
[[ -d $ROOT/base_1 && ! -e $ROOT/base_2 && ! -e $ROOT/base_3 ]] || fail "stop: wrong slots kept"
! ls -d "$ROOT"/standby_copy_* >/dev/null 2>&1 && [[ ! -e $ROOT/standby-stop && -z $STANDBY_PID ]] || fail "stop left files"
! pgrep -f "rsync-stub $ROOT/standby_copy_2" >/dev/null || fail "stop left the copy's rsync running"
echo "standby copies: switch, sparse copies, marks, startup count and reclaim, hooks, refresh equivalence, floor terms, caps, sparse limit and stop passed."
