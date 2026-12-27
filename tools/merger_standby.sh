# Slot copies made on standby (switch .github/merger-standby-copies, "use <count> <expiry>", count 1-56; no file,
# anything else or a past expiry: off, and the standby does exactly what it did before).
# A new merger job waits on standby, on its own runner, until the running merger ends (up to 75 minutes). After the
# takeover it copies main into each review slot, three at a time (merger-cold-checkouts): 26 Dec, about 100 merges
# lost at each hand-over while the slots filled. On standby the runner is idle, so this makes the sparse copies there
# (proofs/ left out, packs linked: the same steps as copy_review_checkout in merger_workers.sh), slot 1 upwards, and
# lists them in standby-made (written before the move: a mark without its directory is ignored): the merger counts them at their real size (review_slot_budget), not at a full copy.
# Nothing here is trusted afterwards: the merger keeps no stamp for these copies, so each slot is copied again from
# the merger's own base/ before its first review, as now. The rsync then finds the files already there and writes
# only what changed (26 Dec, in a scratch test: 0.77 s against 2.9 s for a first copy, 83,000 files outside proofs/).
# Copies stop while the disk would keep less than the room set out in standby_prebuild.
# At the takeover the copy in progress is stopped and its directory removed: the takeover is not delayed.

standby_copies_count() {  # $1 root, $2 now: prints the count while the switch is on
  local mode="" count="" expiry="" extra=""
  { read -r mode count expiry extra < "$1/base/.github/merger-standby-copies"; } 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == use && -z $extra && $count =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( 10#$count <= 56 && $2 < expiry )) || return 1
  printf '%s\n' "$(( 10#$count ))"
}

standby_prebuild() {  # $1 root, $2 count: run in the background by standby_prebuild_start (one process: its copies'
  # timeout, rsync and git are its own descendants, which standby_prebuild_stop ends together)
  ROOT=$1; local count=$2 slot sparse full packs need floor free tmp made=0 why="all $2 made or present"
  # shellcheck source=/dev/null
  source "$ROOT/base/tools/merger_workers.sh" || exit 1
  command -v rsync >/dev/null || { echo "merger: standby copies: no rsync" >> "$ROOT/merger_out.txt"; exit 0; }
  sparse=$(du -sm --exclude="$ROOT/base/proofs" "$ROOT/base" 2>/dev/null | cut -f1)
  [[ $sparse =~ ^[1-9][0-9]*$ ]] || exit 0
  full=$(du -sm "$ROOT/base" 2>/dev/null | cut -f1); packs=$(du -sm "$ROOT/base/.git/objects/pack" 2>/dev/null | cut -f1)
  [[ $full =~ ^[1-9][0-9]*$ && $packs =~ ^[0-9]+$ ]] || exit 0
  # Kept free: the merger's reserve, one full copy (its writer checkout and the backlog's need one, review 26 Dec),
  # base's packs once more (its first gc after the takeover keeps the retired ones while slots still link them) and
  # three refreshing slot copies.
  need=$(( (sparse + 20) * 5 / 4 )); floor=$(( 3072 + full + 20 + packs + 3 * need ))
  # No more copies than the merger will use (review, 26 Dec: up to ~20 surplus copies of ~1.5 GB were never reclaimed
  # and counted as room): its worker target (merger-workers, else SLOTS) and the slots its disk budget holds
  # (review_slot_budget, as the merger reckons it at the takeover). Unreadable: no copies.
  local cap budget
  SLOTS=${SLOTS:-16}; MAXS=${MAX_TRIAL_SLOTS:-56}; review_worker_target "$(date -u +%s)"; cap=${TARGET_SLOTS:-0}
  free=$(review_disk_free) && budget=$(review_slot_budget "$ROOT/base" "$free" "$(( full + 20 ))") && [[ $budget =~ ^[0-9]+$ ]] || budget=0
  (( budget >= cap )) || cap=$budget
  if (( count > cap )); then count=$cap; why="all $count made or present (capped: merger's target ${TARGET_SLOTS:-?}, disk budget $budget)"; fi
  for (( slot = 1; slot <= count; slot++ )); do
    [[ ! -e $ROOT/standby-stop ]] || { why="stopped at the takeover"; break; }
    # Only the slots that the merger copies sparse: the others would be full copies, priced differently.
    review_sparse_planned "$slot" || { why="slot $slot is not a sparse slot"; break; }
    [[ ! -e $ROOT/base_$slot ]] || continue
    free=$(review_disk_free) || { why="free space unreadable"; break; }
    (( free >= floor + need )) || { why="disk: $free MiB free, $(( floor + need )) MiB kept"; break; }
    tmp=$ROOT/standby_copy_$slot; rm -rf -- "$tmp" || break
    seed_review_packs "$slot" "$ROOT/base" "$tmp"
    if timeout -k 10 600 rsync -a --exclude='/proofs/' "$ROOT/base/" "$tmp/" &&
        timeout -k 10 180 git -C "$tmp" sparse-checkout set --no-cone '/*' '!/proofs/' &&
        [[ ! -e $ROOT/standby-stop ]] && printf '%s\n' "$slot" >> "$ROOT/standby-made" && mv -T -- "$tmp" "$ROOT/base_$slot"; then
      made=$(( made + 1 ))
    else
      rm -rf -- "$tmp"; why="copy of slot $slot failed or stopped"; break
    fi
  done
  echo "$(date -u +%H:%M:%S) merger: standby copies: $made made ($why)" >> "$ROOT/merger_out.txt"
}

standby_prebuild_start() {  # $1 root, $2 now: start once, while the switch is on (STANDBY_PID)
  local count
  [[ -z ${STANDBY_PID:-} ]] || return 0
  count=$(standby_copies_count "$1" "$2") || return 0
  rm -f -- "$1/standby-stop"
  standby_prebuild "$1" "$count" & STANDBY_PID=$!
  echo "merger: standby copies: preparing up to $count slot copies"
}

standby_tree() {  # $1 pid: it and all its descendants, one a line
  ps -e -o pid=,ppid= 2>/dev/null | awk -v root="$1" '
    { pid[NR] = $1; parent[NR] = $2 }
    END { keep[root] = 1
      do { added = 0; for (i = 1; i <= NR; i++) if (!(pid[i] in keep) && (parent[i] in keep)) { keep[pid[i]] = 1; added = 1 } } while (added)
      for (p in keep) print p }'
}

standby_prebuild_stop() {  # $1 root: stop at once; finished copies stay, the unfinished one is removed
  local pid=${STANDBY_PID:-} t p alive
  local -a tree=()
  [[ -n $pid ]] || return 0
  : > "$1/standby-stop"
  # TERM to the whole tree (the copying shell, timeout, rsync and its receiver, git), then KILL what is left after 5 s;
  # only then is the unfinished copy removed, so nothing still writes into it.
  mapfile -t tree < <(standby_tree "$pid")
  (( ${#tree[@]} == 0 )) || kill -TERM "${tree[@]}" 2>/dev/null || :
  for (( t = 0; t < 25; t++ )); do
    alive=0; for p in "${tree[@]}"; do kill -0 "$p" 2>/dev/null && { alive=1; break; }; done
    (( alive )) || break; sleep 0.2
  done
  (( ! alive )) || kill -KILL "${tree[@]}" 2>/dev/null || :
  # (reaped only once it has ended: a process stuck in uninterruptible I/O must not hold the takeover)
  for (( t = 0; t < 25; t++ )); do [[ $(ps -o stat= -p "$pid" 2>/dev/null) == [^Z]* ]] || break; sleep 0.2; done
  [[ $(ps -o stat= -p "$pid" 2>/dev/null) == [^Z]* ]] || wait "$pid" 2>/dev/null || :
  for (( t = 0; t < 25; t++ )); do
    alive=0; for p in "${tree[@]}"; do [[ $(ps -o stat= -p "$p" 2>/dev/null) == [^Z]* ]] && { alive=1; break; }; done
    (( alive )) || break; sleep 0.2
  done
  rm -rf -- "$1"/standby_copy_* "$1/standby-stop"
  STANDBY_PID=""
  return 0
}
