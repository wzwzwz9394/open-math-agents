#!/usr/bin/env bash
# Mirror prerequisite regressions without sockets: execute the lane's functions and filing-order branch against
# real Git commits, with failed reads injected at the Git boundary. Run: bash tests/test_site_batch_mirror.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
sb=${SITE_BATCH_SOURCE:-$here/tools/site_batch.sh}
fx=$(mktemp -d); trap 'rm -rf -- "$fx"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
eval "$(sed -n '/^mirror_prereq_same() {/,/^}/p; /^defer_dependents() {/,/^}/p; /^keep_place() {/,/^}/p; /^run_phases() {/,/^}/p' "$sb")"
eval "$(sed -n '/^prerequisite_of() {/,/^}/p' "$here/tools/batch_lib.sh")"
for f in mirror_prereq_same defer_dependents keep_place run_phases prerequisite_of; do
  declare -F "$f" > /dev/null || { echo "$f not found" >&2; exit 2; }
done

# A chain in reverse dependency order must all wait, including a file already routed to local checking.
for state in mirror_pending credited defer fault waiting accepted; do
  N=5
  PATHS=(proofs/P.R1.H1.R1.H1.lean reductions/P.R1.H1.R1.lean reductions/P.R1.lean statements/P.lean proofs/other.lean)
  VERDICT=("" "" "" "$state" ""); REASON=("" "" "" "" ""); RETRY=([3]=1234567890); WAIT=(); LOCAL=([0]=1)
  if [[ $state == waiting ]]; then VERDICT[3]=""; WAIT[3]=1; fi
  defer_dependents
  if [[ $state == accepted ]]; then
    [[ -z ${VERDICT[0]}${VERDICT[1]}${VERDICT[2]} ]] || fail "accepted prerequisite deferred its dependents"
  else
    [[ ${VERDICT[*]} == "defer defer defer ${VERDICT[3]} " ]] || fail "$state: chain not deferred: ${VERDICT[*]}"
    [[ ${RETRY[0]:-} == 1234567890 && ${RETRY[1]:-} == 1234567890 && ${RETRY[2]:-} == 1234567890 ]] || fail "$state: retry lost along the chain"
    if [[ $state == mirror_pending || $state == credited ]]; then
      [[ ${REASON[2]} == 'its statements/P.lean is checked, waiting to land through the mirror' ]] || fail "$state: mirror reason missing"
    fi
  fi
  [[ -z ${VERDICT[4]} ]] || fail "$state: unrelated file deferred"
done

git init -q -b main "$fx/repo" || exit 2
git -C "$fx/repo" commit -qm base --allow-empty || exit 2
START=$(git -C "$fx/repo" rev-parse HEAD)
G=(git -C "$fx/repo")

# run_phases itself: accepted files still build the local TIP, mirror-owned files do not, and a local dependent
# never reaches checkout/check_one on a TIP missing its prerequisite. No remote server or Lean is needed.
for state in mirror_pending credited; do
  for pre in statements/P.lean reductions/P.R1.lean; do
    (
      NOLOCAL=0; REMOTE=1; second_try_ok=0; TIP=$START; N=3; checked=0
      PATHS=("$pre" proofs/P.lean proofs/other.lean)
      [[ $pre != reductions/* ]] || PATHS[1]=proofs/P.R1.H1.lean
      KIND=("${pre%%/*}" proofs proofs); VERDICT=("$state" "" accepted); REASON=("" "" "")
      WAIT=(); RETRY=(); LANDED_AT=(); LOCAL=([1]=1)
      log() { :; }; die() { echo "$*" >&2; exit 1; }
      checkout_tip() { echo 'unexpected local check of a mirror dependent' >&2; return 1; }
      with_files() { printf '%s\n' "$*" > "$fx/tip-input"; "${G[@]}" rev-parse "$1^{tree}"; }
      before=$(date +%s)
      run_phases
      [[ ${VERDICT[1]} == defer && ${REASON[1]} == "its $pre is checked, waiting to land through the mirror" ]] || exit 1
      [[ ${RETRY[1]:-0} -ge $(( before + 900 )) && ${RETRY[1]:-0} -le $(( $(date +%s) + 900 )) ]] || exit 1
      [[ $(cat "$fx/tip-input") == "$START 2" && $checked == 0 ]] || exit 1
    ) || fail "$state / $pre: run_phases checked a dependent or changed the TIP rules"
  done
done

# A real bot-authored, single-parent mirror commit containing both types of prerequisite.
BOT_NAME=github-actions\[bot\]; BOT_EMAIL=bot@example.test
mkdir -p "$fx/repo/statements" "$fx/repo/reductions"
printf 'statement bytes\n' > "$fx/repo/statements/P.lean"
printf 'reduction bytes\n' > "$fx/repo/reductions/P.R1.lean"
statement_sha=$(sha256sum "$fx/repo/statements/P.lean" | cut -c1-64)
reduction_sha=$(sha256sum "$fx/repo/reductions/P.R1.lean" | cut -c1-64)
git -C "$fx/repo" add -A || exit 2
GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
  git -C "$fx/repo" commit -qm "[site] 2 files (claim m123)

Mirrored: 41 statements/P.lean $statement_sha
Mirrored: 42 reductions/P.R1.lean $reduction_sha" || exit 2
mirror=$(git -C "$fx/repo" rev-parse HEAD)

# Fail one Git read at a time, including partial output before the command fails. A failed body read used to be
# hidden in process substitution; a failed blob pipeline used to look like a definitive content mismatch.
real_git=$(command -v git); export real_git
cat > "$fx/git" <<'EOF'
#!/usr/bin/env bash
case ${READ_FAIL:-} in
  meta) [[ $* != *'log -1 --format=%P'* ]] || { echo partial; exit 128; } ;;
  body) [[ $* != *'log -1 --format=%B'* ]] || { "$real_git" "$@"; exit 128; } ;;
  blob) [[ $* != *'cat-file blob'* ]] || { printf partial; exit 128; } ;;
esac
exec "$real_git" "$@"
EOF
chmod +x "$fx/git"
G=("$fx/git" -C "$fx/repo")
timeout() {
  printf '%s\n' "$*" >> "$fx/timeouts"
  [[ $1 == -k && $2 == 2 && $3 == 30 ]] || return 99
  [[ ${READ_FAIL:-} != timeout ]] || return 124
  shift 3; "$@"
}

# Execute the actual filing-order caller too: return 2 must retain the receipt and retry, never reject it.
hunk=$(awk '/^  # Filed early / { p = 1 } /^  # A reduction its file/ { p = 0 } p' "$sb")
[[ $hunk == *'mirror_prereq_same'* && $hunk == *'filed early:'* ]] || { echo 'filing-order branch not found' >&2; exit 2; }
BC=$fx/bc; mkdir "$BC"; : > "$BC/landed-receipts"
on_tree() { return 0; }
reached_main() { printf '200 %s\n' "$fixture_commit"; }
filing() {
  local i=0 p=$1 j pre same other ot tc rc t c s
  N=1; PATHS=("$p"); SUBM=(submission); STATUS=(A); AT=(100)
  VERDICT=(""); REASON=(""); RETRY=()
  for _ in once; do eval "$hunk"; done
}

for pre in statements/P.lean reductions/P.R1.lean; do
  proof=proofs/P.lean; seq=41
  [[ $pre != reductions/* ]] || { proof=proofs/P.R1.H1.lean; seq=42; }
  for fault in none meta body blob timeout; do
    export READ_FAIL=$fault
    GROUP=(" $seq "); fixture_commit=$mirror
    mirror_prereq_same 0 "$pre" "$mirror"; rc=$?
    want=2; [[ $fault != none ]] || want=0
    [[ $rc == "$want" ]] || fail "$pre / $fault: mirror_prereq_same returned $rc, want $want"
    before=$(date +%s); filing "$proof"
    if [[ $fault == none ]]; then
      [[ -z ${VERDICT[0]} ]] || fail "$pre: same submission rejected: ${REASON[0]}"
    else
      [[ ${VERDICT[0]} == defer && ${REASON[0]} == "whether $pre reached main through the mirror could not be read (filing order)" ]] || fail "$pre / $fault: receipt not retained: ${VERDICT[0]} ${REASON[0]}"
      [[ ${RETRY[0]:-0} -ge $(( before + 900 )) ]] || fail "$pre / $fault: missing retry"
    fi
  done
  unset READ_FAIL
  # Group mismatch, wrong bytes, wrong identity, wrong subject, and no trailer are definitive failures.
  for mismatch in group bytes identity subject trailer; do
    GROUP=(" $seq "); fixture_commit=$mirror
    msg=$(git -C "$fx/repo" log -1 --format=%B "$mirror"); name=$BOT_NAME
    case $mismatch in
      group) GROUP=(" 999 ") ;;
      bytes) msg=${msg//${statement_sha}/$(printf '%064d' 0)}; msg=${msg//${reduction_sha}/$(printf '%064d' 0)} ;;
      identity) name=someone ;;
      subject) msg=${msg/claim m123/claim c123} ;;
      trailer) msg='[site] 2 files (claim m123)' ;;
    esac
    if [[ $mismatch != group ]]; then
      fixture_commit=$(GIT_AUTHOR_NAME=$name GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$name GIT_COMMITTER_EMAIL=$BOT_EMAIL \
        git -C "$fx/repo" commit-tree "$mirror^{tree}" -p "$START" -m "$msg") || exit 2
    fi
    mirror_prereq_same 0 "$pre" "$fixture_commit"; rc=$?
    [[ $rc == 1 ]] || fail "$pre / $mismatch: returned $rc, want real mismatch (1)"
    filing "$proof"
    [[ ${VERDICT[0]} == rejected && ${REASON[0]} == 'filed early:'* && -z ${RETRY[0]:-} ]] || fail "$pre / $mismatch: real filing violation not rejected"
  done
  # The ordinary Receipt: exemption still bypasses the mirror reader, even when it cannot read Git.
  printf '%s %s author - %s claim\n' "$seq" "$pre" "$mirror" > "$BC/landed-receipts"
  GROUP=(" $seq "); fixture_commit=$mirror; export READ_FAIL=meta
  filing "$proof"
  [[ -z ${VERDICT[0]} ]] || fail "$pre: ordinary same-submission receipt no longer exempt"
  unset READ_FAIL; : > "$BC/landed-receipts"
done
[[ -s $fx/timeouts ]] || fail 'blob read was never bounded by timeout'
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo 'site batch mirror prerequisites: all checks passed'
