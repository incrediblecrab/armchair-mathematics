#!/usr/bin/env bash
# Checks the Lean development for Erdős problem 40. Exit 0 means all five steps passed; README.md lists what each step checks and the planted defects that made it fail. `./plants.py` reruns those plants.
set -uo pipefail
cd "$(dirname "$0")"

export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || { echo "FAIL: lake not on PATH (install elan)"; exit 1; }

EXPECTED_AXIOM_LINES=38
MODULES="Erdos40.Basic Erdos40.Equivalence Erdos40.Problem158 Erdos40.TheoremB"
fail() { echo "FAIL: $*"; exit 1; }

echo "== 0. vendored formal-conjectures =="
# The statement check in step 1 compares against formal-conjectures as vendored in this repository. Its files must be the ones upstream.sha256 records, none unlisted, and each file not marked modified must equal upstream's at the commit that upstream.sha256 names.
fc=$(sed -n 's/^path = "\(.*\)"$/\1/p' lakefile.toml)
[ -n "$fc" ] && [ -d "$fc" ] || fail "lakefile.toml names no vendored formal-conjectures directory"
list="$fc/upstream.sha256"
[ -f "$list" ] || fail "no upstream.sha256 in the vendored formal-conjectures"
pin=$(sed -n 's/^# google-deepmind\/formal-conjectures \([0-9a-f]\{40\}\)$/\1/p' "$list")
[ -n "$pin" ] || fail "upstream.sha256 names no 40-hex formal-conjectures commit"
sha() { if command -v sha256sum >/dev/null; then sha256sum "$@" | cut -d' ' -f1; else shasum -a 256 "$@" | cut -d' ' -f1; fi; }
listed=$(grep -v '^#' "$list" | awk '{print $2}' | sort)
present=$(cd "$fc" && find . -name '*.lean' -not -path './.lake/*' | sed 's|^\./||' | sort)
unlisted=$(comm -13 <(echo "$listed") <(echo "$present"))
[ -z "$unlisted" ] || fail "vendored formal-conjectures has files upstream.sha256 does not list: $unlisted"
nfiles=0
while read -r h f mark; do
  [ -f "$fc/$f" ] || fail "vendored formal-conjectures lacks $f"
  [ "$(sha "$fc/$f")" = "$h" ] || fail "vendored formal-conjectures has local changes: $f"
  if [ "$mark" != modified ]; then
    up=$(curl -sfL --retry 3 "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/$pin/$f" | sha)
    [ "$up" = "$h" ] || fail "vendored $f is not upstream's at $pin"
  fi
  nfiles=$((nfiles + 1))
done < <(grep -v '^#' "$list")
echo "vendored formal-conjectures: $nfiles files as upstream.sha256 records, the unmodified ones equal to upstream at $pin"

echo "== 1. lake build (includes Erdos40/Audit.lean) =="
lake build || fail "lake build exited non-zero"

echo "== 2. re-elaborating Erdos40/Audit.lean =="
out=$(lake env lean Erdos40/Audit.lean 2>&1) || { echo "$out"; fail "Audit.lean did not elaborate"; }
n=$(grep -c 'depends on: \[propext, Classical.choice, Quot.sound\]' <<<"$out")
[ "$n" -eq "$EXPECTED_AXIOM_LINES" ] || { echo "$out"; fail "expected $EXPECTED_AXIOM_LINES clean axiom reports, got $n"; }
grep -q '^.*statement check passed: exists_iff, answerSet_nonempty_iff, strong_implies_erdos_28, strong_implies_erdos_158, strong_iff_forall_B2, weaker_iff_forall_B2, rpow_not_mem_answerSet, not_erdos40For_rpow match FormalConjectures$' <<<"$out" || { echo "$out"; fail "statement check did not report success"; }
echo "$n axiom reports clean; statement check passed"

echo "== 3. axiom probe, compiled without the library and loading it at runtime =="
probe=$(lake env lean --run Probe.lean 2>&1); rc=$?
echo "$probe"
[ "$rc" -eq 0 ] || fail "probe exited $rc"
tail -n 1 <<<"$probe" | grep -q -E '^probe: [0-9]+ constants checked, 0 problems$' || fail "probe did not report success"

echo "== 4. kernel replay with leanchecker =="
checker="$(lean --print-prefix)/bin/leanchecker"
[ -x "$checker" ] || fail "no leanchecker at $checker"
for m in $MODULES; do
  # No module is nested under these names, so each call replays exactly one module.
  lake env "$checker" "$m" || fail "leanchecker rejected $m"
  echo "replayed $m"
done

echo
echo "PASS: $n theorems on {propext, Classical.choice, Quot.sound}; statements match FormalConjectures at $pin; probe clean; $MODULES replayed by the kernel."
