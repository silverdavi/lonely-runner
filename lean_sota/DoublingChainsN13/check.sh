#!/usr/bin/env bash
# Build and verify the complete DoublingChainsN13 Lean 4 package in a clean temp directory,
# using the cached Mathlib v4.36.0 environment.
set -euo pipefail
cd "$(dirname "$0")"
root="${MATHLIB_ROOT:-../../../../lean/Atlas}"
export MATHLIB_ROOT="$(cd "$root" && pwd)"
if [[ ! -e "$MATHLIB_ROOT/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]]; then
  echo "Set MATHLIB_ROOT to a project with cached Mathlib 4.36.0" >&2
  exit 1
fi

start_ts=$(date +%s)
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp ./*.lean ./env.sh "$tmp/"
cd "$tmp"
bash env.sh --version

# Forbid sorry, admit, axiom, native_decide, unsafe anywhere in the package.
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' ./*.lean; then
  echo "ERROR: forbidden keyword found in Lean sources!" >&2
  exit 1
fi

for module in Basic Periodized Projection DoublingInt DoublingReal FiniteChecks DoublingChainsN13; do
  echo "Checking $module"
  bash env.sh -o "$module.olean" "$module.lean" | tee "$module.log"
  if grep -q 'sorryAx' "$module.log"; then
    echo "ERROR: sorryAx detected in $module!" >&2
    exit 1
  fi
done

echo ""
echo "=== Axiom audit ==="
cat DoublingChainsN13.log

grep -Fq "'DoublingChainsN13.projection_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]" DoublingChainsN13.log
grep -Fq "'DoublingChainsN13.doubling_chains_int_measure' depends on axioms: [propext, Classical.choice, Quot.sound]" DoublingChainsN13.log
grep -Fq "'DoublingChainsN13.doubling_chains_int_exists' depends on axioms: [propext, Classical.choice, Quot.sound]" DoublingChainsN13.log
grep -Fq "'DoublingChainsN13.doubling_chains_real_exists' depends on axioms: [propext, Classical.choice, Quot.sound]" DoublingChainsN13.log
grep -Fq "'DoublingChainsN13.FiniteChecks.doubling_endpoint_margins' depends on axioms: [propext, Classical.choice, Quot.sound]" DoublingChainsN13.log
grep -Fq "'DoublingChainsN13.FiniteChecks.count_allCases' does not depend on any axioms" DoublingChainsN13.log
grep -Fq "'DoublingChainsN13.FiniteChecks.check_all_830_projections' depends on axioms: [propext, Classical.choice, Quot.sound]" DoublingChainsN13.log

end_ts=$(date +%s)
echo ""
echo "All 7 modules passed (0 sorry, 0 native_decide, standard axioms only) in $((end_ts - start_ts))s."
