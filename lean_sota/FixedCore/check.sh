#!/usr/bin/env bash
# Build the complete dependency chain in an empty directory, using cached Mathlib v4.36.0.
set -euo pipefail
cd "$(dirname "$0")"
root="${MATHLIB_ROOT:-../../../lean/Atlas}"
export MATHLIB_ROOT="$(cd "$root" && pwd)"
if [[ ! -e "$MATHLIB_ROOT/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]]; then
  echo "Set MATHLIB_ROOT to a project with cached Mathlib 4.36.0" >&2
  exit 1
fi
tmp="$(mktemp -d)"
cp ./*.lean ./env.sh "$tmp/"
cd "$tmp"
bash env.sh --version
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
for module in Base Peak G1 Wave Derived Fibre Upper Main Point Limit Finite Bands Counterexample Last; do
  echo "Checking $module"
  bash env.sh -o "$module.olean" "$module.lean" | tee "$module.log"
  if grep -q 'sorryAx' "$module.log"; then exit 1; fi
done
grep -Fq "'FixedCore.G1' depends on axioms: [propext, Classical.choice, Quot.sound]" G1.log
grep -Fq "'FixedCore.penultimate' depends on axioms: [propext, Classical.choice, Quot.sound]" Main.log
grep -Fq "'FixedCore.Example.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]" Counterexample.log
grep -Fq "'FixedCore.Example.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]" Counterexample.log
echo 'All 14 modules passed.'
