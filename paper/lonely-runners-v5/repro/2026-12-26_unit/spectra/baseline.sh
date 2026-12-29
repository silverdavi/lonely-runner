#!/bin/bash
# Usage: bash baseline.sh EXISTING_EMPTY_DIRECTORY
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
lab="$1"
base="$(cd ../../2026-12-24_independent/spectra && pwd)"
proof="$(cd ../../2026-12-26_breakthroughs/spectra && pwd)"
pub="$(cd ../../../papers/github_release_sota/lonely-runner && pwd)"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:-../../../lean/Atlas}" && pwd)"
tag=$(git -C "$pub" rev-parse 'v4.0.0^{commit}')
test "$tag" = 77ba9c82f88daa93e3e0cbf6e91252538e9fa035
echo "v4.0.0 $tag"
cd "$lab"
for m in Base Peak G1 Wave Derived Fibre Upper Main Last Bands Point Finite Counterexample Limit; do
  git -C "$pub" show "$tag:lean_sota/FixedCore/$m.lean" > "$m.lean"
  cmp "$m.lean" "$base/$m.lean"
done
echo '14 identical FixedCore files'
cp "$proof"/{Returning,FiniteCaps}.lean .
cp "$src/Global.lean" .
files=(Base Peak G1 Wave Derived Fibre Upper Main Returning FiniteCaps)
{
  grep -h '^import Mathlib' "${files[@]/%/.lean}" | sort -u
  for m in "${files[@]}"; do
    echo section
    sed '/^import /d' "$m.lean"
    printf '\nend\nend\n'
  done
} > CapsOnly.lean
bash "$base/env.sh" -o CapsOnly.olean CapsOnly.lean > tagged.log
bash "$base/env.sh" -o Global.olean Global.lean | tee -a tagged.log
if grep -Eq 'error:|warning:|sorryAx' tagged.log; then exit 1; fi
grep -Fq "'FixedCore.GlobalAudit.finite_spaces' depends on axioms: [propext, Classical.choice, Quot.sound]" tagged.log
echo 'Checked isolated high-side dependency.'
