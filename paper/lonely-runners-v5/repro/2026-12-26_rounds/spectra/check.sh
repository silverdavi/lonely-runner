#!/usr/bin/env bash
# Rebuild the earlier source dependencies and this quarter theorem offline.
# Set SEPARATE=1 to compile every original Lean module independently.
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$PWD"
base="$(cd "${BASE_DIR:-../../2026-12-24_independent/spectra}" && pwd)"
dec="$(cd "${WINDOW_DIR:-../../2026-12-26_independent/spectra}" && pwd)"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:-../../../lean/Atlas}" && pwd)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
prior=(Base Peak G1 Wave Derived Fibre Upper Main)
window=(Grid SliceRank Free Window Exception)
family=(Core Trio Contact Windows Split Small Divisors Large Sharp)
inclusion=(Zones Shift Block Triple Minor Plane Projection Optimum Last Failure FibreBands Trap Multiple Even Odd)
current=(Endpoint "${family[@]}" "${inclusion[@]}" Cutoff)
files=("${prior[@]}" "${window[@]}" "${current[@]}")
for m in "${prior[@]}"; do cp "$base/$m.lean" "$tmp/"; done
for m in "${window[@]}"; do cp "$dec/$m.lean" "$tmp/"; done
for m in "${current[@]}"; do cp "$source_dir/$m.lean" "$tmp/"; done
cd "$tmp"
bash "$base/env.sh" --version
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
if [[ "${SEPARATE:-0}" == 1 ]]; then
  for m in "${files[@]}"; do
    echo "Checking $m"
    bash "$base/env.sh" -o "$m.olean" "$m.lean" | tee -a build.log
  done
else
  grep -h '^import Mathlib' *.lean | sort -u > Complete.lean
  for m in "${files[@]}"; do
    echo "Bundling $m at line $(wc -l < Complete.lean)"
    echo 'section' >>Complete.lean
    sed '/^import /d' "$m.lean" >>Complete.lean
    printf '\nend\nend\n' >>Complete.lean
  done
  bash "$base/env.sh" -o Complete.olean Complete.lean | tee build.log
fi
if grep -Eq 'sorryAx|error:|warning:' build.log; then exit 1; fi
for thm in endpoint limit no_pair sharp strictAnti_Y tendsto_Y optimal shifted_three pattern \
           Block.ratios Block.three three_rows Fail.trapped Fail.not_even Fail.false quarter_iff quarter cutoff; do
  grep -Fq "'FixedCore.Quarter.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
done
echo 'All 18 quarter-theorem axiom checks passed.'
