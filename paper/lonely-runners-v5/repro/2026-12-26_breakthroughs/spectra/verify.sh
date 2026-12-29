#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
base="$(cd "${BASE_DIR:-../../2026-12-24_independent/spectra}" && pwd)"
prev="$(cd "${FRONTIERS_DIR:-../../2026-12-26_frontiers/spectra}" && pwd)"
window="$(cd "${WINDOW_DIR:-../../2026-12-26_independent/spectra}" && pwd)"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:-../../../lean/Atlas}" && pwd)"
tmp="${BREAKTHROUGHS_TMP:-$(mktemp -d)}"
if [[ -z "${BREAKTHROUGHS_TMP:-}" ]]; then trap 'rm -rf "$tmp"' EXIT; fi
BASE_DIR="$base" WINDOW_DIR="$window" FRONTIER_TMP="$tmp" bash "$prev/check.sh"
cd "$tmp"
mods=(Progress Pool Localization Endpoint Target Scalars Family Budget Translate Costs Moments Five Smaller Four Returning Profile Powers Screens Lifting FiniteCaps Catalogue Collision Rates Joins Amplify)
for m in "${mods[@]}";do cp "$src/$m.lean" .;done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' "${mods[@]/%/.lean}"; then exit 1; fi
if [[ "${SEPARATE:-0}" = 1 ]]; then
  for m in "${mods[@]}"; do bash "$base/env.sh" -o "$m.olean" "$m.lean"; done | tee project.log
else
  {
    echo 'import Moving'
    for m in "${mods[@]}"; do
      sed '/^import /d' "$m.lean"
      printf '\nend\n'
    done
  } > Sharp.lean
  bash "$base/env.sh" -o Sharp.olean Sharp.lean | tee project.log
fi
if grep -Eq 'sorryAx|error:|warning:' project.log; then exit 1; fi
for thm in Family.enters Family.exists_moving few_rows five_rows Obstruction.classify saturated_returns Separated.spread profiles Family.derivative Family.screened_or_profile Family.cutoff_of_exclude finite_caps Family.uniform_catalogue Blocks.invariant Blocks.no_odd_double Blocks.no_unit_meeting Blocks.no_thirds Blocks.no_two_triples no_unit_grid; do
  grep -Fq "'FixedCore.Third.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" project.log
done
echo 'All project axiom checks passed.'
