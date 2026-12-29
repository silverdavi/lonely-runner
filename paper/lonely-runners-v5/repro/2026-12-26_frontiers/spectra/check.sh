#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
base="$(cd "${BASE_DIR:-../../2026-12-24_independent/spectra}" && pwd)"
window="$(cd "${WINDOW_DIR:-../../2026-12-26_independent/spectra}" && pwd)"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:-../../../lean/Atlas}" && pwd)"
tmp="${FRONTIER_TMP:-$(mktemp -d)}"
if [[ -z "${FRONTIER_TMP:-}" ]]; then trap 'rm -rf "$tmp"' EXIT; fi
cd "$tmp"
first=(Base Peak G1 Wave Derived Fibre Upper Main)
next=(Grid SliceRank Free Window)
for m in "${first[@]}"; do cp "$base/$m.lean" .; done
for m in "${next[@]}"; do cp "$window/$m.lean" .; done
bash "$base/env.sh" --version
{
  grep -h '^import Mathlib' "${first[@]/%/.lean}" "${next[@]/%/.lean}" | sort -u
  for m in "${first[@]}" "${next[@]}"; do
    echo section
    sed '/^import /d' "$m.lean"
    printf '\nend\nend\n'
  done
} > Earlier.lean
bash "$base/env.sh" -o Earlier.olean Earlier.lean
cp "$here/Moving.lean" .
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
bash "$base/env.sh" -o Moving.olean Moving.lean | tee moving.log
if grep -Eq 'sorryAx|error:|warning:' moving.log; then exit 1; fi
for thm in eighth moving gap_slope; do
  grep -Fq "'FixedCore.Third.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" moving.log
done
echo 'All three axiom checks passed.'
