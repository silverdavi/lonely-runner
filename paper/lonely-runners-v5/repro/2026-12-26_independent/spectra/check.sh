#!/usr/bin/env bash
# Offline rebuild of the whole proof from Lean sources and cached Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
base="${BASE_DIR:-../../2026-12-24_independent/spectra}"
root="${MATHLIB_ROOT:-../../../lean/Atlas}"
export MATHLIB_ROOT="$(cd "$root" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
files=(Base Peak G1 Wave Derived Fibre Upper Main Grid SliceRank Free Window Exception Depth)
cp "$base"/{Base,Peak,G1,Wave,Derived,Fibre,Upper,Main}.lean "$base/env.sh" "$tmp"
cp ./{Grid,SliceRank,Free,Window,Exception,Depth}.lean "$tmp"
cd "$tmp"
bash env.sh --version
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
# Default to a single Lean process so Mathlib is loaded once.
if [[ "${SEPARATE:-0}" == 1 ]]; then
  for m in "${files[@]}"; do
    echo "Checking $m"
    bash env.sh -o "$m.olean" "$m.lean" | tee -a build.log
  done
else
  grep -h '^import Mathlib' *.lean | sort -u > Complete.lean
  for m in "${files[@]}"; do
    echo "Bundling $m at line $(wc -l < Complete.lean)"
    echo 'section' >>Complete.lean
    sed '/^import /d' "$m.lean" >>Complete.lean
    printf '\nend\nend\n' >>Complete.lean
  done
  bash env.sh -o Complete.olean Complete.lean | tee build.log
fi
if grep -q 'sorryAx' build.log; then exit 1; fi
for thm in rescue low_iff low_core exceptional depth isolated; do
  grep -Fq "'FixedCore.Window.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
done
echo 'All six axiom checks passed.'
