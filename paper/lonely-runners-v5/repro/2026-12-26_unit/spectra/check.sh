#!/bin/bash
# Offline replay with the locally cached Lean toolchain and Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
base="$(cd ../../2026-12-24_independent/spectra && pwd)"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:-../../../lean/Atlas}" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -r "$tmp"' EXIT
mkdir "$tmp/iso" "$tmp/full"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|sorryAx)([^[:alnum:]_]|$)' Exposure.lean Global.lean; then exit 1; fi
bash baseline.sh "$tmp/iso"
NEXT_TMP="$tmp/full" bash ../../2026-12-26_next/spectra/verify.sh > "$tmp/compile.log"
head -n 1 "$tmp/compile.log"
tail -n 3 "$tmp/compile.log"
cd "$tmp/full"
cp "$src"/{Edges,Exposure}.lean .
for mod in Exposure Edges; do
  bash "$base/env.sh" -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  if grep -Eq 'sorryAx|error:|warning:' "$mod.log"; then exit 1; fi
done
for decl in cap bounded_rosters; do
  grep -Fq "'FixedCore.Exposure.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" Exposure.log
done
python3 -B "$src/paths.py"
