#!/usr/bin/env bash
# This is independent of the sharpness proof.
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
base="$(cd "${BASE_DIR:-../../2026-12-24_independent/spectra}" && pwd)"
prev="$(cd "${FRONTIERS_DIR:-../../2026-12-26_frontiers/spectra}" && pwd)"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:-../../../lean/Atlas}" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
BASE_DIR="$base" FRONTIER_TMP="$tmp" bash "$prev/check.sh"
cd "$tmp"
cp "$src/OrdinaryBridge.lean" .
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' OrdinaryBridge.lean; then exit 1; fi
bash "$base/env.sh" -o OrdinaryBridge.olean OrdinaryBridge.lean | tee bridge.log
if grep -Eq 'sorryAx|error:|warning:' bridge.log; then exit 1; fi
grep -Fq "'FixedCore.Third.Ordinary.finite_low_scores' depends on axioms: [propext, Classical.choice, Quot.sound]" bridge.log
