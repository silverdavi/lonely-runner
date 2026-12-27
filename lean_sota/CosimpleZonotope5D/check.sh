#!/bin/sh
# Compile the CosimpleZonotope5D Lean 4 formalization and verify axioms.
# ATLAS_LEAN points to a Lean project with Mathlib v4.36.0 built under .lake/packages.
set -eu
cd "$(dirname "$0")"

base="${ATLAS_LEAN:-../../../../lean/Atlas}"
if [ ! -f "$base/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  echo "Set ATLAS_LEAN to a project with Mathlib v4.36.0 installed" >&2
  exit 1
fi

export LEAN_PATH=".build:$(printf '%s\n' "$base"/.lake/packages/*/.lake/build/lib/lean | paste -sd: -)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean="${LEAN_BIN:-$HOME/.elan/bin/lean}"

"$lean" +leanprover/lean4:v4.36.0 --version

# Static hygiene check: forbid sorry, native_decide, and custom axiom declarations
if grep -En '\b(sorry|native_decide)\b|^axiom\b' Defs.lean SixColumn.lean Grouping.lean Gale.lean CountingReduction.lean LargeVolumeLift.lean InductionSpine.lean; then
  echo "ERROR: forbidden sorry, native_decide, or axiom found!" >&2
  exit 1
fi

mkdir -p .build/CosimpleZonotope5D
for mod in Defs SixColumn Grouping Gale CountingReduction LargeVolumeLift InductionSpine; do
  echo "Compiling CosimpleZonotope5D.$mod ..."
  "$lean" +leanprover/lean4:v4.36.0 -j4 -o ".build/CosimpleZonotope5D/$mod.olean" "$mod.lean"
done

echo ""
echo "=== Axiom audit ==="
"$lean" +leanprover/lean4:v4.36.0 -j4 AxiomsCheck.lean
echo "=== All Lean checks passed (exit 0) ==="
