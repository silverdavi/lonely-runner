#!/bin/sh
# Run from this project or any directory. ATLAS_LEAN points to a Lean
# project with a complete Mathlib v4.36.0 installation under .lake/packages.
set -eu
cd "$(dirname "$0")"
base="${ATLAS_LEAN:-../../../lean/Atlas}"
if [ ! -f "$base/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  echo "Set ATLAS_LEAN to a project with Mathlib v4.36.0 installed" >&2
  exit 1
fi
export LEAN_PATH="$(printf '%s\n' "$base"/.lake/packages/*/.lake/build/lib/lean | paste -sd: -)"
export LEAN_NUM_THREADS=4
lean="${LEAN_BIN:-$HOME/.elan/bin/lean}"
"$lean" +leanprover/lean4:v4.36.0 --version
"$lean" +leanprover/lean4:v4.36.0 -j4 Punctured.lean
