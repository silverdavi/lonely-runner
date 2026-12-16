#!/bin/sh
# Type-check DeletionLRC.lean against the already-built LRC17 + Mathlib v4.36.0 caches
# (strictly read-only use of LRC17/.build and learnability/lean/.lake/packages; outputs only inside gemini_general_n/.build).
set -e
CD_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$CD_DIR"
mkdir -p .build logs

LRC17_BUILD="/Users/dsilver/dev/silverdavi/research/papers/matrix_completion_norms/LRC/lean/LRC17/.build"
MATHLIB_PROJECT="${MATHLIB_PROJECT:-/Users/dsilver/dev/silverdavi/research/papers/learnability/lean}"
TC_RAW="$(tr -d '[:space:]' < "$MATHLIB_PROJECT/lean-toolchain")"
TC_DIR="$(printf '%s' "$TC_RAW" | sed 's|/|--|g; s|:|---|g')"
LEAN_BIN="/Users/dsilver/.elan/toolchains/$TC_DIR/bin/lean"

LP="$CD_DIR/.build:$LRC17_BUILD"
for d in "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean; do
  LP="$LP:$d"
done
export LEAN_PATH="$LP"

echo "== Type-checking DeletionLRC.lean with Lean 4 ($TC_RAW)" > "logs/check_lean.txt"
if "$LEAN_BIN" -j 4 -o ".build/DeletionLRC.olean" "DeletionLRC.lean" >> "logs/check_lean.txt" 2>&1; then
  echo "== SUCCESS: DeletionLRC.lean compiled cleanly with zero sorry!" >> "logs/check_lean.txt"
  cat "logs/check_lean.txt"
else
  cat "logs/check_lean.txt"
  exit 1
fi
