#!/bin/bash
# Source from this directory with bash. Use the project's existing mathlib build.
set -eu
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
MATHLIB_PROJECT="${MATHLIB_PROJECT:-$(cd ../../lean/Atlas && pwd)}"
BUILD_DIR="${BUILD_DIR:-$PWD/.build}"
mkdir -p "$BUILD_DIR/Eleven" "$BUILD_DIR/Example" "$BUILD_DIR/Compression" "$BUILD_DIR/Seven" "$BUILD_DIR/Tie"
LEAN_PATH="$BUILD_DIR"
for d in "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
done
export LEAN_PATH LEAN_BIN BUILD_DIR

compile_eleven() {
  "$LEAN_BIN" -j "${LEAN_JOBS:-3}" -o "$BUILD_DIR/${1%.lean}.olean" "$1"
}
