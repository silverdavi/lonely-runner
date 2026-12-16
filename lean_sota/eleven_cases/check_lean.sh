#!/bin/bash
# bash check_lean.sh [--fresh|--deep] compiles into an isolated temporary directory.
set -eu
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--deep|--fresh) ;;
  *) echo "Usage: bash check_lean.sh [--fresh|--deep]" >&2; exit 2;;
esac
BUILD_DIR=$(mktemp -d "${TMPDIR:-/tmp}/eleven.XXXXXXXX")
trap 'rm -rf "$BUILD_DIR"' EXIT
source lean_env.sh
export PATH="$(dirname "$LEAN_BIN"):$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
"$LEAN_BIN" --version
for unit in Basic Intervals Gaps Geometry Transfer Corner Rules Residue Contact Certificate Table; do
    echo "Checking Eleven.$unit"
    compile_eleven "Eleven/$unit.lean"
done
compile_eleven Eleven.lean
for unit in Floors Longest Count Clearance Sieve Optimum; do
    echo "Checking Example.$unit"
    compile_eleven "Example/$unit.lean"
done
compile_eleven Example.lean
for unit in Polygon Lift; do
    echo "Checking Compression.$unit"
    compile_eleven "Compression/$unit.lean"
done
compile_eleven Compression.lean
compile_eleven Jump.lean
compile_eleven Seven.lean
for unit in Orbit Edges Cells Bounds Long Finite Probes Cover Sound Batches Classify Small Models Rows Combine; do
    echo "Checking Seven.$unit"
    compile_eleven "Seven/$unit.lean"
done
compile_eleven Adjacent.lean
compile_eleven Tie/Arithmetic.lean
compile_eleven Tie/Orientation.lean
compile_eleven Uniqueness.lean
compile_eleven Further.lean
compile_eleven All.lean
if [ -n "${1:-}" ]; then
    echo "Replaying in a fresh Lean environment"
    leanchecker --fresh -v All
fi
if [ "${1:-}" = "--deep" ]; then
    echo "Exporting for independent checking"
    leanexport All -- Eleven.primitive_two_gap Eleven.long_transfer Eleven.long_neighbor \
        Eleven.adjacent_two_gap Eleven.Seven.universal Eleven.Seven.three \
        Eleven.unique_when_blocked Eleven.common_partner Eleven.fixed_shift \
        Eleven.Large.example_49704 Eleven.Large.Polygon.compression_38 > "$BUILD_DIR/check.ndjson"
    (cd "$BUILD_DIR"; nanoda_bin "$OLDPWD/nanoda.json")
fi
