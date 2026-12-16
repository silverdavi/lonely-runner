#!/bin/bash
# Exact data checks, independent of the Lean build.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
    ""|--slow|--audit|--pairs) ;;
    *) echo "Usage: bash check_data.sh [--slow|--audit|--pairs]" >&2; exit 2 ;;
esac
export PYTHONOPTIMIZE=0
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'assert __debug__'
mkdir -p .build
build=$(mktemp -d .build/data.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
cxx="${CXX:-c++}"

python3 certificates.py
for pair in examples:examples count_examples:counts check_short_list:short_list check_solver:solver sides:sides windows:windows dilations:dilations; do
    program="${pair%:*}"
    expected="${pair#*:}.txt"
    echo "Checking $program.py against $expected"
    python3 "$program.py" | diff -u "$expected" -
done

echo "Testing the three guarantees at all 58,185 residual pairs"
"$cxx" -O3 -Wall -Wextra -std=c++17 neighbors.cpp -o "$build/neighbors"
"$build/neighbors" | diff -u neighbors.txt -
echo "Testing the nonprimitive obstruction"
"$cxx" -O3 -Wall -Wextra -std=c++17 check_dilations.cpp -o "$build/dilations"
"$build/dilations"
if [ "${1:-}" = "--slow" ]; then
    echo "Repeating the finite sharpness check with independent interval intersections"
    python3 neighbors.py | diff -u neighbors.txt -
fi
if [ "${1:-}" = "--pairs" ]; then
    echo "Comparing the solver pair by pair with direct contacts"
    "$cxx" -O3 -Wall -Wextra -std=c++17 direct_pairs.cpp -o "$build/direct_pairs"
    "$build/direct_pairs" | python3 compare_pairs.py
fi
if [ "${1:-}" = "--audit" ]; then
    echo "Testing the analytic formulas by direct contacts through height 12000"
    "$cxx" -O3 -Wall -Wextra -std=c++17 audit.cpp -o "$build/audit"
    "$build/audit" 12000 | diff -u audit.txt -
    echo "Repeating the pair census by four contacts and Euclidean counts"
    python3 audit_solver.py | diff -u solver_audit.txt -
fi
echo "All requested data checks passed"
