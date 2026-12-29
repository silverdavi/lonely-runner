#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./check-higher.sh
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
temp=$(mktemp -d "${TMPDIR:-/tmp}/gale-unit-level.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
"${CXX:-c++}" -O3 -std=c++17 -ftrapv -UNDEBUG pencil.cpp -o "$temp/pencil"
"${CXX:-c++}" -O3 -std=c++17 -ftrapv -UNDEBUG ../../2026-12-26_further/geometry/slopes.cpp -o "$temp/residual"
python3 verify.py "$temp" | tee "$temp/pencils.txt"
cmp pencils.txt "$temp/pencils.txt"
