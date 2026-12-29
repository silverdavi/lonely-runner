#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
temp=$(mktemp -d "${TMPDIR:-/tmp}/gale-unit.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
for name in small four; do
  "${CXX:-c++}" -O3 -std=c++17 -ftrapv -UNDEBUG "$name.cpp" -o "$temp/$name"
done
"$temp/small" 4 5 > "$temp/small.txt"
"$temp/four" 4 > "$temp/four.txt"
cmp small.txt "$temp/small.txt"
cmp four.txt "$temp/four.txt"
python3 small.py "$temp/small.txt" "$temp/four.txt"
