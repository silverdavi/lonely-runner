#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
temp=$(mktemp -d "${TMPDIR:-/tmp}/gale-affine.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -ftrapv -UNDEBUG cover.cpp -o "$temp/cover"
for k in 3 4; do
    "$temp/cover" "$k" > "$temp/families"
    python3 classify.py "$k" "$temp/families"
done
python3 example.py
case "${1:-}" in
    '') ;;
    --all) ../../2026-12-26_frontiers/geometry/check.sh --six ;;
    *) echo 'Options are no arguments or --all' >&2; exit 2 ;;
esac
