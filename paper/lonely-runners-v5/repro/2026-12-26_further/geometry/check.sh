#!/usr/bin/env bash
# Exact dimension-five replay. All temporary outputs are local to this process.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
temp=$(mktemp -d "${TMPDIR:-/tmp}/gale-five.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
compile() {
    "${CXX:-c++}" -std=c++17 -O3 -ftrapv -UNDEBUG "$1.cpp" -o "$temp/$1"
}
quick() {
    python3 verify.py six planar6.txt
    python3 inventory.py check shadows.txt base.txt extra.txt
}
affine() {
    compile affine
    for k in 3 4; do
        "$temp/affine" "$k" > "$temp/affine-$k"
        python3 classify.py "$k" "$temp/affine-$k"
    done
}
planar() {
    compile two
    "$temp/two" 6 > "$temp/planar"
    cmp "$temp/planar" planar6.txt
    echo 'Reproduced all planar six-row cones.'
}
shadows() {
    compile shadow
    "$temp/shadow" 124 124 124 > "$temp/shadows"
    cmp "$temp/shadows" shadows.txt
    echo 'Reproduced all 37,991,251 input profiles and 8,992 additional targets.'
}
slopes() {
    compile slopes
    python3 inventory.py base > "$temp/base-input"
    "$temp/slopes" < "$temp/base-input" | awk '{$NF=""}1' | sed 's/ $//' > "$temp/base"
    "$temp/slopes" < shadows.txt | awk '{$NF=""}1' | sed 's/ $//' > "$temp/extra"
    cmp "$temp/base" base.txt
    cmp "$temp/extra" extra.txt
    echo 'Reproduced every required seven-row slope search.'
}
quick
case "${1:---quick}" in
    --quick) ;;
    --affine) affine ;;
    --planar) planar ;;
    --shadows) shadows ;;
    --slopes) slopes ;;
    --full) affine; planar; shadows; slopes ;;
    *) echo 'Options: --quick, --affine, --planar, --shadows, --slopes, --full' >&2; exit 2 ;;
esac
