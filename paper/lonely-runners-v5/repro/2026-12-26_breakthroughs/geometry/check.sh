#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
temp=$(mktemp -d "${TMPDIR:-/tmp}/gale-breakthrough.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
compile() {
    "${CXX:-c++}" -std=c++17 -O3 -UNDEBUG -ftrapv "$1.cpp" -o "$temp/$1"
}
main() {
    python3 example.py
    python3 proof.py 18 | tee "$temp/holes"
    cmp proof18.log "$temp/holes"
    compile bounded
    "$temp/bounded" 1 28 > "$temp/base"
    head -n 28 census.txt > "$temp/expected"
    cmp "$temp/expected" "$temp/base"
    echo "Verified the unit census through determinant 28"
}
extension() {
    compile wide
    "$temp/bounded" 29 41 >> "$temp/base"
    "$temp/wide" 42 59 >> "$temp/base"
    cmp census.txt "$temp/base"
    echo "Verified the extended unit census through determinant 59"
}
height() {
    python3 support.py
    python3 inventory.py
    compile heights
    compile faster
    "$temp/heights" 4 4 10 > "$temp/result"
    python3 inventory.py --list > "$temp/profiles"
    while read -r profile; do
        "$temp/faster" "$profile" >> "$temp/result"
    done < "$temp/profiles"
    awk '$1=="P"{NF--} 1' "$temp/result" > "$temp/height"
    cmp height4.txt "$temp/height"
    echo "Verified all specified height-four profiles"
}
case "${1:---main}" in
    --main) main ;;
    --extended) main; extension ;;
    --height) height ;;
    --all) main; extension; height ;;
    *) echo 'Options are --main, --extended, --height and --all' >&2; exit 2 ;;
esac
