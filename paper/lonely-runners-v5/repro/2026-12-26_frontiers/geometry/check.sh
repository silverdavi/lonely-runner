#!/usr/bin/env bash
# Every file created during replay goes in a fresh, private temporary directory.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
CXX=${CXX:-c++}
temp=$(mktemp -d "${TMPDIR:-/tmp}/gale-search.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
compile() {
    "$CXX" -std=c++17 -O3 -ftrapv -UNDEBUG "$@"
}
verify() {
    python3 test_lift.py
    python3 lift.py standard.json > "$temp/standard.json"
    cmp standard-certificate.json "$temp/standard.json"
    python3 verify_incidence.py six outputs.txt
    python3 verify_incidence.py seven outputs-seven.txt
    python3 verify_incidence.py six outputs-basic.txt
    python3 verify_strips.py 2 12 height2.txt
    python3 verify_strips.py 3 11 height3.txt
    python3 verify_strips.py 2 12 height2-basic.txt
    python3 verify_strips.py 3 10 height3-basic.txt
}
six() {
    compile incidence.cpp -o "$temp/six"
    "$temp/six" 3 4 5 6 > "$temp/six.txt"
    cmp outputs.txt "$temp/six.txt"
    echo "Reproduced six-row census"
}
seven() {
    compile incidence.cpp -o "$temp/seven"
    "$temp/seven" 61 52 511 43 421 4111 331 322 3211 3121 2221 31111 > "$temp/seven.txt"
    cmp outputs-seven.txt "$temp/seven.txt"
    echo "Reproduced seven-row subcases"
}
profile() {
    "$temp/strip" "$1" 4 "$2" | awk '$1=="P"{NF--} 1' > "$temp/profile.txt"
    cmp "$3" "$temp/profile.txt"
    echo "Reproduced $3"
}
profiles() {
    compile slopes.cpp -o "$temp/strip"
    profile 2 12 height2.txt
    profile 3 11 height3.txt
}
basic() {
    compile -DBASIC_ONLY incidence.cpp -o "$temp/basic"
    "$temp/basic" 3 4 5 6 > "$temp/basic.txt"
    cmp outputs-basic.txt "$temp/basic.txt"
    echo "Reproduced six-row census with reduced propagation"
    compile strips.cpp -o "$temp/strip"
    profile 2 12 height2-basic.txt
    profile 3 10 height3-basic.txt
}
verify
case "${1:---main}" in
    --quick) ;;
    --six) six ;;
    --seven) seven ;;
    --strips) profiles ;;
    --basic) basic ;;
    --main) six; profiles ;;
    --all) six; profiles; seven; basic ;;
    *) echo 'Options are --quick, --six, --seven, --strips, --basic, --main and --all' >&2; exit 2 ;;
esac
