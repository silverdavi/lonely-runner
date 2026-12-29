#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -r "$tmp"' EXIT
jobs="${JOBS:-6}"
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || exit 1
"${CXX:-c++}" -std=c++17 -O3 -ftrapv -UNDEBUG ../../2026-12-26_further/geometry/slopes.cpp -o "$tmp/slopes"
python3 -B profiles.py 63 1 > "$tmp/in"
pids=()
for ((i=0; i<jobs; i++)); do
  "$tmp/slopes" "$jobs" "$i" < "$tmp/in" > "$tmp/out.$i" &
  pids+=("$!")
done
fail=0
for pid in "${pids[@]}"; do wait "$pid" || fail=1; done
[[ $fail = 0 ]] || exit 1
python3 -B verify.py 63 "$tmp"/out.* > "$tmp/stats"
cmp "$tmp/stats" stats.txt
tail -1 "$tmp/stats"
echo 'Every height profile and all per-sum counter digests reproduced.'
