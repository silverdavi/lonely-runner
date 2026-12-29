#!/bin/sh
# Fresh kernel replay. Run with --standalone to omit only the lower-bound import.
set -eu
cd "$(dirname "$0")"
case "${1:-}" in
  '') sharp=1 ;;
  --standalone) sharp=0 ;;
  *) echo "Usage: $0 [--standalone]" >&2; exit 2 ;;
esac
base="${ATLAS_LEAN:-../../../lean/Atlas}"
prior="${TEN_DIR:-../../2026-12-26_push/geometry}"
lean="${LEAN_BIN:-$HOME/.elan/bin/lean}"
if [ ! -f "$base/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  echo "Set ATLAS_LEAN to a project with Mathlib v4.36.0 installed" >&2
  exit 1
fi
if [ "$sharp" = 1 ] && [ ! -f "$prior/SharpTen.lean" ]; then
  echo "Set TEN_DIR to the directory containing SharpTen.lean, or use --standalone" >&2
  exit 1
fi
tmp=$(mktemp -d "$PWD/.lean-check.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$(printf '%s\n' "$base"/.lake/packages/*/.lake/build/lib/lean | paste -sd: -)"
version=+leanprover/lean4:v4.36.0
"$lean" "$version" --version
compile() {
  for name in "$@"; do
    echo "Checking $name"
    "$lean" "$version" -j1 -DwarningAsError=true -o "$tmp/$name.olean" "$name.lean" || return 1
  done
}
compile Core Engine Sound
# Three certificate groups run alongside the earlier dimension-ten proof.
compile Search18 >"$tmp/a.log" 2>&1 &
a=$!
compile Search16 Search17 Search19 Search12 >"$tmp/b.log" 2>&1 &
b=$!
compile Search15 Search13 Search14 Search10 Search11 Search9 Search8 Search7 Search6 \
        Search5 Search4 Search3 Search2 Search1 Transfer Tables Normalize Grid Equivalence \
        Exceptional >"$tmp/c.log" 2>&1 &
c=$!
if [ "$sharp" = 1 ]; then
  "$lean" "$version" -j2 -DwarningAsError=true -R "$prior" -o "$tmp/SharpTen.olean" \
    "$prior/SharpTen.lean" >"$tmp/ten.log" 2>&1 &
  ten=$!
fi
status=0
for job in "$a" "$b" "$c"; do wait "$job" || status=1; done
cat "$tmp/a.log" "$tmp/b.log" "$tmp/c.log"
if [ "$sharp" = 1 ]; then
  wait "$ten" || status=1
  echo "Checking SharpTen"
  cat "$tmp/ten.log"
fi
[ "$status" = 0 ] || exit 1
compile Coverage Census Main General Grouping Align Endpoint Cosimple Directions Presentations
if [ "$sharp" = 1 ]; then compile SharpClass; fi
