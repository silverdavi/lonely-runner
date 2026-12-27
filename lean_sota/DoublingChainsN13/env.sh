#!/usr/bin/env bash
# Run from this directory. MATHLIB_ROOT may point to an existing v4.36.0 Mathlib project.
set -eu
export PATH="$HOME/.elan/bin:$PATH"
root="${MATHLIB_ROOT:-../../../../lean/Atlas}"
export LEAN_PATH="$PWD"
for pkg in "$root"/.lake/packages/* "$root"; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
exec lean +leanprover/lean4:v4.36.0 -j3 "$@"
