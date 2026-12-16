#!/bin/sh
# Clean build and axiom audit of PhysicalLifts (Lean 4 v4.36.0 + Mathlib fc4f59e5).
# Supports either:
#   1. A standard standalone Lake checkout (`lake exe cache get && lake build`), or
#   2. Offline verification against a pre-built local Mathlib v4.36.0 tree via MATHLIB_PROJECT.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

MATHLIB_PROJECT="${MATHLIB_PROJECT:-}"
CLEAN=0
while [ $# -gt 0 ]; do
  case "$1" in
    --clean)
      CLEAN=1
      shift
      ;;
    --mathlib)
      MATHLIB_PROJECT="$2"
      shift 2
      ;;
    *)
      echo "Unknown option: $1" >&2
      echo "Usage: $0 [--clean] [--mathlib /path/to/prebuilt-mathlib-project]" >&2
      exit 1
      ;;
  esac
done

TC_RAW="$(tr -d '[:space:]' < "$ROOT/lean-toolchain")"
TC_DIR="$(printf '%s' "$TC_RAW" | sed 's|/|--|g; s|:|---|g')"
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/$TC_DIR/bin/lean}"
if [ ! -x "$LEAN_BIN" ]; then
  LEAN_BIN="$(command -v lean || true)"
fi
if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "ERROR: lean binary not found for toolchain $TC_RAW" >&2
  exit 1
fi

if [ -d "$ROOT/.lake/packages/mathlib/.lake/build/lib/lean" ]; then
  USE_DIR="$ROOT"
elif [ -n "$MATHLIB_PROJECT" ] && [ -d "$MATHLIB_PROJECT/.lake/packages/mathlib/.lake/build/lib/lean" ]; then
  USE_DIR="$MATHLIB_PROJECT"
else
  echo "ERROR: Pre-built Mathlib not found in .lake/packages${MATHLIB_PROJECT:+ or $MATHLIB_PROJECT}." >&2
  echo "Run: lake exe cache get && lake build  (or pass --mathlib /path/to/mathlib-v4.36.0-project)" >&2
  exit 1
fi

MATHLIB_LP=""
for d in "$USE_DIR"/.lake/packages/*/.lake/build/lib/lean; do
  [ -d "$d" ] && MATHLIB_LP="${MATHLIB_LP:+$MATHLIB_LP:}$d"
done

if [ "$CLEAN" = "1" ]; then
  rm -rf "$ROOT/.build"
fi
mkdir -p "$ROOT/.build/LonelyRunner" "$ROOT/.build/PhysicalLifts"
export LEAN_PATH="$ROOT/.build:$MATHLIB_LP"

echo "=== Toolchain: $TC_RAW ($LEAN_BIN) ==="
echo "=== Mathlib:   $USE_DIR ==="

MODULES="
LonelyRunner/Defs
LonelyRunner
PhysicalLifts/Fibers
PhysicalLifts/OppositeTransitions
PhysicalLifts/LocalizedHalfRadius
PhysicalLifts/EligibleDeletions
PhysicalLifts/NearHalfLayers
PhysicalLifts
"

for m in $MODULES; do
  if [ -f "$m.lean" ]; then
    if [ "$CLEAN" = "1" ] || [ ! -f ".build/$m.olean" ] || [ "$m.lean" -nt ".build/$m.olean" ]; then
      echo "  lean $m.lean"
      "$LEAN_BIN" -j 4 -o ".build/$m.olean" "$m.lean"
    fi
  fi
done

if [ -f "AxiomAudit.lean" ]; then
  echo ""
  echo "=== Running AxiomAudit.lean ==="
  AUDIT_OUT="$("$LEAN_BIN" -j 4 "AxiomAudit.lean" 2>&1)"
  printf '%s\n' "$AUDIT_OUT"
  if printf '%s\n' "$AUDIT_OUT" | grep -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" >/dev/null 2>&1; then
    echo "ERROR: Forbidden axiom detected in AxiomAudit!" >&2
    exit 1
  fi
fi

python3 -c '
import pathlib, re, sys
root = pathlib.Path(".")
files = list(root.glob("LonelyRunner/*.lean")) + list(root.glob("PhysicalLifts/*.lean")) + [
    p for p in [root/"LonelyRunner.lean", root/"PhysicalLifts.lean", root/"AxiomAudit.lean"] if p.exists()
]
bad = []
for f in files:
    txt = f.read_text()
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--.*", "", txt)
    for m in re.finditer(r"\b(sorry|admit|axiom|native_decide)\b", txt):
        bad.append(f"{f}:{m.group(1)}")
if bad:
    print("ERROR: Forbidden keyword found in code:", bad, file=sys.stderr)
    sys.exit(1)
'

echo ""
echo "=== PhysicalLifts VERIFIED CLEANLY (0 sorry, 0 admit, 0 custom axioms, 0 native_decide) ==="
