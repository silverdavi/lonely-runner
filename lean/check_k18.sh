#!/bin/sh
# Clean end-to-end build and axiom audit for LonelyRunnerK18 (leanprover/lean4:v4.36.0).
#
# Verifies:
#   1. Zero `sorry`, zero `admit`, zero `axiom` declarations, and zero `native_decide` across all
#      `.lean` sources (stripping `--` line comments and `/- ... -/` block comments).
#   2. Clean compilation from scratch (`rm -rf .build`) of all 19 core modules, all 6 new K=18
#      and general structural modules, and the root umbrella `LonelyRunnerK18.lean` (with `-j 2`).
#   3. Full `#check` + `#print axioms` audit via `AxiomAuditK18.lean`, verifying programmatically
#      that every audited theorem depends ONLY on subsets of `{propext, Classical.choice, Quot.sound}`.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

MATHLIB_PROJECT="${MATHLIB_PROJECT:-$ROOT}"

if [ ! -f "$MATHLIB_PROJECT/lean-toolchain" ]; then
  echo "ERROR: MATHLIB_PROJECT=$MATHLIB_PROJECT does not contain lean-toolchain" >&2
  exit 1
fi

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

MATHLIB_LP=""
for d in "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean; do
  [ -d "$d" ] && MATHLIB_LP="${MATHLIB_LP:+$MATHLIB_LP:}$d"
done

echo "=== LonelyRunnerK18 Clean Verification & Axiom Audit ==="
echo "Toolchain: $TC_RAW ($LEAN_BIN)"
echo "Mathlib:   $MATHLIB_PROJECT"
echo "Root:      $ROOT"
echo ""

echo "--- [1/3] Static Source Audit (sorry / admit / axiom / native_decide) ---"
python3 - <<'PY'
import pathlib, re, sys

root = pathlib.Path(".")
lean_files = sorted(p for p in root.rglob("*.lean") if ".build" not in p.parts)
if not lean_files:
    print("ERROR: no .lean files found", file=sys.stderr)
    sys.exit(1)

def strip_comments(src: str) -> str:
    # Strip nested /- ... -/ block comments, string literals, and -- line comments
    out = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str:
            if src.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if src.startswith("--", i):
                while i < n and src[i] != "\n":
                    i += 1
                continue
            if src[i] == '"':
                in_str = True
                out.append(" ")
                i += 1
                continue
            out.append(src[i])
            i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
        else:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)

forbidden = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "axiom": re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", re.M),
    "native_decide": re.compile(r"\bnative_decide\b"),
}

violations = []
for f in lean_files:
    code = strip_comments(f.read_text(encoding="utf-8"))
    for name, pat in forbidden.items():
        for m in pat.finditer(code):
            line_no = code.count("\n", 0, m.start()) + 1
            violations.append(f"{f}:{line_no}: forbidden `{name}`")

if violations:
    for v in violations:
        print("ERROR:", v, file=sys.stderr)
    sys.exit(1)

print(f"  Static source audit PASSED across {len(lean_files)} .lean files "
      "(0 sorry, 0 admit, 0 axiom, 0 native_decide).")
PY

echo ""
echo "--- [2/3] Clean Compilation from Scratch (rm -rf .build, -j 2) ---"
rm -rf .build
mkdir -p .build/LonelyRunner/UpTo15
export LEAN_PATH="$PWD/.build:$MATHLIB_LP"

MODULES="
  LonelyRunner/Defs
  LonelyRunner/Glue
  LonelyRunner/GlueNumerics
  LonelyRunner/Shift
  LonelyRunner/Search
  LonelyRunner/TopSum
  LonelyRunner/Criterion
  LonelyRunner/Waste
  LonelyRunner/Tight
  LonelyRunner/Lemma11
  LonelyRunner/ForcedDivisors
  LonelyRunner/SmallLRC
  LonelyRunner/CertCheckers
  LonelyRunner/BoundedLRC
  LonelyRunner/Level1Cover
  LonelyRunner/UpTo15/TightPrime
  LonelyRunner/UpTo15/Level1Bridge
  LonelyRunner/ProductionNumerics
  LonelyRunner/ProductionRoutes
  LonelyRunner/K18Numerics
  LonelyRunner/K18Sieve
  LonelyRunner/DyadicHorn
  LonelyRunner/PrimeTwoLayer
  LonelyRunner/DyadicCriticalSplit
  LonelyRunner/BoundedBeyond2K
  LonelyRunnerK18
"

COUNT=0
for m in $MODULES; do
  COUNT=$((COUNT + 1))
  printf "  [%02d/26] lean -j 2 %s.lean\n" "$COUNT" "$m"
  "$LEAN_BIN" -j 2 -o ".build/$m.olean" "$m.lean"
done
echo "  Clean build PASSED (26/26 modules compiled with 0 errors)."

echo ""
echo "--- [3/3] Kernel Axiom & Signature Audit (AxiomAuditK18.lean) ---"
AUDIT_OUT="$("$LEAN_BIN" -j 2 AxiomAuditK18.lean)"
printf '%s\n' "$AUDIT_OUT"

AUDIT_ENV="$AUDIT_OUT" python3 - <<'PY'
import os, re, sys

out = os.getenv("AUDIT_ENV", "")
allowed = {"propext", "Classical.choice", "Quot.sound"}
dep_lines = []
bad = []

for line in out.splitlines():
    if "depends on axioms:" in line:
        dep_lines.append(line)
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if not m:
            bad.append(f"Unrecognized axiom format: {line}")
            continue
        axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axs - allowed
        if extra:
            bad.append(f"Disallowed axioms {sorted(extra)} in: {line}")
    elif "does not depend on any axioms" in line:
        dep_lines.append(line)

if len(dep_lines) < 35:
    print(f"ERROR: expected >= 35 audited declarations, saw {len(dep_lines)}", file=sys.stderr)
    sys.exit(1)

if bad:
    for b in bad:
        print("ERROR:", b, file=sys.stderr)
    sys.exit(1)

print(f"\n  Axiom audit PASSED ({len(dep_lines)} declarations verified; "
      "all axioms subset of {propext, Classical.choice, Quot.sound}).")
PY

echo ""
echo "=== ALL K18 LEAN 4 CHECKS PASSED (26/26 modules, 0 sorry, 0 admit, 0 custom axiom, 0 native_decide) ==="
