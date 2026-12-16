#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
ROOT_DIR="$(cd ../.. && pwd)"
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
NCPU="$(sysctl -n hw.physicalcpu 2>/dev/null || nproc 2>/dev/null || echo 8)"
JOBS="${JOBS:-$NCPU}"

if [[ "${1:-}" == "--clean" ]]; then
  echo "[CLEAN] Removing .build/"
  rm -rf .build
fi

mkdir -p .build/LRC89/LRC8/Segs .build/LRC89/LRC9/Segs

echo "=== [1/6] Zero-Trust Source Hygiene Scan (0 sorry, 0 axiom, 0 native_decide, 0 external certs) ==="
PYTHONDONTWRITEBYTECODE=1 python3 - <<'PY'
import pathlib, re, sys

base = pathlib.Path(".")
lean_files = sorted(base.rglob("*.lean"))
assert lean_files, "No .lean files found!"

forbidden = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"^\s*(?:private\s+|protected\s+|public\s+)*axiom\b", "custom axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bofReduceBool\b", "Lean.ofReduceBool"),
    (r"@\[extern\b", "@[extern]"),
    (r"@\[implemented_by\b", "@[implemented_by]"),
    (r"\binclude_str\b|\binclude_bytes\b|IO\.FS\.read", "external file read"),
]

def strip_comments(src: str) -> str:
    # Strip nested /- ... -/ block comments and -- line comments
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)

for f in lean_files:
    code = strip_comments(f.read_text(encoding="utf-8"))
    for pat, label in forbidden:
        m = re.search(pat, code, flags=re.MULTILINE)
        if m:
            line_no = code[:m.start()].count("\n") + 1
            print(f"[FAIL] Forbidden token '{label}' in {f}:{line_no}", file=sys.stderr)
            sys.exit(1)

print(f"[PASS] Scanned {len(lean_files)} Lean files: 0 sorry, 0 custom axiom, 0 native_decide, 0 external file reads.")
PY

LP="$PWD/.build:$ROOT_DIR/final/lean/LRC17/.build"
for d in "$ROOT_DIR"/lean/Atlas/.lake/packages/*/.lake/build/lib/lean; do
  LP="$LP:$d"
done

compile_mod() {
  local src="$1"
  local out="$2"
  local path_env="$3"
  if [[ ! -f "$out" || "$src" -nt "$out" ]]; then
    echo "  [LEAN] $src -> $out"
    LEAN_PATH="$path_env" "$LEAN_BIN" -j 4 -o "$out" "$src"
  else
    echo "  [UP-TO-DATE] $out"
  fi
}

echo "=== [2/6] Core Theory & Soundness Bridge ==="
compile_mod "LRC89/LaneFarkasVM.lean"     ".build/LRC89/LaneFarkasVM.olean"     "$PWD/.build"
compile_mod "LRC89/KZBasis.lean"          ".build/LRC89/KZBasis.olean"          "$LP"
compile_mod "LRC89/Tight89.lean"          ".build/LRC89/Tight89.olean"          "$LP"
compile_mod "LRC89/LaneFarkasBridge.lean" ".build/LRC89/LaneFarkasBridge.olean" "$LP"

echo "=== [3/6] Kernel-Verifying K=8 Segment & Prime Shards (Init-only, -P $JOBS) ==="
export LEAN_BIN
export FAST_LP="$PWD/.build"
printf "%s\n" LRC89/LRC8/Segs/P*.lean | xargs -n 1 -P "$JOBS" bash -c '
  set -euo pipefail
  src="$1"
  out=".build/${src%.lean}.olean"
  if [[ ! -f "$out" || "$src" -nt "$out" || ".build/LRC89/LaneFarkasVM.olean" -nt "$out" ]]; then
    t0=$(python3 -c "import time; print(time.time())")
    LEAN_PATH="$FAST_LP" "$LEAN_BIN" -j 1 -o "$out" "$src"
    dt=$(python3 -c "import time; print(f\"{time.time() - $t0:.2f}s\")")
    echo "  [OK] $src ($dt)"
  fi
' _
printf "%s\n" LRC89/LRC8/P*.lean | xargs -n 1 -P "$JOBS" bash -c '
  set -euo pipefail
  src="$1"
  out=".build/${src%.lean}.olean"
  if [[ ! -f "$out" || "$src" -nt "$out" || ".build/LRC89/LaneFarkasVM.olean" -nt "$out" ]]; then
    LEAN_PATH="$FAST_LP" "$LEAN_BIN" -j 1 -o "$out" "$src"
    echo "  [GATE] $src"
  fi
' _
compile_mod "LRC89/LRC8.lean" ".build/LRC89/LRC8.olean" "$LP"

echo "=== [4/6] Kernel-Verifying K=9 Segment & Prime Shards (Init-only, -P $JOBS) ==="
printf "%s\n" LRC89/LRC9/Segs/P*.lean | xargs -n 1 -P "$JOBS" bash -c '
  set -euo pipefail
  src="$1"
  out=".build/${src%.lean}.olean"
  if [[ ! -f "$out" || "$src" -nt "$out" || ".build/LRC89/LaneFarkasVM.olean" -nt "$out" ]]; then
    t0=$(python3 -c "import time; print(time.time())")
    LEAN_PATH="$FAST_LP" "$LEAN_BIN" -j 1 -o "$out" "$src"
    dt=$(python3 -c "import time; print(f\"{time.time() - $t0:.2f}s\")")
    echo "  [OK] $src ($dt)"
  fi
' _
printf "%s\n" LRC89/LRC9/P*.lean | xargs -n 1 -P "$JOBS" bash -c '
  set -euo pipefail
  src="$1"
  out=".build/${src%.lean}.olean"
  if [[ ! -f "$out" || "$src" -nt "$out" || ".build/LRC89/LaneFarkasVM.olean" -nt "$out" ]]; then
    LEAN_PATH="$FAST_LP" "$LEAN_BIN" -j 1 -o "$out" "$src"
    echo "  [GATE] $src"
  fi
' _
compile_mod "LRC89/LRC9.lean" ".build/LRC89/LRC9.olean" "$LP"

echo "=== [5/6] Compiling Umbrella Module LRC89.lean ==="
compile_mod "LRC89.lean" ".build/LRC89.olean" "$LP"

echo "=== [6/6] Clean-Room Axiom Audit (AxiomAudit89.lean) ==="
AUDIT_OUT="$(LEAN_PATH="$LP" "$LEAN_BIN" AxiomAudit89.lean)"
echo "$AUDIT_OUT"

AUDIT_OUT="$AUDIT_OUT" PYTHONDONTWRITEBYTECODE=1 python3 - <<'PY'
import os, re, sys

out = os.environ["AUDIT_OUT"]
expected_thms = [
    "LonelyRunner.hypFlagCovolume_4_to_16",
    "LonelyRunner.lrc_eight",
    "LonelyRunner.hypH_nine",
    "LonelyRunner.lrc_nine",
    "LonelyRunner.hypH_ten",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}

for thm in expected_thms:
    m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
    if not m:
        print(f"[FAIL] Missing axiom report for {thm}", file=sys.stderr)
        sys.exit(1)
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = axs - allowed
    if extra:
        print(f"[FAIL] {thm} uses disallowed axioms: {sorted(extra)}", file=sys.stderr)
        sys.exit(1)

print("[PASS] All 5 top-level theorems depend ONLY on standard axioms [propext, Classical.choice, Quot.sound]!")
PY
