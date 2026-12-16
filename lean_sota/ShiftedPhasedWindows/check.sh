#!/bin/bash
# Kernel-check the LN2_lean_ph files, one at a time, and append a receipt to verification.txt.
#
# Usage:  LEAN=/path/to/lean BUILD=/scratch/build bash check.sh [File.lean ...]
#   default files: FCRules.lean SchemeGain.lean SmallN.lean Roster96.lean Roster120.lean
#                  Roster216.lean Consequences.lean Roster672.lean Roster840.lean
#                  (in this order: Consequences imports Roster120 and Roster216)
# The libraries are always compiled first, to .olean files in the build directory BUILD (default:
# a fresh mktemp directory), which is put on LEAN_PATH:
#   ../LN_lean/LNCover.lean (LN's library, read from its own directory, never modified),
#   PHLib.lean, PHRules.lean, PHSeg.lean.
# Instance files are compiled to .olean as well (for leanchecker; set LEANCHECK=1 to run it on every
# module afterwards, one module at a time).
# Every run uses `nice -n 19` and `-j 1`; peak RSS is polled from /proc/<pid>/status (VmHWM) once a
# second, and a guard kills a run above 6 GB.
set -u
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
BUILD=${BUILD:-$(mktemp -d)}
LEANCHECK=${LEANCHECK:-0}
LOG=verification.txt
tmp=$(mktemp -d)
mkdir -p "$BUILD"
BUILD=$(cd "$BUILD" && pwd)                     # absolute: LNCover is compiled from ../LN_lean
LEAN=$(realpath "$(command -v "$LEAN")")
files=("$@")
[ ${#files[@]} -eq 0 ] && files=(FCRules.lean SchemeGain.lean SmallN.lean Roster96.lean Roster120.lean \
  Roster216.lean Consequences.lean Roster672.lean Roster840.lean)

run_one() {   # $1 = description of the command, rest = command
  local desc=$1; shift
  local start; start=$(date -u '+%Y-%m-%d %H:%M:%S UTC')
  TIMEFORMAT='wall %R s, user %U s, sys %S s'
  { time (
      "$@" > "$tmp/out" 2>&1 &
      pid=$!
      peak=0
      while kill -0 $pid 2>/dev/null; do
        r=$(awk '/VmHWM/{print $2}' /proc/$pid/status 2>/dev/null)
        [ -n "$r" ] && [ "$r" -gt "$peak" ] && peak=$r
        if [ -n "$r" ] && [ "$r" -gt 6000000 ]; then echo "GUARD: killed at $r kB" >> "$tmp/out"; kill $pid; fi
        sleep 1
      done
      wait $pid; echo $? > "$tmp/st"; echo $peak > "$tmp/peak"
    ); } 2> "$tmp/time"
  {
    echo "\$ $desc"
    echo "  (started $start; $(cat "$tmp/time"); peak RSS $(( $(cat "$tmp/peak") / 1024 )) MB)"
    sed 's/^/  /' "$tmp/out"
    echo "  exit status $(cat "$tmp/st")"
    echo
  } | tee -a "$LOG"
  return "$(cat "$tmp/st")"
}

{
  echo "==== check.sh run $(date -u '+%Y-%m-%d %H:%M:%S UTC') on $(hostname), $(nproc) CPUs, load: $(cut -d' ' -f1-3 /proc/loadavg)"
  echo "\$ lean --version"
  echo "  $("$LEAN" --version)"
  echo "\$ sha256sum ../LN_lean/LNCover.lean *.lean *.py check.sh"
  sha256sum ../LN_lean/LNCover.lean *.lean *.py check.sh | sed 's/^/  /'
  echo "\$ grep -nE 'sorry|admit|native_decide|^ *axiom|unsafe|implemented_by|extern' *.lean ../LN_lean/LNCover.lean"
  if grep -nE 'sorry|admit|native_decide|^ *axiom|unsafe|implemented_by|extern' *.lean ../LN_lean/LNCover.lean; then
    echo "  (matches above)"; else echo "  (no matches)"; fi
  echo
} | tee -a "$LOG"

# Lean wants the input file under the current directory, so LNCover is compiled from inside
# ../LN_lean; only $BUILD/LNCover.olean is written (nothing in LN_lean).
run_one "(cd ../LN_lean && nice -n 19 lean -j 1 -o \$BUILD/LNCover.olean LNCover.lean)" \
  bash -c 'cd ../LN_lean && exec nice -n 19 "$0" -j 1 -o "$1/LNCover.olean" LNCover.lean' "$LEAN" "$BUILD" \
  || exit 1
for lib in PHLib PHRules PHSeg; do
  run_one "LEAN_PATH=\$BUILD nice -n 19 lean -j 1 -o \$BUILD/$lib.olean $lib.lean" \
    env LEAN_PATH="$BUILD" nice -n 19 "$LEAN" -j 1 -o "$BUILD/$lib.olean" $lib.lean || exit 1
done

status=0
for f in "${files[@]}"; do
  m=${f%.lean}
  run_one "LEAN_PATH=\$BUILD nice -n 19 lean -j 1 -o \$BUILD/$m.olean $f" \
    env LEAN_PATH="$BUILD" nice -n 19 "$LEAN" -j 1 -o "$BUILD/$m.olean" "$f" || status=1
done

if [ "$LEANCHECK" = 1 ]; then
  LEANBIN=$(dirname "$LEAN")
  for m in LNCover PHLib PHRules PHSeg "${files[@]%.lean}"; do
    run_one "LEAN_PATH=\$BUILD PATH=<lean bin>:\$PATH nice -n 19 leanchecker $m" \
      env LEAN_PATH="$BUILD" PATH="$LEANBIN:$PATH" nice -n 19 "$LEANBIN/leanchecker" "$m" || status=1
  done
fi
echo "check.sh exit status $status" | tee -a "$LOG"
rm -rf "$tmp"
exit $status
