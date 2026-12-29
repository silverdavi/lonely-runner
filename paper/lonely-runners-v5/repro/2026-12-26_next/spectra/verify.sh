#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
base="$(cd "${BASE_DIR:-../../2026-12-24_independent/spectra}" && pwd)"
prev="$(cd "${BREAKTHROUGHS_DIR:-../../2026-12-26_breakthroughs/spectra}" && pwd)"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:-../../../lean/Atlas}" && pwd)"
tmp="${NEXT_TMP:-$(mktemp -d)}"
if [[ -z "${NEXT_TMP:-}" ]]; then trap 'rm -rf "$tmp"' EXIT; fi
BASE_DIR="$base" BREAKTHROUGHS_TMP="$tmp" bash "$prev/verify.sh"
cd "$tmp"
mods=(Multiples Kernel Universal Strict Orient Touch Lock Alignment Meeting GPoints Mixed Order Layout Ready Resolution)
for m in "${mods[@]}";do cp "$src/$m.lean" .;done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' "${mods[@]/%/.lean}"; then exit 1; fi
if [[ "${SEPARATE:-0}" = 1 ]]; then
  for m in "${mods[@]}"; do bash "$base/env.sh" -o "$m.olean" "$m.lean"; done | tee next.log
else
  {
    echo 'import Sharp'
    for m in "${mods[@]}"; do
      sed '/^import /d' "$m.lean"
      printf '\nend\n'
    done
  } > Next.lean
  bash "$base/env.sh" -o Next.olean Next.lean | tee next.log
fi
if grep -Eq 'sorryAx|error:|warning:' next.log; then exit 1; fi
for thm in protected_at meeting homogeneous no_homogeneous bound_all obtain_live exclude_profiles sharp cutoff; do
  grep -Fq "'FixedCore.Third.Family.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" next.log
done
echo 'All next-round project axiom checks passed.'
