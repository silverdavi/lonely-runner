#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export SOURCE_DATE_EPOCH=1798545600
export FORCE_SOURCE_DATE=1
export TZ=UTC
python3 analysis/make_tables.py
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=build main.tex
if grep -Ei 'undefined (references|citations)|citation .*undefined|reference .*undefined|multiply defined|Overfull \\[hv]box' build/main.log; then
    echo "Please review the build log." >&2
    exit 1
fi
cp build/main.pdf main.pdf
cp build/main.bbl main.bbl
