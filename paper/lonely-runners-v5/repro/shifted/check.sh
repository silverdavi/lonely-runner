#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for job in finite78 uniform improved room deep million; do
    echo "Checking $job"
    if [ "$job" = million ]; then
        python3 -B new/replay.py --deep >"$tmp/$job.txt"
    else
        python3 -B "new/$job.py" >"$tmp/$job.txt"
    fi
    cmp "$tmp/$job.txt" "../../data/raw/$job.txt"
done
echo "Six computed transcripts matched."
