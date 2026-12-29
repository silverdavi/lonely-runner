# The operator calculation for the proposed vacancy estimate

These are auxiliary computations for Section 3. The bound for all sufficiently large lists requires a separate mathematical argument for the analytic estimates, including the reduction to a weighted operator inequality. The computations test the resulting finite inequalities.

From this directory with Python 3.11+, C++17 and GMP development headers, run

```sh
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
a=campaigns/2026-12-13_arithmetic_tensor_lrc
b=campaigns/2026-12-15_prime_long/full
python3 -B "$b/angle.py"
python3 -B research_20261213/prefix.py
python3 -B research_20261213/operator_check.py 35000 4
c++ -O3 -std=c++17 "$a/wide_polygons.cpp" -lgmpxx -lgmp -o "$tmp/wide"
WIDE_BINARY="$tmp/wide" python3 -B "$b/angle.py" --pairs
python3 -B research_20261213/operator_check.py 35000 6
c++ -O3 -std=c++17 "$b/cap.cpp" -lgmpxx -lgmp -o "$tmp/cap"
python3 -B "$b/cap.py" "$tmp/cap"
```

If GMP is outside the compiler's default search paths, add the include and library directories to the two compilation commands. The recorded outputs are [angle.txt](campaigns/2026-12-15_prime_long/full/angle.txt) and [cap.txt](campaigns/2026-12-15_prime_long/full/cap.txt). The last script with `--states` in place of the executable checks only the discrete inequalities.
