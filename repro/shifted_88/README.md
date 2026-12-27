# Self-Contained Reproducibility Bundle: Shifted Lonely Runner Covers Beyond 1/88

This directory contains a 100% self-contained Python 3.11+ verification bundle (standard library only, exact `int` / `fractions.Fraction` arithmetic, assertions enabled) for *Shifted Lonely Runner Covers Beyond $1/88$: Double-Duty Odd Velocities and an Independent Finite Greedy Proof*.

## Directory Layout

- `shifted/` — Primary 68-rule joint-scheduling proof (`proof.py`, `rules.txt`), independent priority-replay verifier (`independent.py`), uniform finite cutoff proof `E(n) >= floor(n/88)` for `n >= 1,787,820` (`uniform.py`), model-ceiling bound (`room.py`), and golden outputs (`*.txt`).
- `audit_shifted/` — Independent finite greedy proof beating `1/88` with zero density input or optimality claims (`simple.py`), direct finite witness verifier (`finite.py`), and golden outputs (`simple.txt`, `large.txt`, `finite.txt`).
- `baseline/` — Minimal bundled baseline rule data and helper modules (`baseline/shifted/`, `baseline/packing/ceiling.py`) imported by `shifted/` and `audit_shifted/`.

## Quick Verification Commands

Run with Python 3.11+ and assertions enabled (do not pass `-O`):

```sh
# 1. Fast primary replay at M = 1000 (already crosses 1/88: reciprocal ~87.9658)
(cd shifted && python3 -B proof.py 1000)

# 2. Independent finite greedy proof (default M = 120000: reciprocal ~87.9840)
(cd audit_shifted && python3 -B simple.py | diff -u simple.txt -)

# 3. Full primary replays (M = 1000, 25000, 1000000; takes several minutes)
(cd shifted && python3 -B proof.py | diff -u proof.txt -)
(cd shifted && python3 -B independent.py | diff -u independent.txt -)
(cd shifted && python3 -B uniform.py | diff -u uniform.txt -)
(cd shifted && python3 -B room.py | diff -u room.txt -)
(cd shifted && python3 -B room.py 450000 | diff -u room2.txt -)

# 4. Large greedy replay (M = 1000000: reciprocal ~87.9640) and finite witnesses
(cd audit_shifted && python3 -B simple.py 1000000 | diff -u large.txt -)
(cd audit_shifted && python3 -B finite.py | diff -u finite.txt -)
```
