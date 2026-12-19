# `lrc20` — Unified verification package up to 20 runners (`1 <= k <= 19`)

Companion Lean 4 spine, exact rational arithmetic verifier, and prime-gate manifests for [*The lonely runner conjecture holds for up to twenty runners*](./lonely_runner_up_to_twenty_runners.pdf) (David H. Silver, `v3.0.0`, 2026) and the permanent Zenodo archive ([doi:10.5281/zenodo.25305946](https://doi.org/10.5281/zenodo.25305946)).

## Quick verification (single CPU thread, Python 3 standard library only)

```bash
cd lrc20
shasum -a 256 -c SHA256SUMS
python3 -IB verify.py
python3 -IB trees18.py
```

- **`verify.py`** checks in `< 1 s`:
  - **`10 <= k <= 18` (`586` prime gates):** all `27` rational flag-rounding cells and `351` prefix inequalities in `cells.json`, all `586` prime gates in `inventory.tsv`, and all `9` exact integer `lcm` comparisons `C_k <= L_k` matched verbatim against `Uniform.lean`.
  - **`k = 19` (`N = 20` runners, `92` certified prime gates, `0` pending):** extracts all `92` primes (`89` direct gates up to `q_max = 619` plus `3` ordered divisibility implications `97, 109, 67`, omitting `127` and `131`) directly from `Priced.lean`, cross-checks `inputs92.json`, computes `C = lcm(128, 1..20, *qs92)` (`d_19 = 1,862,340,480`), verifies all `2,560` scalar/mass slots (`slots.json`), `2,852` refined intervals (`partition.json`), all `925` floor-pair strict integer contradictions `19^i * 10^5130 < C^2 * 20^i * (19p)^19` (`floors.json`), and all `925` stricter worker-target triples `X < C` in `Retained.lean`.
- **`trees18.py`** verifies all `34` dyadic lifting tree units in `trees18.tar.gz` (`q in {31, 37, 53, 71, 73}`) against `tree-units.tsv` and matches every level of `(k, q) = (18, 37)` against the independent C++ replay transcript `replay37.txt` (`tree_replay.cpp`).
- **`Retained.lean`** compiles standalone in the Lean 4 kernel (`lean Retained.lean`, `Init` only, zero Mathlib imports, zero axioms) via `by decide +kernel`.

## Contents

| File | Role |
|---|---|
| `Uniform.lean` | Unified `lcm` induction spine (`1 <= k <= 19`), importing `LRC89` (`1 <= k <= 9` pure-kernel proof) and `LonelyRunner` |
| `Priced.lean` | `LadderTrial1.physical497` & `every_floor` checking the `92`-prime `k = 19` composition and `925` floor pairs |
| `Retained.lean` | Standalone pure-kernel check (`X < C` and `all_rows`) across all `925` worker-target triples (`retained.log`) |
| `enumerators.pdf` | Two-page verification note *Correctness of the prime-gate enumerations* |
| `PROOF.md`, `REPLAY92.md` | Architecture of the `k = 19` physical comparison, predecessor induction, and ordered `97 -> 109 -> 67` implications |
| `cells.json`, `slots.json`, `partition.json`, `floors.json`, `sensitivity.json` | Exact rational cell bounds (`10 <= k <= 18`) and `k = 19` slots, `2,852` intervals, and floor sensitivity tables |
| `inventory.tsv`, `replay.tsv`, `tiers.txt`, `inputs92.json` | Prime-gate inventory (`586 + 92 = 678` certified gates) and replay evidence ledger |
| `trees18.tar.gz`, `trees18.py`, `tree-units.tsv`, `tree_replay.cpp`, `replay37.txt` | Dyadic tree units and independent C++ `(18, 37)` seven-level tree replay |

## Full archive on Zenodo (`doi:10.5281/zenodo.25305946`)

The full `1,235`-module Lean 4 tree (`lrc20-unified-lean4-and-gates.zip`) and the `43 MB` sealed `k = 19` integration & spacing-inequality audit bundle (`k19-integration497-d4a26031c0a995e9.zip`, covering all `16,609,867` spacing inequalities and `9,741` matched archive digests) are archived permanently at [doi:10.5281/zenodo.25305946](https://doi.org/10.5281/zenodo.25305946).
