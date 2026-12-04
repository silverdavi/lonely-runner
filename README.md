<div align="center">

<h1>The lonely runner conjecture for 19 runners and unconditional Lean 4 companion theorems</h1>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24822931.svg)](https://doi.org/10.5281/zenodo.24822931)
[![Manuscript PDF](https://img.shields.io/badge/manuscript-PDF%20(27%20pp)-0F766E)](./paper/lonely-runner-k18.pdf)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-28%20files%20%C2%B7%200%20sorry-1D4ED8)](./lean/)
[![Prime Gates](https://img.shields.io/badge/K%3D18%20gates-102%20%2F%20102%20certified-6D28D9)](./data/k18_primes.tsv)
[![License: MIT](https://img.shields.io/badge/license-MIT-334155)](./LICENSE)

[**Manuscript (PDF)**](./paper/lonely-runner-k18.pdf) · [**Theorem catalog**](./proofs/THEOREMS_K18.md) · [**Lean 4 suite**](./lean/) · [**Prime ledger**](./data/k18_primes.tsv) · [**Prior `K <= 17` (`main`)**](https://github.com/silverdavi/lonely-runner) · [**Zenodo (`K <= 17`)**](https://doi.org/10.5281/zenodo.24641893)

</div>

Computer-assisted proof of the lonely runner conjecture for **19 runners** ($K = 18$ distinct positive integer speeds; all `102 / 102` prime gates certified, independent final audit verdict `NO GAP`), accompanied by a **28-file** zero-`sorry` Lean 4 + Mathlib formalization and two unconditional general-$n$ companion theorems proved inside the Lean 4 kernel. Combined with the `K <= 17` (up to 18 runners) release on [`main`](https://github.com/silverdavi/lonely-runner) ([Zenodo `10.5281/zenodo.24641893`](https://doi.org/10.5281/zenodo.24641893)), this establishes the lonely runner conjecture up to 19 runners.

**Convention.** $\mathrm{LRC}(K)$ denotes $K$ distinct positive integer speeds ($K + 1$ total runners on a unit circular track, including the stationary runner at speed $0$). For every set of $K$ distinct positive integers $v_1, \dots, v_K$, there exists a time $t \in \mathbb{R}$ with $\lVert t v_i \rVert \ge 1/(K+1)$ for all $1 \le i \le K$, where $\lVert x \rVert$ is the distance from $x$ to the nearest integer. Under this indexing, $K = 18$ is the 19-runner case.

<p align="center">
  <img src="./figures/f1_k18_pipeline.png" width="760" alt="K = 18 prime-sieve closure across all 102 certified primes and six verification routes" />
  <br />
  <sub><b>Figure 1.</b> The 102-prime ledger <i>Q</i><sub>18</sub> = {31, 37, 53, 71, 73} &cup; ([127, 733] \ {139, 229, 233}) and its six certification routes (5 pure divisor trees, 31 hybrid tree-plus-census primes, 48 clean <code>sbdd4</code> gates, 10 standard <code>BLOCK=1</code> gates, 6 accelerated <code>BLOCK=1</code> gates, and 2 <code>C1V4</code> row-shard gates), closing log <i>D</i><sub>18</sub> + &Sigma; log <i>q</i> = 615.293767 &gt; 609.3 (margin +5.993767 nats).</sub>
</p>

---

## Results at a glance

| Scope | Runners | Method and invariants | Verification layer |
|---|---:|---|---|
| **$K = 18$ (`Theorem 1.1` & `1.2`)** | **19** | Bound $B_{18} = 609.3$ (scenario $607.814054$ at cell `(5, 7)`), forced divisor $D_{18} = 232{,}792{,}560$, tight threshold $Q_T = 325$, **102 / 102** primes certified ($\log D_{18} + \sum \log q = 615.293767$, margin $+5.993767$) | Audited `NO GAP` ([`data/k18_primes.tsv`](./data/k18_primes.tsv)) + Lean 4 spine ([`K18Numerics.lean`](./lean/LonelyRunner/K18Numerics.lean), [`LedgerK18.lean`](./lean/LonelyRunner/LedgerK18.lean), [`K18Sieve.lean`](./lean/LonelyRunner/K18Sieve.lean)) |
| **Dyadic Horn rule (`Proposition 2.5`)** | $N < q < 2N$ | Exact equivalence for $\frac{1}{2q}\mathbb{Z}$ blocking on the $q$-unit branch; worked $K = 18, q = 37$ transfer-matrix trace (`16,156` words, `905` Burnside orbits) | Pure Lean 4 kernel ([`DyadicHorn.lean`](./lean/LonelyRunner/DyadicHorn.lean); `0 sorry`, `0 native_decide`) |
| **Prime-count two-layer & critical split (`Theorem 1.3`)** | All prime $p \ge 5$ | Induction-free two-layer equivalence for $\mathrm{LRC}(p - 1)$; dyadic $\frac{1}{Hp}\mathbb{Z}$ witnesses for odd critical splits ($p \equiv 3 \pmod 4$ and all 667 primes $5 \le p \le 5000$) and mixed critical splits ($p \equiv 3 \pmod 4$, sharp onset $p \ge 19$) | Pure Lean 4 kernel ([`PrimeTwoLayer.lean`](./lean/LonelyRunner/PrimeTwoLayer.lean), [`DyadicCriticalSplit.lean`](./lean/LonelyRunner/DyadicCriticalSplit.lean); `0 sorry`) + [`verify_companion_theorems.py`](./repro/verify_companion_theorems.py) |
| **Crossing the $2K$ barrier (`Theorem 1.4`)** | All $K$ with $2K+3$ prime | Signed-class doubling orbits prove $\mathrm{LRC}(K)$ on $[1, 2K+2]$, the punctured triple-width box $[1, 3K+2]\setminus\{2K+3\}$ (and $[1, 3K+3]\setminus\{2K+3\}$ when $K+1$ is prime), and the prime-offset window $D = 2N + c$ | Pure Lean 4 kernel ([`BoundedBeyond2K.lean`](./lean/LonelyRunner/BoundedBeyond2K.lean); `0 sorry`) + [`verify_companion_theorems.py`](./repro/verify_companion_theorems.py) |

---

## Frontier prime sieve (`K = 18`, 19 runners)

Assume $\mathrm{LRC}(m)$ for all $m < 18$ (established in [`10.5281/zenodo.24641893`](https://doi.org/10.5281/zenodo.24641893)) and suppose $v = (v_1, \dots, v_{18})$ is a primitive counterexample to $\mathrm{LRC}(18)$.

1. **Product upper bound ($B_{18} = 609.3$).** Carrying the audited prime-free bound chain (Theorem R, Lemma PB, Lemma $R^{++}$, squarefree-cofactor gain Lemma 3.1 `pdd_exponent_bound`, greedy-run basis symmetry Theorem 3.2, and audited low-rank relation-cell determinant caps) to $K = 18$ gives a scenario maximum of $607.814054$ at cell $(5, 7)$, strictly below $B_{18} = 609.3$.
2. **Forced divisor and prime-modulus tight orbits.** Unconditional divisibility forces $D_{18} = \mathrm{lcm}(2, \dots, 19) = 232{,}792{,}560 \mid \prod_{i=1}^{18} v_i$ (`forced_lcm_dvd_prod_18`). Because $N = 19$ is prime, the $\mathbb{F}_{19}$ polynomial method discharges tight orbits above $Q_T = 325$ (`tight_18_325`).
3. **102 certified prime divisibility gates.** Every prime $q \in \mathcal{Q}_{18} = \{31, 37, 53, 71, 73\} \cup (\{q \text{ prime} : 127 \le q \le 733\} \setminus \{139, 229, 233\})$ divides $\prod_{i=1}^{18} v_i$ across six audited routes (`5` pure divisor trees, `31` hybrid tree-plus-census primes, `48` clean `sbdd4` gates, `10` `BLOCK=1` gates, `6` accelerated `BLOCK=1` gates with pinned binaries verified by `ROWSCHECK` and `VERIFY_BLOCK`, and `2` `C1V4` row-shard gates).

```math
\log \prod_{i=1}^{18} v_i < 609.3 < 615.2937673939\dots = \log D_{18} + \sum_{q \in \mathcal{Q}_{18}} \log q
```

---

## Companion theorems for every $n$

Full statements and proof summaries appear in the [manuscript PDF](./paper/lonely-runner-k18.pdf) and [`proofs/THEOREMS_K18.md`](./proofs/THEOREMS_K18.md):

1. **Prime-count two-layer equivalence and dyadic critical splits (`Theorem 1.3`).** For any prime $p \ge 5$, $\mathrm{LRC}(p - 1)$ reduces without induction on smaller $K$ to heavy-layer pairs $V = U \cup pW$. At the critical split $|U| = (p+1)/2$, $|W| \le (p-3)/2$ with unbounded heights, the dyadic grid $\frac{1}{Hp}\mathbb{Z}$ ($H = 2^{\lfloor \log_2(p-1) \rfloor}$) always contains a witness for odd $W$ when $p \equiv 3 \pmod 4$ and for all $667$ primes $5 \le p \le 5000$, and for mixed $W$ ($4 \nmid w$) when $p \equiv 3 \pmod 4$ with sharp onset $p \ge 19$ (grid-blocked at $p = 7, 11$).
2. **Crossing the $2K$ barrier via signed-class doubling orbits (`Theorem 1.4`).** When $2K + 3$ is prime, every $K$-subset of $[1, 2K+2]$ and every $K$-subset of the punctured triple-width box $[1, 3K+2] \setminus \{2K+3\}$ satisfies $\mathrm{LRC}(K)$ (extending to $[1, 3K+3] \setminus \{2K+3\}$ when $K + 1$ is also prime), as does every $K$-subset of $[1, 2N - 2c + 2]$ whenever $D = 2N + c$ is prime with $1 \le c \le N/3$.

<p align="center">
  <img src="./figures/f2_companion_boundaries.png" width="760" alt="Dyadic critical-split onset at p = 19 and signed-class doubling boxes beyond 2K" />
  <br />
  <sub><b>Figure 2.</b> Sharp boundaries of the two unconditional companion theorems: dyadic odd-moment nonvanishing and mixed critical-split onset at <i>p</i> = 19 (<b>Theorem 1.3</b>) and signed-class doubling orbit coverage on [1, 2<i>K</i> + 2] and the punctured triple-width box [1, 3<i>K</i> + 2] \ {2<i>K</i> + 3} (<b>Theorem 1.4</b>).</sub>
</p>

---

## Lean 4 formalization and trust boundary

All **28** Lean 4 files in [`lean/`](./lean/) compile under `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e5`) with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms** (`#print axioms` checked in [`AxiomAuditK18.lean`](./lean/AxiomAuditK18.lean), depending only on `{propext, Classical.choice, Quot.sound}`).

- **Unconditional kernel theorems (zero external hypotheses):** `forced_lcm_dvd_prod_18`, `tight_18_325`, `tight_18_343`, `numeric18_ledger` / `numeric18_I_L5` (`log D18 + sum log q > 609.3` via `decide +kernel`), `pdd_exponent_bound`, `dyadic_horn_iff` and `q37_horn_traces` (`Proposition 2.5`), `lrc_pred_prime_iff_heavyPairs`, `dyadic_critical_odd_mod4_eq_3`, `dyadic_critical_odd_le_5000`, `dyadic_critical_mixed_ge_19`, `p7_grid_blocked`, `p11_grid_blocked` (`Theorem 1.3`), and `hasLR_of_two_mul_add_three_prime`, `hasLR_punctured_triple_box`, `hasLR_of_prime_offset` (`Theorem 1.4`).
- **Parameterized `K = 18` reduction spine and standing hypothesis (H5):** `lrc18_of_arrows_ledger` ([`LedgerK18.lean`](./lean/LonelyRunner/LedgerK18.lean)) and `lrc18_of_sieve_and_routes` ([`K18Sieve.lean`](./lean/LonelyRunner/K18Sieve.lean)) formalize the prime-sieve contradiction taking $\mathrm{HypH}(18)$ ($K \le 17$), the audited product bound $\log \prod v_i < 609.3$, and the 102 per-prime divisibility certificates as explicit hypotheses. As at $K = 17$, the sharded level-1 `sbdd4` cover lists carry standing computational hypothesis H5 (completeness cross-checked on sampled tasks of every prime against independent `sbdd2` via `C1V4`). The independent final audit verdict is `NO GAP` (frozen evidence manifest SHA-256 `c80a1ec6636f87485ec9f31b1b8587ff7b5928e63e4f9ccf9b61cc76848f8af5`).

<details>
<summary><b>Module map across <code>lean/</code> (28 files, click to expand)</b></summary>

| Path | Role |
|---|---|
| `lean/LonelyRunner/K18Numerics.lean` | `D18`, `forced_lcm_dvd_prod_18`, `tight_18_325`, `tight_18_343`, and kernel-checked `K = 18` log inequalities |
| `lean/LonelyRunner/LedgerK18.lean` | Close-out 102-prime list `P18_ledger`, `numeric18_ledger`, single-prime drop variants, and `lrc18_of_arrows_ledger` |
| `lean/LonelyRunner/K18Sieve.lean` | Squarefree-cofactor gain `pdd_exponent_bound`, hybrid/pure-tree route bridges (Theorem H), and `lrc18_of_sieve_and_routes` |
| `lean/LonelyRunner/DyadicHorn.lean` | `Proposition 2.5`: `dyadic_horn_iff` and kernel verification of the `K = 18, q = 37` trace (`16,156` words, `905` orbits) |
| `lean/LonelyRunner/PrimeTwoLayer.lean` | `Theorem 1.3(a)`: induction-free prime-count two-layer equivalence `lrc_pred_prime_iff_heavyPairs` |
| `lean/LonelyRunner/DyadicCriticalSplit.lean` | `Theorem 1.3(b)-(c)`: odd-moment nonvanishing (`5 <= p <= 5000`), `p = 3 (mod 4)` mixed onset at `p >= 19`, and `p = 7, 11` grid blocks |
| `lean/LonelyRunner/BoundedBeyond2K.lean` | `Theorem 1.4(a)-(c)`: signed-class doubling orbits on `[1, 2K+2]`, punctured triple-width box, and prime-offset window |
| `lean/LonelyRunner/*.lean`, `UpTo15/*.lean` | 19 shared core modules from `LRC17` (`Defs`, `Glue`, `Shift`, `Search`, `Tight`, `Lemma11`, `ProductionNumerics`, `ProductionRoutes`, etc.) |
| `lean/LonelyRunnerK18.lean`, `AxiomAuditK18.lean` | Root umbrella module and `#print axioms` audit across all crosswalk declarations |

</details>

---

## Reproducing the verification

### 1. Verify the `K = 18` ledger and companion theorems (< 2 seconds, Python standard library only)

```bash
python3 repro/verify_k18_ledger.py
python3 repro/verify_companion_theorems.py
```

### 2. Build the Lean 4 formalization and verify checksums

```bash
cd lean
shasum -a 256 -c LEAN_SHA256SUMS.txt
lake exe cache get
lake build
```

---

## Repository structure

```text
lonely-runner (branch: k18)/
├── paper/
│   └── lonely-runner-k18.pdf              # Compiled manuscript
├── figures/                               # Vector PDFs and 300-dpi PNGs (f1, f2)
├── proofs/
│   └── THEOREMS_K18.md                    # Theorem catalog and proof overview
├── data/
│   ├── canonical_state_k18.json           # Machine-readable K = 18 verification ledger
│   ├── k18_primes.tsv                     # 102 certified K = 18 prime gates + SHA-256 digests
│   └── accel_packages_sha256.tsv          # 6 accelerated BLOCK=1 packages (ROWSCHECK + VERIFY_BLOCK)
├── lean/
│   ├── LonelyRunner/                      # 26 Lean 4 modules (19 shared core + 7 K = 18 / all-n modules)
│   ├── LonelyRunnerK18.lean               # Root umbrella module
│   ├── AxiomAuditK18.lean                 # Automated #print axioms verification
│   ├── LEAN_SHA256SUMS.txt                # Per-file SHA-256 manifest (28 zero-sorry files)
│   ├── lakefile.toml, lean-toolchain      # Pinned Lean 4.36.0 + Mathlib fc4f59e5
│   └── check_k18.sh                       # Standalone clean-build and axiom audit script
├── repro/
│   ├── verify_k18_ledger.py               # 90-digit decimal ledger and prime-list verifier
│   └── verify_companion_theorems.py       # Exact verification of Theorems 1.3 and 1.4
├── CITATION.cff                           # Citation metadata (Concept DOI 10.5281/zenodo.24822931)
├── .zenodo.json                           # Zenodo archival metadata
└── LICENSE                                # MIT License
```

---

## Citation

```bibtex
@misc{silver2026lonelyrunnerk18,
  author       = {Silver, David H.},
  title        = {The lonely runner conjecture for 19 runners and unconditional {Lean 4} companion theorems},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24822931},
  url          = {https://github.com/silverdavi/lonely-runner/tree/k18}
}
```

**Author:** David H. Silver · Remiza, Poughkeepsie, NY, USA · `david@remiza.ai` · [ORCID 0000-0002-3071-304X](https://orcid.org/0000-0002-3071-304X)  
**License:** [MIT](./LICENSE)
