<div align="center">

<h1>Lonely runner conjecture up to 18 runners and theorems for every <i>n</i></h1>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24641893.svg)](https://doi.org/10.5281/zenodo.24641893)
[![Manuscript PDF](https://img.shields.io/badge/manuscript-PDF%20(11%20pp)-0F766E)](./paper/lonely-runner-k17.pdf)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-77%20files%20%C2%B7%200%20sorry-1D4ED8)](./lean/)
[![Prime Gates](https://img.shields.io/badge/certificates-554%20prime%20gates-6D28D9)](https://doi.org/10.5281/zenodo.24641893)
[![License: MIT](https://img.shields.io/badge/license-MIT-334155)](./LICENSE)

[**Manuscript (PDF)**](./paper/lonely-runner-k17.pdf) · [**Theorem catalog**](./proofs/THEOREMS.md) · [**Lean 4 suite**](./lean/) · [**Prime ledgers**](./data/) · [**Palomar package**](https://github.com/silverdavi/lonely-runner-palomar) · [**Zenodo archive**](https://doi.org/10.5281/zenodo.24641893)

</div>

> **Update (19 runners, $K = 18$):** The 19-runner case ($K = 18$) is now also proved (102/102 prime gates certified, independent final audit `NO GAP`), together with Lean 4 formalizations of prime-count two-layer reductions, dyadic critical-split witnesses, and crossing the $2K$ barrier. See the [**`k18` branch**](https://github.com/silverdavi/lonely-runner/tree/k18), the [**`k18-v1.0.0` release**](https://github.com/silverdavi/lonely-runner/releases/tag/k18-v1.0.0), and the companion Zenodo archive [**`10.5281/zenodo.24822931`**](https://doi.org/10.5281/zenodo.24822931). The `main` branch below remains frozen at the $K \le 17$ (up to 18 runners) release (`10.5281/zenodo.24641893`).

Unconditional computer-assisted proofs, open prime-gate cover certificates, dual-implementation replay verifiers, and a 77-file Lean 4 + Mathlib formalization proving the lonely runner conjecture up to **18 runners** ($1 \le K \le 17$ distinct positive integer speeds, with $1 \le K \le 7$ proved unconditionally inside the Lean 4 kernel), accompanied by five families of theorems valid for every $n$.

**Convention.** $\mathrm{LRC}(K)$ denotes $K$ distinct positive integer speeds ($K + 1$ total runners on a unit circular track, including the stationary runner at speed $0$). For every set of $K$ distinct positive integers $v_1, \dots, v_K$, there exists a time $t \in \mathbb{R}$ with $\lVert t v_i \rVert \ge 1/(K+1)$ for all $1 \le i \le K$, where $\lVert x \rVert$ is the distance from $x$ to the nearest integer. Under this indexing, $K = 16$ is the 17-runner case and $K = 17$ is the 18-runner case.

<p align="center">
  <img src="./figures/f1_lonely_runner.png" width="520" alt="Lonely runner geometry on the unit circle and period timeline for speeds 1, 2, 3" />
  <br />
  <sub><b>Figure 1.</b> Four runners (<i>K</i> = 3, moving speeds {1, 2, 3} plus stationary runner 0). <b>a</b>: at <i>t</i> = 1/4 every moving runner lies at distance at least 1/4 from 0 on the unit circle. <b>b</b>: shaded bands mark times when each runner enters the forbidden arc (&minus;1/4, 1/4) mod 1; only <i>t</i> = 1/4 and <i>t</i> = 3/4 avoid all three bands.</sub>
</p>

---

## Results at a glance

| Scope | Runners | Method and invariants | Verification layer |
|---|---:|---|---|
| **$K = 1 \dots 7$** | 2–8 | Direct algebraic proofs ($K \le 4$) plus proved ceiling $v_i \le (n(n+1)/2)^{n-1}$ and `decide +kernel` prime-sieve replay ($K = 5, 6, 7$, including Rosenfeld's 8-runner theorem `lrc_seven`) | Pure Lean 4 kernel ([`SmallLRC.lean`](./lean/LRC17/LonelyRunner/SmallLRC.lean), [`LRC4.lean`](./lean/LRC17/LonelyRunner/LRC4.lean)--[`LRC7.lean`](./lean/LRC17/LonelyRunner/LRC7.lean); `0 sorry`, `0 native_decide`) |
| **$K = 3 \dots 15$** | 4–16 | Uniform open-cover recertification across all **387** prime gates (`1,000` core-hours), removing reliance on unrefereed preprints | Open cover replay + Lean 4 ladder ([`UpTo15/`](./lean/LRC17/LonelyRunner/UpTo15/)) |
| **$K = 16$** | **17** | Lowered bound $B_{16} = 487.82$ (scenario $468.6631$), divisor $D_1 = 882{,}161{,}280$, **76** primes $257 \dots 733$ ($\log D_1 + \sum \log q = 487.8277$, `36,500` core-hours) | Open cover replay ([`data/k16_primes.tsv`](./data/k16_primes.tsv)) + Lean 4 ([`LRC16/`](./lean/LRC16/), [`LRC17/`](./lean/LRC17/)) |
| **$K = 17$** | **18** | Lowered bound $B_{17} = 561.98$ (scenario $551.0744$), divisor $D_2 = 1{,}764{,}322{,}560$, **91** primes $\{31,53,71\} \cup ([173,719]\setminus\{181\})$ ($\log D_2 + \sum \log q = 561.9894$, `39,200` core-hours) | Dual-tester replay ([`data/k17_primes.tsv`](./data/k17_primes.tsv)) + Lean 4 ([`LRC17/`](./lean/LRC17/)) |
| **Bounded speeds** | All $n$ | Prime reflection on $\{1, \dots, q-1\}$ for $(3n+4)/2 \le q \le 2n+1$, giving $\max V \le 1.9n \Rightarrow \mathrm{LRC}(n)$ for all $n \ge 1$ | Prime core in Lean 4 ([`BoundedLRC.lean`](./lean/LRC17/LonelyRunner/BoundedLRC.lean)) + prime-gap bound |
| **Single deletion (Zhang Q8.4)** | All $n$ | Exact upper-half formula $\mathrm{ML}([n]\setminus\{r\}) = 1/r$ ($n \ge 2$, $n/2 < r \le n$) and $\mathrm{ML}([n]\setminus\{r\}) > 1/n$ ($n \ge 3$, $1 \le r \le n-1$) | Pure Lean 4 kernel ([`DeletionLRC.lean`](./lean/GeneralN/DeletionLRC.lean); `0 sorry`) |
| **Arbitrary 2-modifications** | All $n$ | Every $n$-element set $V$ of positive integers with $\lvert V \cap [n] \rvert \ge n - 2$ satisfies $\mathrm{LRC}(n)$ | Analytic and finite-case proof ([`proofs/THEOREMS.md`](./proofs/THEOREMS.md)) |
| **Tight 2-modifications** | All $n \ge 3$ | $\max V < (1.51\log(n+1) + 52)(n+1) = O(n\log n)$ (Zhang Q8.2 for $\lvert R \rvert = 2$); full classification for $p \le n/2$ and all pairs up to $n = 510{,}509$ | Analytic proof + exact enumeration ([`proofs/THEOREMS.md`](./proofs/THEOREMS.md)) |
| **Three doubling chains** | All $n$ | Partition into at most 3 chains $\{a_i 2^j\}$ gives $\mathrm{ML}(V) \ge 1/(n+1)$; $c \ge 3$ chains give $\mathrm{ML}(V) > 1/(n + c - 15/8)$ | Analytic and prime-grid proof ([`proofs/THEOREMS.md`](./proofs/THEOREMS.md)) |

---

## Frontier prime sieve ($K = 16$ and $K = 17$)

Assume $\mathrm{LRC}(m)$ for all $m < K$ and suppose $v = (v_1, \dots, v_K)$ is a primitive counterexample to $\mathrm{LRC}(K)$. A counterexample is ruled out once known divisors of $\prod_{i=1}^K v_i$ exceed an upper bound on $\log \prod_{i=1}^K v_i$:

1. **Six product-bound refinements.** Starting from Allikvere's geometry-of-numbers flag bound ($587.25$ at $K = 16$; $686.60$ at $K = 17$), relation-space covolume sharpening, low-rank cell classification, Theorem K kernel-torus LP certificates, prefix gcd rounding (Theorems P and P1), multi-step flag bounds, and non-circular staged closure (`Lemma PB` + `Lemma R++`) lower the log-product ceiling by $99.43$ nats at $K = 16$ and $124.62$ nats at $K = 17$.
2. **Forced prime-power divisors.** Unconditional divisibility $\mathrm{lcm}(2, \dots, K+1) \mid \prod v_i$ paired with leafless $2$-adic and $3$-adic lifting trees forces $D_{16} = 2^7 \cdot 3^4 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 = 882{,}161{,}280$ at $K = 16$ and $D_{17} = 2 D_{16} = 1{,}764{,}322{,}560$ at $K = 17$.
3. **Weighted-gain search (`sbdd4`) and prime divisibility gates.** The `sbdd4` branch-and-bound engine orders residue classes by marginal arc-coverage gain and prunes subtrees via an exact Lagrangian prefix cap, visiting **21 to 49 times fewer search nodes** than `sbdd2`. Combined with small-prime lifting trees (`31, 53, 71`), 14-cover divisibility closure (`257..317` at $K = 16$), dual-tester minimal-cover census closure (31 census primes at $K = 17$), and tight-orbit lifting above $Q_0(16) = 257$ and $Q_0(17) = 336$, every prime $q \in P_K$ divides $\prod v_i$.

```math
\log \prod_{i=1}^{16} v_i < 487.82 < 487.8277369 = \log D_{16} + \sum_{q \in P_{16}} \log q
```

```math
\log \prod_{i=1}^{17} v_i < 561.98 < 561.9893743 = \log D_{17} + \sum_{q \in P_{17}} \log q
```

<p align="center">
  <img src="./figures/f2_prime_trick.png" width="560" alt="Product bound progression and prime-sieve closure at K = 17 and K = 16" />
  <br />
  <sub><b>Figure 2.</b> Successive product-bound reductions lower the log-product ceiling to 561.98 at <i>K</i> = 17 (<b>a</b>, 91 primes, margin +0.0094 nats) and 487.82 at <i>K</i> = 16 (<b>b</b>, 76 primes, margin +0.0077 nats), dropping the heaviest top primes until log <i>D<sub>K</sub></i> + &Sigma; log <i>q</i> exceeds the ceiling.</sub>
</p>

---

## Five theorems for every $n$

Full proofs appear in the [manuscript PDF](./paper/lonely-runner-k17.pdf) and [`proofs/THEOREMS.md`](./proofs/THEOREMS.md):

1. **Bounded speeds ($\max V \le 1.9n$).** Whenever a prime $q$ satisfies $(3n+4)/2 \le q \le 2n+1$, prime reflection at $t = r/q$ proves $\mathrm{LRC}(n)$ on every $n$-element subset of $\{1, \dots, q-1\}$ ([`BoundedLRC.lean`](./lean/LRC17/LonelyRunner/BoundedLRC.lean)). Combining this window with explicit prime-gap bounds proves $\mathrm{LRC}(n)$ whenever $\max V \le 1.9n$ for all $n \ge 1$.
2. **Single-runner deletion and Zhang's Question 8.4 (Lean 4).** Deleting speed $r$ in the upper half $n/2 < r \le n$ ($n \ge 2$) gives the exact maximum loneliness $\mathrm{ML}([n]\setminus\{r\}) = 1/r$; across the full range $1 \le r \le n-1$ ($n \ge 3$), $\mathrm{ML}([n]\setminus\{r\}) > 1/n$ ([`DeletionLRC.lean`](./lean/GeneralN/DeletionLRC.lean)).
3. **Arbitrary two-entry modifications.** Every $n$-element set $V$ of positive integers satisfying $\lvert V \cap [n] \rvert \ge n - 2$ has $\mathrm{ML}(V) \ge 1/(n+1)$ for all $n \ge 1$.
4. **Tight two-entry modifications (Zhang's Questions 8.1 and 8.2 for $\lvert R \rvert = 2$).** Every tight two-entry modification of $[n]$ satisfies $\max V < (1.51\log(n+1) + 52)(n+1) = O(n\log n)$ for all $n \ge 3$, with a complete parametric classification for $p \le n/2$ and an exact census up to $n = 510{,}509$.
5. **Three doubling chains.** Every speed set $V$ partitioned into at most three doubling chains $\{a_i 2^j\}$ satisfies $\mathrm{ML}(V) \ge 1/(\lvert V \rvert + 1)$, and $c \ge 3$ chains satisfy $\mathrm{ML}(V) > 1/(\lvert V \rvert + c - 15/8)$.

<p align="center">
  <img src="./figures/f3_towards_larger_k_and_more_sets.png" width="820" alt="Per-prime search scaling and solved speed families for every n" />
  <br />
  <sub><b>Figure 3.</b> <b>a</b>: Apple-silicon core-hours per prime gate <i>q</i> and the 23&times; list-total cost reduction from lowered bounds and <code>sbdd4</code> at <i>K</i> = 17. <b>b</b>: bounded-speed regimes (1.9<i>n</i> for all <i>n</i>, exact finite searches up to 8<i>n</i>) and unbounded families settled for all <i>n</i> (arbitrary two-entry modifications of [<i>n</i>] and at most 3 doubling chains).</sub>
</p>

---

## Lean 4 formalization and trust boundary

All **77** Lean 4 files in [`lean/`](./lean/) compile under `leanprover/lean4:v4.36.0` with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`#print axioms` checked across 317 declarations in [`AxiomAudit.lean`](./lean/LRC17/AxiomAudit.lean), using only `[propext, Classical.choice, Quot.sound]`).

- **Unconditional kernel theorems (zero external hypotheses):** `lrc_zero` .. `lrc_seven` and `hypH_eight` ($K \le 7$, up to 8 runners, including Rosenfeld's eight-runner theorem), `LRC567.coord_le_of_counterexample` ($v_i \le (n(n+1)/2)^{n-1}$), `zhang_question_8_4` and `dist1_deletion_upper_half_ge`, `hasLR_of_prime_reflection` and `hasLR_of_two_mul_add_one_prime`, and `tight_of_succ_prime` / `tight_16_257`. Fifteen unconditional theorems are packaged for Comparator verification in [`silverdavi/lonely-runner-palomar`](https://github.com/silverdavi/lonely-runner-palomar).
- **Parameterized frontier architecture ($K = 8 \dots 17$):** Formalizes the prime-sieve contradiction glue, exact rational and integer log inequalities for the 76-prime and 91-prime lists ([`ProductionNumerics.lean`](./lean/LRC17/LonelyRunner/ProductionNumerics.lean)), weighted shifts and cost tables for general $K$, `sbdd4` weighted-gain and orbit-pruning completeness ([`Search.lean`](./lean/LRC17/LonelyRunner/Search.lean), [`Level1Bridge.lean`](./lean/LRC17/LonelyRunner/UpTo15/Level1Bridge.lean)), census / 14-cover / tree / sporadic tight-orbit routes ([`ProductionRoutes.lean`](./lean/LRC17/LonelyRunner/ProductionRoutes.lean)), Schur-complement covolumes ([`FlagGeometry.lean`](./lean/LRC17/LonelyRunner/FlagGeometry.lean)), and Lemma $R^{++}$ / `PB`-to-`PD` staged closure ([`RppBound.lean`](./lean/LRC17/LonelyRunner/RppBound.lean)), taking the finite cover certificates and Korkine–Zolotarev reduced-basis bound as explicit hypotheses. Formalizing this stack caught seven hypothesis and boundary bugs before the production runs.

<details>
<summary><b>Module map across <code>lean/</code> (click to expand)</b></summary>

| Path | Role |
|---|---|
| `lean/LRC17/LonelyRunner/SmallLRC.lean`, `LRC4.lean` | Unconditional algebraic proofs of `LRC 0` .. `LRC 4` (`hypH_five`) |
| `lean/LRC17/LonelyRunner/LRC5.lean`, `LRC6.lean`, `LRC7.lean`, `LRC7/*` | Unconditional ceiling $v_i \le (n(n+1)/2)^{n-1}$ + `decide +kernel` sieve proofs of `LRC 5` .. `LRC 7` (`hypH_eight`, 35 modules) |
| `lean/GeneralN/DeletionLRC.lean` | Exact upper-half deletion loneliness `1/r` (`n >= 2`) and affirmative proof of Zhang's Question 8.4 |
| `lean/LRC17/LonelyRunner/BoundedLRC.lean` | Prime-reflection theorem for speed sets in `{1, ..., q - 1}` |
| `lean/LRC17/LonelyRunner/Lemma11.lean`, `UpTo15/TightPrime.lean` | Polynomial-method tight-orbit lifting `Tight K (K^2 + 1)` for all prime `K + 1` |
| `lean/LRC17/LonelyRunner/Glue.lean`, `GlueNumerics.lean`, `ProductionNumerics.lean` | Prime-sieve log-product contradiction and kernel-checked 76-prime and 91-prime inequalities |
| `lean/LRC17/LonelyRunner/Shift.lean`, `Budget.lean`, `BudgetTables.lean` | Weighted shift for general `K`, gcd cost tables (`N = 17, 18`), and divisor budget bounds |
| `lean/LRC17/LonelyRunner/Search.lean`, `Level1Cover.lean`, `ForcedDivisors.lean` | `sbdd4` weighted-gain `(B)`/`(E)` pruning, unit-orbit canonization, and prime-power forced divisors |
| `lean/LRC17/LonelyRunner/Criterion.lean`, `CertCheckers.lean`, `ProductionRoutes.lean`, `Tight.lean` | Dyadic lifting, census Lemma R, 14-cover divisibility, small-prime trees, and tight-orbit routes |
| `lean/LRC17/LonelyRunner/FlagGeometry.lean`, `FlagBound.lean`, `RppBound.lean`, `ProductBound.lean` | Ellipsoidal inclusion, Schur-complement covolume, `R++`, `TorusPoints.lean`, `NearestPlane.lean`, `Waste.lean`, `Rounding.lean`, and two-stage `PB -> PD` (`Staged.lean`, `StagedBounds.lean`) |
| `lean/LRC17/LonelyRunner/UpTo15/FlagNumerics.lean`, `Level1Bridge.lean`, `InductionLadder.lean` | `K = 4 .. 15` algebraic flag sieve and unified `K = 0 .. 17` inductive ladder |
| `lean/LRC17/LonelyRunner/Master.lean`, `lean/LRC17/AxiomAudit.lean` | Master assembly theorems and `#print axioms` verification across 310+ declarations |

</details>

---

## Reproducing the verification

### 1. Build the Lean 4 formalization and check axioms (~37 minutes; ~4 minutes for core spine)

```bash
cd lean/LRC17
lake exe cache get
lake build
```

Verify file digests against [`lean/LEAN_SHA256SUMS.txt`](./lean/LEAN_SHA256SUMS.txt):

```bash
cd lean && shasum -a 256 -c LEAN_SHA256SUMS.txt
```

### 2. Verify and replay prime-gate cover certificates

Download the certificate archives from the [GitHub Release](https://github.com/silverdavi/lonely-runner/releases/tag/v1.0.0) or [Zenodo (`10.5281/zenodo.24641893`)](https://doi.org/10.5281/zenodo.24641893):

```bash
# Verify archive checksums
shasum -a 256 -c SHA256SUMS.txt

# If downloading split (> 2 GiB) assets from GitHub Releases, reassemble first:
cat certificates-k17-v1.0.0.tar.part-* > certificates-k17-v1.0.0.tar
cat certificates-k3-to-k15-v1.0.0.tar.part-* > certificates-k3-to-k15-v1.0.0.tar
```

Standalone C++ and Python replay checkers (`check17r_v3.py`, `check17r.py`, `assemble17.sh`) are bundled in `lonely-runner-source-and-lean4-v1.0.0.tar.gz` and replay all 554 prime gates (`387` across $K = 3 \dots 15$, `76` at $K = 16$, and `91` at $K = 17$) in under 4 hours on one workstation.

---

## Repository structure

```text
lonely-runner/
├── paper/
│   └── lonely-runner-k17.pdf        # Compiled 11-page manuscript
├── figures/                         # Vector PDFs and 300-dpi PNGs (f1, f2, f3)
├── proofs/
│   └── THEOREMS.md                  # Complete theorem statements and proof overview
├── data/
│   ├── canonical_state.json         # Machine-readable verification ledger
│   ├── k16_primes.tsv               # 76 certified K = 16 prime gates + SHA-256 digests
│   ├── k17_primes.tsv               # 91 certified K = 17 prime gates + SHA-256 digests
│   └── citations_k3_15.md           # Literature and independent recertification table
├── lean/
│   ├── LRC17/                       # Unified 70-file Lake package (K = 0..17 + all-n)
│   ├── GeneralN/DeletionLRC.lean    # Standalone Zhang Question 8.4 formalization
│   ├── LRC16/                       # Standalone 6-file K = 16 modules
│   └── LEAN_SHA256SUMS.txt          # Per-file SHA-256 manifest (77 zero-sorry files + AxiomAudit)
├── CITATION.cff                     # Citation metadata (Concept DOI 10.5281/zenodo.24641893)
├── .zenodo.json                     # Zenodo archival metadata
└── LICENSE                          # MIT License
```

---

## Citation

```bibtex
@misc{silver2026lonelyrunner,
  author       = {Silver, David H.},
  title        = {Unconditional computer-assisted proofs and {Lean 4} verification of the lonely runner conjecture up to 18 runners},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24641893},
  url          = {https://github.com/silverdavi/lonely-runner}
}
```

**Author:** David H. Silver · Remiza, Poughkeepsie, NY, USA · `david@remiza.ai` · [ORCID 0000-0002-3071-304X](https://orcid.org/0000-0002-3071-304X)  
**License:** [MIT](./LICENSE)
