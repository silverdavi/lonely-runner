<div align="center">

<h1>The lonely runner conjecture holds for up to twenty runners: proofs, subproblems, barriers, and Lean 4 formalizations</h1>

[![Zenodo series](https://zenodo.org/badge/DOI/10.5281/zenodo.25305946.svg)](https://doi.org/10.5281/zenodo.25305946)
[![v5.0.0 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25771794.svg)](https://doi.org/10.5281/zenodo.25771794)
[![20-Runner Paper](https://img.shields.io/badge/20--runner%20paper-PDF%20(12%20pp)-0F766E)](./lrc20/lonely_runner_up_to_twenty_runners.pdf)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-15%20packages%20%C2%B7%200%20sorry-1D4ED8)](./lean_sota/)
[![Finite Frontier](https://img.shields.io/badge/verified-k%20%E2%89%A4%2019%20(20%20runners)-6D28D9)](./lrc20/)
[![DOI k<=18](https://zenodo.org/badge/DOI/10.5281/zenodo.24822931.svg)](https://doi.org/10.5281/zenodo.24822931)
[![License: MIT](https://img.shields.io/badge/license-MIT-334155)](./LICENSE)

[**Lonely runners at equality and with shifted starts (PDF, 29 pp)**](./paper/lonely-runners-v5/main.pdf)

[**Doubling Chains & 5D Zonotopes (PDF, 10 pp)**](./paper/lonely-runner-doubling-chains-and-5d-zonotopes.pdf) · [**Shifted Covers > 1/88 (PDF, 7 pp)**](./paper/lonely-runner-shifted-beyond-1-88.pdf) · [**Unified Map Paper v4.0 (PDF, 14 pp)**](./paper/lonely-runner-unified-map-v4.pdf) · [**20-Runner Paper (PDF)**](./lrc20/lonely_runner_up_to_twenty_runners.pdf) · [**`lrc20/` Archive**](./lrc20/) · [**Panoramic Survey (PDF)**](./paper/lonely-runner-subproblems-barriers-sota.pdf) · [**Lean 4 Suite (`lean_sota/`)**](./lean_sota/) · [**`K = 18` Release (`k18-v1.0.0`)**](https://github.com/silverdavi/lonely-runner/releases/tag/k18-v1.0.0) · [**Zenodo (`K <= 17`)**](https://doi.org/10.5281/zenodo.24641893)

</div>

## Lonely runners at equality and with shifted starts

The runners of speeds one and two clear a third of a lap twice per period, for a total time of zero. Give the faster runner a head start of a tenth of a lap. The observer gains time.

[Read the paper](./paper/lonely-runners-v5/main.pdf) · [Source and proofs](./paper/lonely-runners-v5/) · [Verification record](./paper/lonely-runners-v5/repro/verification/) · [Release v5.0.0](https://github.com/silverdavi/lonely-runner/releases/tag/v5.0.0) · [Zenodo](https://doi.org/10.5281/zenodo.25771794)

The 29 December 2026 paper gives sharp uniform fixed-core cutoffs of $1/4$ and $1/8$, a shifted excess coefficient above $1/87.93572$ and a ten-dimensional example with exact dilation $4/3$. In dimension five, unit containment holds through normalized volume 2,047. The decision result uses parity for distinct speeds and a many-one reduction for independent repeated speeds. The proposed $0.565/k$ estimate in Section 3 remains conditional.

## Earlier releases

> **New in `v4.2.0` (27 December 2026):** Adds the 10-page paper [*Linearly Many Doubling Chains in the Lonely Runner Problem and Dilation-4/3 Containment for Five-Dimensional Cosimple Zonotopes*](./paper/lonely-runner-doubling-chains-and-5d-zonotopes.pdf) ([LaTeX](./paper/lonely-runner-doubling-chains-and-5d-zonotopes.tex)) and two new zero-`sorry`, zero-`native_decide` Lean 4 packages:
> - **[`lean_sota/DoublingChainsN13/`](./lean_sota/DoublingChainsN13/)** (7 modules, **100% Lean FULL**): strict clearance above $1/N$ for $\le \lfloor N/13\rfloor$ doubling chains (clear-time measure $> 1/625$ for integer speeds, elementary pigeonhole extension to arbitrary positive real speeds, and all 830 kernel-checked projection tests), plus audited $\le \lfloor N/100\rfloor$ $\{3, 3/2\}$-chain partition corollary ($> 7/10000$).
> - **[`lean_sota/CosimpleZonotope5D/`](./lean_sota/CosimpleZonotope5D/)** (7 modules, Lean 4 structural spine + audited finite base): in dimension 5 for **any** number of columns $n \ge 6$ (unrestricted heights/determinants/holes), dilation $4/3$ always suffices and unit dilation $1$ suffices for $S \le 511$ (unconditional Lean `reduce_to_le_10`, `S`-monotonicity, and induction spine paired with audited `36,045`-profile higher-rank and `21,986`-profile 7-column exact C++/Python searches).

> **New in `v4.1.0` (26 December 2026):** Adds the 7-page short paper [*Shifted Lonely Runner Covers Beyond 1/88: Double-Duty Odd Velocities and an Independent Finite Greedy Proof*](./paper/lonely-runner-shifted-beyond-1-88.pdf) ([LaTeX](./paper/lonely-runner-shifted-beyond-1-88.tex)) and its self-contained exact-rational verification bundle ([`repro/shifted_88/`](./repro/shifted_88/)), proving $\liminf_{n\to\infty} E(n)/n > 1/87.95392$ (reciprocal `87.95391300159505`, $+6.13\%$ over S.U.'s `1/93.344`) and $E(n) \ge \lfloor n/88 \rfloor$ for all $n \ge 1{,}787{,}820$, corroborated by an independent finite greedy proof ($> 1/87.965$).

> **New in `v4.0.0` (24 December 2026):** Adds the 14-page unified panoramic map paper [*A Map of the Lonely Runner Conjecture: Verified Bounds, Spectra, Random Laws, Complexity, and Barriers*](./paper/lonely-runner-unified-map-v4.pdf) ([LaTeX](./paper/lonely-runner-unified-map-v4.tex)), featuring a front-page SOTA table current through 24 Dec 2026, a **14-module pure-kernel Lean 4 formalization of Fixed-Core Loneliness Spectra** ([`lean_sota/FixedCore/`](./lean_sota/FixedCore/): $D^{r-1}(S_r(C)) = S_1(C)$ for all $r \ge 1$ and $\frac{31}{102} \in D^{r-2}(S_r(\{2,7,8,12\})) \setminus S_2(C)$ for all $r \ge 3$), a **Lean 4 rigid 12-dimensional cosimple lattice zonotope counterexample** ([`lean_sota/CosimpleZonotope12D/`](./lean_sota/CosimpleZonotope12D/), 14 generators, MIT-adapted from Cinna Davis & Codex), **all 5 audited regimes of random lonely runners and rare deletions**, **exact sum-free multiple deletions**, and **audited `NP`- / `Π₂^P`- / `coNP`-complexity at the exact shifted threshold $1/(k+1)$** ([`repro/exact_threshold_complexity/`](./repro/exact_threshold_complexity/)).

Public verification repository for [*The lonely runner conjecture holds for up to twenty runners*](./lrc20/lonely_runner_up_to_twenty_runners.pdf) ($1 \le k \le 19$, **20 runners**, in [`lrc20/`](./lrc20/): unified $\mathrm{lcm}$ reduction, pure-kernel Lean 4 proofs for $1 \le k \le 9$, `Uniform.lean` and `Retained.lean` exact integer checks across all 678 certified prime gates, standalone exact-rational verifier `verify.py`, and the 2-page C++20 correctness note `enumerators.pdf`) together with [*Subproblems, machinery, barriers, and new bounds across the lonely runner conjecture*](./paper/lonely-runner-subproblems-barriers-sota.pdf) (David H. Silver, 2026), **15** zero-`sorry`, zero-`native_decide` Lean 4 formalizations, reproducible verification scripts, and expository diagrams.

**Convention.** $\mathrm{LRC}(k)$ denotes $k$ moving runners with distinct positive integer speeds $V = \{v_1, \dots, v_k\}$ starting at $0$ alongside one stationary observer ($N = k + 1$ total runners on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$). The maximum loneliness is $\mathrm{ML}(V) = \max_{t \in \mathbb{T}} \min_{v \in V} \lVert t v \rVert$, and $\mathrm{LRC}(k)$ asserts $\mathrm{ML}(V) \ge 1/(k+1)$ for every $k$-element set $V \subset \mathbb{Z}_{>0}$.

---

## Architectural map of the lonely runner conjecture

<p align="center">
  <img src="./figures/sota/f1_problem_and_barrier_map.png" width="840" alt="Architectural map of the lonely runner conjecture, its ten subproblem vectors, cross-vector theorem inheritance, and proved method barriers" />
  <br />
  <sub><b>Figure 1.</b> Architectural map connecting the seven classical formulations of LRC(<i>k</i>), six orthogonal quantifier axes, ten subproblem vectors (&sect;2&ndash;&sect;11), cross-vector theorem inheritance channels, the 15-package Lean 4 verification bedrock, and the proved method-barrier horizon (&parallel;) separating each specialized paradigm from general LRC(<i>k</i>).</sub>
</p>

---

## Headline results across all ten vectors

| Vector | Pre-paper baseline | New positive theorems | Proved barrier or refutation |
|---|---|---|---|
| **I. Relaxations & exact regions** | LP bounds; first-lap $k=5$ | Lean LP optimum $\Lambda(1/(k+1))=(k+1)/2$; exact non-convex $F(1,2,3)$ & local $F(1..k)$; 45-file Lean 6-speed blocker ($>7/24$) | All order-$J \le 22$ hierarchies refuted; Conjecture W refuted on $(1,2,3)$; 1-speed extension $A(V)=2/17 > 1/9$ |
| **II. Fixed runner counts & grids** | $k \le 7$ (published), $k \le 15$ (preprints) | **$k \le 19$ (20 runners; unified $\mathrm{lcm}$ + 92-prime closure)**; **pure-kernel Lean $k \le 9$** (10 runners) & KZ $4 \le k \le 16$; all-prime $\mathrm{GOOD}(4..7,p)$; RSD $k^*=45$ | Reservoir $\le k^2 + o(k^2)$ nats + $q^{8.33}$ LP floor $\implies 0.70$--$0.77$ OOM/$k$ scaling; composite-$q$ $C_1$ ($q=280$) refuted |
| **III. Universal lower gaps & coprime** | $(1+c)/(2k)$ ($c \ll 10^{-4}$); coprime $2/(3k)$; Lean $2^{-117}$ | Four-rung ladder: **$0.505/k$** (Lean), **$0.514/k$** (all $k \ge 2$), **$0.53605/k$** (eff.), **$0.561/k$** (asymp.); $\exp(-10^{66})$; coprime $g_{1/2} > 1/127$ | Hu--Jing Conjecture Y refuted ($<1/905$ at $n=864$); $n=459$ peeling ceiling $<0.556/k$ |
| **IV. Bounded height $\le 2N$** | $1.2k$; $2k-o(k)$; ineff. $(2+\varepsilon)N$ | Exact $[1,2N]$ for $N \le 12{,}735$ & prime $2N+c$; all-$k$ $2k - 20 - \frac{2k+1}{25\ln^2 k}$; Lean $9k/5$ to $1.1\times 10^6$; $\le 4$ hole runs | Universal $(k+1)$-atom window measures vanish identically for $C > 2$; $O(k^2)$ gate onset refuted |
| **V. Outliers, deletions & spectra** | Goddyn--Wong tight sets; $29r \le N$ | **Lean proof of Zhang Open Question 8.4**; $A_7$ ($\forall k$) & $A_8$ ($k \ge 153$); $35{,}960$ 4-hole sets; Conj. O.3 for $29r \le N$; $\omega^3+1$ core | Sharp $r \le \log^* N + O(1)$ tight-deletion spacing (Lean); branch blowup in $r$ gives 0 nats on generic $r=k$ |
| **VI. Sumsets, towers & random** | Lacunary $>2$; random sets | $\|V+V\| \le 3k+1$ & all $k \le 19$ incommensurate reals (from $\mathrm{LRC}(18)$); $\le 9$ doubling chains ($\forall k$); 125-stage towers ($R\to 1$); mixed Gumbel law | Crossover kink $\beta_{\mathrm{crit}}=5/3$; generic 1D sets have $\|V+V\|=\Theta(k^2)$, rank $k$, and zero scale gap |
| **VII. Prime counts $N=p$ lifts** | $p=7$ lift; GCD boxes | **36-theorem Lean `PhysicalLifts`**; one-upper $\le 1.99p$; $503 \times 311$ opt $21/10582$; Lean `own(k)` (`A137702`) | Barajas--Serra $\{p^2, 2p^2\}$ grids & $p=17$ fiber sufficiency refuted; composite-$N$ divisor sublattices |
| **VIII. Shifted phases & edits** | $k=5$ $15/94$; $E(k) \ge \lfloor k/287\rfloor$ | **Lean all-$N$ combo** & 4-rule **$E(k)/k \ge 229971/32520877 \approx 1/141.41$ ($2.03\times$)**; eff. $>\frac{1}{2k}+c_1 k^{-9/5}(\log k)^{1/5}$; exact $b_6..b_{25}$ (**$b_{22}=13$**, $52.4\%$); every-start $c < 1/2$ | $\mathrm{sLRC}$ false for $k \ge 5$; linear capacity loss $E(k) = \Theta(k)$; arbitrary-placement relation test refuted |
| **IX. Analogues & extensions** | $\mathbb{F}_q((1/T))$; Schoenberg $r/(2m)$ | Planar $k$-band $k\varepsilon > 0.505$ (Lean) & $> 0.514$; $\mathbb{R}^d$ cube density; mixed-threshold Lemma TL | Characteristic-2 disproof $C_3(2) \le 13 < 15$; ultrametric carry absence |
| **X. Formal verification** | $2^{-117}$; $(2+\varepsilon)N$; $29r \le N$ | **15 public zero-`sorry`, zero-`native_decide` Lean 4 packages** incl. pure-kernel `LaneFarkasVM` ($45\times$ size, $>65\times$ RAM cut) | Eliminates finite trust gaps while inheriting mathematical barriers I--IX |

---

## Visual gallery: breakthroughs and expository intuition

### Why common-start LRC and shifted sLRC diverge at $k = 5$ ($N = 6$)

<p align="center">
  <img src="./figures/sota/f3_common_vs_shifted_k5.png" width="800" alt="Common-start vs shifted-start divergence on V={1,2,3,4,5} and signed b_6 = 3 partition" />
  <br />
  <sub><b>Figure 2.</b> Keeping speeds <i>V</i> = {1, 2, 3, 4, 5} fixed: common-start arcs leave exact clear channels at <i>t</i> &isin; {1/6, 5/6} (<b>a</b>), whereas Blanco&ndash;Criado&ndash;Santos starting shifts stagger the five tracks and cap clearance at 15/94 &lt; 1/6 (<b>b</b>). Allowing signed relative speeds tiles &Ropf;/&Zopf; with only three closed 1/6-arcs (<b>c</b>, <i>b</i><sub>6</sub> = 3 &lt; <i>b</i><sub>6</sub><sup>&circ;</sup> = 4 &lt; <i>b</i><sub>6</sub><sup>+</sup> = 5).</sub>
</p>

### Universal clearance ladder, bounded-height frontier, and shifted capacity loss

<p align="center">
  <img src="./figures/sota/f2_subproblem_frontiers.png" width="800" alt="Universal lower-bound ladder above 0.500/k and verified bounded-height ratios up to k=10^7" />
</p>
<p align="center">
  <img src="./figures/sota/f4_shifted_and_edit_regimes.png" width="800" alt="Four-rule phased-window packing exceeding 2x Poliakova and exact b_6..b_25 edit tolerance" />
</p>

### Expository intuition (from the companion geometric introduction)

<p align="center">
  <img src="./figures/expository/first-clock.png" width="265" alt="Distance profile for speeds 1 and 2 clearing 1/3" />
  <img src="./figures/expository/view-obstruction.png" width="265" alt="View-obstruction billiard ray (t, 2t) missing cubes" />
  <img src="./figures/expository/prime-fibre.png" width="265" alt="Prime-count p=7 physical lift fibre diagram" />
  <br />
  <sub><b>Expository diagrams</b> (<code>figures/expository/</code>): minimum-distance tent profile for <i>V</i> = {1, 2} (left), Cusick's view-obstruction ray interpretation (center), and prime-count physical-lift fibre structure at <i>p</i> = 7 (right).</sub>
</p>

---

## Public Lean 4 formalizations (`lean_sota/`, Lean `v4.36.0`)

Every Lean 4 module in `lean_sota/` compiles under `leanprover/lean4:v4.36.0` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Directory | Vector | Scope | Highlights |
|---|---|---|---|
| [`lean_sota/LRC89_core/`](./lean_sota/LRC89_core/) | II, X | Full | `LaneFarkasVM` (pure-kernel `Init`-only VM for `LRC(0..9)`), `Tight89`, `KZBasis` ($4 \le k \le 16$); unpack `LRC89_segments.tar.gz` from the Release assets for all 1,124 segment modules |
| [`lean_sota/AtlasPublic/FractionalBarrier/`](./lean_sota/AtlasPublic/FractionalBarrier/) | I | Full | Exact hitting-set LP optimum $\Lambda(1/(k+1)) = (k+1)/2$ for all $k \ge 1$ |
| [`lean_sota/AtlasPublic/WeightedLRC/`](./lean_sota/AtlasPublic/WeightedLRC/) | I | Full | Refutation of weighted Conjecture W on $V = (1, 2, 3)$ |
| [`lean_sota/AtlasPublic/Pyramid/`](./lean_sota/AtlasPublic/Pyramid/) | I | Full | Rational pyramid lonely-time lower bound |
| [`lean_sota/eleven_cases/`](./lean_sota/eleven_cases/) | I | Full | 45-module Lean 4 proof of the 6-speed blocker theorem ($> 7/24$) |
| [`lean_sota/AtlasPublic/UniformClearance/`](./lean_sota/AtlasPublic/UniformClearance/) | III, IX | Core | Deductive core for $\mathrm{ML}(V) > 0.505/k$, $G_{1/(2k)} > 1/240$, and planar $k\varepsilon > 0.505$ |
| [`lean_sota/AtlasPublic/LinearHeight/`](./lean_sota/AtlasPublic/LinearHeight/) | IV | Full/Core | `DisjointClocks.lean`: full proof of $\max V \le 9k/5$ ($74 \le k \le 1{,}100{,}000$) and $7(k+1)/5$ core |
| [`lean_sota/DeletionLRC/`](./lean_sota/DeletionLRC/) | V | Full | Complete Lean 4 resolution of Zhang's Open Question 8.4 |
| [`lean_sota/AtlasPublic/DeletionSpacing/`](./lean_sota/AtlasPublic/DeletionSpacing/) | V | Core | `LogStar.lean`: sharp $r \le \log^* N + O(1)$ tight-deletion spacing |
| [`lean_sota/AtlasPublic/Composition/`](./lean_sota/AtlasPublic/Composition/) | VI | Full | `CosetTower.lean`: modular coset, valuation, and scale-separated infinite towers |
| [`lean_sota/PhysicalLifts/`](./lean_sota/PhysicalLifts/) | VII | Full | 36-theorem prime-count physical lift library (`p = 1,000,003` deletion, critical splits) |
| [`lean_sota/LRCFamily/`](./lean_sota/LRCFamily/) | VII | Full | Private-column divisor identity `own(k)` (OEIS `A137702`) |
| [`lean_sota/ShiftedPhasedWindows/`](./lean_sota/ShiftedPhasedWindows/) | VIII | Full | All 7 rules `FC(r)`, `E(5)..E(835)`, and general-$N$ `CombinationTheorem.lean` (`scheme81` slope `101/15259`) |

## Quick reproduction

Verify all four shifted-LRC theorems (`S1` exact $b_6 \dots b_{25}$ including $b_{22} = 13$, `S2` four-rule $2.03\times$ Poliakova packing, `S3` effective all-$k \ge 2$ lower bound, `S4` every-start $c < 1/2$ simultaneous observers) on a single CPU thread:

```bash
python3 repro/shifted_push/s1_blocking_table/verify_s1.py
python3 repro/shifted_push/s2_poliakova_slope/verify_s2.py
python3 repro/shifted_push/s3_universal_lower/verify_s3.py
python3 repro/shifted_push/s4_shared_clearance/verify_s4.py
```

## Related prior Lean 4 formalizations

In addition to the literature cited in the manuscript, two earlier public Lean 4 releases by Vico Bonfioli directly overlap with bounded-speed and fixed-count results in this archive:
- **[`ElVec1o/lonely-runner-covering`](https://github.com/ElVec1o/lonely-runner-covering):** v1.0.0 (17 Oct 2026, [doi:10.5281/zenodo.23435305](https://doi.org/10.5281/zenodo.23435305)) formalized Theorem D (`dense_floor_of_prime`, `Delta2DenseWindow.lean`), proving $\mathrm{ML}(V) \ge 1/(m+1)$ for any $m$-subset of $[1, 2m]$ whenever $2m + 1$ is prime—predating `hasLR_of_two_mul_add_one_prime` in `BoundedLRC.lean` (29 Nov 2026). Version v1.1.0 (9 Nov 2026, [doi:10.5281/zenodo.24088074](https://doi.org/10.5281/zenodo.24088074)) also provides a Lean-verified table proving the $[1, 2m]$ bound for every $2 \le m \le 126$ (composite $2m + 1$ included), predating our `[1, 2N]` verification for $m \le 126$.
- **[`ElVec1o/lonely-runner-eight-and-nine-runners`](https://github.com/ElVec1o/lonely-runner-eight-and-nine-runners)** ([doi:10.5281/zenodo.24359604](https://doi.org/10.5281/zenodo.24359604)): independent Lean 4 kernel proofs for $8$ and $9$ runners ($k = 7, 8$).

## Citation

For the v5.0.0 paper use [its version DOI](https://doi.org/10.5281/zenodo.25771794).

```bibtex
@misc{silver2026equality,
  author       = {Silver, David H.},
  title        = {Lonely runners at equality and with shifted starts},
  year         = {2026},
  version      = {5.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25771794}
}
```

See [`CITATION.cff`](./CITATION.cff). If you cite the panoramic survey, barriers, or Lean 4 libraries, please cite:

```bibtex
@misc{silver2026subproblems,
  author       = {Silver, David H.},
  title        = {Subproblems, machinery, barriers, and new bounds across the lonely runner conjecture},
  year         = {2026},
  doi          = {10.5281/zenodo.25305946},
  howpublished = {Zenodo and GitHub archive, \url{https://doi.org/10.5281/zenodo.25305946}}
}
```
