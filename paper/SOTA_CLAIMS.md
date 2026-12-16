# Claim

## Central thesis and results

Across sixty years of research on the lonely runner conjecture $\mathrm{LRC}(k)$ ($\mathrm{ML}(V) \ge 1/(k+1)$ for all $k$-element sets $V \subset \mathbb{Z}_{>0}$), partial progress has separated into ten subproblem vectors determined by six quantifier axes (runner count, gap threshold versus positive measure, speed domain, starting phases, observer and trajectory-edit models, and worst-case versus random inputs). Changing one quantifier alters the extremal obstruction and invalidates neighboring proof techniques.

For each of the ten vectors (\S2--\S11), this manuscript pairs new positive theorems and explicit refutations with a proved method barrier demonstrating why that vector's machinery cannot resolve general $\mathrm{LRC}(k)$:

1. **Universal lower bounds and coprime sets (\S4, Theorems 4.1--4.2):**
   - Four-rung uniform clearance ladder above $0.500/k$: $\mathrm{ML}(V) > 101/(200k) = 0.505/k$ and $G_{1/(2k)}(V) > 1/240$ for all $k \ge 2$ (`UniformClearance/` Lean 4 deductive core); $\mathrm{ML}(V) > 257/(500k) = 0.514/k$ and $G_{1/(2k)}(V) > 0.007$ for all $k \ge 2$ ($\mathrm{ML}(V) > 0.514/(k+1)$ for all $k \ge 1$, computer-assisted proof with nine exact rational checkers); effective $\mathrm{ML}(V) > 0.53605/k$ for $k \ge 10^{10^{38}}$; and asymptotic $G_{0.561/k}(V) \ge \varepsilon$ for $k \ge k_0$ via $24$-bin nearest-angle pricing, which hits a method ceiling near $\sim 0.56/k$.
   - Single-exponential rational-box measure floor $G_{1/(2k)}(V) \ge \exp(-10^{66})$ (refined to $\exp(-10^{35})$) for all $k \ge 2$, and refutation of Hu and Jing's Conjecture Y by a factor exceeding $18$ at $n = 864$ ($\Phi < 1/905$).
   - Elementary Parseval-spillover bounds for pairwise-coprime sets ($G_{1/(2k)}(V) > 1/127$, beating Rosenfeld's $2/(3k)$ for $4 \nmid v$, $k \ge 10^{26}$, or $\deg_V(p) = o(\log k)$) and multiplicative Sidon $B_2^\times$ sets ($\theta < 1/\sqrt{2}$ and order-$5$ $\theta_* \approx 1.3725$), paired with an explicit $n = 459$ Pocklington-prime witness capping chained modular peeling below $3/(5n)$.
2. **Relaxations, fixed counts, bounded boxes, outliers, additive towers, prime lifts, shifted phases, analogues, and formalization (\S2--\S3, \S5--\S11):**
   - Lean 4 fractional hitting-set LP barrier $\Lambda(1/(k+1)) = (k+1)/2$, refutation of all order-$J \le 22$ Bonferroni relaxations, Lean 4 weighted LRC refutation on $(1,2,3)$, $45$-module Lean 4 six-speed blocker theorem, and $1$-speed extension gap $A(V) = 2/17 > 1/9$ (\S2).
   - Fixed-count verification through $k \le 18$ ($19$ runners), pure-kernel Lean 4 proofs for $k \le 9$ and rational KZ covolumes for $4 \le k \le 16$, complete all-prime classifications of $\mathrm{GOOD}(4,p)$ through $\mathrm{GOOD}(7,p)$, reverse-Minkowski superflag crossover $k^* = 45$, and the $0.70$--$0.77$ OOM/$k$ prime-sieve slope barrier (\S3).
   - Exact $[1, 2N]$ clearance for $2 \le N \le 12{,}735$ and prime $2N+c$ ($c \le 35$), explicit all-$k$ curve $2k - 20 - (2k+1)/(25\ln^2 k)$, Lean 4 $9k/5$ up to $k = 1.1\times 10^6$, $\le 4$ hole runs, and the $C = 2$ universal $(k+1)$-atom window-measure death barrier (\S5).
   - Lean 4 resolution of Zhang's Open Question 8.4 (`DeletionLRC.lean`), unbounded outliers $A_7$ (all $k$) and $A_8$ ($k \ge 153$), $35{,}960$ four-hole deletions, sharp $r \le \log^* N + O(1)$ tight spacing, Facet-Contact Conjecture O.3 for $29r \le N$, and $\omega^3 + 1$ core spectrum (\S6).
   - $\mathbb{Q}$-incommensurate real clearance for $|V+V| \le 3k+1$ (all $k$) and every incommensurate real set of $k \le 19$ speeds, $\le 9$ doubling chains (all $k$), $125$-stage compositional towers reaching lacunarity $1 + o(1)$, and the exact mixed Gumbel limit law at $H \asymp k^{5/3}/(\log k)^4$ (\S7).
   - $36$-theorem Lean 4 `PhysicalLifts` package past the prime-$p$ half-split, one-upper rosters up to $1.99p$, exact $503 \times 311$ subboard optimum $21/10582$, and Lean 4 `own(k)` private-column formula (`A137702`) (\S8).
   - Lean 4 phased-window shifted excesses $E(5)\dots E(10)$, $E(95)\ge 1 \dots E(835)\ge 5$, and the general-$N$ combination theorem (`CombinationTheorem.lean`), four-rule periodic capacity-loss slope $\liminf E(k)/k \ge 229971/32520877 \approx 1/141.41$ ($2.03\times$ Poliakova's $1/287$), effective all-$k \ge 2$ universal distinct-speed shifted lower bounds $> \frac{1}{2k} + \frac{1}{4k^2}$ and $> \frac{1}{2k} + c_1 k^{-9/5}(\log k)^{1/5}$, complete exact shifted blocking numbers $b_6 \dots b_{25}$ (settling $b_{22} = 13$, budget $11/21 = 52.38\% > 50\%$), prime/Mersenne hosts surviving $>50\%$ real edits up to $N = 2^{19936}$, and sharp every-start $\lfloor c\log N\rfloor$ ($c < 1/2$) simultaneous observers (\S9).
   - Homogeneous planar $k$-band covering $k\varepsilon > 0.505$ (Lean 4) and $k\varepsilon > 0.514$, mixed-threshold Lemma TL (\S10), and synthesis of $16$ zero-`sorry`, zero-`native_decide` Lean 4 formalizations (\S11).

## Abstract (source of truth)

`paper_source/sections/00_abstract.tex`

## Figure and table slate (in citation order)

1. `Figure 1` (`figures/f1_problem_and_barrier_map.pdf`): Full-page architectural map of $\mathrm{LRC}(k)$, its seven classical equivalences, six quantifier axes, ten subproblem vectors, cross-vector proof inheritance, and proved method-barrier horizon.
2. `Table 1` (`paper_source/tables/tab_taxonomy.tex`): Six orthogonal quantifier axes and neighboring-machinery invalidation across lonely runner subproblems.
3. `Table 2` (`paper_source/tables/tab_vectors_summary.tex`): Pre-paper baselines, new positive theorems, and new refutations across the ten vectors.
4. `Table 3` (`paper_source/tables/tab_barriers.tex`): Proved method barriers blocking each vector's machinery from general $\mathrm{LRC}(k)$.
5. `Figure 2` (`figures/f2_subproblem_frontiers.pdf`): Normalized clearance constants $k \cdot \mathrm{ML}(V)$ (Panel **a**) and verified bounded-height ratios $\max V / k$ across $k = 1\dots 10^7$ (Panel **b**).
6. `Table 4` (`paper_source/tables/tab_clearance_ladder.tex`): Decimal-aligned universal and multiplicatively structured lower-bound ladder for $k \cdot \mathrm{ML}(V)$ and half-radius measure $G_{1/(2k)}(V)$.
7. `Figure 3` (`figures/f3_common_vs_shifted_k5.pdf`): Exact forbidden-arc and loneliness-profile divergence on $V = \{1,2,3,4,5\}$ between common start ($\mathrm{ML} = 1/6$) and Blanco--Criado--Santos shifted start ($\gamma^{\mathrm{sh}} = 15/94 < 1/6$), paired with the $b_6 = 3$ signed tiling.
8. `Figure 4` (`figures/f4_shifted_and_edit_regimes.pdf`): Shifted capacity loss $E(k)$ reaching $2.03\times$ Poliakova and all-$k$ lower floor (Panel **a**), alongside complete exact trajectory-replacement percentages $(b_N - 2)/(N - 1)$ across $6 \le N \le 25$ and $>50\%$ edit-tolerant hosts (Panel **b**).
9. `Table 5` (`paper_source/tables/tab_shifted_sota.tex`): Phased-window capacity-loss schemes vs. Poliakova (Panel A) and complete exact signed blocking numbers $b_6 \dots b_{25}$ (Panel B).
10. `Table 6` (`paper_source/tables/tab_lean_public.tex`): Public zero-`sorry`, zero-`native_decide` Lean 4 packages separated into unconditional kernel proofs (`Full`) and formal deductive cores (`Core`).

## What this paper does not show

The general lonely runner conjecture $\mathrm{ML}(V) \ge 1/(k+1)$ remains open for arbitrary unstructured integer sets of $k \ge 20$ moving speeds above height $2k$. Within the uniform clearance ladder (\S4), Rung 1 ($0.505/k$) has a Lean 4 deductive core parameterized by $k = 2$ and $k \ge 3$ pair-valuation outputs, Rung 2 ($0.514/k$, all $k \ge 2$) and Rung 3 ($0.53605/k$, $k \ge 10^{10^{38}}$) are computer-assisted proofs verified by exact rational Python checkers without Lean formalization, and Rung 4 ($0.561/k$, $k \ge k_0$) is an ineffective asymptotic computer-assisted bound checked across $5{,}825{,}637$ binary-quadratic segments.
