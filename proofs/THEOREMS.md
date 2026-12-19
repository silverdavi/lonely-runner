# Mathematical statements and proof overview

Let $n \ge 1$ and let $V = \{v_1, \dots, v_n\}$ be a set of $n$ distinct positive integer speeds. Write $\lVert x \rVert$ for the distance from $x \in \mathbb{R}$ to the nearest integer, and define

```math
\mathrm{ML}(V) = \max_{t \in \mathbb{R}} \min_{v \in V} \lVert t v \rVert, \qquad \lVert x \rVert = \min_{z \in \mathbb{Z}} \lvert x - z \rvert.
```

The lonely runner conjecture $\mathrm{LRC}(n)$ asserts $\mathrm{ML}(V) \ge 1/(n+1)$ for every $n$-element set $V$ of positive integers. A set $V$ is *tight* if $\mathrm{ML}(V) = 1/(n+1)$.

## 1. Small cases ($n \le 4$) in Lean 4

- **Theorem (`SmallLRC.lean`, `LRC4.lean`):** $\mathrm{LRC}(n)$ holds unconditionally for $n \in \{0, 1, 2, 3, 4\}$ (`lrc_zero`, `lrc_one`, `lrc_two`, `lrc_three`, `lrc_four`, `hypH_four`, `hypH_five`).

## 2. Prime-sieve framework for $n = 16, 17$ (17 and 18 runners)

Suppose $v = (v_1, \dots, v_K)$ is a primitive counterexample ($\gcd(v_1, \dots, v_K) = 1$) to $\mathrm{LRC}(K)$ assuming $\mathrm{LRC}(m)$ for all $m < K$. The contradiction combines three inputs:

1. **Product upper bound:** $\log \prod_{i=1}^K v_i < B_K$, obtained from Korkine–Zolotarev reduced flag bases (`FlagGeometry.lean`), relation-space cell classification, kernel-torus emptiness certificates, subspace rounding (`TorusPoints.lean`, `NearestPlane.lean`), and staged `PB`-to-`PD` and $R^{++}$ closure (`StagedBounds.lean`, `RppBound.lean`).
   - At $K = 16$: $B_{16} = 487.82$ (scenario bound $468.663097$).
   - At $K = 17$: $B_{17} = 561.98$ (scenario bound $551.074377$).
2. **Forced prime-power divisor:** $D_K \mid \prod_{i=1}^K v_i$, combining unconditional $\mathrm{lcm}(2, \dots, K+1) \mid \prod v_i$ with hypothesis-free leafless $2$-adic and $3$-adic lifting trees:
   - $D_{16} = 2^7 \cdot 3^4 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 = 882{,}161{,}280$.
   - $D_{17} = 2^8 \cdot 3^4 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 = 1{,}764{,}322{,}560$.
3. **Prime divisibility gates:** $q \mid \prod_{i=1}^K v_i$ for every prime $q \in P_K$ via exhaustive level-1 modular cover enumeration and dyadic lifting or weighted-shift closure (`ProductionRoutes.lean`), discharging tight orbits above $Q_0(K)$ ($Q_0(16) = 257$ via the $\mathbb{F}_{17}$ polynomial method in `Lemma11.lean`; $Q_0(17) = 336$ via the interval model and prime-power CRT in `Tight.lean`).
   - At $K = 16$: $P_{16} = \{q \text{ prime} : 257 \le q \le 733\}$ (76 primes, all 76 certified; `numeric16_prod` in `ProductionNumerics.lean`).
   - At $K = 17$: $P_{17} = \{31, 53, 71\} \cup \{q \text{ prime} : 173 \le q \le 719,\; q \ne 181\}$ (91 primes; `numeric17_prod` in `ProductionNumerics.lean`).

```math
\log D_{16} + \sum_{q \in P_{16}} \log q = 487.827736939\dots > 487.82, \qquad \log D_{17} + \sum_{q \in P_{17}} \log q = 561.989374310\dots > 561.98.
```

## 3. Theorems for every $n$

### Theorem A (prime-reflection bounded-speed theorem; Lean 4 core in `BoundedLRC.lean`)
For every $n \ge 1$ and every prime $q$ with $(3n + 4)/2 \le q \le 2n + 1$, every $n$-subset $V \subseteq \{1, \dots, q - 1\}$ satisfies $\mathrm{ML}(V) \ge 1/(n+1)$. Consequently, $\mathrm{LRC}(n)$ holds whenever $\max V \le 1.9n$ for all $n \ge 1$, and no non-trivial subset of $\{1, \dots, q-1\}$ is tight for primes $q \in [(3n+2)/2, 2n+1]$.

*Prior Lean 4 credit:* The special case $q = 2n + 1$ prime (`hasLR_of_two_mul_add_one_prime`) matches Theorem D (`dense_floor_of_prime`) previously formalized and released in Lean 4 by Vico Bonfioli in [`ElVec1o/lonely-runner-covering`](https://github.com/ElVec1o/lonely-runner-covering) v1.0.0 (17 Oct 2026, [doi:10.5281/zenodo.23435305](https://doi.org/10.5281/zenodo.23435305)); v1.1.0 of the same archive (9 Nov 2026, [doi:10.5281/zenodo.24088074](https://doi.org/10.5281/zenodo.24088074)) also includes a Lean-verified table proving the $[1, 2m]$ bound for all $2 \le m \le 126$.

### Theorem B (exact deletion loneliness and Zhang's Question 8.4; Lean 4 in `DeletionLRC.lean`)
1. For every $n \ge 2$ and $n/2 < r \le n$, $\mathrm{ML}([n] \setminus \{r\}) = 1/r$.
2. For every $n \ge 3$ and $1 \le r \le n - 1$, $\mathrm{ML}([n] \setminus \{r\}) > 1/n$, resolving Zhang's Question 8.4 unconditionally.

### Theorem C (arbitrary two-entry modifications)
For every $n \ge 1$, every $1 \le p < q \le n$, and all integers $n < w_1 < w_2$, the set $V = ([n] \setminus \{p, q\}) \cup \{w_1, w_2\}$ satisfies $\mathrm{ML}(V) \ge 1/(n+1)$. Equivalently, every counterexample to $\mathrm{LRC}(n)$ satisfies $|V \setminus [n]| \ge 3$.

### Theorem D (tight two-entry modifications; Zhang's Questions 8.1 and 8.2 for $|R| = 2$)
1. For $n \ge 3$ and $1 \le p \le n/2$, $V = ([n]\setminus\{p,q\}) \cup \{w_1, w_2\}$ is tight if and only if $V \in \{\{2,4,6\}, \{3,6,9\}, \{2,4,6,8\}, \{1,4,5,6,7,11,13\}\}$.
2. For all $n \ge 5$ and $n/2 < p < q \le n$, every tight two-entry modification satisfies $\{w_1, w_2\} = \{m_p p, m_q q\}$ ($m_p, m_q \ge 2$) and $\max V < (1.51 \log(n+1) + 52)(n+1) = O(n \log n)$, resolving Zhang's Question 8.2 for $|R| = |W| = 2$. For all $3 \le n \le 510{,}509$, every tight two-entry modification is either one of the four sporadic sets above or arises from the Goddyn–Wong construction.

### Theorem E (doubling chains and loneliness-gap bounds)
1. For every $n \ge 1$, every $n$-element speed set $V \subset \mathbb{Z}_{>0}$ partitioned into at most three doubling chains $C_i = \{a_i 2^j : 0 \le j < L_i\}$ satisfies $\mathrm{ML}(V) \ge 1/(n+1)$.
2. For any speed set $V$ of size $n$ partitioned into $c \ge 3$ doubling chains, $\mathrm{ML}(V) > 1/(n + c - 15/8)$.
3. For general $V$, explicit sparse-branch refinements of the Hu–Jing framework yield $\mathrm{ML}(V) \ge \sqrt{2}/((1 + \sqrt{\beta_V})2n)$, $\mathrm{ML}(V) \ge 1/(2n_{\mathrm{eff}}(V))$, and $\mathrm{ML}(A \cup 2A \cup 4A) \ge 1.0017/n$.
