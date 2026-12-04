# Theorem catalog and proof overview (`K = 18` and general-$n$ companions)

Let $K \ge 1$ and let $V = \{v_1, \dots, v_K\}$ be a set of $K$ distinct positive integer speeds. Write $\lVert x \rVert = \min_{z \in \mathbb{Z}} \lvert x - z \rvert$ for the distance from $x \in \mathbb{R}$ to the nearest integer, and define

```math
\mathrm{ML}(V) = \max_{t \in \mathbb{R}} \min_{v \in V} \lVert t v \rVert.
```

The lonely runner conjecture $\mathrm{LRC}(K)$ asserts $\mathrm{ML}(V) \ge 1/(K+1)$ for every $K$-element set $V$ of positive integers ($K + 1$ runners on the unit circle, including the stationary runner at speed $0$). Under this indexing, $K = 18$ is the 19-runner case. Cases $1 \le K \le 17$ (up to 18 runners) are established in [Silver (2026)](https://doi.org/10.5281/zenodo.24641893) ([`silverdavi/lonely-runner`](https://github.com/silverdavi/lonely-runner)).

---

## 1. The 19-runner theorem (`K = 18`)

### Theorem 1.1 (Reduction spine for `K = 18`; Lean 4 in `K18Numerics.lean`, `K18Sieve.lean`, `LedgerK18.lean`)

Assume $\mathrm{LRC}(m)$ holds for all $m < 18$ ($\mathrm{HypH}(18)$) and suppose $v = (v_1, \dots, v_{18})$ is a primitive counterexample ($\gcd(v_1, \dots, v_{18}) = 1$) to $\mathrm{LRC}(18)$.

1. **Forced divisibility and tight-orbit threshold (unconditional in Lean 4):** The least common multiple
   $$D_{18} = \mathrm{lcm}(2, \dots, 19) = 2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 = 232{,}792{,}560$$
   divides $\prod_{i=1}^{18} v_i$ (`forced_lcm_dvd_prod_18`). Because $N = 19$ is prime, the $\mathbb{F}_{19}$ polynomial method proves $\mathrm{Tight}_{18}(Q_0)$ for every $Q_0 \ge 325$ (`tight_18_325`, `tight_18_343`), discharging tight orbits above $Q_T = 325$.
2. **Partitioned census-plus-tree prime-gate sufficiency (Theorem H; Lean 4):** For any prime $q \nmid D_{18}$ and split threshold $s_0 \in \{16, 17, 18\}$, if every minimal cover of size $< s_0$ closes in the $q$-adic divisor tree and every cover of size $\ge s_0$ closes in the streamed census checker, then $q \mid \prod_{i=1}^{18} v_i$ (`prime_dvd_of_hybrid_route_18`, `prime_dvd_of_hybrid_route_18_s17`, `prime_dvd_of_pure_tree_route_18`).
3. **Logarithmic closure (unconditional in Lean 4):** Let
   $$\mathcal{Q}_{18} = \{31, 37, 53, 71, 73\} \cup (\{q \text{ prime} : 127 \le q \le 733\} \setminus \{139, 229, 233\})$$
   ($102$ distinct primes, all coprime to $D_{18}$). Then
   $$\log D_{18} + \sum_{q \in \mathcal{Q}_{18}} \log q = 615.2937673939\dots > 609.3$$
   with margin $+5.993767$ nats (`numeric18_ledger`, `numeric18_I_L5`, checked by exact natural-number power comparison via `decide +kernel`). Consequently, if $\log \prod_{i=1}^{18} v_i < 609.3$ and $q \mid \prod_{i=1}^{18} v_i$ for all $q \in \mathcal{Q}_{18}$, then $\mathrm{LRC}(18)$ holds (`lrc18_of_arrows_ledger`, `lrc18_of_sieve_and_routes`).

### Theorem 1.2 (`LRC(18)`, 19 runners; audited `NO GAP`)

For every set of $18$ distinct positive integers $v_1, \dots, v_{18}$, there exists $t \in \mathbb{R}$ with $\lVert t v_i \rVert \ge 1/19$ for all $1 \le i \le 18$. Combined with $K \le 17$ ([Zenodo `10.5281/zenodo.24641893`](https://doi.org/10.5281/zenodo.24641893)), the lonely runner conjecture holds for every count up to $19$ runners.

**Proof summary and certification routes.**
- **Product upper bound ($\log \prod v_i < 609.3$):** Extending the audited prime-free bound chain (Theorem R, Lemma PB, Lemma $R^{++}$, squarefree-cofactor gain Lemma 3.1 `pdd_exponent_bound`, greedy-run basis symmetry Theorem 3.2, and audited low-rank relation-cell determinant caps) to $K = 18$ yields a scenario maximum of $607.814054$ at cell $(5, 7)$, below $B_{18} = 609.3$.
- **Prime divisibility gates ($102 / 102$ certified):** Every prime $q \in \mathcal{Q}_{18}$ is certified by one of six routes (recorded in [`data/k18_primes.tsv`](../data/k18_primes.tsv)):

| Route | Count | Primes | Method |
|---|---:|---|---|
| `tree-pure` | 5 | `31, 37, 53, 71, 73` | Complete $q$-adic divisor tree closes at $s_0 = 18$ |
| `hybrid` | 31 | `[127, 311] \ {139, 229, 233}` | Small covers ($< 17$) closed by trees, size-17/18 covers closed by streamed census and replay checker |
| `gate-clean` | 48 | `379, 397, [419, 733] \ {421, 461, 701, 719}` | Complete sharded level-1 `sbdd4` search, dual-engine `C1V4` cross-check, clean gate (`J` empty) |
| `gate-block` | 10 | `337, 353, 359, 367, 373, 389, 401, 409, 421, 461` | Complete level-1 search plus `BLOCK=1` stages (lift, parallel classify, F1/F2, `TIGHTK`) |
| `gate-block-accel` | 6 | `313, 317, 331, 347, 349, 383` | Same pinned `BLOCK=1` binaries with invocation-only chunk/range parallelism; verified by `ROWSCHECK` and deep `VERIFY_BLOCK` ([`data/accel_packages_sha256.tsv`](../data/accel_packages_sha256.tsv)) |
| `gate-c1v4` | 2 | `701, 719` | Audited `C1V4` row-shard selection fix plus clean gate assembly |

- **Accelerated `BLOCK=1` verification:** For the six largest `BLOCK=1` primes (`313, 317, 331, 347, 349, 383`, up to $8{,}835{,}770{,}270$ `rowsK` at $q = 313$), only invocation parallelism changed while all mathematical binaries remained pinned. Byte-identity was proved on $q = 373$, `VERIFY_BLOCK` passed with zero failures on all six packages, and `ROWSCHECK` passed on all six (`byte-cmp` of the run's own merged `rowsK`/`rowsKm1` against serial `sort -m -u` for `313, 317, 347, 349`; re-derived merge plus run-side chunk counts and independent serial cross-checks for `331, 383`).
- **Trust boundary and standing computational hypothesis (H5):** As at $K = 17$, the formal Lean 4 kernel proofs cover the forced divisor $D_{18}$, the tight-orbit bound $Q_T = 325$, the hybrid route logic, the squarefree-cofactor gain, and the exact 102-prime logarithmic inequality (`0 sorry`, `0 native_decide`, standard axioms only). The per-prime divisibility gates rest on the audited search, tree, census, and `BLOCK=1` pipelines, including the standing computational hypothesis (H5) that the sharded level-1 `sbdd4` cover lists are complete, cross-checked on sampled tasks of every prime against independent `sbdd2` (`C1V4`). The independent final audit verdict is `NO GAP` (frozen evidence manifest SHA-256 `c80a1ec6636f87485ec9f31b1b8587ff7b5928e63e4f9ccf9b61cc76848f8af5`).

---

## 2. Dyadic Horn rule for small primes (`Proposition 2.5`)

### Proposition 2.5 (Lean 4 in `DyadicHorn.lean`)

Let $N = K + 1$ and let $q$ be an odd prime with $N < q < 2N$. For a speed vector on the $q$-unit branch (no speed divisible by $q$), blocking every candidate time on $\frac{1}{2q}\mathbb{Z}$ is equivalent to three simultaneous conditions on the folded residue classes modulo $q$ (`dyadic_horn_iff`):
1. Full folded-class coverage modulo $q$;
2. At least one speed lifts to an even residue modulo $2q$ (`dyadic_horn_not_all_pure_even`);
3. A periodic Horn implication along the doubling orbit on $(\mathbb{Z}/q\mathbb{Z})^\times / \{\pm 1\}$.

**Worked trace at $K = 18, q = 37$:** The transfer matrix traces for the periodic Horn words are $(2, 2, 5, 29, 77, 16157)$, yielding $16{,}156$ valid words and exactly $905$ Burnside orbits under the unit-group action (`card_periodicHornWords_eq_trace`, `q37_horn_traces`, checked unconditionally inside the Lean 4 kernel via `decide +kernel`).

---

## 3. Prime-count two-layer equivalence and dyadic critical-split witnesses (`Theorem 1.3`)

### Theorem 1.3 (Unconditional in Lean 4: `PrimeTwoLayer.lean`, `DyadicCriticalSplit.lean`)

Let $p \ge 5$ be prime and $K = p - 1$ ($p$ total runners).

1. **Two-layer equivalence (`Theorem 1.3(a)`):** Without invoking $\mathrm{LRC}(m)$ for $m < p - 1$, every $p$-adic speed profile that is balanced or has an empty top layer admits an explicit lonely time (`hasLR_pred_prime_of_no_heavy_or_top_empty`). Thus $\mathrm{LRC}(p - 1)$ is equivalent to resolving heavy-layer pairs $V = U \cup pW$ with $p \nmid u$ for $u \in U$ (`lrc_pred_prime_iff_heavyPairs`).
2. **Odd critical split (`Theorem 1.3(b)`):** Let $H = 2^{\lfloor \log_2(p-1) \rfloor}$ be the largest power of $2$ below $p$. For any critical split with $|U| = (p+1)/2$, $|W| \le (p-3)/2$, all $w \in W$ odd, and arbitrary unbounded heights, a lonely time exists on the dyadic grid $\frac{1}{Hp}\mathbb{Z}$ whenever $p \equiv 3 \pmod 4$ (`dyadic_critical_odd_mod4_eq_3`), and for any prime $p$ passing the Vandermonde odd-moment nonvanishing test $C_h(j) \not\equiv 0 \pmod p$ (`dyadic_critical_odd_of_moments`). All $667$ primes $5 \le p \le 5000$ pass this test unconditionally inside the Lean 4 kernel (`dyadic_critical_odd_le_5000`), with first-level histogram $(447, 121, 66, 26, 5, 2)$ over $h \in \{4, 8, 16, 32, 64, 128\}$.
3. **Mixed critical split and sharp onset at $p = 19$ (`Theorem 1.3(c)`):** Allowing even elements in $W$ with $4 \nmid w$ (still with unbounded heights), a witness on $\frac{1}{Hp}\mathbb{Z}$ exists for every prime $p \equiv 3 \pmod 4$ with $p \ge 19$ (`dyadic_critical_mixed_ge_19`). The threshold $p = 19$ is sharp: explicit speed sets at $p = 7$ ($U = \{2, 4, 6, 10\}, W = \{1, 2\}$) and $p = 11$ ($U = \{2, 8, 10, 18, 50, 74\}, W = \{1, 2, 3, 5\}$) block every point of $\frac{1}{Hp}\mathbb{Z}$ (`p7_grid_blocked`, `p11_grid_blocked`), while still admitting off-grid lonely times ($t = 3/8$ and $t = 1/7$).

---

## 4. Crossing the $2K$ barrier via signed-class doubling orbits (`Theorem 1.4`)

### Theorem 1.4 (Unconditional in Lean 4: `BoundedBeyond2K.lean`)

Let $K \ge 1$ and $N = K + 1$.

1. **Crossing $2K$ (`Theorem 1.4(a)`):** Whenever $p = 2K + 3$ is prime, every $K$-subset $V \subseteq [1, 2K + 2]$ satisfies $\mathrm{ML}(V) \ge 1/(K + 1)$ (`hasLR_of_two_mul_add_three_prime`).
2. **Punctured triple-width box (`Theorem 1.4(b)`):** Whenever $p = 2K + 3$ is prime, every $K$-subset $V \subseteq [1, 3K + 2] \setminus \{2K + 3\}$ satisfies $\mathrm{ML}(V) \ge 1/(K + 1)$ (`hasLR_punctured_triple_box`). If $K + 1$ is also prime, the box extends to $[1, 3K + 3] \setminus \{2K + 3\}$ (`hasLR_punctured_triple_box_prime_succ`).
3. **General prime-offset window (`Theorem 1.4(c)`):** Whenever $D = 2N + c$ is prime with $1 \le c \le N/3$ ($N \ge 3$), every $K$-subset $V \subseteq [1, 2N - 2c + 2]$ admits an explicit witness of the form $a/D$ or $a/D + c/(y N D)$ (`hasLR_of_prime_offset`), clearing $1/N$ via signed-class doubling orbits modulo $D$.
