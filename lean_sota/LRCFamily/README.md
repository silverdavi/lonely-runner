# LRCFamily: Lean 4 + Mathlib formalization of LRC family statements

Lean `v4.36.0`, Mathlib at the matching tag. Build: `lake build` (after `lake exe cache get`).
Follows the "fix the target statement first" lesson of
[`ALPOGE_PLAYBOOK.md`](../../2026-12-10_overnight_families/ALPOGE_PLAYBOOK.md).

## Status (2026-12-11, updated after the general-row pass)

`lake build` succeeds with no `sorry`. Every theorem below depends only on
`propext`, `Classical.choice`, `Quot.sound` (`#print axioms`).

| File | Content | Status |
|---|---|---|
| `Statement.lean` | `distZ`, `LonelyRunnerFor`, `LonelyRunner k`, `LonelyRunnerConjecture`, family targets (`2k+1` prime, `k+1` prime), `LonelyRunnerHeight`, `TaoTwoK`, statements of Theorems A, B(i), C | definitions |
| `GridReduction.lean` | `lonelyRunnerFor_iff_grid`: a roster is lonely iff some rational clock `c/m` works (integer test `GridGood`) | **proved** |
| `TheoremA.lean` | `theoremA`: `2k+1` prime ⇒ every `k`-subset of `[1,2k]` has a lonely time; `lonelyRunnerHeight_two_k` | **proved** |
| `OwnFormula.lean` | `Private`, `own k j` for the roster `{1..k}` at clocks `λ/q²`; `blocks_iff_not_gridGood` (real ⇔ integer); `decide` checks for `q ≤ 31` | **proved** |
| `OwnFormulaProof.lean` | `Own.own_formula`: for `q = 2k+1` prime, `own(k) = #{d≥3 : d ∣ k+1} + #{d≥3 : d ∣ 3k+1}` (Theorem 2 of `OWN_DIVISOR_FORMULA.md`) | **proved** |
| `OwnGeneral.lean` | `Crit k j y` (conditions (a), (b), (c)); `rowFreeJ_iff_crit`; `private_iff`: a unit clock `l` is private to row `j` iff `j l ≡ ± y (mod q²)` with `1 ≤ y ≤ 4k`, `q ∤ y`, `Crit k j y` (Theorem 1 of `OWN_DIVISOR_FORMULA.md`, every row `1 ≤ j ≤ k`) | **proved** |
| `OwnRows.lean` | `ownSet_eq_J` (private columns are `± y/j mod q`); `ownSet_theorem3`, `own_theorem3`: `own(j) = #{± n/i mod q : (n, i) ∈ T3 k j}` (Theorem 3) | **proved** |
| `OwnGeTwo.lean` | `one_two_mem_ownSet`: columns `±1` and `±2` are private to every row `j`; `own_ge_two`: `own(j) ≥ 2` (Theorem 4). All primes `q = 2k+1 ≥ 5`, uniform proof, no `decide` and no small-prime table | **proved** |
| `ConjADeletion.lean` | `BlockedBy`, `deadCols`, `F`, `UnitRoster`, `ConjectureA` (statement, open); `conjA_delRoster`: `F(c·({1..k}∖{j})) ≤ m − 1`, `m = k − 1` (Corollary 4.1); `dirichlet_grid`; `F_delRoster_one`: `F({1..k}∖{j}) = k − own(j)`; `s1b`, `own_k_ge_two_direct` (Proposition S1-B of `TOY_CONCEPTUAL.md`) | **proved** |

Theorems B(i) and C are stated only. Not formalized: Theorem 4′ of `OWN_DIVISOR_FORMULA.md`
(`own(1) = k`, `own(j) ≥ 3` for `j < k` with two exceptions), and the equality
`F(c·({1..k}∖{j})) = k − own(j)` for `c ≠ 1` (only `≤ k − 2` is proved for general `c`).

### Referee notes on `OWN_DIVISOR_FORMULA.md` (found while formalizing)

* Theorem 4, rows `j ≤ k/2` (Lemma 6): the paper proof uses an inclusion–exclusion bound for
  `k ≥ 1000` and a script plus the brute-force table for `k ≤ 1500`. The Lean proof does not use
  it. For `2j ≤ k` the values `y = q + j` and `y = q + 2j` are private (`i₀ = q − 3j` if `3j > k`;
  if `3j ≤ k`, condition (c) holds for every `i ≤ k`). For `2j > k` the values `y = q − j` and
  `y = q − 2j` are private (`i₀ = q − 2j`), which also covers `j = k`. The columns are `±1`, `±2`.
  So Theorem 4 holds for all primes `q ≥ 5` with no computation, and with the two columns named.
* Theorem 1, case `iy − jw = Q`: "the class does not contain `j`, because `Q ≢ 0 mod j`" is false
  for `j = 1`. The conclusion still holds for `k ≥ 2`, because `i₀ = k ≠ 1`. The Lean proof
  treats `j = 1` separately (`crit_of_rowFreeJ`).
* Theorem 1 (b): "`2y > T`" is `y ≥ q`; "equivalently `y ≥ q+1`" uses `q ∤ y`. `Crit` states
  `y > 2k`, and `T3` states `M/i ≥ q+1`; the two agree on unit clocks.
* No error was found in the statements of Theorems 1, 3, 4 or Corollary 4.1.
