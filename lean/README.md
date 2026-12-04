# Lean 4 formalization (`LonelyRunnerK18`)

Self-contained, zero-`sorry`, zero-`admit`, zero-custom-axiom, zero-`native_decide` Lean 4 formalization (28 `.lean` files) accompanying the 19-runner (`K = 18`) lonely runner conjecture proof and general-$n$ companion theorems.

## Pinned toolchain and Mathlib

- **Lean 4 toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`)
- **Mathlib revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lakefile.toml`, `lake-manifest.json`)
- **Trusted base:** Lean 4 kernel and standard classical axioms `{propext, Classical.choice, Quot.sound}` only (verified by `AxiomAuditK18.lean` and `./check_k18.sh`).

## Module layout

### Core `LonelyRunner` infrastructure (19 modules from `LRC17`)
- `LonelyRunner/Defs.lean`: `dist1`, `HasLonelyRunner`, `LRC`, `IsCounterexample`, `HypH`
- `LonelyRunner/Glue.lean`, `GlueNumerics.lean`: `lrc_of_glue` product-glue criterion
- `LonelyRunner/Shift.lean`, `Search.lean`, `TopSum.lean`, `Criterion.lean`, `Waste.lean`: shifted residue-grid search and covering criteria
- `LonelyRunner/Tight.lean`, `Lemma11.lean`, `ForcedDivisors.lean`, `SmallLRC.lean`: tight pairs, forced lcm divisors, base cases
- `LonelyRunner/CertCheckers.lean`, `BoundedLRC.lean`, `Level1Cover.lean`: certificate checkers, bounded-velocity and level-1 covering
- `LonelyRunner/UpTo15/TightPrime.lean`, `UpTo15/Level1Bridge.lean`: `F_p` polynomial method (`tight_of_succ_prime`) and level-1 bridges
- `LonelyRunner/ProductionNumerics.lean`, `ProductionRoutes.lean`: exact rational `exp(1)` certificate engine (`log_bound_of_cert_sub`) and tree/census route bridges

### New modules for `K = 18` and general structural results (7 modules + umbrella + audit)
1. **`LonelyRunner/K18Numerics.lean`** (Theorem 1.1(a) and `K = 18` logarithmic bounds):
   - `D18`, `lcm_Icc_2_19`, `forced_lcm_dvd_prod_18`
   - `tight_18_325`, `tight_18_343` (unconditional via `F_19` polynomial method)
   - `P18_I_L5` (102 primes), `P18_I_L4b` (100 primes), `P18_II_L1` (101 primes), `mem_P18_I_L5_iff`, and kernel-checked bounds `numeric18_I_L5` (`> 609.3`), `numeric18_I_L4b` (`> 609.3`), `numeric18_II_L1` (`> 606.3`).
2. **`LonelyRunner/LedgerK18.lean`** (close-out ledger inequality and single-prime drop variants):
   - `P18_ledger` (the exact 102-prime list), `numeric18_ledger` (`> 609.3`), `lrc18_of_arrows_ledger`, `numeric18_no31`, `numeric18_drop_one`, `numeric18_drop_one_le397`.
3. **`LonelyRunner/K18Sieve.lean`** (Lemma 3.1 and Theorem 1.1(b)-(c)):
   - `pdd_exponent_bound` (squarefree-cofactor prime divisibility gain)
   - `prime_dvd_of_hybrid_route_18`, `prime_dvd_of_hybrid_route_18_s17`, `prime_dvd_of_pure_tree_route_18`
   - `lrc18_of_sieve_and_routes` (`LRC 18` reduction spine).
4. **`LonelyRunner/DyadicHorn.lean`** (Proposition 2.5):
   - `dyadic_horn_iff` (exact characterization of `ZMod (2 * q)` blocking via folded-class coverage, nonempty even lift, and Horn implication)
   - `card_periodicHornWords_eq_trace` and `q37_horn_traces` (kernel verification via `decide +kernel` at `K = 18, q = 37` of traces `(2, 2, 5, 29, 77, 16157)`, `16156` words/subsets, and `905` Burnside orbits).
5. **`LonelyRunner/PrimeTwoLayer.lean`** (Lemmas 4.1-4.2 and Theorem 1.3(a)):
   - `killSet_card_le_two`, `descent_light_layer`, `lrc_pred_prime_iff_heavyPairs` (prime-denominator two-layer equivalence without smaller-`K` induction).
6. **`LonelyRunner/DyadicCriticalSplit.lean`** (Lemmas 4.4-4.7 and Theorem 1.3(b)-(c)):
   - `dyadic_partition_of_no_witness`, `parity_obstruction_dyadic` (via commuting `Z`-valued normal operators and `F_2`-Frobenius squaring), `vandermonde_odd_moment`, `exists_odd_nonres_lt_H`, `exists_odd_nonres_lt_half_H`
   - `dyadic_critical_odd_mod4_eq_3`, `dyadic_critical_odd_of_moments`, `checkOddMomentsPrime_of_prime_le_5000`, `dyadic_critical_odd_le_5000` (all 667 primes `5 <= p <= 5000` checked in kernel)
   - `dyadic_critical_mixed_ge_19` (`p = 3 (mod 4)`, `p >= 19`, `4` does not divide `w`), `p7_grid_blocked`, `p11_grid_blocked`.
7. **`LonelyRunner/BoundedBeyond2K.lean`** (Lemmas 5.1-5.2 and Theorem 1.4(a)-(c)):
   - `bad_perturbed_iff`, `bad_singleton_shift`
   - `hasLR_of_prime_offset`, `hasLR_of_two_mul_add_three_prime`, `hasLR_punctured_triple_box`.
8. **`LonelyRunnerK18.lean`** and **`AxiomAuditK18.lean`**:
   - Root umbrella module and automated `#check` / `#print axioms` audit across all crosswalk declarations.

## Replay instructions

```sh
lake exe cache get
lake build
```

Or run the standalone build and axiom audit script against a pre-built Mathlib (`fc4f59e5`) checkout:

```sh
MATHLIB_PROJECT=/path/to/mathlib_project ./check_k18.sh
```

SHA-256 digests of all 28 `.lean` files are recorded in `LEAN_SHA256SUMS.txt`.
