# `PhysicalLifts` — Lean 4 Formalization (`v4.36.0`)

Standalone Lean 4 (`leanprover/lean4:v4.36.0`) formalization for *"Physical lifts, opposite transitions, and unrestricted near-half layers in the lonely runner problem"*, pinned to Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`).

- **Zero `sorry` / `admit`**
- **Zero custom `axiom` declarations**
- **Zero `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`)**
- Reuses `LonelyRunner/Defs.lean` (`dist1`, `HasLR`, `LRC`, `HypH`) verbatim from the companion `K ≤ 17` Lean 4 archive.

## Module Layout

| File | Description |
|---|---|
| `LonelyRunner/Defs.lean` | Core circular distance `dist1` and `LRC` definitions (reused verbatim from the companion `K ≤ 17` Lean 4 archive). |
| `PhysicalLifts/Fibers.lean` | Physical `N`-sheeted lifts `liftTime`, base invariance of upper multiples (`dist1_upper_lift`), Haar `N`-sheet disintegration (`integral_fiber_sum`), universal `3`-sheet closed-arc bound (`fiber_bad_closed_card_le_three`), and exact `2`-sheet open-arc count (`fiber_bad_open_card_eq_two`). |
| `PhysicalLifts/OppositeTransitions.lean` | Transition balance, pointwise `R ≤ |R - P| + R * P`, shared-root exclusion across windings (`shared_root_leaving_mul_entering_eq_zero`), symmetric decreasing `Q`-grid quadrature (`symm_antitone_grid_sum_le`), `4 / N^2` GCD cancellation (`opposite_transition_gcd_cancellation`), Cauchy–Schwarz return, and contradiction engine. |
| `PhysicalLifts/LocalizedHalfRadius.lean` | `HypGreenWalkerBox`, unconditional zero-sheet host clearance (`single_sheet_clears_whole_host`), million-runner certificate (`million_runner_whole_host_witness`), **unconditional sharp converse of Theorem 1.2(b)** (`no_common_time_below_floor_omissions`), and Theorem 1.2(b) deduction (`whole_host_with_uppers_of_localized`). |
| `PhysicalLifts/EligibleDeletions.lean` | Exact Lebesgue bad-arc bounds on `[0, 1)`, private singleton projection (`singleton_blocker_projected_base_ge`), **unconditional effective Theorem 1.3(b)** (`eligible_deletions_triple_pool`) and `p = 1,000,003` corollary (`million_runner_triple_pool_corollary`), and conditional Theorem 1.3(a) (`eligible_deletions_general_pool_conditional` on `HypOrderTwoMultiplicity`). |
| `PhysicalLifts/NearHalfLayers.lean` | Unit fiber-sum identity, `D₀^2` bounded-ratio partner bound (`bounded_ratio_partners_card_le`), annulus measure bound, **unconditional fiber-to-physical lifting and radius inflation** (`physical_clearance_of_fiber_quantile_and_upper_base`), **Theorem 1.1(a) & prime critical-split corollary**, `HypBondarenkoSeipGcd`, **Theorem 1.1(b)**, and unconditional semiprime/`lpf(N) ≥ N^ε` GCD check (`gcd_le_pow_one_sub_of_minFac_ge`). |
| `AxiomAudit.lean` | `#print axioms` audit across all 36 exported theorems. |

## Clean Build Instructions

### Option A: Standard standalone Lake checkout (with network access for Mathlib cache)
```sh
cd paper_physical_lifts_2026-12-02/lean
lake exe cache get
lake build
lean AxiomAudit.lean
```

### Option B: Clean offline build & axiom audit against a local pre-built Mathlib `v4.36.0`
```sh
cd paper_physical_lifts_2026-12-02/lean
./check_lean.sh --clean --mathlib /path/to/mathlib-v4.36.0-project
```
