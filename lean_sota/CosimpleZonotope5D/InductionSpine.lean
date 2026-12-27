import CosimpleZonotope5D.CountingReduction
import CosimpleZonotope5D.LargeVolumeLift

/-!
# Master induction spine for dimension-5 cosimple lattice zonotopes

Combines:
* `SixColumn.lean` (`n = 6` strong list, 100% Lean FULL)
* `Grouping.lean` (deletion & signed grouping preserving `K`, `Λ`, and `normVol`, 100% Lean FULL)
* `Gale.lean` (Gale rows and singleton reduction, 100% Lean FULL)
* `CountingReduction.lean` (`n ≥ 11` unconditional reduction, 100% Lean FULL)
* `LargeVolumeLift.lean` (`1 + 2 δ` lift and `S ≥ 7776 → 4/3` threshold, 100% Lean FULL)

Exports:
* `card_ge_6_of_spanning_cosimple` (100% Lean FULL, unconditional)
* `reduce_to_le_10` (100% Lean FULL, unconditional reduction from arbitrary `n` to `6 ≤ m ≤ 10`)
* `reduce_to_le_7_of_le_7775` (reduces arbitrary `n` with `S ≤ 7775` to `m ∈ {6, 7}` given `HigherRankSingletonBase`)
* `unit_containment_le_511` (arbitrary `n`, `S ≤ 511` unit containment given `SevenColUnitBase` + `HigherRankSingletonBase`)
* `four_thirds_dilation_all_n` (arbitrary `n`, unrestricted `S` `4/3`-dilation containment given
  `SevenColFourThirdsBase` + `HigherRankSingletonBase` + `MinkowskiTwoSingletonLiftBase`)
-/

namespace CosimpleZonotope5D

/-! ### Unconditional lower bound `n ≥ 6` -/

/-- Every spanning cosimple list in `ℤ^5` has at least 6 columns. -/
theorem card_ge_6_of_spanning_cosimple {n : ℕ} {U : Fin n → Fin 5 → ℤ}
    (hspan : Spanning U) (hcos : Cosimple U) : 6 ≤ n := by
  have hker := finrank_ker_evalMap hspan
  obtain ⟨lam, hsum, hne, _⟩ := hcos
  by_contra hlt
  push Not at hlt
  have hn5 : n = 5 := by omega
  have hdim0 : Module.finrank ℝ (LinearMap.ker (evalMap U)) = 0 := by omega
  have hker_bot : LinearMap.ker (evalMap U) = ⊥ := Submodule.finrank_eq_zero.mp hdim0
  have hmem : lam ∈ LinearMap.ker (evalMap U) := hsum
  rw [hker_bot, Submodule.mem_bot] at hmem
  have h0 : lam ⟨0, by omega⟩ = 0 := congrFun hmem ⟨0, by omega⟩
  exact hne ⟨0, by omega⟩ h0

/-! ### Unconditional reduction from arbitrary `n` to `6 ≤ m ≤ 10` -/

/-- **Unconditional column reduction (`n → m ∈ [6, 10]`)** (100% Lean FULL, zero external hypotheses):
every spanning cosimple list `U : Fin n → Fin 5 → ℤ` reduces by deletions and signed groupings
to a spanning cosimple list `V : Fin m → Fin 5 → ℤ` with `6 ≤ m ≤ 10`, `V ⊆ Λ`, `K[V] ⊆ K[U]`,
and `normVol V ≤ normVol U`. -/
theorem reduce_to_le_10 : ∀ (n : ℕ) (U : Fin n → Fin 5 → ℤ),
    Spanning U → Cosimple U →
    ∃ m : ℕ, 6 ≤ m ∧ m ≤ 10 ∧ ∃ V : Fin m → Fin 5 → ℤ,
      Spanning V ∧ Cosimple V ∧ inLatSpan V U ∧
      centeredZonotope V ⊆ centeredZonotope U ∧ normVol V ≤ normVol U := by
  intro n
  induction n with
  | zero =>
    intro U hspan hcos
    have := card_ge_6_of_spanning_cosimple hspan hcos
    omega
  | succ n ih =>
    intro U hspan hcos
    have hge6 := card_ge_6_of_spanning_cosimple hspan hcos
    by_cases hle10 : n + 1 ≤ 10
    · exact ⟨n + 1, hge6, hle10, U, hspan, hcos, inLatSpan_refl U, Set.Subset.rfl, le_rfl⟩
    · have hn10 : 10 ≤ n := by omega
      obtain ⟨R⟩ := validReduction_of_ge_11 hn10 hspan hcos
      obtain ⟨m, hm6, hm10, V, hVspan, hVcos, hVlat, hVcent, hVvol⟩ := ih R.U' R.spanning R.cosimple
      exact ⟨m, hm6, hm10, V, hVspan, hVcos,
        inLatSpan_trans hVlat R.inLat,
        Set.Subset.trans hVcent R.centered_sub,
        le_trans hVvol R.normVol_le⟩

/-! ### Explicit finite computer-assisted base-case predicates -/

/-- Seven-column unit-containment base case (`S ≤ 511`): backed by `geometry/slopes.cpp`
(height sums `≤ 31`: 12,994 profiles, 9,872,365 states, 0 survivors). -/
def SevenColUnitBase : Prop :=
  ∀ U : Fin 7 → Fin 5 → ℤ, Spanning U → Cosimple U → normVol U ≤ 511 →
    ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ centeredZonotope U

/-- Seven-column `4/3`-dilation base case (`S ≤ 7775`): backed by `geometry/shadow.cpp`
+ `geometry/slopes.cpp` (height sums `≤ 124`: 37,991,251 septuples, 8,992 profiles,
64,127,644 states, 0 survivors). -/
def SevenColFourThirdsBase : Prop :=
  ∀ U : Fin 7 → Fin 5 → ℤ, Spanning U → Cosimple U → normVol U ≤ 7775 →
    ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ dilatedCentered (4 / 3 : ℝ) U

/-- Higher-rank (`n ∈ {8, 9, 10}`, Gale ranks `k = 3, 4, 5`) singleton reduction base case
for `S ≤ 7775`: backed by `higher/HEIGHT.md` + `higher/rank.cpp` + `audit_rank.py`
(36,045 checked profiles, 194,129,284 recursive states, 0 survivors). -/
def HigherRankSingletonBase : Prop :=
  ∀ (n : ℕ), (n = 7 ∨ n = 8 ∨ n = 9) →
    ∀ U : Fin (n + 1) → Fin 5 → ℤ, Spanning U → Cosimple U → normVol U ≤ 7775 →
      Nonempty (ValidReduction U)

/-- Minkowski short-vector + two-singleton quotient-lift oracle (`geometry/THEOREM.md`
Section 1–2 + `geometry/TWO.md` / `two.cpp` + `affine.cpp`). -/
def MinkowskiTwoSingletonLiftBase : Prop :=
  ∀ (n : ℕ) (U : Fin n → Fin 5 → ℤ), Spanning U → Cosimple U →
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ^ 5 ≤ (normVol U : ℝ)⁻¹ ∧ Nonempty (ShortVectorLiftData U δ)

/-! ### Reduction to `m ∈ {6, 7}` when `S ≤ 7775` -/

/-- For any `n` and any spanning cosimple `U : Fin n → Fin 5 → ℤ` with `normVol U ≤ 7775`,
assuming `HigherRankSingletonBase`, `U` reduces to `m = 6` or `m = 7` preserving `Spanning`,
`Cosimple`, `inLatSpan`, `centeredZonotope`, and `normVol`. -/
theorem reduce_to_le_7_of_le_7775 (hHigher : HigherRankSingletonBase) :
    ∀ (n : ℕ) (U : Fin n → Fin 5 → ℤ),
      Spanning U → Cosimple U → normVol U ≤ 7775 →
      ∃ m : ℕ, (m = 6 ∨ m = 7) ∧ ∃ V : Fin m → Fin 5 → ℤ,
        Spanning V ∧ Cosimple V ∧ inLatSpan V U ∧
        centeredZonotope V ⊆ centeredZonotope U ∧ normVol V ≤ normVol U := by
  intro n
  induction n with
  | zero =>
    intro U hspan hcos _
    have := card_ge_6_of_spanning_cosimple hspan hcos
    omega
  | succ n ih =>
    intro U hspan hcos hvol
    have hge6 := card_ge_6_of_spanning_cosimple hspan hcos
    by_cases hle7 : n + 1 ≤ 7
    · exact ⟨n + 1, by omega, U, hspan, hcos, inLatSpan_refl U, Set.Subset.rfl, le_rfl⟩
    · have hred : Nonempty (ValidReduction U) := by
        by_cases hn10 : 10 ≤ n
        · exact validReduction_of_ge_11 hn10 hspan hcos
        · exact hHigher n (by omega) U hspan hcos hvol
      obtain ⟨R⟩ := hred
      obtain ⟨m, hm67, V, hVspan, hVcos, hVlat, hVcent, hVvol⟩ :=
        ih R.U' R.spanning R.cosimple (le_trans R.normVol_le hvol)
      exact ⟨m, hm67, V, hVspan, hVcos,
        inLatSpan_trans hVlat R.inLat,
        Set.Subset.trans hVcent R.centered_sub,
        le_trans hVvol R.normVol_le⟩

/-! ### Master Theorem 1: Unit containment for `S ≤ 511` at arbitrary column count `n` -/

/-- **Master Theorem 1 (`S ≤ 511` unit containment for arbitrary `n`)**:
For every `n : ℕ` and every spanning cosimple `U : Fin n → Fin 5 → ℤ` with `normVol U ≤ 511`,
given `SevenColUnitBase` and `HigherRankSingletonBase`, there is a 6-column strong list `W`
in `Λ = U ℤ^n` with `K[W] ⊆ K[U]` and `∃ t, t + Z[W] ⊆ Z[U]`. -/
theorem unit_containment_le_511
    (h7 : SevenColUnitBase) (hHigher : HigherRankSingletonBase)
    {n : ℕ} (U : Fin n → Fin 5 → ℤ)
    (hspan : Spanning U) (hcos : Cosimple U) (hvol : normVol U ≤ 511) :
    ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ centeredZonotope U ∧
      ∃ t : Fin 5 → ℝ, ∀ p ∈ zonotope W, t + p ∈ zonotope U := by
  obtain ⟨m, hm67, V, hVspan, hVcos, hVlat, hVcent, hVvol⟩ :=
    reduce_to_le_7_of_le_7775 hHigher n U hspan hcos (by omega)
  have hW_core : ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ centeredZonotope U := by
    rcases hm67 with rfl | rfl
    · exact ⟨V, six_column_strong V hVspan hVcos, hVlat, hVcent⟩
    · obtain ⟨W, hWstrong, hWlat, hWcent⟩ := h7 V hVspan hVcos (le_trans hVvol hvol)
      exact ⟨W, hWstrong, inLatSpan_trans hWlat hVlat, Set.Subset.trans hWcent hVcent⟩
  obtain ⟨W, hWstrong, hWlat, hWcent⟩ := hW_core
  have htr : ∃ t : Fin 5 → ℝ, ∀ p ∈ zonotope W, t + p ∈ zonotope U := by
    obtain ⟨t, ht⟩ := exists_translate_zonotope_of_centered (ρ := 1) (by norm_num) hWcent
    refine ⟨t, fun p hp => ?_⟩
    obtain ⟨q, hq, hEq⟩ := ht p hp
    rw [← hEq]
    simpa only [one_smul] using hq
  exact ⟨W, hWstrong, hWlat, hWcent, htr⟩

/-! ### Master Theorem 2: `4/3`-dilation containment for ALL `n` and ALL `S` -/

/-- **Master Theorem 2 (`4/3`-dilation containment for arbitrary `n` and arbitrary `S`)**:
For every `n : ℕ` and every spanning cosimple `U : Fin n → Fin 5 → ℤ`, given
`SevenColFourThirdsBase`, `HigherRankSingletonBase`, and `MinkowskiTwoSingletonLiftBase`,
there is a 6-column strong list `W` in `Λ = U ℤ^n` with `K[W] ⊆ (4/3) K[U]` and
`∃ t, t + Z[W] ⊆ (4/3) Z[U]`. -/
theorem four_thirds_dilation_all_n
    (h7 : SevenColFourThirdsBase) (hHigher : HigherRankSingletonBase)
    (hLift : MinkowskiTwoSingletonLiftBase)
    {n : ℕ} (U : Fin n → Fin 5 → ℤ)
    (hspan : Spanning U) (hcos : Cosimple U) :
    ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ dilatedCentered (4 / 3 : ℝ) U ∧
      ∃ t : Fin 5 → ℝ, ∀ p ∈ zonotope W,
        t + p ∈ (fun q => (4 / 3 : ℝ) • q) '' zonotope U := by
  have hW_core : ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ dilatedCentered (4 / 3 : ℝ) U := by
    by_cases hS : 7776 ≤ normVol U
    · -- Large-volume regime `S ≥ 7776`
      obtain ⟨δ, hδ, hpow, ⟨D⟩⟩ := hLift n U hspan hcos
      exact large_volume_four_thirds hS hδ hpow D
    · -- Bounded-volume regime `S ≤ 7775`: reduce to `m ∈ {6, 7}`
      have hvol : normVol U ≤ 7775 := by omega
      obtain ⟨m, hm67, V, hVspan, hVcos, hVlat, hVcent, hVvol⟩ :=
        reduce_to_le_7_of_le_7775 hHigher n U hspan hcos hvol
      rcases hm67 with rfl | rfl
      · refine ⟨V, six_column_strong V hVspan hVcos, hVlat, ?_⟩
        exact Set.Subset.trans hVcent (dilatedCentered_mono_radius (by norm_num) U)
      · obtain ⟨W, hWstrong, hWlat, hWcent⟩ := h7 V hVspan hVcos (le_trans hVvol hvol)
        exact ⟨W, hWstrong, inLatSpan_trans hWlat hVlat,
          Set.Subset.trans hWcent (dilatedCentered_mono_set (by norm_num) hVcent)⟩
  obtain ⟨W, hWstrong, hWlat, hWcent⟩ := hW_core
  obtain ⟨t, ht⟩ := exists_translate_zonotope_of_centered (ρ := 4 / 3) (by norm_num) hWcent
  exact ⟨W, hWstrong, hWlat, hWcent, ⟨t, ht⟩⟩

end CosimpleZonotope5D
