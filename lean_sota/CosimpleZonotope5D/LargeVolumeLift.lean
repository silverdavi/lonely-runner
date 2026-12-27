import CosimpleZonotope5D.SixColumn

/-!
# Large-volume projection-and-lift lemma in dimension 5

Formalizes the algebraic lift step of `geometry/THEOREM.md` (Section 1 & Section 2):

* `strong_lift_from_short_vector`: Given a lattice vector `b ∈ Λ ∩ δ K[U]` (`0 ≤ δ`) and
  a 5-column lifted basis `w : Fin 5 → Fin 5 → ℤ` in `Λ` with `K[w] ⊆ K[U]` and a
  cosimple projected dependence `∑ a_i w_i = c b` (`c ≠ 0`), replacing the max-`|a_j|`
  column `w_{j₀}` by `w_{j₀} ± b` and appending `b` yields a 6-column strong list
  `W : Fin 6 → Fin 5 → ℤ` in `Λ` with `K[W] ⊆ (1 + 2 δ) K[U]`.
* `large_volume_dilation_le_four_thirds`: Whenever `7776 ≤ S` and `0 ≤ δ` satisfies
  `δ^5 ≤ S⁻¹` (i.e. `δ ≤ S^{-1/5}`), we have `δ ≤ 1/6` and `1 + 2 δ ≤ 4/3`.
* `large_volume_four_thirds`: Combines both into `4/3`-dilation containment for `S ≥ 7776`.
-/

open Finset

namespace CosimpleZonotope5D

/-- Data of a short lattice vector `b ∈ Λ ∩ δ K[U]` together with a 5-column lifted basis
`w` whose image modulo `ℝ b` is cosimple with nonzero `b`-coefficient `c`. -/
structure ShortVectorLiftData {n : ℕ} (U : Fin n → Fin 5 → ℤ) (δ : ℝ) where
  b : Fin 5 → ℤ
  b_inLat : b ∈ latSpan U
  b_short : toR b ∈ dilatedCentered δ U
  w : Fin 5 → Fin 5 → ℤ
  w_span : Spanning w
  w_inLat : inLatSpan w U
  w_centered : centeredZonotope w ⊆ centeredZonotope U
  a : Fin 5 → ℝ
  c : ℝ
  hc_ne : c ≠ 0
  ha_ne : ∀ i, a i ≠ 0
  ha_abs : ∀ i j, i ≠ j → |a i| ≠ |a j|
  hdep : ∑ i : Fin 5, a i • toR (w i) = c • toR b

/-- **Algebraic Lift Lemma (`ρ ≤ 1 + 2 δ`)**: from a short vector `b ∈ Λ ∩ δ K[U]` and a
5-column lifted basis `w` with cosimple projected dependence `∑ a_i w_i = c b` (`c ≠ 0`),
construct a 6-column strong list `W` in `Λ` fitting inside `(1 + 2 δ) K[U]`. -/
theorem strong_lift_from_short_vector {n : ℕ} {U : Fin n → Fin 5 → ℤ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (D : ShortVectorLiftData U δ) :
    ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ dilatedCentered (1 + 2 * δ) U := by
  classical
  -- Step 1: pick `j₀ : Fin 5` maximizing `|D.a j|`
  have hne5 : (Finset.univ : Finset (Fin 5)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 5 => |D.a i|) hne5
  -- Step 2: choose `σ ∈ {1, -1}` so that `|D.c + σ * D.a j₀| = |D.c| + |D.a j₀|`
  let σ : ℤ := if 0 ≤ D.c * D.a j₀ then 1 else -1
  have hσ_sign : σ = 1 ∨ σ = -1 := by unfold σ; split_ifs <;> simp
  have hσ_abs : |D.c + (σ : ℝ) * D.a j₀| = |D.c| + |D.a j₀| := by
    unfold σ
    split_ifs with h
    · simp only [Int.cast_one, one_mul]
      rcases le_or_gt 0 D.c with hc0 | hc0 <;> rcases le_or_gt 0 (D.a j₀) with ha0 | ha0
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg hc0, abs_of_nonneg ha0]
      · exfalso
        have hlt : D.c * D.a j₀ < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne hc0 (Ne.symm D.hc_ne)) ha0
        linarith
      · exfalso
        have hlt : D.c * D.a j₀ < 0 := mul_neg_of_neg_of_pos hc0 (lt_of_le_of_ne ha0 (Ne.symm (D.ha_ne j₀)))
        linarith
      · rw [abs_of_neg (by linarith), abs_of_neg hc0, abs_of_neg ha0]; ring
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      push Not at h
      rcases le_or_gt 0 D.c with hc0 | hc0 <;> rcases le_or_gt 0 (D.a j₀) with ha0 | ha0
      · exfalso; nlinarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg hc0, abs_of_neg ha0]
      · rw [abs_of_neg (by linarith), abs_of_neg hc0, abs_of_nonneg ha0]; ring
      · exfalso; nlinarith
  -- Step 3: define `W : Fin 6 → Fin 5 → ℤ`
  let W : Fin 6 → Fin 5 → ℤ :=
    Fin.snoc (fun i : Fin 5 => if i = j₀ then D.w j₀ + σ • D.b else D.w i) D.b
  -- Step 4: `inLatSpan W U`
  have hW_lat : inLatSpan W U := by
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [W, Fin.snoc_last]; exact D.b_inLat
    · simp only [W, Fin.snoc_castSucc]
      split_ifs with h
      · exact AddSubgroup.add_mem _ (D.w_inLat j₀) (AddSubgroup.zsmul_mem _ D.b_inLat σ)
      · exact D.w_inLat i
  -- Step 5: `Spanning W`
  have hW_span : Spanning W := by
    rw [Spanning, eq_top_iff, ← D.w_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j₀
    · subst i
      have hW_last : toR D.b ∈ Submodule.span ℝ (Set.range fun k => toR (W k)) :=
        Submodule.subset_span ⟨Fin.last 5, by simp only [W, Fin.snoc_last]⟩
      have hW_j0 : toR (D.w j₀ + σ • D.b) ∈ Submodule.span ℝ (Set.range fun k => toR (W k)) :=
        Submodule.subset_span ⟨Fin.castSucc j₀, by simp only [W, Fin.snoc_castSucc, ↓reduceIte]⟩
      have heq : toR (D.w j₀) = toR (D.w j₀ + σ • D.b) - (σ : ℝ) • toR D.b := by
        rw [toR_add, toR_zsmul]; abel
      dsimp only
      rw [heq]
      exact Submodule.sub_mem _ hW_j0 (Submodule.smul_mem _ _ hW_last)
    · exact Submodule.subset_span ⟨Fin.castSucc i, by simp [W, hi]⟩
  -- Step 6: `Cosimple W`
  have hW_cos : Cosimple W := by
    let lam : Fin 6 → ℝ := Fin.snoc D.a (-(D.c + (σ : ℝ) * D.a j₀))
    refine ⟨lam, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [lam, W, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest : ∑ i ∈ Finset.univ.erase j₀, D.a i • toR (if i = j₀ then D.w j₀ + σ • D.b else D.w i) =
          ∑ i ∈ Finset.univ.erase j₀, D.a i • toR (D.w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [(Finset.mem_erase.mp hi).1]
      rw [hrest]
      simp only [↓reduceIte, toR_add, toR_zsmul, smul_add, smul_smul]
      have hsum_w : D.a j₀ • toR (D.w j₀) + ∑ i ∈ Finset.univ.erase j₀, D.a i • toR (D.w i) =
          D.c • toR D.b := by
        rw [Finset.add_sum_erase Finset.univ (fun i => D.a i • toR (D.w i)) (Finset.mem_univ j₀)]
        exact D.hdep
      calc D.a j₀ • toR (D.w j₀) + (D.a j₀ * (σ : ℝ)) • toR D.b +
            ∑ i ∈ Finset.univ.erase j₀, D.a i • toR (D.w i) +
            (-(D.c + (σ : ℝ) * D.a j₀)) • toR D.b
          = (D.a j₀ • toR (D.w j₀) + ∑ i ∈ Finset.univ.erase j₀, D.a i • toR (D.w i)) +
            ((D.a j₀ * (σ : ℝ)) • toR D.b + (-(D.c + (σ : ℝ) * D.a j₀)) • toR D.b) := by abel
        _ = D.c • toR D.b + ((D.a j₀ * (σ : ℝ)) • toR D.b + (-(D.c + (σ : ℝ) * D.a j₀)) • toR D.b) := by
            rw [hsum_w]
        _ = (D.c + (D.a j₀ * (σ : ℝ) + -(D.c + (σ : ℝ) * D.a j₀))) • toR D.b := by
            rw [← add_smul, ← add_smul]
        _ = 0 := by
            have : D.c + (D.a j₀ * (σ : ℝ) + -(D.c + (σ : ℝ) * D.a j₀)) = 0 := by ring
            rw [this, zero_smul]
    · intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [lam, Fin.snoc_last, neg_ne_zero]
        intro h0
        have habs0 : |D.c + (σ : ℝ) * D.a j₀| = 0 := by rw [h0, abs_zero]
        rw [hσ_abs] at habs0
        have hcpos : 0 < |D.c| := abs_pos.mpr D.hc_ne
        have hapos : 0 < |D.a j₀| := abs_pos.mpr (D.ha_ne j₀)
        linarith
      · simp only [lam, Fin.snoc_castSucc]
        exact D.ha_ne i
    · intro k l
      refine Fin.lastCases ?_ (fun i => ?_) k <;> refine Fin.lastCases ?_ (fun j => ?_) l
      · intro hkl; exact absurd rfl hkl
      · intro _
        simp only [lam, Fin.snoc_last, Fin.snoc_castSucc, abs_neg, hσ_abs]
        have hle : |D.a j| ≤ |D.a j₀| := hj₀_max j (Finset.mem_univ j)
        have hcpos : 0 < |D.c| := abs_pos.mpr D.hc_ne
        linarith
      · intro _
        simp only [lam, Fin.snoc_last, Fin.snoc_castSucc, abs_neg, hσ_abs]
        have hle : |D.a i| ≤ |D.a j₀| := hj₀_max i (Finset.mem_univ i)
        have hcpos : 0 < |D.c| := abs_pos.mpr D.hc_ne
        linarith
      · intro hkl
        simp only [lam, Fin.snoc_castSucc]
        exact D.ha_abs i j (fun h => hkl (by rw [h]))
  -- Step 7: `StrongList5 W` from `six_column_strong`
  have hW_strong : StrongList5 W := six_column_strong W hW_span hW_cos
  -- Step 8: `centeredZonotope W ⊆ dilatedCentered (1 + 2 * δ) U`
  have hW_cont : centeredZonotope W ⊆ dilatedCentered (1 + 2 * δ) U := by
    rintro p ⟨t, ht, rfl⟩
    rw [Fin.sum_univ_castSucc]
    simp only [W, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest : ∑ i ∈ Finset.univ.erase j₀,
        t (Fin.castSucc i) • toR (if i = j₀ then D.w j₀ + σ • D.b else D.w i) =
        ∑ i ∈ Finset.univ.erase j₀, t (Fin.castSucc i) • toR (D.w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [↓reduceIte, toR_add, toR_zsmul, smul_add, smul_smul]
    -- Split into `p₁ ∈ K[w] ⊆ K[U]` and `p₂ = (t j₀ * σ + t 5) • b ∈ (2 δ) K[U]`
    let p₁ : Fin 5 → ℝ := ∑ i : Fin 5, t (Fin.castSucc i) • toR (D.w i)
    let r : ℝ := t (Fin.castSucc j₀) * (σ : ℝ) + t (Fin.last 5)
    let p₂ : Fin 5 → ℝ := r • toR D.b
    have hp_eq : t (Fin.castSucc j₀) • toR (D.w j₀) +
        (t (Fin.castSucc j₀) * (σ : ℝ)) • toR D.b +
        ∑ i ∈ Finset.univ.erase j₀, t (Fin.castSucc i) • toR (D.w i) +
        t (Fin.last 5) • toR D.b = p₁ + p₂ := by
      simp only [p₁, p₂, r, add_smul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      abel
    rw [hp_eq]
    have hp₁ : p₁ ∈ dilatedCentered 1 U := by
      rw [dilatedCentered_one]
      exact D.w_centered ⟨fun i => t (Fin.castSucc i), fun i => ht (Fin.castSucc i), rfl⟩
    have hp₂ : p₂ ∈ dilatedCentered (2 * δ) U := by
      have hr : |r| ≤ 2 := by
        have hσ1 : |(σ : ℝ)| = 1 := by rcases hσ_sign with h | h <;> simp [h]
        calc |r| ≤ |t (Fin.castSucc j₀) * (σ : ℝ)| + |t (Fin.last 5)| := abs_add_le _ _
          _ = |t (Fin.castSucc j₀)| * |(σ : ℝ)| + |t (Fin.last 5)| := by rw [abs_mul]
          _ = |t (Fin.castSucc j₀)| + |t (Fin.last 5)| := by rw [hσ1, mul_one]
          _ ≤ 1 + 1 := add_le_add (ht (Fin.castSucc j₀)) (ht (Fin.last 5))
          _ = 2 := by norm_num
      obtain ⟨c, hc, hb_eq⟩ := D.b_short
      refine ⟨fun k => r * c k, fun k => ?_, ?_⟩
      · rw [abs_mul]
        exact mul_le_mul hr (hc k) (abs_nonneg _) (by norm_num)
      · simp only [p₂, hb_eq, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro k _; rw [smul_smul]
    exact dilatedCentered_add U hp₁ hp₂
  exact ⟨W, hW_strong, hW_lat, hW_cont⟩

/-- **Threshold arithmetic for `S ≥ 7776 = 6^5`**:
if `7776 ≤ S` and `0 ≤ δ` satisfies `δ^5 ≤ (S : ℝ)⁻¹`, then `δ ≤ 1/6` and `1 + 2 δ ≤ 4/3`. -/
theorem large_volume_dilation_le_four_thirds {S : ℕ} (hS : 7776 ≤ S) {δ : ℝ}
    (_hδ : 0 ≤ δ) (hpow : δ ^ 5 ≤ (S : ℝ)⁻¹) :
    δ ≤ 1 / 6 ∧ 1 + 2 * δ ≤ 4 / 3 := by
  have hSR : (7776 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < (S : ℝ) := by linarith
  have hinv : (S : ℝ)⁻¹ ≤ (1 / 6 : ℝ) ^ 5 := by
    have h6 : (1 / 6 : ℝ) ^ 5 = (7776 : ℝ)⁻¹ := by norm_num
    rw [h6]
    exact inv_anti₀ (by norm_num) hSR
  have hpow6 : δ ^ 5 ≤ (1 / 6 : ℝ) ^ 5 := le_trans hpow hinv
  have hle : δ ≤ 1 / 6 := by
    by_contra hgt
    push Not at hgt
    have : (1 / 6 : ℝ) ^ 5 < δ ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  exact ⟨hle, by linarith⟩

/-- **Large-volume `4/3`-dilation theorem (`S ≥ 7776` at arbitrary column count `n`)**:
given `ShortVectorLiftData U δ` with `0 ≤ δ` and `δ^5 ≤ (normVol U : ℝ)⁻¹` (supplied by
Minkowski's first theorem + the two-singleton quotient lift), `7776 ≤ normVol U` implies
`4/3`-dilation containment of a strong list in `Λ`. -/
theorem large_volume_four_thirds {n : ℕ} {U : Fin n → Fin 5 → ℤ}
    (hS : 7776 ≤ normVol U) {δ : ℝ} (hδ : 0 ≤ δ) (hpow : δ ^ 5 ≤ (normVol U : ℝ)⁻¹)
    (D : ShortVectorLiftData U δ) :
    ∃ W : Fin 6 → Fin 5 → ℤ, StrongList5 W ∧ inLatSpan W U ∧
      centeredZonotope W ⊆ dilatedCentered (4 / 3 : ℝ) U := by
  obtain ⟨W, hstrong, hlat, hcont⟩ := strong_lift_from_short_vector hδ D
  have h43 := (large_volume_dilation_le_four_thirds hS hδ hpow).2
  exact ⟨W, hstrong, hlat, Set.Subset.trans hcont (dilatedCentered_mono_radius h43 U)⟩

end CosimpleZonotope5D
