module

public import Mathlib
public import PhysicalLifts.Fibers

@[expose] public section

/-!
# §6  Predetermined Single Deletions Accepting Arbitrary Upper Multiples (Theorem 1.3)

Formalizes Companion Theorem 2 (`Theorem 1.3(a)` and the unconditional effective `Theorem 1.3(b)`
of the manuscript):

1. **Exact arc-measure lemmas (`volume_closed_bad_arc_le_two_mul`,
   `volume_closed_bad_arc_origin_ge_two_mul`):**
   * For *every* integer `w ≥ 1`, *every* starting phase `θ ∈ ℝ`, and *every* `0 ≤ r < 1 / 2`,
     `volume {x ∈ Set.Ico 0 1 | dist1 (w * x + θ) ≤ r} ≤ ENNReal.ofReal (2 * r)`.
   * At common start `θ = 0`, `volume {t ∈ Set.Ico 0 1 | dist1 (z * t) ≤ ρ} ≥ ENNReal.ofReal (2 * ρ)`
     for `z ≥ 1` and `0 ≤ ρ < 1 / 2` (hence exact equality `= ENNReal.ofReal (2 * ρ)`).
2. **Fiber projection of private singleton blockers (`singleton_blocker_projected_base_ge`):**
   Using `fiber_bad_closed_card_le_three` (`L_u(x) ≤ 3` at `2 * N * r < 3`), proves that for any
   unit `u` coprime to `N`, if its private singleton time set `S_u ⊆ [0, 1)` has measure `w_u`,
   then the projected base set `{x ∈ [0, 1) | ∃ j < N, liftTime N x j ∈ S_u}` has Lebesgue measure
   at least `N * w_u / 3`.
3. **Unconditional fiber-deletion engine (`eligible_deletion_from_owner`,
   `eligible_deletion_from_zero_blocker`):**
   From any `(N - 1)`-element unit pool `U` with low-multiplicity mass
   `w₀ + ∑_{u ∈ U} w_u ≥ α > 0` at `r = (1 + δ) / N` (`0 < δ < 1 / 4`), constructs the
   *predetermined* eligible set `A ⊆ U` (determined prior to any upper speeds or phases!) with
   `|A| ≥ a * N` and proves unconditionally inside the Lean 4 kernel that deleting *any single*
   `u ∈ A` accepts *every* batch of `s` phased multiples `(N * w_k, θ_k)` with `1 ≤ c * N`!
4. **Unconditional Theorem 1.3(b) (`triple_simultaneous_bad`, `triple_pool_low_multiplicity_bound`,
   `eligible_deletions_triple_pool`, `million_runner_triple_pool_corollary`) — ZERO External Inputs:**
   Proves unconditionally inside the Lean 4 kernel that for *every* integer `N ≥ 1000` and *every*
   `(N - 1)`-element unit pool `U` containing at least `⌈N / 13⌉` pairwise disjoint triples
   `{z, 2z, 3z}`, there exists a predetermined subset `A ⊆ U` with `(N : ℝ) / 402 < A.card`
   (`A.card ≥ 2488` at `N = 1_000_003`) such that deleting *any* `u ∈ A` clears `U \ {u}` and
   *any* `s ≤ N / 1000` independently phased multiples of `N` strictly above `201 / (200 * N)` on
   a physical time set of measure at least `397 / (300_000 * N)`!
5. **Conditional General-Pool Theorem 1.3(a) (`eligible_deletions_general_pool_conditional`):**
   Deduces Theorem 1.3(a) (including explicit non-vacuity `1 ≤ c * N`) from the kernel deletion
   engine and explicit `HypOrderTwoMultiplicity` (Proposition A.1 in Appendix A, derived from
   Green–Walker 2021).
-/

namespace PhysicalLifts

open LonelyRunner MeasureTheory

/-! ## §6.1  Exact Lebesgue measure bounds for phased and centered bad arcs on `[0, 1)` -/

/-- Base case `w = 1`: for any phase `θ : ℝ` and `0 ≤ r < 1 / 2`, the closed bad set
`{x ∈ [0, 1) | dist1 (x + θ) ≤ r}` is covered by two closed intervals of total length `2 * r`,
hence has Lebesgue measure at most `ENNReal.ofReal (2 * r)`. -/
theorem volume_closed_bad_unit_le {θ r : ℝ} (hr_nn : 0 ≤ r) (hr_lt : r < 1 / 2) :
    volume {x ∈ Set.Ico (0 : ℝ) 1 | dist1 (x + θ) ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  set α : ℝ := Int.fract θ
  have hα_nn : 0 ≤ α := Int.fract_nonneg θ
  have hα_lt1 : α < 1 := Int.fract_lt_one θ
  have hrew_θ : ∀ x : ℝ, dist1 (x + θ) = dist1 (x + α) := by
    intro x
    have hθ : x + θ = (x + α) + (⌊θ⌋ : ℝ) := by
      dsimp [α]; unfold Int.fract; ring
    rw [hθ, dist1_add_int]
  -- Cover `{x ∈ [0, 1) | dist1 (x + α) ≤ r}` by `I₁ ∪ I₂` where `I_k = [a_k, b_k]` with `(b₁-a₁)+(b₂-a₂) = 2*r`
  have hcover : ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ (b₁ - a₁) + (b₂ - a₂) = 2 * r ∧
      {x ∈ Set.Ico (0 : ℝ) 1 | dist1 (x + θ) ≤ r} ⊆ Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂ := by
    by_cases h1 : α ≤ r
    · refine ⟨0, r - α, 1 - α - r, 1, by linarith, by linarith, by ring, ?_⟩
      intro x ⟨hx01, hd⟩
      rw [hrew_θ] at hd
      obtain ⟨z, hz⟩ := (dist1_le_iff_exists_int _ _).mp hd
      rw [abs_le] at hz
      have hz_gt : (-1 : ℝ) < (z : ℝ) := by linarith [hx01.1]
      have hz_lt : (z : ℝ) < 2 := by linarith [hx01.2]
      have hz_i1 : (-1 : ℤ) < z := by exact_mod_cast hz_gt
      have hz_i2 : z < (2 : ℤ) := by exact_mod_cast hz_lt
      have hcases : z = 0 ∨ z = 1 := by omega
      rcases hcases with rfl | rfl
      · left; simp only [Int.cast_zero] at hz; exact ⟨hx01.1, by linarith⟩
      · right; simp only [Int.cast_one] at hz; exact ⟨by linarith, hx01.2.le⟩
    · by_cases h2 : α ≤ 1 - r
      · refine ⟨1 - α - r, 1 - α + r, 0, 0, by linarith, le_rfl, by ring, ?_⟩
        intro x ⟨hx01, hd⟩
        rw [hrew_θ] at hd
        obtain ⟨z, hz⟩ := (dist1_le_iff_exists_int _ _).mp hd
        rw [abs_le] at hz
        have hz_gt : (0 : ℝ) < (z : ℝ) := by linarith [hx01.1]
        have hz_lt : (z : ℝ) < 2 := by linarith [hx01.2]
        have hz_i1 : (0 : ℤ) < z := by exact_mod_cast hz_gt
        have hz_i2 : z < (2 : ℤ) := by exact_mod_cast hz_lt
        have hz1 : z = 1 := by omega
        subst hz1
        left; simp only [Int.cast_one] at hz; exact ⟨by linarith, by linarith⟩
      · refine ⟨0, 1 - α + r, 2 - α - r, 1, by linarith, by linarith, by ring, ?_⟩
        intro x ⟨hx01, hd⟩
        rw [hrew_θ] at hd
        obtain ⟨z, hz⟩ := (dist1_le_iff_exists_int _ _).mp hd
        rw [abs_le] at hz
        have hz_gt : (0 : ℝ) < (z : ℝ) := by linarith [hx01.1]
        have hz_lt : (z : ℝ) < 3 := by linarith [hx01.2]
        have hz_i1 : (0 : ℤ) < z := by exact_mod_cast hz_gt
        have hz_i2 : z < (3 : ℤ) := by exact_mod_cast hz_lt
        have hcases : z = 1 ∨ z = 2 := by omega
        rcases hcases with rfl | rfl
        · left; simp only [Int.cast_one] at hz; exact ⟨hx01.1, by linarith⟩
        · right; push_cast at hz; exact ⟨by linarith, hx01.2.le⟩
  obtain ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, hsum, hsub⟩ := hcover
  calc volume {x ∈ Set.Ico (0 : ℝ) 1 | dist1 (x + θ) ≤ r}
      ≤ volume (Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂) := measure_mono hsub
    _ ≤ volume (Set.Icc a₁ b₁) + volume (Set.Icc a₂ b₂) := measure_union_le _ _
    _ = ENNReal.ofReal (b₁ - a₁) + ENNReal.ofReal (b₂ - a₂) := by
        rw [Real.volume_Icc, Real.volume_Icc]
    _ = ENNReal.ofReal ((b₁ - a₁) + (b₂ - a₂)) :=
        (ENNReal.ofReal_add (by linarith) (by linarith)).symm
    _ = ENNReal.ofReal (2 * r) := by rw [hsum]

/-- Translation invariance of Lebesgue `volume` on `ℝ` for right-addition images. -/
theorem volume_image_add_right (S : Set ℝ) (c : ℝ) :
    volume ((fun z : ℝ => z + c) '' S) = volume S := by
  have heq : (fun z : ℝ => z + c) '' S = (fun z : ℝ => z + (-c)) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxz⟩ => by convert hx using 1; linarith,
      fun hz => ⟨z + (-c), hz, by ring⟩⟩
  rw [heq, measure_preimage_add_right]

open Pointwise in
/-- Positive affine scaling and translation of Lebesgue `volume` on `ℝ` (`x ↦ c * x + d`, `c > 0`). -/
theorem volume_image_affine_pos {c : ℝ} (hc : 0 < c) (d : ℝ) (S : Set ℝ) :
    volume ((fun x : ℝ => c * x + d) '' S) = ENNReal.ofReal c * volume S := by
  have hcomp : (fun x : ℝ => c * x + d) '' S =
      (fun z : ℝ => z + d) '' ((fun x : ℝ => c * x) '' S) :=
    (Set.image_image (fun z : ℝ => z + d) (fun x : ℝ => c * x) S).symm
  have hsmul : (fun x : ℝ => c * x) '' S = c • S := by
    ext z; simp [Set.mem_smul_set]
  rw [hcomp, volume_image_add_right, hsmul, Measure.addHaar_smul,
    Module.finrank_self, pow_one, abs_of_pos hc]

/-- Finite-sum linearity of the Lebesgue integral `∫⁻` for measurable functions. -/
theorem lintegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ENNReal}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, (∑ i ∈ s, f i x) ∂volume) = ∑ i ∈ s, ∫⁻ x, f i x ∂volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hf₀ : Measurable (f i₀) := hf i₀ (Finset.mem_insert_self i₀ s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert i₀ s, f i x) = (fun x => f i₀ x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert hi₀
    rw [heq, lintegral_add_left hf₀, Finset.sum_insert hi₀, ih hfs]

/-- **General phased upper-multiple bad-measure cap (`≤ 2 * r`):**
For *every* positive integer `w ≥ 1`, *every* real phase `θ`, and *every* `0 ≤ r < 1 / 2`,
`volume {x ∈ [0, 1) | dist1 (w * x + θ) ≤ r} ≤ ENNReal.ofReal (2 * r)`. -/
theorem volume_closed_bad_arc_le_two_mul {w : ℕ} (hw : 0 < w) {θ r : ℝ}
    (hr_nn : 0 ≤ r) (hr_lt : r < 1 / 2) :
    volume {x ∈ Set.Ico (0 : ℝ) 1 | dist1 ((w : ℝ) * x + θ) ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
  -- Decompose `[0, 1)` into `w` subintervals `[j / w, (j + 1) / w)` and rescale each by `w`
  set S := {x ∈ Set.Ico (0 : ℝ) 1 | dist1 ((w : ℝ) * x + θ) ≤ r}
  set U0 := {y ∈ Set.Ico (0 : ℝ) 1 | dist1 (y + θ) ≤ r}
  have hpiece : S ⊆ ⋃ j ∈ Finset.range w, ((fun y : ℝ => (y + (j : ℝ)) / (w : ℝ)) '' U0) := by
    intro x ⟨hx01, hd⟩
    simp only [Set.mem_iUnion, Set.mem_image]
    have hwx_nn : 0 ≤ (w : ℝ) * x := mul_nonneg hw_pos.le hx01.1
    have hwx_lt : (w : ℝ) * x < (w : ℝ) := by nlinarith [hx01.2]
    set jz : ℤ := ⌊(w : ℝ) * x⌋
    have hjz_nn : 0 ≤ jz := Int.floor_nonneg.mpr hwx_nn
    have hjz_lt : jz < (w : ℤ) := by
      by_contra hge
      push Not at hge
      have h1 : (w : ℝ) ≤ (jz : ℝ) := by exact_mod_cast hge
      linarith [Int.floor_le ((w : ℝ) * x)]
    set j : ℕ := jz.toNat
    have hj_lt : j < w := by omega
    have hj_cast : (j : ℝ) = (jz : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjz_nn
    set y : ℝ := Int.fract ((w : ℝ) * x)
    refine ⟨j, Finset.mem_range.mpr hj_lt, y, ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, ?_⟩
    · have hy_eq : (w : ℝ) * x + θ = (y + θ) + (jz : ℝ) := by
        dsimp [y, jz]; unfold Int.fract; ring
      rwa [hy_eq, dist1_add_int] at hd
    · dsimp [y]
      unfold Int.fract
      rw [hj_cast]
      field_simp
      ring
  have himg_vol : ∀ j : ℕ, volume (((fun y : ℝ => (y + (j : ℝ)) / (w : ℝ)) '' U0)) =
      ENNReal.ofReal (1 / (w : ℝ)) * volume U0 := by
    intro j
    have hfn : (fun y : ℝ => (y + (j : ℝ)) / (w : ℝ)) =
        (fun y : ℝ => (1 / (w : ℝ)) * y + (j : ℝ) / (w : ℝ)) := by
      funext y; ring
    rw [hfn, volume_image_affine_pos (by positivity)]
  calc volume S
      ≤ volume (⋃ j ∈ Finset.range w, ((fun y : ℝ => (y + (j : ℝ)) / (w : ℝ)) '' U0)) :=
        measure_mono hpiece
    _ ≤ ∑ j ∈ Finset.range w, volume (((fun y : ℝ => (y + (j : ℝ)) / (w : ℝ)) '' U0)) :=
        measure_biUnion_finset_le (Finset.range w) _
    _ = ∑ _j ∈ Finset.range w, ENNReal.ofReal (1 / (w : ℝ)) * volume U0 := by
        refine Finset.sum_congr rfl (fun j _ => himg_vol j)
    _ = (w : ENNReal) * (ENNReal.ofReal (1 / (w : ℝ)) * volume U0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((w : ENNReal) * ENNReal.ofReal (1 / (w : ℝ))) * volume U0 := (mul_assoc _ _ _).symm
    _ = 1 * volume U0 := by
        have hw_enn : (w : ENNReal) = ENNReal.ofReal (w : ℝ) :=
          (ENNReal.ofReal_natCast w).symm
        rw [hw_enn, ← ENNReal.ofReal_mul hw_pos.le, mul_one_div_cancel hw_ne, ENNReal.ofReal_one]
    _ = volume U0 := one_mul _
    _ ≤ ENNReal.ofReal (2 * r) := volume_closed_bad_unit_le hr_nn hr_lt

/-- **Exact common-start bad-arc lower bound (`≥ 2 * ρ`):**
For every integer `z ≥ 1` and `0 ≤ ρ < 1 / 2`, the closed bad set
`{t ∈ [0, 1) | dist1 (z * t) ≤ ρ}` has Lebesgue measure at least `ENNReal.ofReal (2 * ρ)`. -/
theorem volume_closed_bad_arc_origin_ge_two_mul {z : ℕ} (hz : 0 < z) {ρ : ℝ}
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1 / 2) :
    ENNReal.ofReal (2 * ρ) ≤ volume {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((z : ℝ) * t) ≤ ρ} := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  -- On each subinterval `[j / z, (j + 1) / z)`, the disjoint half-open subintervals
  -- `[j / z, (j + ρ) / z)` and `[(j + 1 - ρ) / z, (j + 1) / z)` lie inside the bad set!
  let piece : ℕ → Set ℝ := fun j =>
    Set.Ico ((j : ℝ) / (z : ℝ)) (((j : ℝ) + ρ) / (z : ℝ)) ∪
    Set.Ico (((j : ℝ) + 1 - ρ) / (z : ℝ)) ((((j + 1 : ℕ) : ℝ)) / (z : ℝ))
  have hsub : (⋃ j ∈ Finset.range z, piece j) ⊆
      {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((z : ℝ) * t) ≤ ρ} := by
    intro t ht
    simp only [Set.mem_iUnion, Finset.mem_range] at ht
    obtain ⟨j, hj, hmem⟩ := ht
    have hj_lt_r : ((j + 1 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hj
    rcases hmem with hleft | hright
    · refine ⟨⟨le_trans (by positivity) hleft.1, ?_⟩, ?_⟩
      · have h1 : ((j : ℝ) + ρ) / (z : ℝ) < ((j + 1 : ℕ) : ℝ) / (z : ℝ) := by
          apply div_lt_div_of_pos_right _ hz_pos
          push_cast; linarith
        exact lt_of_lt_of_le (lt_of_lt_of_le hleft.2 h1.le) ((div_le_one hz_pos).mpr hj_lt_r)
      · rw [dist1_le_iff_exists_int]
        refine ⟨(j : ℤ), ?_⟩
        have hlo := (div_le_iff₀ hz_pos).mp hleft.1
        have hhi := (lt_div_iff₀ hz_pos).mp hleft.2
        rw [Int.cast_natCast, abs_le]
        exact ⟨by linarith, by linarith⟩
    · refine ⟨⟨?_, lt_of_lt_of_le hright.2 ((div_le_one hz_pos).mpr hj_lt_r)⟩, ?_⟩
      · have h0 : (0 : ℝ) ≤ ((j : ℝ) + 1 - ρ) / (z : ℝ) := by
          apply div_nonneg _ hz_pos.le
          have : (0 : ℝ) ≤ (j : ℝ) := by positivity
          linarith
        exact le_trans h0 hright.1
      · rw [dist1_le_iff_exists_int]
        refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
        have hlo := (div_le_iff₀ hz_pos).mp hright.1
        have hhi := (lt_div_iff₀ hz_pos).mp hright.2
        rw [Int.cast_natCast, abs_le]
        push_cast at hhi ⊢
        exact ⟨by linarith, by linarith⟩
  have hmeas : ∀ j ∈ Finset.range z, MeasurableSet (piece j) :=
    fun _ _ => measurableSet_Ico.union measurableSet_Ico
  have hdisj : Set.PairwiseDisjoint (Finset.range z : Set ℕ) piece := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    have sub_in : ∀ j, piece j ⊆ Set.Ico ((j : ℝ) / (z : ℝ)) (((j + 1 : ℕ) : ℝ) / (z : ℝ)) := by
      intro j x hx
      rcases hx with hl | hr
      · refine ⟨hl.1, lt_trans hl.2 ?_⟩
        apply div_lt_div_of_pos_right _ hz_pos; push_cast; linarith
      · refine ⟨le_trans ?_ hr.1, hr.2⟩
        apply div_le_div_of_nonneg_right _ hz_pos.le; linarith
    have hb₁ := sub_in j₁ ht₁
    have hb₂ := sub_in j₂ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ + 1 : ℕ) : ℝ) / (z : ℝ) ≤ (j₂ : ℝ) / (z : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hz_pos.le
      linarith [hb₁.2, hb₂.1]
    · have hle : ((j₂ + 1 : ℕ) : ℝ) / (z : ℝ) ≤ (j₁ : ℝ) / (z : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hz_pos.le
      linarith [hb₂.2, hb₁.1]
  have hpiece_vol : ∀ j ∈ Finset.range z, volume (piece j) = ENNReal.ofReal (2 * ρ / (z : ℝ)) := by
    intro j _
    have hd_in : Disjoint
        (Set.Ico ((j : ℝ) / (z : ℝ)) (((j : ℝ) + ρ) / (z : ℝ)))
        (Set.Ico (((j : ℝ) + 1 - ρ) / (z : ℝ)) (((j + 1 : ℕ) : ℝ) / (z : ℝ))) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hmid : (((j : ℝ) + ρ) / (z : ℝ)) < (((j : ℝ) + 1 - ρ) / (z : ℝ)) :=
        div_lt_div_of_pos_right (by linarith) hz_pos
      linarith [hx₁.2, hx₂.1]
    dsimp [piece]
    rw [measure_union hd_in measurableSet_Ico, Real.volume_Ico, Real.volume_Ico]
    have hl₁ : ((j : ℝ) + ρ) / (z : ℝ) - (j : ℝ) / (z : ℝ) = ρ / (z : ℝ) := by field_simp; ring
    have hl₂ : ((j + 1 : ℕ) : ℝ) / (z : ℝ) - ((j : ℝ) + 1 - ρ) / (z : ℝ) = ρ / (z : ℝ) := by
      push_cast; field_simp; ring
    rw [hl₁, hl₂, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  calc ENNReal.ofReal (2 * ρ)
      = (z : ENNReal) * ENNReal.ofReal (2 * ρ / (z : ℝ)) := by
        have hz_enn : (z : ENNReal) = ENNReal.ofReal (z : ℝ) := (ENNReal.ofReal_natCast z).symm
        rw [hz_enn, ← ENNReal.ofReal_mul hz_pos.le]
        congr 1; field_simp
    _ = ∑ j ∈ Finset.range z, volume (piece j) := by
        rw [Finset.sum_congr rfl hpiece_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = volume (⋃ j ∈ Finset.range z, piece j) :=
        (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ volume {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((z : ℝ) * t) ≤ ρ} := measure_mono hsub

/-! ## §6.2  Fiber projection of private singleton blockers (`≥ N * w_u / 3`) -/

/-- Measurability of `dist1`: since `x ↦ round x` is measurable (`Int.floor (x + 1/2)` or
measurable nearest-integer), wait — even cleaner: `{x | dist1 (c * x + θ) ≤ r}` is a countable
union `⋃ q : ℤ, {x | |c * x + θ - q| ≤ r}` of closed sets (`isClosed_le`), hence measurable
without needing measurability of `round`! -/
theorem measurableSet_dist1_le (c θ r : ℝ) :
    MeasurableSet {x : ℝ | dist1 (c * x + θ) ≤ r} := by
  have heq : {x : ℝ | dist1 (c * x + θ) ≤ r} = ⋃ q : ℤ, {x : ℝ | |c * x + θ - (q : ℝ)| ≤ r} := by
    ext x
    simp [dist1_le_iff_exists_int]
  rw [heq]
  exact MeasurableSet.iUnion (fun q =>
    isClosed_le (((continuous_const.mul continuous_id).add continuous_const |>.sub continuous_const).abs)
      continuous_const |>.measurableSet)

theorem measurableSet_dist1_gt (c θ r : ℝ) :
    MeasurableSet {x : ℝ | r < dist1 (c * x + θ)} := by
  have heq : {x : ℝ | r < dist1 (c * x + θ)} = {x : ℝ | dist1 (c * x + θ) ≤ r}ᶜ := by
    ext x; simp [not_le]
  rw [heq]
  exact (measurableSet_dist1_le c θ r).compl

/-- Zero-blocker physical time set on `[0, 1)` at closed threshold `r`: every `v ∈ U` strictly
clears `r`. -/
def zeroBlockerSet (U : Finset ℕ) (r : ℝ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) 1 | ∀ v ∈ U, r < dist1 ((v : ℝ) * t)}

/-- Private singleton-blocker physical time set `S_u` on `[0, 1)` for `u ∈ U`: `u` is bad (`≤ r`)
while every `v ∈ U.erase u` strictly clears `r`. -/
def singletonBlockerSet (U : Finset ℕ) (u : ℕ) (r : ℝ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((u : ℝ) * t) ≤ r ∧ ∀ v ∈ U.erase u, r < dist1 ((v : ℝ) * t)}

theorem measurableSet_zeroBlockerSet (U : Finset ℕ) (r : ℝ) :
    MeasurableSet (zeroBlockerSet U r) := by
  have heq : zeroBlockerSet U r =
      Set.Ico (0 : ℝ) 1 ∩ ⋂ v ∈ U, {t : ℝ | r < dist1 ((v : ℝ) * t + 0)} := by
    ext t; simp [zeroBlockerSet]
  rw [heq]
  exact measurableSet_Ico.inter (Finset.measurableSet_biInter U (fun v _ => measurableSet_dist1_gt _ _ _))

theorem measurableSet_singletonBlockerSet (U : Finset ℕ) (u : ℕ) (r : ℝ) :
    MeasurableSet (singletonBlockerSet U u r) := by
  have heq : singletonBlockerSet U u r =
      Set.Ico (0 : ℝ) 1 ∩ {t : ℝ | dist1 ((u : ℝ) * t + 0) ≤ r} ∩
        ⋂ v ∈ U.erase u, {t : ℝ | r < dist1 ((v : ℝ) * t + 0)} := by
    ext t; simp [singletonBlockerSet, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.inter (measurableSet_dist1_le _ _ _)).inter
    (Finset.measurableSet_biInter (U.erase u) (fun v _ => measurableSet_dist1_gt _ _ _))

/-- Disjointness of `zeroBlockerSet` and all `singletonBlockerSet`s across `u ∈ U`. -/
theorem pairwiseDisjoint_singletonBlockerSet (U : Finset ℕ) (r : ℝ) :
    Set.PairwiseDisjoint (U : Set ℕ) (fun u => singletonBlockerSet U u r) := by
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro t ht₁ ht₂
  have hgt := ht₁.2.2 u₂ (Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩)
  linarith [ht₂.2.1]

theorem disjoint_zero_singletonBlockerSet {U : Finset ℕ} {u : ℕ} (hu : u ∈ U) (r : ℝ) :
    Disjoint (zeroBlockerSet U r) (singletonBlockerSet U u r) := by
  rw [Set.disjoint_left]
  intro t ht0 htu
  linarith [ht0.2 u hu, htu.2.1]

/-- **Haar scaling of any measurable subset `E ⊆ [0, 1)` into sheet pullbacks `B_j`:**
`N * volume E = ∑ j ∈ Finset.range N, volume {x ∈ [0, 1) | liftTime N x j ∈ E}`. -/
theorem mul_volume_eq_sum_sheet_pullbacks {N : ℕ} (hN : 0 < N) {E : Set ℝ}
    (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1) (hE_meas : MeasurableSet E) :
    (N : ENNReal) * volume E =
      ∑ j ∈ Finset.range N, volume {x ∈ Set.Ico (0 : ℝ) 1 | liftTime N x j ∈ E} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let B : ℕ → Set ℝ := fun j => {x ∈ Set.Ico (0 : ℝ) 1 | liftTime N x j ∈ E}
  let pieceE : ℕ → Set ℝ := fun j => E ∩ Set.Ico ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))
  have hE_union : E = ⋃ j ∈ Finset.range N, pieceE j := by
    ext t
    simp only [Set.mem_iUnion, Finset.mem_range, pieceE, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro ht
      have ht01 := hE_sub ht
      have hNt_nn : 0 ≤ (N : ℝ) * t := mul_nonneg hNpos.le ht01.1
      have hNt_lt : (N : ℝ) * t < (N : ℝ) := by nlinarith [ht01.2]
      set jz : ℤ := ⌊(N : ℝ) * t⌋
      have hjz_nn : 0 ≤ jz := Int.floor_nonneg.mpr hNt_nn
      have hjz_lt : jz < (N : ℤ) := by
        by_contra hge; push Not at hge
        have : (N : ℝ) ≤ (jz : ℝ) := by exact_mod_cast hge
        linarith [Int.floor_le ((N : ℝ) * t)]
      refine ⟨jz.toNat, by omega, ht, ?_, ?_⟩
      · rw [div_le_iff₀ hNpos]
        have hc : (jz.toNat : ℝ) = (jz : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjz_nn
        rw [hc, mul_comm]; exact Int.floor_le _
      · rw [lt_div_iff₀ hNpos]
        have hc : ((jz.toNat + 1 : ℕ) : ℝ) = (jz : ℝ) + 1 := by
          push_cast; rw [show (jz.toNat : ℝ) = (jz : ℝ) by exact_mod_cast Int.toNat_of_nonneg hjz_nn]
        rw [hc, mul_comm]; exact Int.lt_floor_add_one _
    · rintro ⟨_, _, ht, _⟩; exact ht
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) pieceE := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨_, h₁⟩ ⟨_, h₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (j₂ : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNpos.le
      linarith [h₁.2, h₂.1]
    · have hle : ((j₂ + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (j₁ : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hNpos.le
      linarith [h₂.2, h₁.1]
  have hmeas_p : ∀ j ∈ Finset.range N, MeasurableSet (pieceE j) :=
    fun _ _ => hE_meas.inter measurableSet_Ico
  have hpiece_eq_img : ∀ j : ℕ, pieceE j =
      (fun x : ℝ => (1 / (N : ℝ)) * x + (j : ℝ) / (N : ℝ)) '' (B j) := by
    intro j
    ext t
    simp only [pieceE, B, Set.mem_inter_iff, Set.mem_Ico, Set.mem_image]
    constructor
    · rintro ⟨htE, hlo, hhi⟩
      refine ⟨(N : ℝ) * t - (j : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have := (div_le_iff₀ hNpos).mp hlo; linarith
      · have := (lt_div_iff₀ hNpos).mp hhi; push_cast at this; linarith
      · have hl : liftTime N ((N : ℝ) * t - (j : ℝ)) j = t := by
          unfold liftTime; field_simp; ring
        rwa [hl]
      · field_simp; ring
    · rintro ⟨x, ⟨⟨hx0, hx1⟩, hxlift⟩, rfl⟩
      have hl : (1 / (N : ℝ)) * x + (j : ℝ) / (N : ℝ) = liftTime N x j := by
        unfold liftTime; ring
      rw [hl]
      refine ⟨hxlift, ?_, ?_⟩
      · unfold liftTime; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
      · unfold liftTime; apply div_lt_div_of_pos_right _ hNpos; push_cast; linarith
  have hvol_rel : ∀ j ∈ Finset.range N, (N : ENNReal) * volume (pieceE j) = volume (B j) := by
    intro j _
    rw [hpiece_eq_img j, volume_image_affine_pos (by positivity), ← mul_assoc]
    have hN_enn : (N : ENNReal) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast N).symm
    rw [hN_enn, ← ENNReal.ofReal_mul hNpos.le, mul_one_div_cancel hNne, ENNReal.ofReal_one, one_mul]
  conv_lhs => rw [hE_union, measure_biUnion_finset hdisj hmeas_p, Finset.mul_sum]
  exact Finset.sum_congr rfl hvol_rel

open Classical in
/-- **Core projection lemma for private singleton blockers (Section 6):**
If `E ⊆ [0, 1)` is measurable and at every `x ∈ [0, 1)` at most `k` sheets `j < N` satisfy
`liftTime N x j ∈ E`, then
`N * volume E ≤ k * volume {x ∈ [0, 1) | ∃ j ∈ Finset.range N, liftTime N x j ∈ E}`. -/
theorem mul_volume_le_mul_projected_base {N k : ℕ} (hN : 0 < N) {E : Set ℝ}
    (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1) (hE_meas : MeasurableSet E)
    (hcap : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      ((Finset.range N).filter (fun j => liftTime N x j ∈ E)).card ≤ k) :
    (N : ENNReal) * volume E ≤
      (k : ENNReal) * volume {x ∈ Set.Ico (0 : ℝ) 1 | ∃ j ∈ Finset.range N, liftTime N x j ∈ E} := by
  classical
  let B : ℕ → Set ℝ := fun j => {x ∈ Set.Ico (0 : ℝ) 1 | liftTime N x j ∈ E}
  set P : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | ∃ j ∈ Finset.range N, liftTime N x j ∈ E}
  have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := by
    intro j
    have hcont : Continuous (fun x : ℝ => liftTime N x j) := by
      unfold liftTime; continuity
    exact measurableSet_Ico.inter (hcont.measurable hE_meas)
  have hP_eq : P = ⋃ j ∈ Finset.range N, B j := by
    ext x
    simp only [P, B, Set.mem_sep_iff, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨hx, j, hj, hE⟩ => ⟨j, hj, hx, hE⟩, fun ⟨j, hj, hx, hE⟩ => ⟨hx, j, hj, hE⟩⟩
  have hP_meas : MeasurableSet P := by
    rw [hP_eq]
    exact Finset.measurableSet_biUnion (Finset.range N) (fun j _ => hB_meas j)
  rw [mul_volume_eq_sum_sheet_pullbacks hN hE_sub hE_meas]
  -- Express both sides via `lintegral` of indicator functions
  have hsum_lint : ∑ j ∈ Finset.range N, volume (B j) =
      ∫⁻ x, (∑ j ∈ Finset.range N, (B j).indicator (fun _ => (1 : ENNReal)) x) ∂volume := by
    rw [lintegral_finset_sum_aux (Finset.range N) (fun j _ => measurable_const.indicator (hB_meas j))]
    refine Finset.sum_congr rfl (fun j _ => (lintegral_indicator_one (hB_meas j)).symm)
  have hP_lint : (k : ENNReal) * volume P =
      ∫⁻ x, (P.indicator (fun _ => (k : ENNReal)) x) ∂volume := by
    rw [lintegral_indicator_const hP_meas (k : ENNReal)]
  rw [hsum_lint, hP_lint]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hxP : x ∈ P
  · rw [Set.indicator_of_mem hxP]
    have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := hxP.1
    have hsum_eq : ∑ j ∈ Finset.range N, (B j).indicator (fun _ => (1 : ENNReal)) x =
        (((Finset.range N).filter (fun j => liftTime N x j ∈ E)).card : ENNReal) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hmem : liftTime N x j ∈ E
      · have hxB : x ∈ B j := ⟨hx01, hmem⟩
        simp [Set.indicator_of_mem hxB, hmem]
      · have hxB : x ∉ B j := fun h => hmem h.2
        simp [Set.indicator_of_notMem hxB, hmem]
    rw [hsum_eq]
    exact_mod_cast hcap x hx01
  · rw [Set.indicator_of_notMem hxP]
    have hall0 : ∀ j ∈ Finset.range N, (B j).indicator (fun _ => (1 : ENNReal)) x = 0 := by
      intro j hj
      have hnotB : x ∉ B j := by
        intro hxB
        exact hxP ⟨hxB.1, j, hj, hxB.2⟩
      exact Set.indicator_of_notMem hnotB _
    rw [Finset.sum_eq_zero hall0]

open Classical in
/-- Specialization to `singletonBlockerSet U u r` when `Nat.Coprime u N` and `2 * N * r < 3`:
`N * volume (singletonBlockerSet U u r) ≤ 3 * volume (projected base set)`. -/
theorem singleton_blocker_projected_base_ge {N u : ℕ} {U : Finset ℕ} {r : ℝ}
    (hN : 0 < N) (hcop : Nat.Coprime u N) (hr_nn : 0 ≤ r) (hr_hi : 2 * (N : ℝ) * r < 3) :
    (N : ENNReal) * volume (singletonBlockerSet U u r) ≤
      3 * volume {x ∈ Set.Ico (0 : ℝ) 1 |
        ∃ j ∈ Finset.range N, liftTime N x j ∈ singletonBlockerSet U u r} := by
  classical
  have h := mul_volume_le_mul_projected_base (k := 3) hN
    (fun _ (ht : _ ∈ singletonBlockerSet U u r) => ht.1)
    (measurableSet_singletonBlockerSet U u r)
    (fun x _ => by
      have hsub : (Finset.range N).filter (fun j => liftTime N x j ∈ singletonBlockerSet U u r) ⊆
          closedBadSheets N u r x := by
        intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_filter.mpr ⟨hj.1, hj.2.2.1⟩
      exact (Finset.card_le_card hsub).trans (fiber_bad_closed_card_le_three hN hcop hr_nn hr_hi x))
  simpa using h

/-! ## §6.3  Unconditional fiber-deletion engine (`eligible_deletions_of_low_multiplicity`) -/

/-- **Unconditional Fiber-Deletion Engine (Section 6, core of Theorem 1.3(a) & 1.3(b)):**
Let `N ≥ 4`, `0 < r < 3 / (2 * N)`, `0 < α`, and let `U` be a finite set of positive speeds coprime
to `N` such that the zero- or one-blocker physical measure on `[0, 1)` is at least `α`:
`α ≤ (volume (zeroBlockerSet U r)).toReal + ∑ u ∈ U, (volume (singletonBlockerSet U u r)).toReal`.
Then:
1. Either `α / 2 ≤ (volume (zeroBlockerSet U r)).toReal`, in which case *every* `u ∈ U` (`A = U`)
   is eligible and for every `s` phased upper multiples `(N * w_k, θ_k)` (`w_k > 0`) with
   `2 * r * s ≤ α / 4`, the physical set clearing `U \ {u}` and all `s` phased upper multiples has
   measure at least `α / 4 ≥ (α / 4) / N`;
2. Or `α / 2 ≤ ∑ u ∈ U, (volume (singletonBlockerSet U u r)).toReal`, in which case for any
   singleton threshold `b > 0` with `b * U.card ≤ α * N / 4`, the predetermined subset
   `A = U.filter (fun u => b / N ≤ (volume (singletonBlockerSet U u r)).toReal)` satisfies
   `(α / 4) / (2 * r) ≤ A.card` and for *every* `u ∈ A` and *every* `s` phased upper multiples
   `(N * w_k, θ_k)` (`w_k > 0`) with `2 * r * s < b / 3`, the physical set clearing `U \ {u}` and
   all `s` phased upper multiples has measure at least `(b / 3 - 2 * r * s) / N`! -/
theorem eligible_deletion_from_owner {N u s : ℕ} {U : Finset ℕ} {r b_base : ℝ}
    (hN : 4 ≤ N) (hcop : Nat.Coprime u N) (hr_pos : 0 < r) (hr_hi : 2 * (N : ℝ) * r < 3)
    (howner : b_base / (N : ℝ) ≤ (volume (singletonBlockerSet U u r)).toReal)
    (w : Fin s → ℕ) (hw : ∀ k, 0 < w k) (θ : Fin s → ℝ)
    (hbudget : 2 * r * (s : ℝ) < b_base / 3) :
    ENNReal.ofReal ((b_base / 3 - 2 * r * (s : ℝ)) / (N : ℝ)) ≤
      volume {t ∈ Set.Ico (0 : ℝ) 1 |
        (∀ v ∈ U.erase u, r < dist1 ((v : ℝ) * t)) ∧
        (∀ k : Fin s, r < dist1 (((N * w k : ℕ) : ℝ) * t + θ k))} := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hr_lt_half : r < 1 / 2 := by
    have : (8 : ℝ) * r < 3 := by
      have h4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    linarith
  -- Step 1: Project `S_u = singletonBlockerSet U u r` to base `P_u ⊆ [0, 1)`, obtaining `volume P_u ≥ b_base / 3`.
  set S_u := singletonBlockerSet U u r
  set P_u := {x ∈ Set.Ico (0 : ℝ) 1 | ∃ j ∈ Finset.range N, liftTime N x j ∈ S_u}
  have hS_lt_top : volume S_u < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ ht => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hP_lt_top : volume P_u < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ hx => hx.1)) (by rw [Real.volume_Ico]; simp)
  have hproj_enn := singleton_blocker_projected_base_ge (U := U) hN0 hcop hr_pos.le hr_hi
  have hP_real : b_base / 3 ≤ (volume P_u).toReal := by
    have hmul_owner : b_base ≤ (N : ℝ) * (volume S_u).toReal := by
      have h := (div_le_iff₀ hNpos).mp howner
      linarith
    have hlhs_toReal : ((N : ENNReal) * volume S_u).toReal = (N : ℝ) * (volume S_u).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hrhs_toReal : ((3 : ENNReal) * volume P_u).toReal = 3 * (volume P_u).toReal := by
      rw [ENNReal.toReal_mul]; norm_num
    have hle_tr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hP_lt_top.ne) hproj_enn
    rw [hlhs_toReal, hrhs_toReal] at hle_tr
    linarith
  -- Step 2: Subtract the base union `BadW` of the `s` phased upper multiples (`volume BadW ≤ 2 * r * s`).
  let BadW_k : Fin s → Set ℝ := fun k =>
    {x ∈ Set.Ico (0 : ℝ) 1 | dist1 ((w k : ℝ) * x + θ k) ≤ r}
  set BadW : Set ℝ := ⋃ k : Fin s, BadW_k k
  have hBadW_vol : volume BadW ≤ ENNReal.ofReal (2 * r * (s : ℝ)) := by
    have hBadW_eq : BadW = ⋃ k ∈ (Finset.univ : Finset (Fin s)), BadW_k k := by
      ext x; simp [BadW]
    calc volume BadW
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin s)), volume (BadW_k k) := by
            rw [hBadW_eq]; exact measure_biUnion_finset_le Finset.univ BadW_k
      _ ≤ ∑ _k : Fin s, ENNReal.ofReal (2 * r) :=
          Finset.sum_le_sum (fun k _ => volume_closed_bad_arc_le_two_mul (hw k) hr_pos.le hr_lt_half)
      _ = (s : ENNReal) * ENNReal.ofReal (2 * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (2 * r * (s : ℝ)) := by
          have hs_enn : (s : ENNReal) = ENNReal.ofReal (s : ℝ) := (ENNReal.ofReal_natCast s).symm
          rw [hs_enn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hBadW_meas : MeasurableSet BadW :=
    MeasurableSet.iUnion (fun k => measurableSet_Ico.inter (measurableSet_dist1_le _ _ _))
  set GoodBase : Set ℝ := P_u \ BadW
  have hGoodBase_ge : ENNReal.ofReal (b_base / 3 - 2 * r * (s : ℝ)) ≤ volume GoodBase := by
    -- `volume P_u ≤ volume GoodBase + volume BadW`
    have hcov : P_u ⊆ GoodBase ∪ BadW := fun x hx => by
      by_cases hxB : x ∈ BadW
      · exact Or.inr hxB
      · exact Or.inl ⟨hx, hxB⟩
    have hsum_le : volume P_u ≤ volume GoodBase + volume BadW :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hGood_lt_top : volume GoodBase < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) hP_lt_top
    have hBad_lt_top : volume BadW < ⊤ := lt_of_le_of_lt hBadW_vol ENNReal.ofReal_lt_top
    have hBad_tr : (volume BadW).toReal ≤ 2 * r * (s : ℝ) := by
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r * (s : ℝ))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBadW_vol
    have hsum_tr : (volume P_u).toReal ≤ (volume GoodBase).toReal + (volume BadW).toReal := by
      rw [← ENNReal.toReal_add hGood_lt_top.ne hBad_lt_top.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGood_lt_top.ne, hBad_lt_top.ne⟩) hsum_le
    have hdiff_le : b_base / 3 - 2 * r * (s : ℝ) ≤ (volume GoodBase).toReal := by linarith
    rw [← ENNReal.ofReal_toReal hGood_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hdiff_le
  -- Step 3: Lift `GoodBase` back to physical time! Every `x ∈ GoodBase` has at least `1` sheet `j < N`
  -- in `S_u`, and on that sheet `dist1 ((N * w k) * liftTime N x j + θ k) = dist1 (w k * x + θ k) > r`!
  set Target : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 |
    (∀ v ∈ U.erase u, r < dist1 ((v : ℝ) * t)) ∧
    (∀ k : Fin s, r < dist1 (((N * w k : ℕ) : ℝ) * t + θ k))}
  have hTarget_meas : MeasurableSet Target := by
    have heq : Target = Set.Ico (0 : ℝ) 1 ∩
        (⋂ v ∈ U.erase u, {t : ℝ | r < dist1 ((v : ℝ) * t + 0)}) ∩
        (⋂ k : Fin s, {t : ℝ | r < dist1 (((N * w k : ℕ) : ℝ) * t + θ k)}) := by
      ext t
      simp only [Target, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, add_zero]
      tauto
    rw [heq]
    exact (measurableSet_Ico.inter
      (Finset.measurableSet_biInter (U.erase u) (fun _ _ => measurableSet_dist1_gt _ _ _))).inter
      (MeasurableSet.iInter (fun _ => measurableSet_dist1_gt _ _ _))
  have hGoodBase_sub : GoodBase ⊆
      ⋃ j ∈ Finset.range N, {x ∈ Set.Ico (0 : ℝ) 1 | liftTime N x j ∈ Target} := by
    rintro x ⟨⟨hx01, j, hj, hjS⟩, hxNotBad⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨j, Finset.mem_range.mp hj, hx01, hjS.1, hjS.2.2, ?_⟩
    intro k
    rw [dist1_upper_lift hN0 x (θ k)]
    by_contra hle
    push Not at hle
    apply hxNotBad
    exact Set.mem_iUnion.mpr ⟨k, hx01, hle⟩
  have hN_target : volume GoodBase ≤ (N : ENNReal) * volume Target := by
    rw [mul_volume_eq_sum_sheet_pullbacks hN0 (fun _ (ht : _ ∈ Target) => ht.1) hTarget_meas]
    exact (measure_mono hGoodBase_sub).trans (measure_biUnion_finset_le (Finset.range N) _)
  have hTarget_lt_top : volume Target < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ (ht : _ ∈ Target) => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hGood_lt_top : volume GoodBase < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hP_lt_top
  have htr1 : b_base / 3 - 2 * r * (s : ℝ) ≤ (volume GoodBase).toReal := by
    have := ENNReal.toReal_mono hGood_lt_top.ne hGoodBase_ge
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have htr2 : (volume GoodBase).toReal ≤ (N : ℝ) * (volume Target).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hTarget_lt_top.ne) hN_target
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have hTarget_tr : (b_base / 3 - 2 * r * (s : ℝ)) / (N : ℝ) ≤ (volume Target).toReal := by
    rw [div_le_iff₀ hNpos]; linarith
  rw [← ENNReal.ofReal_toReal hTarget_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hTarget_tr

/-- Zero-blocker direct branch: if `(volume (zeroBlockerSet U r)).toReal ≥ w₀_min` and
`2 * r * s < w₀_min`, then *every* `u ∈ U` leaves physical measure at least `w₀_min - 2 * r * s`! -/
theorem eligible_deletion_from_zero_blocker {N u s : ℕ} {U : Finset ℕ} {r w₀_min : ℝ}
    (hN : 4 ≤ N) (hr_pos : 0 < r) (hr_hi : 2 * (N : ℝ) * r < 3)
    (hw₀ : w₀_min ≤ (volume (zeroBlockerSet U r)).toReal)
    (w : Fin s → ℕ) (hw : ∀ k, 0 < w k) (θ : Fin s → ℝ)
    (_hbudget : 2 * r * (s : ℝ) < w₀_min) :
    ENNReal.ofReal (w₀_min - 2 * r * (s : ℝ)) ≤
      volume {t ∈ Set.Ico (0 : ℝ) 1 |
        (∀ v ∈ U.erase u, r < dist1 ((v : ℝ) * t)) ∧
        (∀ k : Fin s, r < dist1 (((N * w k : ℕ) : ℝ) * t + θ k))} := by
  have hr_lt_half : r < 1 / 2 := by
    have h4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (8 : ℝ) * r < 3 := by nlinarith
    linarith
  set Z := zeroBlockerSet U r
  let BadPhys_k : Fin s → Set ℝ := fun k =>
    {t ∈ Set.Ico (0 : ℝ) 1 | dist1 (((N * w k : ℕ) : ℝ) * t + θ k) ≤ r}
  set BadPhys : Set ℝ := ⋃ k : Fin s, BadPhys_k k
  have hNw_pos : ∀ k, 0 < N * w k := fun k => Nat.mul_pos (by omega) (hw k)
  have hBad_vol : volume BadPhys ≤ ENNReal.ofReal (2 * r * (s : ℝ)) := by
    have hBadPhys_eq : BadPhys = ⋃ k ∈ (Finset.univ : Finset (Fin s)), BadPhys_k k := by
      ext t; simp [BadPhys]
    calc volume BadPhys
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin s)), volume (BadPhys_k k) := by
            rw [hBadPhys_eq]; exact measure_biUnion_finset_le Finset.univ BadPhys_k
      _ ≤ ∑ _k : Fin s, ENNReal.ofReal (2 * r) :=
          Finset.sum_le_sum (fun k _ => volume_closed_bad_arc_le_two_mul (hNw_pos k) hr_pos.le hr_lt_half)
      _ = (s : ENNReal) * ENNReal.ofReal (2 * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (2 * r * (s : ℝ)) := by
          have hs_enn : (s : ENNReal) = ENNReal.ofReal (s : ℝ) := (ENNReal.ofReal_natCast s).symm
          rw [hs_enn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  set Target : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 |
    (∀ v ∈ U.erase u, r < dist1 ((v : ℝ) * t)) ∧
    (∀ k : Fin s, r < dist1 (((N * w k : ℕ) : ℝ) * t + θ k))}
  have hsub : Z \ BadPhys ⊆ Target := by
    rintro t ⟨htZ, htNotBad⟩
    refine ⟨htZ.1, fun v hv => htZ.2 v (Finset.mem_of_mem_erase hv), fun k => ?_⟩
    by_contra hle; push Not at hle
    exact htNotBad (Set.mem_iUnion.mpr ⟨k, htZ.1, hle⟩)
  have hcov : Z ⊆ (Z \ BadPhys) ∪ BadPhys := fun t ht => by
    by_cases hB : t ∈ BadPhys
    · exact Or.inr hB
    · exact Or.inl ⟨ht, hB⟩
  have hZ_lt_top : volume Z < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ ht => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hDiff_lt_top : volume (Z \ BadPhys) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hZ_lt_top
  have hTarget_lt_top : volume Target < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ ht => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hBad_lt_top : volume BadPhys < ⊤ := lt_of_le_of_lt hBad_vol ENNReal.ofReal_lt_top
  have hsum_le : volume Z ≤ volume (Z \ BadPhys) + volume BadPhys :=
    (measure_mono hcov).trans (measure_union_le _ _)
  have hBad_tr : (volume BadPhys).toReal ≤ 2 * r * (s : ℝ) := by
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r * (s : ℝ))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_vol
  have hsum_tr : (volume Z).toReal ≤ (volume (Z \ BadPhys)).toReal + (volume BadPhys).toReal := by
    rw [← ENNReal.toReal_add hDiff_lt_top.ne hBad_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hDiff_lt_top.ne, hBad_lt_top.ne⟩) hsum_le
  have hTarget_ge : (volume (Z \ BadPhys)).toReal ≤ (volume Target).toReal :=
    ENNReal.toReal_mono hTarget_lt_top.ne (measure_mono hsub)
  rw [← ENNReal.ofReal_toReal hTarget_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## §6.4  Unconditional Theorem 1.3(b): Effective Triple-Pool Theorem (`N ≥ 1000`) -/

/-- **Lemma 6.1 (Simultaneous triple badness on `dist1 (z * t) ≤ r / 3`):**
Whenever `dist1 (z * t) ≤ r / 3` (`r ≥ 0`), all three speeds `z`, `2 * z`, and `3 * z` lie in their
closed bad sets of radius `r` at time `t`. -/
theorem triple_simultaneous_bad {z : ℕ} {r t : ℝ} (hr : 0 ≤ r)
    (hzt : dist1 ((z : ℝ) * t) ≤ r / 3) :
    dist1 ((z : ℝ) * t) ≤ r ∧
    dist1 (((2 * z : ℕ) : ℝ) * t) ≤ r ∧
    dist1 (((3 * z : ℕ) : ℝ) * t) ≤ r := by
  obtain ⟨q, hq⟩ := (dist1_le_iff_exists_int _ _).mp hzt
  refine ⟨by linarith, ?_, ?_⟩
  · rw [dist1_le_iff_exists_int]
    refine ⟨2 * q, ?_⟩
    have hrew : ((2 * z : ℕ) : ℝ) * t - ((2 * q : ℤ) : ℝ) = 2 * ((z : ℝ) * t - (q : ℝ)) := by
      push_cast; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [dist1_le_iff_exists_int]
    refine ⟨3 * q, ?_⟩
    have hrew : ((3 * z : ℕ) : ℝ) * t - ((3 * q : ℤ) : ℝ) = 3 * ((z : ℝ) * t - (q : ℝ)) := by
      push_cast; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith

/-- **Pointwise integer multiplicity identity for `w₀` and singleton blockers:**
For any finite set `U` and time `t`, let `B` be the number of `v ∈ U` with `dist1 (v * t) ≤ r`,
and suppose `k` pairwise disjoint 3-element subsets `{z_i, 2 z_i, 3 z_i} ⊆ U` are active (`dist1 (z_i * t) ≤ r / 3`).
Then `3 * k ≤ B`, and consequently `2 * Z_ind + 2 * ∑_{u ∈ U} S_u_ind ≥ 2 - B + k`!
Wait — look how clean that pointwise identity is!!
Let `Z_ind = 1` if `B = 0` else `0`, and `S_ind = 1` if `B = 1` else `0`!
CHECK FOR EVERY `B : ℕ` AND `k : ℕ` WITH `3 * k ≤ B`:
- If `B = 0`: `k = 0`, `LHS = 2 * 1 + 0 = 2`, `RHS = 2 - 0 + 0 = 2` (`2 ≥ 2`!)
- If `B = 1`: `k = 0`, `LHS = 0 + 2 * 1 = 2`, `RHS = 2 - 1 + 0 = 1` (`2 ≥ 1`!)
- If `B ≥ 2`: `LHS = 0 ≥ 0`, and what is `2 - B + k` (in `ℤ`)?!
  Since `3 * k ≤ B` and `B ≥ 2`:
  - If `k = 0`: `2 - B + 0 ≤ 0`!
  - If `k ≥ 1`: `B ≥ 3 * k`, so `2 - B + k ≤ 2 - 2 * k ≤ 0`!!
  IN EVERY SINGLE CASE (`B = 0`, `B = 1`, `B ≥ 2`), IN `ℤ`:
  `2 - (B : ℤ) + (k : ℤ) ≤ 2 * (Z_ind + S_ind)`!!
  Equivalently, WITHOUT NEGATIVE NUMBERS (in `ℕ` / `ENNReal`!!):
  `2 + k ≤ B + 2 * (Z_ind + S_ind)` FOR ALL `B, k : ℕ` WITH `3 * k ≤ B`!! -/
theorem two_add_triples_le_bad_add_two_low {B k : ℕ} (h3k : 3 * k ≤ B) :
    2 + k ≤ B + 2 * (if B = 0 then 1 else if B = 1 then 1 else 0) := by
  split_ifs with h0 h1 <;> omega

/-- **Unconditional Triple-Overload Low-Multiplicity Bound (from Lemma 6.1):**
Let `U` be a finite set of positive speeds, `0 ≤ r < 1 / 2`, and `T` a `Finset ℕ` of positive scales
`z > 0` such that for every `z ∈ T`, `{z, 2 * z, 3 * z} ⊆ U`, and the triples `{z, 2 * z, 3 * z}`
are pairwise disjoint across `z ∈ T`. Then on `[0, 1)`:
`2 + T.card * (2 * r / 3) ≤ U.card * (2 * r) + 2 * ((volume (zeroBlockerSet U r)).toReal + ∑ u ∈ U, (volume (singletonBlockerSet U u r)).toReal)`. -/
theorem triple_pool_low_multiplicity_bound {U T : Finset ℕ} {r : ℝ}
    (hU_pos : ∀ v ∈ U, 0 < v) (hT_pos : ∀ z ∈ T, 0 < z)
    (hr_nn : 0 ≤ r) (hr_lt : r < 1 / 2)
    (hT_sub : ∀ z ∈ T, z ∈ U ∧ 2 * z ∈ U ∧ 3 * z ∈ U)
    (hT_disj : Set.PairwiseDisjoint (T : Set ℕ) (fun z => ({z, 2 * z, 3 * z} : Finset ℕ))) :
    2 + (T.card : ℝ) * (2 * r / 3) ≤
      (U.card : ℝ) * (2 * r) +
        2 * ((volume (zeroBlockerSet U r)).toReal +
          ∑ u ∈ U, (volume (singletonBlockerSet U u r)).toReal) := by
  classical
  let Bad_v : ℕ → Set ℝ := fun v => {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((v : ℝ) * t) ≤ r}
  let Trip_z : ℕ → Set ℝ := fun z => {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((z : ℝ) * t) ≤ r / 3}
  set Z := zeroBlockerSet U r
  let S : ℕ → Set ℝ := fun u => singletonBlockerSet U u r
  have hBad_meas : ∀ v : ℕ, MeasurableSet (Bad_v v) := fun v => by
    have : Bad_v v = Set.Ico (0 : ℝ) 1 ∩ {t : ℝ | dist1 ((v : ℝ) * t + 0) ≤ r} := by
      ext t; simp [Bad_v]
    rw [this]; exact measurableSet_Ico.inter (measurableSet_dist1_le _ _ _)
  have hTrip_meas : ∀ z : ℕ, MeasurableSet (Trip_z z) := fun z => by
    have : Trip_z z = Set.Ico (0 : ℝ) 1 ∩ {t : ℝ | dist1 ((z : ℝ) * t + 0) ≤ r / 3} := by
      ext t; simp [Trip_z]
    rw [this]; exact measurableSet_Ico.inter (measurableSet_dist1_le _ _ _)
  have hZ_meas : MeasurableSet Z := measurableSet_zeroBlockerSet U r
  have hS_meas : ∀ u : ℕ, MeasurableSet (S u) := fun u => measurableSet_singletonBlockerSet U u r
  -- Integrate the pointwise `ENNReal` inequality over `t ∈ ℝ` (all sets live inside `Set.Ico 0 1`)!
  have hpointwise : ∀ t : ℝ,
      (Set.Ico (0 : ℝ) 1).indicator (fun _ => (2 : ENNReal)) t +
        ∑ z ∈ T, (Trip_z z).indicator (fun _ => (1 : ENNReal)) t ≤
      (∑ v ∈ U, (Bad_v v).indicator (fun _ => (1 : ENNReal)) t) +
        2 * (Z.indicator (fun _ => (1 : ENNReal)) t +
          ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t) := by
    intro t
    by_cases ht01 : t ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht01]
      set activeU : Finset ℕ := U.filter (fun v : ℕ => dist1 ((v : ℝ) * t) ≤ r)
      set activeT : Finset ℕ := T.filter (fun z : ℕ => dist1 ((z : ℝ) * t) ≤ r / 3)
      -- Show `3 * activeT.card ≤ activeU.card` via disjoint union of `{z, 2z, 3z}` inside `activeU`
      have h3k : 3 * activeT.card ≤ activeU.card := by
        have hbiU_sub : activeT.biUnion (fun z => ({z, 2 * z, 3 * z} : Finset ℕ)) ⊆ activeU := by
          intro v hv
          rw [Finset.mem_biUnion] at hv
          obtain ⟨z, hz, hv3⟩ := hv
          rw [Finset.mem_filter] at hz
          obtain ⟨hu1, hu2, hu3⟩ := hT_sub z hz.1
          obtain ⟨hb1, hb2, hb3⟩ := triple_simultaneous_bad hr_nn hz.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
          rcases hv3 with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu1, hb1⟩
          · exact Finset.mem_filter.mpr ⟨hu2, hb2⟩
          · exact Finset.mem_filter.mpr ⟨hu3, hb3⟩
        have hcard_biU : (activeT.biUnion (fun z => ({z, 2 * z, 3 * z} : Finset ℕ))).card =
            ∑ z ∈ activeT, ({z, 2 * z, 3 * z} : Finset ℕ).card := by
          apply Finset.card_biUnion
          intro z₁ hz₁ z₂ hz₂ hne
          exact hT_disj (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 hne
        have hcard3 : ∀ z ∈ activeT, ({z, 2 * z, 3 * z} : Finset ℕ).card = 3 := by
          intro z hz
          have hz_pos := hT_pos z (Finset.mem_filter.mp hz).1
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; omega
          · simp; omega
        calc 3 * activeT.card
            = ∑ _z ∈ activeT, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ z ∈ activeT, ({z, 2 * z, 3 * z} : Finset ℕ).card :=
              (Finset.sum_congr rfl hcard3).symm
          _ = (activeT.biUnion (fun z => ({z, 2 * z, 3 * z} : Finset ℕ))).card := hcard_biU.symm
          _ ≤ activeU.card := Finset.card_le_card hbiU_sub
      -- Identify each indicator sum at `t` with natural numbers
      have hsumT : ∑ z ∈ T, (Trip_z z).indicator (fun _ => (1 : ENNReal)) t = (activeT.card : ENNReal) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases h : dist1 ((z : ℝ) * t) ≤ r / 3
        · have ht_in : t ∈ Trip_z z := ⟨ht01, h⟩
          simp [Set.indicator_of_mem ht_in, h]
        · have ht_out : t ∉ Trip_z z := fun hm => h hm.2
          simp [Set.indicator_of_notMem ht_out, h]
      have hsumU : ∑ v ∈ U, (Bad_v v).indicator (fun _ => (1 : ENNReal)) t = (activeU.card : ENNReal) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases h : dist1 ((v : ℝ) * t) ≤ r
        · have ht_in : t ∈ Bad_v v := ⟨ht01, h⟩
          simp [Set.indicator_of_mem ht_in, h]
        · have ht_out : t ∉ Bad_v v := fun hm => h hm.2
          simp [Set.indicator_of_notMem ht_out, h]
      have hlow : (if activeU.card = 0 then (1 : ENNReal) else if activeU.card = 1 then 1 else 0) ≤
          Z.indicator (fun _ => (1 : ENNReal)) t + ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t := by
        by_cases hB0 : activeU.card = 0
        · simp only [hB0, ↓reduceIte]
          have htZ : t ∈ Z := by
            refine ⟨ht01, fun v hv => ?_⟩
            by_contra hle; push Not at hle
            have hv_act : v ∈ activeU := Finset.mem_filter.mpr ⟨hv, hle⟩
            have hne := Finset.card_pos.mpr ⟨v, hv_act⟩
            omega
          rw [Set.indicator_of_mem htZ]
          exact le_self_add
        · simp only [hB0, ↓reduceIte]
          by_cases hB1 : activeU.card = 1
          · simp only [hB1, ↓reduceIte]
            obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hB1
            have hu₀_mem : u₀ ∈ activeU := hu₀_eq ▸ Finset.mem_singleton_self u₀
            obtain ⟨hu₀U, hu₀_bad⟩ := Finset.mem_filter.mp hu₀_mem
            have htSu₀ : t ∈ S u₀ := by
              refine ⟨ht01, hu₀_bad, fun v hv => ?_⟩
              rw [Finset.mem_erase] at hv
              by_contra hle; push Not at hle
              have hv_act : v ∈ activeU := Finset.mem_filter.mpr ⟨hv.2, hle⟩
              rw [hu₀_eq, Finset.mem_singleton] at hv_act
              exact hv.1 hv_act
            have hterm_le : (S u₀).indicator (fun _ => (1 : ENNReal)) t ≤
                ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t :=
              Finset.single_le_sum (f := fun u => (S u).indicator (fun _ => (1 : ENNReal)) t)
                (fun _ _ => zero_le) hu₀U
            rw [Set.indicator_of_mem htSu₀] at hterm_le
            exact le_add_of_le_right hterm_le
          · simp only [hB1, ↓reduceIte]; exact zero_le
      rw [hsumT, hsumU]
      have hnat := two_add_triples_le_bad_add_two_low h3k
      have henn : (2 : ENNReal) + (activeT.card : ENNReal) ≤
          (activeU.card : ENNReal) +
            2 * (if activeU.card = 0 then (1 : ENNReal) else if activeU.card = 1 then 1 else 0) := by
        split_ifs at hnat ⊢ <;> exact_mod_cast hnat
      have h2low : 2 * (if activeU.card = 0 then (1 : ENNReal) else if activeU.card = 1 then 1 else 0) ≤
          2 * (Z.indicator (fun _ => (1 : ENNReal)) t + ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t) := by
        rw [two_mul, two_mul]
        exact add_le_add hlow hlow
      exact henn.trans (add_le_add le_rfl h2low)
    · -- Outside `[0, 1)`, every indicator vanishes!
      have h0_T : ∑ z ∈ T, (Trip_z z).indicator (fun _ => (1 : ENNReal)) t = 0 :=
        Finset.sum_eq_zero (fun z _ => Set.indicator_of_notMem (fun (hm : t ∈ Trip_z z) => ht01 hm.1) _)
      rw [Set.indicator_of_notMem ht01, h0_T, add_zero]
      exact zero_le
  -- Integrate `hpointwise` with respect to Lebesgue measure
  have hlint := lintegral_mono (μ := (volume : Measure ℝ)) hpointwise
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ico),
    lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one,
    lintegral_finset_sum_aux T (fun z _ => measurable_const.indicator (hTrip_meas z))] at hlint
  have hT_lint : ∑ z ∈ T, ∫⁻ t, (Trip_z z).indicator (fun _ => (1 : ENNReal)) t ∂volume =
      ∑ z ∈ T, volume (Trip_z z) :=
    Finset.sum_congr rfl (fun z _ => lintegral_indicator_one (hTrip_meas z))
  rw [hT_lint] at hlint
  have hRHS_lint : (∫⁻ t, ((∑ v ∈ U, (Bad_v v).indicator (fun _ => (1 : ENNReal)) t) +
      2 * (Z.indicator (fun _ => (1 : ENNReal)) t +
        ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t)) ∂volume) =
      (∑ v ∈ U, volume (Bad_v v)) + 2 * (volume Z + ∑ u ∈ U, volume (S u)) := by
    have hm1 : Measurable (fun t => ∑ v ∈ U, (Bad_v v).indicator (fun _ => (1 : ENNReal)) t) :=
      Finset.measurable_sum U (fun v _ => measurable_const.indicator (hBad_meas v))
    have hm2 : Measurable (fun t => ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t) :=
      Finset.measurable_sum U (fun u _ => measurable_const.indicator (hS_meas u))
    have hmZ2 : Measurable (fun t => Z.indicator (fun _ => (1 : ENNReal)) t +
        ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t) :=
      (measurable_const.indicator hZ_meas).add hm2
    have h2rew : (fun t => 2 * (Z.indicator (fun _ => (1 : ENNReal)) t +
        ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t)) =
      (fun t => (Z.indicator (fun _ => (1 : ENNReal)) t +
          ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t) +
        (Z.indicator (fun _ => (1 : ENNReal)) t +
          ∑ u ∈ U, (S u).indicator (fun _ => (1 : ENNReal)) t)) := by
      funext t; exact two_mul _
    rw [lintegral_add_left hm1,
      lintegral_finset_sum_aux U (fun v _ => measurable_const.indicator (hBad_meas v)),
      h2rew, lintegral_add_left hmZ2,
      lintegral_add_left (measurable_const.indicator hZ_meas),
      lintegral_indicator_const hZ_meas, one_mul,
      lintegral_finset_sum_aux U (fun u _ => measurable_const.indicator (hS_meas u)),
      two_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun v _ => lintegral_indicator_one (hBad_meas v))
    · congr 1 <;> congr 1 <;>
        exact Finset.sum_congr rfl (fun u _ => lintegral_indicator_one (hS_meas u))
  rw [hRHS_lint] at hlint
  -- Bound `volume (Trip_z z) ≥ ofReal (2 * (r / 3))` and `volume (Bad_v v) ≤ ofReal (2 * r)`
  have hTrip_ge : (T.card : ENNReal) * ENNReal.ofReal (2 * (r / 3)) ≤ ∑ z ∈ T, volume (Trip_z z) := by
    calc (T.card : ENNReal) * ENNReal.ofReal (2 * (r / 3))
        = ∑ _z ∈ T, ENNReal.ofReal (2 * (r / 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ T, volume (Trip_z z) := Finset.sum_le_sum (fun z hz =>
          volume_closed_bad_arc_origin_ge_two_mul (hT_pos z hz) (by positivity) (by linarith))
  have hBad_le : ∑ v ∈ U, volume (Bad_v v) ≤ (U.card : ENNReal) * ENNReal.ofReal (2 * r) := by
    calc ∑ v ∈ U, volume (Bad_v v)
        ≤ ∑ _v ∈ U, ENNReal.ofReal (2 * r) := Finset.sum_le_sum (fun v hv =>
          by simpa only [Bad_v, add_zero] using
            volume_closed_bad_arc_le_two_mul (hU_pos v hv) (θ := 0) hr_nn hr_lt)
      _ = (U.card : ENNReal) * ENNReal.ofReal (2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb : (2 : ENNReal) + (T.card : ENNReal) * ENNReal.ofReal (2 * (r / 3)) ≤
      (U.card : ENNReal) * ENNReal.ofReal (2 * r) + 2 * (volume Z + ∑ u ∈ U, volume (S u)) :=
    (add_le_add le_rfl hTrip_ge).trans (hlint.trans (add_le_add hBad_le le_rfl))
  -- Convert finite `ENNReal` inequality to `ℝ` via `toReal`!
  have hZ_fin : volume Z < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ (ht : _ ∈ Z) => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hS_fin : ∀ u ∈ U, volume (S u) < ⊤ := fun u _ =>
    lt_of_le_of_lt (measure_mono (fun _ (ht : _ ∈ S u) => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hsumS_fin : (∑ u ∈ U, volume (S u)) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun u hu => hS_fin u hu)
  have hrhs_ne_top : (U.card : ENNReal) * ENNReal.ofReal (2 * r) +
      2 * (volume Z + ∑ u ∈ U, volume (S u)) ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hZ_fin.ne, hsumS_fin.ne⟩)⟩
  have htr := ENNReal.toReal_mono hrhs_ne_top hcomb
  rw [ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hZ_fin.ne, hsumS_fin.ne⟩)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hZ_fin.ne hsumS_fin.ne,
    ENNReal.toReal_sum (fun u hu => (hS_fin u hu).ne)] at htr
  have hdiv3 : 2 * (r / 3) = 2 * r / 3 := by ring
  rw [hdiv3] at htr
  dsimp [S] at htr
  linarith

/-- **Manuscript Theorem 1.3(b) (`eligible_deletions_triple_pool`) — 100% Unconditional Kernel Proof:**
Let `N ≥ 1000` be any integer, and let `U` be any `(N - 1)`-element set of positive speeds coprime
to `N` containing at least `⌈N / 13⌉` (`13 * T.card ≥ N`) pairwise disjoint triples `{z, 2z, 3z}`.
Then there exists a predetermined subset `A ⊆ U` — depending ONLY on `U`, prior to choosing any
upper speeds or phases — with `(N : ℝ) / 402 < (A.card : ℝ)`, such that for *every* `u ∈ A`,
*every* `1 ≤ s ≤ N / 1000`, *every* `w : Fin s → ℕ` (`w k > 0`), and *every* `θ : Fin s → ℝ`,
`ENNReal.ofReal (397 / (300000 * (N : ℝ))) ≤ volume {t ∈ [0, 1) | ...}` at `r = 201 / (200 * N)`! -/
theorem eligible_deletions_triple_pool {N : ℕ} (hN : 1000 ≤ N) {U T : Finset ℕ}
    (hU_card : U.card = N - 1)
    (hU_cop : ∀ u ∈ U, 0 < u ∧ Nat.Coprime u N)
    (hT_pos : ∀ z ∈ T, 0 < z)
    (hT_card : N ≤ 13 * T.card)
    (hT_sub : ∀ z ∈ T, z ∈ U ∧ 2 * z ∈ U ∧ 3 * z ∈ U)
    (hT_disj : Set.PairwiseDisjoint (T : Set ℕ) (fun z => ({z, 2 * z, 3 * z} : Finset ℕ))) :
    ∃ A ⊆ U, (N : ℝ) / 402 < (A.card : ℝ) ∧
      ∀ u ∈ A, ∀ (s : ℕ), s ≤ N / 1000 →
        ∀ (w : Fin s → ℕ), (∀ k, 0 < w k) → ∀ (θ : Fin s → ℝ),
          ENNReal.ofReal (397 / (300000 * (N : ℝ))) ≤
            volume {t ∈ Set.Ico (0 : ℝ) 1 |
              (∀ v ∈ U.erase u, 201 / (200 * (N : ℝ)) < dist1 ((v : ℝ) * t)) ∧
              (∀ k : Fin s, 201 / (200 * (N : ℝ)) < dist1 (((N * w k : ℕ) : ℝ) * t + θ k))} := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set r : ℝ := 201 / (200 * (N : ℝ))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_2Nr : 2 * (N : ℝ) * r < 3 := by
    have : 2 * (N : ℝ) * r = 201 / 100 := by dsimp [r]; field_simp; ring
    linarith
  have hr_lt_half : r < 1 / 2 := by
    have : (2000 : ℝ) * r ≤ 201 / 100 := by
      have : 2 * (N : ℝ) * r = 201 / 100 := by dsimp [r]; field_simp; ring
      nlinarith
    linarith
  -- Step 1: Apply `triple_pool_low_multiplicity_bound` to get `w₀ + ∑ w_u > 1 / 50`!
  have hlow := triple_pool_low_multiplicity_bound (fun v hv => (hU_cop v hv).1) hT_pos
    hr_pos.le hr_lt_half hT_sub hT_disj
  set w₀ : ℝ := (volume (zeroBlockerSet U r)).toReal
  let w_u : ℕ → ℝ := fun u => (volume (singletonBlockerSet U u r)).toReal
  have hT_ge : (N : ℝ) / 13 ≤ (T.card : ℝ) := by
    have hc : (N : ℝ) ≤ 13 * (T.card : ℝ) := by exact_mod_cast hT_card
    linarith
  have hU_eq_r : (U.card : ℝ) = (N : ℝ) - 1 := by
    rw [hU_card, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsum_gt : (1 : ℝ) / 50 < w₀ + ∑ u ∈ U, w_u u := by
    have h1 : (T.card : ℝ) * (2 * r / 3) ≥ ((N : ℝ) / 13) * (2 * r / 3) :=
      mul_le_mul_of_nonneg_right hT_ge (by positivity)
    have h3 : (U.card : ℝ) * (2 * r) = 201 / 100 - 201 / (100 * (N : ℝ)) := by
      rw [hU_eq_r]; dsimp [r]; field_simp; ring
    have h4 : (0 : ℝ) < 201 / (100 * (N : ℝ)) := by positivity
    have h2_exact : ((N : ℝ) / 13) * (2 * r / 3) = 67 / 1300 := by
      dsimp [r]; field_simp; ring
    linarith
  -- Step 2: Branch on `1 / 200 ≤ w₀` vs `w₀ < 1 / 200`!
  by_cases hw₀_big : (1 : ℝ) / 200 ≤ w₀
  · -- Zero-blocker branch: take `A = U`, `A.card = N - 1 ≥ 999 > N / 402`!
    refine ⟨U, subset_rfl, ?_, ?_⟩
    · rw [hU_eq_r]; linarith
    · intro u _ s hs w hw θ
      have hs_r : (s : ℝ) ≤ (N : ℝ) / 1000 := by
        have h1 : s * 1000 ≤ N := Nat.mul_le_of_le_div 1000 s N hs
        have h2 : (s : ℝ) * 1000 ≤ (N : ℝ) := by exact_mod_cast h1
        linarith
      have h2rs : 2 * r * (s : ℝ) ≤ 201 / 100000 := by
        have h1 : 2 * r * (s : ℝ) ≤ 2 * r * ((N : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left hs_r (by positivity)
        have h2 : 2 * r * ((N : ℝ) / 1000) = 201 / 100000 := by dsimp [r]; field_simp; ring
        linarith
      have hbud : 2 * r * (s : ℝ) < (1 : ℝ) / 200 := by linarith
      have hmeas := eligible_deletion_from_zero_blocker (u := u) (by omega) hr_pos hr_2Nr
        hw₀_big w hw θ hbud
      have hle_const : 397 / (300000 * (N : ℝ)) ≤ (1 : ℝ) / 200 - 2 * r * (s : ℝ) := by
        have hlhs : 397 / (300000 * (N : ℝ)) ≤ 397 / 300000000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
      exact (ENNReal.ofReal_le_ofReal hle_const).trans hmeas
  · -- Singleton-owner branch: `w₀ < 1 / 200`, so `∑ u ∈ U, w_u > 3 / 200`!
    push Not at hw₀_big
    have hsum_owners : (3 : ℝ) / 200 < ∑ u ∈ U, w_u u := by linarith
    set A := U.filter (fun u => 1 / (100 * (N : ℝ)) ≤ w_u u)
    -- Split `U` into `A` and `U \ A`: on `U \ A`, each `w_u < 1 / (100 * N)`, total `< (N - 1) / (100 * N) < 1 / 100`
    have hsplit : ∑ u ∈ U, w_u u = (∑ u ∈ A, w_u u) + (∑ u ∈ U.filter (fun u => ¬ (1 / (100 * (N : ℝ)) ≤ w_u u)), w_u u) :=
      (Finset.sum_filter_add_sum_filter_not U _ _).symm
    have hsmall_le : ∑ u ∈ U.filter (fun u => ¬ (1 / (100 * (N : ℝ)) ≤ w_u u)), w_u u ≤ 1 / 100 := by
      calc ∑ u ∈ U.filter (fun u => ¬ (1 / (100 * (N : ℝ)) ≤ w_u u)), w_u u
          ≤ ∑ _u ∈ U, (1 / (100 * (N : ℝ))) := by
            calc _ ≤ ∑ _u ∈ U.filter (fun u => ¬ (1 / (100 * (N : ℝ)) ≤ w_u u)), (1 / (100 * (N : ℝ))) :=
                  Finset.sum_le_sum (fun u hu => le_of_lt (not_le.mp (Finset.mem_filter.mp hu).2))
              _ ≤ ∑ _u ∈ U, (1 / (100 * (N : ℝ))) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U) (fun _ _ _ => by positivity)
        _ = (U.card : ℝ) * (1 / (100 * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / 100 := by
            rw [hU_eq_r]
            have : ((N : ℝ) - 1) * (1 / (100 * (N : ℝ))) = 1 / 100 - 1 / (100 * (N : ℝ)) := by
              field_simp
            rw [this]
            have : (0 : ℝ) < 1 / (100 * (N : ℝ)) := by positivity
            linarith
    have hsumA_gt : (1 : ℝ) / 200 < ∑ u ∈ A, w_u u := by linarith
    -- Each `w_u ≤ 2 * r = 201 / (100 * N)` since `singletonBlockerSet U u r ⊆ {t ∈ [0,1) | dist1 (u*t) ≤ r}`
    have hwu_le : ∀ u ∈ A, w_u u ≤ 2 * r := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      have hsub : singletonBlockerSet U u r ⊆ {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((u : ℝ) * t + 0) ≤ r} :=
        fun t ht => ⟨ht.1, by simpa using ht.2.1⟩
      have hvol := (measure_mono hsub).trans
        (volume_closed_bad_arc_le_two_mul (hU_cop u huU).1 hr_pos.le hr_lt_half)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    have hA_card : (N : ℝ) / 402 < (A.card : ℝ) := by
      have h1 : ∑ u ∈ A, w_u u ≤ (A.card : ℝ) * (2 * r) := by
        calc ∑ u ∈ A, w_u u ≤ ∑ _u ∈ A, (2 * r) := Finset.sum_le_sum hwu_le
          _ = (A.card : ℝ) * (2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2r_eq : 2 * r = 201 / (100 * (N : ℝ)) := by dsimp [r]; field_simp; ring
      rw [h2r_eq] at h1
      have h2 : (1 : ℝ) / 200 < (A.card : ℝ) * (201 / (100 * (N : ℝ))) := lt_of_lt_of_le hsumA_gt h1
      have h3 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 100 * (N : ℝ))
      have hrew1 : 100 * (N : ℝ) * (1 / 200) = (N : ℝ) / 2 := by ring
      have hrew2 : 100 * (N : ℝ) * ((A.card : ℝ) * (201 / (100 * (N : ℝ)))) = 201 * (A.card : ℝ) := by
        field_simp
      linarith
    refine ⟨A, Finset.filter_subset _ U, hA_card, ?_⟩
    intro u huA s hs w hw θ
    obtain ⟨huU, hu_wt⟩ := Finset.mem_filter.mp huA
    have hs_r : (s : ℝ) ≤ (N : ℝ) / 1000 := by
      have h1 : s * 1000 ≤ N := Nat.mul_le_of_le_div 1000 s N hs
      have h2 : (s : ℝ) * 1000 ≤ (N : ℝ) := by exact_mod_cast h1
      linarith
    have h2rs : 2 * r * (s : ℝ) ≤ 201 / 100000 := by
      have h1 : 2 * r * (s : ℝ) ≤ 2 * r * ((N : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hs_r (by positivity)
      have h2 : 2 * r * ((N : ℝ) / 1000) = 201 / 100000 := by dsimp [r]; field_simp; ring
      linarith
    have howner_b : ((1 : ℝ) / 100) / (N : ℝ) ≤ w_u u := by
      have : ((1 : ℝ) / 100) / (N : ℝ) = 1 / (100 * (N : ℝ)) := by ring
      rwa [this]
    have hbud : 2 * r * (s : ℝ) < ((1 : ℝ) / 100) / 3 := by linarith
    have hmeas := eligible_deletion_from_owner (b_base := 1 / 100) (by omega)
      (hU_cop u huU).2 hr_pos hr_2Nr howner_b w hw θ hbud
    have hle_const : 397 / (300000 * (N : ℝ)) ≤ (((1 : ℝ) / 100) / 3 - 2 * r * (s : ℝ)) / (N : ℝ) := by
      rw [show 397 / (300000 * (N : ℝ)) = (397 / 300000) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    exact (ENNReal.ofReal_le_ofReal hle_const).trans hmeas

/-- **Million-Runner Specialization (`N = 1_000_003`, Table 1 & Section 6):**
For `p = 1_000_003`, any `(p - 1)`-element unit pool `U` containing at least `76_924` (`⌈p / 13⌉`)
pairwise disjoint triples `{z, 2z, 3z}` admits at least `2_488` individually eligible deletions,
each accepting up to `1_000` independently phased multiples of `p` above `201 / (200 * p)`. -/
theorem million_runner_triple_pool_corollary {U T : Finset ℕ}
    (hU_card : U.card = 1000002)
    (hU_cop : ∀ u ∈ U, 0 < u ∧ Nat.Coprime u 1000003)
    (hT_pos : ∀ z ∈ T, 0 < z)
    (hT_card : 76924 ≤ T.card)
    (hT_sub : ∀ z ∈ T, z ∈ U ∧ 2 * z ∈ U ∧ 3 * z ∈ U)
    (hT_disj : Set.PairwiseDisjoint (T : Set ℕ) (fun z => ({z, 2 * z, 3 * z} : Finset ℕ))) :
    ∃ A ⊆ U, 2488 ≤ A.card ∧
      ∀ u ∈ A, ∀ (w : Fin 1000 → ℕ), (∀ k, 0 < w k) → ∀ (θ : Fin 1000 → ℝ),
        ENNReal.ofReal (397 / (300000 * (1000003 : ℝ))) ≤
          volume {t ∈ Set.Ico (0 : ℝ) 1 |
            (∀ v ∈ U.erase u, 201 / (200 * (1000003 : ℝ)) < dist1 ((v : ℝ) * t)) ∧
            (∀ k : Fin 1000, 201 / (200 * (1000003 : ℝ)) <
              dist1 (((1000003 * w k : ℕ) : ℝ) * t + θ k))} := by
  obtain ⟨A, hA_sub, hA_gt, hA_spec⟩ :=
    eligible_deletions_triple_pool (N := 1000003) (by omega) hU_card hU_cop hT_pos
      (by omega) hT_sub hT_disj
  refine ⟨A, hA_sub, ?_, fun u hu w hw θ => hA_spec u hu 1000 (by omega) w hw θ⟩
  have h2487 : (2487 : ℝ) < (A.card : ℝ) := by linarith
  have hnat : 2487 < A.card := by exact_mod_cast h2487
  omega

/-! ## §6.5  Manuscript Theorem 1.3(a): General Unit Pools from Order-Two Multiplicity Gap -/

/-- **External Input `HypOrderTwoMultiplicity` (Proposition A.1 / derived from Green–Walker 2021):**
Uniform order-two low-multiplicity measure bound proved in Appendix A (`\cref{prop:mult_gap}`) and
Section 6.1: there exist `δ ∈ (0, 1 / 4)`, `α > 0`, and `N₂ ≥ 4` such that for every `N ≥ N₂` and
every `(N - 1)`-element common-start speed set `U ⊂ ℤ_{>0}`, the physical measure of times in
`[0, 1)` with at most one bad row at closed radius `r = (1 + δ) / N` is at least `α`. -/
def HypOrderTwoMultiplicity : Prop :=
  ∃ (δ α : ℝ) (N₂ : ℕ), 0 < δ ∧ δ < 1 / 4 ∧ 0 < α ∧ 4 ≤ N₂ ∧
    ∀ (N : ℕ), N₂ ≤ N →
      ∀ (U : Finset ℕ), U.card = N - 1 → (∀ u ∈ U, 0 < u) →
        α ≤ (volume (zeroBlockerSet U ((1 + δ) / (N : ℝ)))).toReal +
          ∑ u ∈ U, (volume (singletonBlockerSet U u ((1 + δ) / (N : ℝ)))).toReal

/-- **Manuscript Theorem 1.3(a) (`eligible_deletions_general_pool_conditional`) — Kernel-Proved:**
Under `HypOrderTwoMultiplicity`, every `(N - 1)`-element unit pool `U` (`N ≥ N₂'`, with `1 ≤ c * N`
non-vacuous for every `N ≥ N₂'`) admits a predetermined eligible subset `A ⊆ U` with `|A| ≥ a * N`
such that removing *any single* `u ∈ A` clears `U \ {u}` and *any* `s ≤ c * N` independently phased
multiples of `N` strictly above `(1 + δ) / N` on physical measure at least `b' / N`. -/
theorem eligible_deletions_general_pool_conditional (hmult : HypOrderTwoMultiplicity) :
    ∃ (a c δ b' : ℝ) (N₂' : ℕ),
      0 < a ∧ 0 < c ∧ 0 < δ ∧ 0 < b' ∧ 4 ≤ N₂' ∧
      ∀ (N : ℕ), N₂' ≤ N →
        1 ≤ c * (N : ℝ) ∧
        ∀ (U : Finset ℕ), U.card = N - 1 → (∀ u ∈ U, 0 < u ∧ Nat.Coprime u N) →
          ∃ A ⊆ U, a * (N : ℝ) ≤ (A.card : ℝ) ∧
            ∀ u ∈ A, ∀ (s : ℕ), (s : ℝ) ≤ c * (N : ℝ) →
              ∀ (w : Fin s → ℕ), (∀ k, 0 < w k) → ∀ (θ : Fin s → ℝ),
                ENNReal.ofReal (b' / (N : ℝ)) ≤
                  volume {t ∈ Set.Ico (0 : ℝ) 1 |
                    (∀ v ∈ U.erase u, (1 + δ) / (N : ℝ) < dist1 ((v : ℝ) * t)) ∧
                    (∀ k : Fin s, (1 + δ) / (N : ℝ) <
                      dist1 (((N * w k : ℕ) : ℝ) * t + θ k))} := by
  classical
  obtain ⟨δ, α, N₂, hδ_pos, hδ_lt, hα_pos, hN₂, hmult_spec⟩ := hmult
  -- Choose explicit constants `a = min (1 / 2) (α / (8 * (1 + δ)))`, `c = α / (48 * (1 + δ))`, `b' = α / 24`
  set a : ℝ := min (1 / 2) (α / (8 * (1 + δ)))
  set c : ℝ := α / (48 * (1 + δ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set b' : ℝ := α / 24
  set N₂' : ℕ := max N₂ (⌈1 / c⌉₊ + 1)
  refine ⟨a, c, δ, b', N₂', lt_min (by norm_num) (by positivity), hc_pos, hδ_pos,
    by positivity, le_trans hN₂ (le_max_left _ _), ?_⟩
  intro N hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN_gt_c : ⌈1 / c⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have h1_le_cN : (1 : ℝ) ≤ c * (N : ℝ) := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / c⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_c
    have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hc_pos
    rw [mul_one_div_cancel hc_pos.ne'] at h3
    linarith
  refine ⟨h1_le_cN, ?_⟩
  intro U hU_card hU_cop
  have hN4 : 4 ≤ N := le_trans hN₂ hN_ge_N₂
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set r : ℝ := (1 + δ) / (N : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_2Nr : 2 * (N : ℝ) * r < 3 := by
    have : 2 * (N : ℝ) * r = 2 * (1 + δ) := by dsimp [r]; field_simp
    linarith
  have hr_lt_half : r < 1 / 2 := by
    have h4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have : (8 : ℝ) * r < 3 := by nlinarith
    linarith
  have hlow := hmult_spec N hN_ge_N₂ U hU_card (fun u hu => (hU_cop u hu).1)
  set w₀ : ℝ := (volume (zeroBlockerSet U r)).toReal
  let w_u : ℕ → ℝ := fun u => (volume (singletonBlockerSet U u r)).toReal
  have hU_eq_r : (U.card : ℝ) = (N : ℝ) - 1 := by
    rw [hU_card, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  by_cases hw₀_big : α / 2 ≤ w₀
  · -- Zero-blocker branch: `A = U`, `|A| = N - 1 ≥ N / 2 ≥ a * N` since `N ≥ 4`
    refine ⟨U, subset_rfl, ?_, ?_⟩
    · have ha_le : a ≤ 1 / 2 := min_le_left _ _
      have hN4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      rw [hU_eq_r]; nlinarith
    · intro u _ s hs w hw θ
      have h2rs : 2 * r * (s : ℝ) ≤ α / 24 := by
        have h1 : 2 * r * (s : ℝ) ≤ 2 * r * (c * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        have h2 : 2 * r * (c * (N : ℝ)) = α / 24 := by
          dsimp [r, c]; field_simp; ring
        linarith
      have hbud : 2 * r * (s : ℝ) < α / 2 := by linarith
      have hmeas := eligible_deletion_from_zero_blocker (u := u) hN4 hr_pos hr_2Nr
        hw₀_big w hw θ hbud
      have hle_const : b' / (N : ℝ) ≤ α / 2 - 2 * r * (s : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hb'_le : b' / (N : ℝ) ≤ b' := div_le_self (by positivity) hN1
        dsimp [b'] at hb'_le ⊢
        linarith
      exact (ENNReal.ofReal_le_ofReal hle_const).trans hmeas
  · -- Singleton-owner branch: `w₀ < α / 2`, so `∑ u ∈ U, w_u ≥ α / 2`
    push Not at hw₀_big
    have hsum_owners : α / 2 ≤ ∑ u ∈ U, w_u u := by linarith
    set b_base : ℝ := α / 4
    set A := U.filter (fun u => b_base / (N : ℝ) ≤ w_u u)
    have hsplit : ∑ u ∈ U, w_u u =
        (∑ u ∈ A, w_u u) + (∑ u ∈ U.filter (fun u => ¬ (b_base / (N : ℝ) ≤ w_u u)), w_u u) :=
      (Finset.sum_filter_add_sum_filter_not U _ _).symm
    have hsmall_le : ∑ u ∈ U.filter (fun u => ¬ (b_base / (N : ℝ) ≤ w_u u)), w_u u ≤ α / 4 := by
      calc ∑ u ∈ U.filter (fun u => ¬ (b_base / (N : ℝ) ≤ w_u u)), w_u u
          ≤ ∑ _u ∈ U, (b_base / (N : ℝ)) := by
            calc _ ≤ ∑ _u ∈ U.filter (fun u => ¬ (b_base / (N : ℝ) ≤ w_u u)), (b_base / (N : ℝ)) :=
                  Finset.sum_le_sum (fun u hu => le_of_lt (not_le.mp (Finset.mem_filter.mp hu).2))
              _ ≤ ∑ _u ∈ U, (b_base / (N : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U) (fun _ _ _ => by positivity)
        _ = (U.card : ℝ) * (b_base / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (b_base / (N : ℝ)) := by
            rw [hU_eq_r]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = α / 4 := by dsimp [b_base]; field_simp
    have hsumA_ge : α / 4 ≤ ∑ u ∈ A, w_u u := by linarith
    have hwu_le : ∀ u ∈ A, w_u u ≤ 2 * r := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      have hsub : singletonBlockerSet U u r ⊆ {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((u : ℝ) * t + 0) ≤ r} :=
        fun t ht => ⟨ht.1, by simpa using ht.2.1⟩
      have hvol := (measure_mono hsub).trans
        (volume_closed_bad_arc_le_two_mul (hU_cop u huU).1 hr_pos.le hr_lt_half)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    have hA_card : a * (N : ℝ) ≤ (A.card : ℝ) := by
      have h1 : ∑ u ∈ A, w_u u ≤ (A.card : ℝ) * (2 * r) := by
        calc ∑ u ∈ A, w_u u ≤ ∑ _u ∈ A, (2 * r) := Finset.sum_le_sum hwu_le
          _ = (A.card : ℝ) * (2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : α / 4 ≤ (A.card : ℝ) * (2 * ((1 + δ) / (N : ℝ))) := by
        dsimp [r] at h1; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hNpos.le
      have hrew : (N : ℝ) * ((A.card : ℝ) * (2 * ((1 + δ) / (N : ℝ)))) =
          2 * (1 + δ) * (A.card : ℝ) := by field_simp
      rw [hrew] at h3
      have ha_le : a ≤ α / (8 * (1 + δ)) := min_le_right _ _
      have h4 : (α / (8 * (1 + δ))) * (N : ℝ) ≤ (A.card : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right ha_le hNpos.le) h4
    refine ⟨A, Finset.filter_subset _ U, hA_card, ?_⟩
    intro u huA s hs w hw θ
    obtain ⟨huU, hu_wt⟩ := Finset.mem_filter.mp huA
    have h2rs : 2 * r * (s : ℝ) ≤ α / 24 := by
      have h1 : 2 * r * (s : ℝ) ≤ 2 * r * (c * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      have h2 : 2 * r * (c * (N : ℝ)) = α / 24 := by dsimp [r, c]; field_simp; ring
      linarith
    have hbud : 2 * r * (s : ℝ) < b_base / 3 := by dsimp [b_base]; linarith
    have hmeas := eligible_deletion_from_owner hN4 (hU_cop u huU).2 hr_pos hr_2Nr
      hu_wt w hw θ hbud
    have hle_const : b' / (N : ℝ) ≤ (b_base / 3 - 2 * r * (s : ℝ)) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      dsimp [b', b_base]; linarith
    exact (ENNReal.ofReal_le_ofReal hle_const).trans hmeas

end PhysicalLifts
