import Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Fin

open Filter Topology Set MeasureTheory
open scoped BigOperators

namespace DoublingChainsN13

/-! ## 1. Periodized interval counting function `chi` -/

/-- Periodized indicator of `[c - r, c + r]` modulo 1: counts integer shifts `n`
    with `|y - c - n| ≤ r`. -/
noncomputable def chi (c r y : ℝ) : ℝ :=
  ∑' n : ℤ, if |y - c - (n : ℝ)| ≤ r then (1 : ℝ) else 0

theorem chi_support_subset (c r y : ℝ) :
    Function.support (fun n : ℤ => if |y - c - (n : ℝ)| ≤ r then (1 : ℝ) else 0) ⊆
      (Finset.Icc (⌊y - c - r⌋ - 1) (⌈y - c + r⌉ + 1) : Set ℤ) := by
  intro n hn
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at hn
  have h1 : y - c - r ≤ (n : ℝ) := by linarith [(abs_le.mp hn).2]
  have h2 : (n : ℝ) ≤ y - c + r := by linarith [(abs_le.mp hn).1]
  have hlo : ⌊y - c - r⌋ - 1 ≤ n := by
    have : (⌊y - c - r⌋ : ℝ) ≤ y - c - r := Int.floor_le _
    have : (⌊y - c - r⌋ : ℝ) ≤ (n : ℝ) := this.trans h1
    have : ⌊y - c - r⌋ ≤ n := by exact_mod_cast this
    omega
  have hhi : n ≤ ⌈y - c + r⌉ + 1 := by
    have : y - c + r ≤ (⌈y - c + r⌉ : ℝ) := Int.le_ceil _
    have : (n : ℝ) ≤ (⌈y - c + r⌉ : ℝ) := h2.trans this
    have : n ≤ ⌈y - c + r⌉ := by exact_mod_cast this
    omega
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

theorem chi_summable (c r y : ℝ) :
    Summable (fun n : ℤ => if |y - c - (n : ℝ)| ≤ r then (1 : ℝ) else 0) :=
  summable_of_ne_finset_zero (s := Finset.Icc (⌊y - c - r⌋ - 1) (⌈y - c + r⌉ + 1)) fun n hn => by
    by_contra hne
    exact hn (Finset.mem_coe.mp (chi_support_subset c r y hne))

theorem chi_eq_sum (c r y : ℝ) (S : Finset ℤ)
    (hS : ∀ n : ℤ, |y - c - (n : ℝ)| ≤ r → n ∈ S) :
    chi c r y = ∑ n ∈ S, if |y - c - (n : ℝ)| ≤ r then (1 : ℝ) else 0 := by
  unfold chi
  exact tsum_eq_sum fun n hn => ite_eq_right_iff.mpr fun h => (hn (hS n h)).elim

theorem chi_eq_sum_Ico (c r : ℝ) (M : ℕ) (hM : |c| + max r 0 + 2 ≤ (M : ℝ))
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    chi c r y = ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      if |y - c - (n : ℝ)| ≤ r then (1 : ℝ) else 0 := by
  apply chi_eq_sum
  intro n hn
  have h1 : |(n : ℝ)| ≤ |y - c| + |y - c - (n : ℝ)| := by
    have hsplit : (n : ℝ) = (y - c) - (y - c - (n : ℝ)) := by ring
    conv_lhs => rw [hsplit]
    exact abs_sub _ _
  have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
  have hyc : |y - c| ≤ 1 + |c| := (abs_sub y c).trans (by linarith)
  have hnr : |(n : ℝ)| ≤ (M : ℝ) := by
    have hr : r ≤ max r 0 := le_max_left _ _
    linarith
  have hle : -(M : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (M : ℝ) := abs_le.mp hnr
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

theorem chi_nonneg (c r y : ℝ) : 0 ≤ chi c r y := by
  rw [chi_eq_sum c r y (Finset.Icc (⌊y - c - r⌋ - 1) (⌈y - c + r⌉ + 1)) (fun n hn =>
    Finset.mem_coe.mp (chi_support_subset c r y (by simp [hn])))]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem chi_ge_one_of_dist {c r y : ℝ} (h : d (y - c) ≤ r) : 1 ≤ chi c r y := by
  obtain ⟨n₀, hn₀⟩ := d_le_iff.mp h
  let S := Finset.Icc (⌊y - c - r⌋ - 1) (⌈y - c + r⌉ + 1)
  have hn₀S : n₀ ∈ S :=
    Finset.mem_coe.mp (chi_support_subset c r y (by simp [hn₀]))
  rw [chi_eq_sum c r y S (fun n hn =>
    Finset.mem_coe.mp (chi_support_subset c r y (by simp [hn])))]
  have hsingle : (if |y - c - (n₀ : ℝ)| ≤ r then (1 : ℝ) else 0) ≤
      ∑ n ∈ S, if |y - c - (n : ℝ)| ≤ r then (1 : ℝ) else 0 :=
    Finset.single_le_sum (f := fun n : ℤ => if |y - c - (n : ℝ)| ≤ r then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hn₀S
  simpa [hn₀] using hsingle

theorem chi_periodic (c r : ℝ) : Function.Periodic (chi c r) 1 := by
  intro y
  unfold chi
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1; funext n
  change (if |y + 1 - c - ((n + 1 : ℤ) : ℝ)| ≤ r then (1 : ℝ) else 0) = _
  push_cast
  have h : y + 1 - c - ((n : ℝ) + 1) = y - c - (n : ℝ) := by ring
  rw [h]

theorem chi_center_shift (c r : ℝ) (m : ℤ) (y : ℝ) :
    chi (c + (m : ℝ)) r y = chi c r y := by
  unfold chi
  rw [← (Equiv.subRight m).tsum_eq]
  congr 1; funext n
  change (if |y - (c + (m : ℝ)) - ((n - m : ℤ) : ℝ)| ≤ r then (1 : ℝ) else 0) = _
  push_cast
  have h : y - (c + (m : ℝ)) - ((n : ℝ) - (m : ℝ)) = y - c - (n : ℝ) := by ring
  rw [h]

/-- Bijection `Fin q × ℤ ≃ ℤ` sending `(j, n) ↦ q * n - j`. -/
def finProdIntEquiv (q : ℕ) (hq : 0 < q) : Fin q × ℤ ≃ ℤ where
  toFun p := (q : ℤ) * p.2 - (p.1 : ℤ)
  invFun m :=
    (⟨((-m) % (q : ℤ)).toNat, by
      have hnn : 0 ≤ (-m) % (q : ℤ) := Int.emod_nonneg _ (by positivity)
      have hlt : (-m) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      omega⟩,
     (m + ((-m) % (q : ℤ))) / (q : ℤ))
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, n⟩
    have hqZ : (0 : ℤ) < (q : ℤ) := by positivity
    have hneg : -((q : ℤ) * n - (j : ℤ)) = (j : ℤ) + (q : ℤ) * (-n) := by ring
    have hmod : (-((q : ℤ) * n - (j : ℤ))) % (q : ℤ) = (j : ℤ) := by
      rw [hneg, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    ext
    · dsimp only
      rw [hmod]
      exact Int.toNat_natCast j
    · dsimp only
      rw [hmod]
      have h1 : (q : ℤ) * n - (j : ℤ) + (j : ℤ) = (q : ℤ) * n := by ring
      rw [h1, Int.mul_ediv_cancel_left _ hqZ.ne']
  right_inv m := by
    have hnn : 0 ≤ (-m) % (q : ℤ) := Int.emod_nonneg _ (by positivity)
    have hto : (((-m) % (q : ℤ)).toNat : ℤ) = (-m) % (q : ℤ) := Int.toNat_of_nonneg hnn
    dsimp only
    rw [hto]
    have hdiv : (q : ℤ) ∣ m + (-m) % (q : ℤ) := by
      have h := Int.emod_add_mul_ediv (-m) (q : ℤ)
      exact ⟨-((-m) / (q : ℤ)), by linarith⟩
    have hmul := Int.mul_ediv_cancel' hdiv
    linarith

/-- Pointwise dyadic projection identity for `chi`: summing over all `2^a` translates
    `t + j / 2^a` rescales center, radius, and argument by `2^a`. -/
theorem chi_sum_dyadic (c r t : ℝ) (a : ℕ) :
    ∑ j ∈ Finset.range (2 ^ a), chi c r (t + (j : ℝ) / ((2 : ℝ) ^ a)) =
      chi (((2 : ℝ) ^ a) * c) (((2 : ℝ) ^ a) * r) (((2 : ℝ) ^ a) * t) := by
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h2a_nat : 0 < 2 ^ a := by positivity
  let e := finProdIntEquiv (2 ^ a) h2a_nat
  let G : ℤ → ℝ := fun m =>
    if |((2 : ℝ) ^ a) * t - ((2 : ℝ) ^ a) * c - (m : ℝ)| ≤ ((2 : ℝ) ^ a) * r then (1 : ℝ) else 0
  have hG_sum : Summable G := chi_summable _ _ _
  have hF_eq : ∀ p : Fin (2 ^ a) × ℤ,
      (if |t + ((p.1 : ℕ) : ℝ) / ((2 : ℝ) ^ a) - c - (p.2 : ℝ)| ≤ r then (1 : ℝ) else 0) =
        G (e p) := by
    intro p
    have hdiff : ((2 : ℝ) ^ a) * t - ((2 : ℝ) ^ a) * c - ((e p : ℤ) : ℝ) =
        ((2 : ℝ) ^ a) * (t + ((p.1 : ℕ) : ℝ) / ((2 : ℝ) ^ a) - c - (p.2 : ℝ)) := by
      simp only [e, finProdIntEquiv, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp; ring
    dsimp only [G]
    rw [hdiff, abs_mul, abs_of_pos h2a_pos]
    by_cases h : |t + ((p.1 : ℕ) : ℝ) / ((2 : ℝ) ^ a) - c - (p.2 : ℝ)| ≤ r
    · have h' : ((2 : ℝ) ^ a) * |t + ((p.1 : ℕ) : ℝ) / ((2 : ℝ) ^ a) - c - (p.2 : ℝ)| ≤
          ((2 : ℝ) ^ a) * r := mul_le_mul_of_nonneg_left h h2a_pos.le
      simp [h, h']
    · have h' : ¬ ((2 : ℝ) ^ a) * |t + ((p.1 : ℕ) : ℝ) / ((2 : ℝ) ^ a) - c - (p.2 : ℝ)| ≤
          ((2 : ℝ) ^ a) * r := fun hc => h ((mul_le_mul_iff_right₀ h2a_pos).mp hc)
      simp [h, h']
  have hF_sum : Summable (fun p : Fin (2 ^ a) × ℤ => G (e p)) :=
    e.summable_iff.mpr hG_sum
  rw [← Fin.sum_univ_eq_sum_range (fun j => chi c r (t + (j : ℝ) / ((2 : ℝ) ^ a)))]
  calc ∑ j : Fin (2 ^ a), chi c r (t + ((j : ℕ) : ℝ) / ((2 : ℝ) ^ a))
      = ∑ j : Fin (2 ^ a), ∑' n : ℤ, G (e (j, n)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold chi; congr 1; funext n; exact hF_eq (j, n)
    _ = ∑' j : Fin (2 ^ a), ∑' n : ℤ, G (e (j, n)) := (tsum_fintype _).symm
    _ = ∑' p : Fin (2 ^ a) × ℤ, G (e p) :=
          (hF_sum.tsum_prod' fun j => by
            have h : (fun n : ℤ => G (e (j, n))) =
                fun n : ℤ => if |t + ((j : ℕ) : ℝ) / ((2 : ℝ) ^ a) - c - (n : ℝ)| ≤ r
                             then (1 : ℝ) else 0 :=
              funext fun n => (hF_eq (j, n)).symm
            rw [h]
            exact chi_summable c r _).symm
    _ = ∑' m : ℤ, G m := e.tsum_eq G
    _ = chi (((2 : ℝ) ^ a) * c) (((2 : ℝ) ^ a) * r) (((2 : ℝ) ^ a) * t) := rfl

/-! ## 2. Integrability and integral of `chi` on `[0, 1)` -/

theorem integrableOn_finset_sum_Ico {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ico (0 : ℝ) 1) volume) :
    IntegrableOn (fun y => ∑ i ∈ s, f i y) (Ico (0 : ℝ) 1) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : IntegrableOn (f a) (Ico (0 : ℝ) 1) volume := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun y => ∑ i ∈ s, f i y) (Ico (0 : ℝ) 1) volume :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

theorem integral_finset_sum_Ico {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ico (0 : ℝ) 1) volume) :
    ∫ y in Ico (0 : ℝ) 1, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y in Ico (0 : ℝ) 1, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : IntegrableOn (f a) (Ico (0 : ℝ) 1) volume := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun y => ∑ i ∈ s, f i y) (Ico (0 : ℝ) 1) volume :=
      integrableOn_finset_sum_Ico s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, MeasureTheory.integral_add h1 h2,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem chi_eq_indicator_sum_Ico (c r : ℝ) (M : ℕ) (hM : |c| + max r 0 + 2 ≤ (M : ℝ)) :
    EqOn (chi c r)
      (fun y => ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (Icc (c + (n : ℝ) - r) (c + (n : ℝ) + r)).indicator (fun _ => (1 : ℝ)) y)
      (Ico (0 : ℝ) 1) := by
  intro y hy
  rw [chi_eq_sum_Ico c r M hM hy]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : |y - c - (n : ℝ)| ≤ r
  · have hmem : y ∈ Icc (c + (n : ℝ) - r) (c + (n : ℝ) + r) := by
      rw [abs_le] at h; exact ⟨by linarith, by linarith⟩
    simp [h, hmem]
  · have hmem : y ∉ Icc (c + (n : ℝ) - r) (c + (n : ℝ) + r) := by
      intro hm; apply h; rw [abs_le]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    simp [h, hmem]

theorem integrableOn_chi (c r : ℝ) : IntegrableOn (chi c r) (Ico (0 : ℝ) 1) volume := by
  let M : ℕ := ⌈|c| + max r 0 + 2⌉₊
  have hM : |c| + max r 0 + 2 ≤ (M : ℝ) := Nat.le_ceil _
  refine (integrableOn_finset_sum_Ico _ _ fun n _ => ?_).congr_fun
    (chi_eq_indicator_sum_Ico c r M hM).symm measurableSet_Ico
  exact (integrableOn_const (by simp [Real.volume_Ico])).indicator measurableSet_Icc

theorem integrableOn_chi_mul_chi (c₁ r₁ c₂ r₂ : ℝ) :
    IntegrableOn (fun y => chi c₁ r₁ y * chi c₂ r₂ y) (Ico (0 : ℝ) 1) volume := by
  let M₁ : ℕ := ⌈|c₁| + max r₁ 0 + 2⌉₊
  let M₂ : ℕ := ⌈|c₂| + max r₂ 0 + 2⌉₊
  have hEq : EqOn (fun y => chi c₁ r₁ y * chi c₂ r₂ y)
      (fun y => ∑ p ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ) ×ˢ Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ),
        (Icc (c₁ + (p.1 : ℝ) - r₁) (c₁ + (p.1 : ℝ) + r₁) ∩
         Icc (c₂ + (p.2 : ℝ) - r₂) (c₂ + (p.2 : ℝ) + r₂)).indicator (fun _ => (1 : ℝ)) y)
      (Ico (0 : ℝ) 1) := by
    intro y hy
    dsimp only
    rw [chi_eq_indicator_sum_Ico c₁ r₁ M₁ (Nat.le_ceil _) hy,
        chi_eq_indicator_sum_Ico c₂ r₂ M₂ (Nat.le_ceil _) hy,
        Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : y ∈ Icc (c₁ + (p.1 : ℝ) - r₁) (c₁ + (p.1 : ℝ) + r₁) <;>
    by_cases h2 : y ∈ Icc (c₂ + (p.2 : ℝ) - r₂) (c₂ + (p.2 : ℝ) + r₂) <;>
    simp [Set.indicator, h1, h2]
  refine (integrableOn_finset_sum_Ico _ _ fun p _ => ?_).congr_fun hEq.symm measurableSet_Ico
  exact (integrableOn_const (by simp [Real.volume_Ico])).indicator
    (measurableSet_Icc.inter measurableSet_Icc)

theorem integral_chi (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in Ico (0 : ℝ) 1, chi c r y = 2 * r := by
  let M : ℕ := ⌈|c| + r + 2⌉₊
  have hM : |c| + max r 0 + 2 ≤ (M : ℝ) := by
    rw [max_eq_left hr]; exact Nat.le_ceil _
  rw [setIntegral_congr_fun measurableSet_Ico (chi_eq_indicator_sum_Ico c r M hM)]
  rw [integral_finset_sum_Ico _ _ fun n _ =>
    (integrableOn_const (by simp [Real.volume_Ico])).indicator measurableSet_Icc]
  have hterm : ∀ n : ℤ,
      ∫ y in Ico (0 : ℝ) 1,
        (Icc (c + (n : ℝ) - r) (c + (n : ℝ) + r)).indicator (fun _ => (1 : ℝ)) y =
      volume.real (Icc (c - r) (c + r) ∩ Ico (-(n : ℝ)) (-(n : ℝ) + 1)) := by
    intro n
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply measurableSet_Icc]
    congr 1
    have htr : (Icc (c + (n : ℝ) - r) (c + (n : ℝ) + r) ∩ Ico (0 : ℝ) 1) =
        (fun x => x + (-(n : ℝ))) ⁻¹' (Icc (c - r) (c + r) ∩ Ico (-(n : ℝ)) (-(n : ℝ) + 1)) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Set.mem_preimage]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [htr, measure_preimage_add_right]
  simp_rw [hterm]
  have hdisj : (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ).PairwiseDisjoint
      (fun n => Icc (c - r) (c + r) ∩ Ico (-(n : ℝ)) (-(n : ℝ) + 1)) := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have h1 := hx1.2; have h2 := hx2.2
    have : (n₁ : ℝ) < (n₂ : ℝ) + 1 ∧ (n₂ : ℝ) < (n₁ : ℝ) + 1 :=
      ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
    have : n₁ < n₂ + 1 ∧ n₂ < n₁ + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  have hmeas : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      MeasurableSet (Icc (c - r) (c + r) ∩ Ico (-(n : ℝ)) (-(n : ℝ) + 1)) :=
    fun _ _ => measurableSet_Icc.inter measurableSet_Ico
  have hne_top : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      volume (Icc (c - r) (c + r) ∩ Ico (-(n : ℝ)) (-(n : ℝ) + 1)) ≠ ⊤ := fun _ _ =>
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right)
  rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas hne_top]
  have hunion : (⋃ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Icc (c - r) (c + r) ∩ Ico (-(n : ℝ)) (-(n : ℝ) + 1)) = Icc (c - r) (c + r) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx
      refine ⟨-⌊x⌋, ?_, hx, ?_⟩
      · have hMge : |c| + r + 2 ≤ (M : ℝ) := by
          have : max r 0 = r := max_eq_left hr
          linarith
        have hx_abs : |x| ≤ |c| + r := abs_le.mpr ⟨by linarith [hx.1, neg_abs_le c], by linarith [hx.2, le_abs_self c]⟩
        have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
        have hfl2 : x - 1 < (⌊x⌋ : ℝ) := Int.sub_one_lt_floor x
        have h1 : (-(M : ℤ) : ℝ) ≤ (-⌊x⌋ : ℝ) := by
          simp only [Int.cast_natCast]; linarith [(abs_le.mp hx_abs).2]
        have h2 : (-⌊x⌋ : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hx_abs).1]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · simp only [Set.mem_Ico, Int.cast_neg, neg_neg]
        exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  rw [hunion, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-! ## 3. Overlap function `phi` and pairwise integral of `chi` -/

/-- Overlap length of `[-r₁, r₁]` and `[-r₂ - Δ, r₂ - Δ]`:
    `phi r₁ r₂ Δ = max 0 (min (2 * min r₁ r₂) (r₁ + r₂ - |Δ|))`. -/
noncomputable def phi (r₁ r₂ Δ : ℝ) : ℝ :=
  max 0 (min (2 * min r₁ r₂) (r₁ + r₂ - |Δ|))

theorem phi_nonneg (r₁ r₂ Δ : ℝ) : 0 ≤ phi r₁ r₂ Δ := le_max_left _ _

theorem phi_comm (r₁ r₂ Δ : ℝ) : phi r₁ r₂ Δ = phi r₂ r₁ Δ := by
  unfold phi; rw [min_comm r₁ r₂, add_comm r₁ r₂]

theorem phi_even (r₁ r₂ Δ : ℝ) : phi r₁ r₂ (-Δ) = phi r₁ r₂ Δ := by
  unfold phi; rw [abs_neg]

theorem phi_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    phi r₁ r₂ 0 = 2 * min r₁ r₂ := by
  unfold phi
  rw [abs_zero, sub_zero]
  have h1 : 2 * min r₁ r₂ ≤ r₁ + r₂ := by
    rcases le_total r₁ r₂ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  rw [min_eq_left h1, max_eq_right (by positivity)]

theorem phi_antitone_nonneg {r₁ r₂ Δ₁ Δ₂ : ℝ} (h₁ : 0 ≤ Δ₁) (h : Δ₁ ≤ Δ₂) :
    phi r₁ r₂ Δ₂ ≤ phi r₁ r₂ Δ₁ := by
  unfold phi
  rw [abs_of_nonneg h₁, abs_of_nonneg (h₁.trans h)]
  gcongr

theorem phi_eq_zero_of_le {r₁ r₂ Δ : ℝ} (h : r₁ + r₂ ≤ |Δ|) : phi r₁ r₂ Δ = 0 := by
  unfold phi
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

theorem phi_eq_measureReal_Icc {r₁ r₂ : ℝ} (c₁ c₂ : ℝ) :
    volume.real (Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ - r₂) (c₂ + r₂)) = phi r₁ r₂ (c₁ - c₂) := by
  rw [Set.Icc_inter_Icc, Measure.real, Real.volume_Icc]
  have hdiff : min (c₁ + r₁) (c₂ + r₂) - max (c₁ - r₁) (c₂ - r₂) =
      min (2 * min r₁ r₂) (r₁ + r₂ - |c₁ - c₂|) := by
    rcases le_total c₁ c₂ with hc | hc <;>
    rcases le_total (c₁ + r₁) (c₂ + r₂) with h1 | h1 <;>
    rcases le_total (c₁ - r₁) (c₂ - r₂) with h2 | h2 <;>
    rcases le_total r₁ r₂ with hr | hr
    all_goals
      try rw [abs_of_nonpos (sub_nonpos.mpr hc)]
      try rw [abs_of_nonneg (sub_nonneg.mpr hc)]
      try rw [min_eq_left h1]
      try rw [min_eq_right h1]
      try rw [max_eq_left h2]
      try rw [max_eq_right h2]
      try rw [min_eq_left hr]
      try rw [min_eq_right hr]
      first | (rw [min_eq_left (by linarith)]; linarith) | (rw [min_eq_right (by linarith)]; linarith)
  unfold phi
  by_cases hpos : 0 ≤ min (c₁ + r₁) (c₂ + r₂) - max (c₁ - r₁) (c₂ - r₂)
  · rw [ENNReal.toReal_ofReal hpos, hdiff, max_eq_right (by linarith)]
  · push Not at hpos
    rw [ENNReal.ofReal_of_nonpos hpos.le, ENNReal.toReal_zero, max_eq_left (by linarith)]

theorem phi_summable_shift (r₁ r₂ δ : ℝ) :
    Summable (fun n : ℤ => phi r₁ r₂ (δ - (n : ℝ))) := by
  let M : ℕ := ⌈|δ| + max r₁ 0 + max r₂ 0 + 2⌉₊
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) (M : ℤ)) fun n hn => ?_
  apply phi_eq_zero_of_le
  by_contra hlt
  push Not at hlt
  apply hn
  have h1 : |(n : ℝ)| ≤ |δ| + |δ - (n : ℝ)| := by
    have hs : (n : ℝ) = δ - (δ - (n : ℝ)) := by ring
    conv_lhs => rw [hs]
    exact abs_sub _ _
  have hM : |δ| + max r₁ 0 + max r₂ 0 + 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hr₁ : r₁ ≤ max r₁ 0 := le_max_left _ _
  have hr₂ : r₂ ≤ max r₂ 0 := le_max_left _ _
  have hle : -(M : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (M : ℝ) := abs_le.mp (by linarith)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

theorem integral_chi_mul_chi (c₁ c₂ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ∫ y in Ico (0 : ℝ) 1, chi c₁ r₁ y * chi c₂ r₂ y =
      ∑' n : ℤ, phi r₁ r₂ (c₁ - c₂ - (n : ℝ)) := by
  let M₁ : ℕ := ⌈|c₁| + r₁ + 2⌉₊
  let M₂ : ℕ := ⌈|c₂| + r₂ + 2⌉₊
  let K : ℕ := M₁ + M₂ + 2
  have hM₁ : |c₁| + max r₁ 0 + 2 ≤ (M₁ : ℝ) := by rw [max_eq_left hr₁]; exact Nat.le_ceil _
  have hM₂ : |c₂| + max r₂ 0 + 2 ≤ (M₂ : ℝ) := by rw [max_eq_left hr₂]; exact Nat.le_ceil _
  have hEq : EqOn (fun y => chi c₁ r₁ y * chi c₂ r₂ y)
      (fun y => ∑ n₁ ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ),
        ∑ n₂ ∈ Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ),
          (Icc (c₁ + (n₁ : ℝ) - r₁) (c₁ + (n₁ : ℝ) + r₁) ∩
           Icc (c₂ + (n₂ : ℝ) - r₂) (c₂ + (n₂ : ℝ) + r₂)).indicator (fun _ => (1 : ℝ)) y)
      (Ico (0 : ℝ) 1) := by
    intro y hy
    dsimp only
    rw [chi_eq_indicator_sum_Ico c₁ r₁ M₁ hM₁ hy,
        chi_eq_indicator_sum_Ico c₂ r₂ M₂ hM₂ hy, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases h1 : y ∈ Icc (c₁ + (n₁ : ℝ) - r₁) (c₁ + (n₁ : ℝ) + r₁) <;>
    by_cases h2 : y ∈ Icc (c₂ + (n₂ : ℝ) - r₂) (c₂ + (n₂ : ℝ) + r₂) <;>
    simp [Set.indicator, h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ico hEq]
  rw [integral_finset_sum_Ico _ _ fun n₁ _ => integrableOn_finset_sum_Ico _ _ fun n₂ _ =>
    (integrableOn_const (by simp [Real.volume_Ico])).indicator (measurableSet_Icc.inter measurableSet_Icc)]
  rw [Finset.sum_congr rfl fun n₁ _ => integral_finset_sum_Ico _ _ fun n₂ _ =>
    (integrableOn_const (by simp [Real.volume_Ico])).indicator (measurableSet_Icc.inter measurableSet_Icc)]
  have hterm : ∀ n₁ n₂ : ℤ,
      ∫ y in Ico (0 : ℝ) 1,
        (Icc (c₁ + (n₁ : ℝ) - r₁) (c₁ + (n₁ : ℝ) + r₁) ∩
         Icc (c₂ + (n₂ : ℝ) - r₂) (c₂ + (n₂ : ℝ) + r₂)).indicator (fun _ => (1 : ℝ)) y =
      volume.real ((Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + ((n₂ - n₁ : ℤ) : ℝ) - r₂)
        (c₂ + ((n₂ - n₁ : ℤ) : ℝ) + r₂)) ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) := by
    intro n₁ n₂
    have hmeas : MeasurableSet (Icc (c₁ + (n₁ : ℝ) - r₁) (c₁ + (n₁ : ℝ) + r₁) ∩
        Icc (c₂ + (n₂ : ℝ) - r₂) (c₂ + (n₂ : ℝ) + r₂)) :=
      measurableSet_Icc.inter measurableSet_Icc
    rw [MeasureTheory.integral_indicator hmeas, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply hmeas]
    congr 1
    have htr : ((Icc (c₁ + (n₁ : ℝ) - r₁) (c₁ + (n₁ : ℝ) + r₁) ∩
        Icc (c₂ + (n₂ : ℝ) - r₂) (c₂ + (n₂ : ℝ) + r₂)) ∩ Ico (0 : ℝ) 1) =
        (fun x => x + (-(n₁ : ℝ))) ⁻¹'
          ((Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + ((n₂ - n₁ : ℤ) : ℝ) - r₂)
            (c₂ + ((n₂ - n₁ : ℤ) : ℝ) + r₂)) ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Set.mem_preimage, Int.cast_sub]
      constructor <;> rintro ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, ⟨c3, c4⟩⟩ <;>
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
    rw [htr, measure_preimage_add_right]
  simp_rw [hterm]
  -- Reindex n = n₂ - n₁ ∈ Icc (-K) K
  have htsum : ∑' n : ℤ, phi r₁ r₂ (c₁ - c₂ - (n : ℝ)) =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), phi r₁ r₂ (c₁ - c₂ - (n : ℝ)) := by
    refine tsum_eq_sum fun n hn => phi_eq_zero_of_le ?_
    by_contra hlt; push Not at hlt; apply hn
    have h1 : |(n : ℝ)| ≤ |c₁ - c₂| + |c₁ - c₂ - (n : ℝ)| := by
      have hs : (n : ℝ) = (c₁ - c₂) - (c₁ - c₂ - (n : ℝ)) := by ring
      conv_lhs => rw [hs]
      exact abs_sub _ _
    have hc12 : |c₁ - c₂| ≤ |c₁| + |c₂| := abs_sub c₁ c₂
    have hKge : (M₁ : ℝ) + (M₂ : ℝ) + 2 ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    have hle : -(K : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (K : ℝ) := abs_le.mp (by
      have := hM₁; have := hM₂; rw [max_eq_left hr₁] at *; rw [max_eq_left hr₂] at *; linarith)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  rw [htsum]
  -- For each n₁ ∈ Icc (-M₁) M₁, extending n₂ from Icc (-M₂) M₂ to {n₁ + n | n ∈ Icc (-K) K} adds only 0-measure terms
  have hinner : ∀ n₁ ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ),
      ∑ n₂ ∈ Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ),
        volume.real ((Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + ((n₂ - n₁ : ℤ) : ℝ) - r₂)
          (c₂ + ((n₂ - n₁ : ℤ) : ℝ) + r₂)) ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        volume.real ((Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + (n : ℝ) - r₂)
          (c₂ + (n : ℝ) + r₂)) ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) := by
    intro n₁ hn₁
    rw [Finset.mem_Icc] at hn₁
    -- Reindex LHS by n = n₂ - n₁
    have hsub : (Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ)).image (fun n₂ => n₂ - n₁) ⊆
        Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨n₂, hn₂, rfl⟩
      rw [Finset.mem_Icc] at hn₂ ⊢
      dsimp [K]; omega
    have hinj : Set.InjOn (fun n₂ : ℤ => n₂ - n₁) (Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ)) :=
      fun _ _ _ _ h => by dsimp only at h; omega
    rw [← Finset.sum_image (f := fun n : ℤ =>
        volume.real ((Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + (n : ℝ) - r₂)
          (c₂ + (n : ℝ) + r₂)) ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1))) (by
            intro a ha b hb h; exact hinj ha hb h)]
    refine Finset.sum_subset hsub fun n _ hn_not => ?_
    -- If n ∉ image, then n₂ := n + n₁ ∉ Icc (-M₂) M₂, so the intersection is empty!
    have hn₂_not : n + n₁ ∉ Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ) := by
      intro hmem
      apply hn_not
      exact Finset.mem_image.mpr ⟨n + n₁, hmem, by omega⟩
    have hempty : ((Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + (n : ℝ) - r₂) (c₂ + (n : ℝ) + r₂)) ∩
        Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, ⟨hb1, hb2⟩⟩, ⟨hc1, hc2⟩⟩
      -- Then y = x + n₁ ∈ [0, 1) and |y - c₂ - (n + n₁)| ≤ r₂, contradicting hn₂_not!
      have hy : x + (n₁ : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have habs : |(x + (n₁ : ℝ)) - c₂ - ((n + n₁ : ℤ) : ℝ)| ≤ r₂ := by
        rw [abs_le]; push_cast; exact ⟨by linarith, by linarith⟩
      have h1 : |((n + n₁ : ℤ) : ℝ)| ≤ |x + (n₁ : ℝ) - c₂| + |(x + (n₁ : ℝ)) - c₂ - ((n + n₁ : ℤ) : ℝ)| := by
        have hs : ((n + n₁ : ℤ) : ℝ) = (x + (n₁ : ℝ) - c₂) - ((x + (n₁ : ℝ)) - c₂ - ((n + n₁ : ℤ) : ℝ)) := by ring
        conv_lhs => rw [hs]
        exact abs_sub _ _
      have hy_abs : |x + (n₁ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      have hyc : |x + (n₁ : ℝ) - c₂| ≤ 1 + |c₂| := (abs_sub _ _).trans (by linarith)
      have hM₂' : |c₂| + r₂ + 2 ≤ (M₂ : ℝ) := by rw [max_eq_left hr₂] at hM₂; exact hM₂
      have hle : -(M₂ : ℝ) ≤ ((n + n₁ : ℤ) : ℝ) ∧ ((n + n₁ : ℤ) : ℝ) ≤ (M₂ : ℝ) :=
        abs_le.mp (by linarith)
      exact hn₂_not (Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩)
    rw [hempty]; simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  -- Collapse sum over n₁ ∈ Icc (-M₁) M₁ to volume.real (Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + n - r₂) (c₂ + n + r₂))
  let A := Icc (c₁ - r₁) (c₁ + r₁) ∩ Icc (c₂ + (n : ℝ) - r₂) (c₂ + (n : ℝ) + r₂)
  have hdisj : (Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ) : Set ℤ).PairwiseDisjoint
      (fun n₁ => A ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) := by
    intro a _ b _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have h1 := hx1.2; have h2 := hx2.2
    have : (a : ℝ) < (b : ℝ) + 1 ∧ (b : ℝ) < (a : ℝ) + 1 :=
      ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
    have : a < b + 1 ∧ b < a + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  have hmeas : ∀ n₁ ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ),
      MeasurableSet (A ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) :=
    fun _ _ => (measurableSet_Icc.inter measurableSet_Icc).inter measurableSet_Ico
  have hne_top : ∀ n₁ ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ),
      volume (A ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) ≠ ⊤ := fun _ _ =>
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right)
  rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas hne_top]
  have hunion : (⋃ n₁ ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ), A ∩ Ico (-(n₁ : ℝ)) (-(n₁ : ℝ) + 1)) = A := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx
      refine ⟨-⌊x⌋, ?_, hx, ?_⟩
      · have hx1 := hx.1
        have hM₁' : |c₁| + r₁ + 2 ≤ (M₁ : ℝ) := by rw [max_eq_left hr₁] at hM₁; exact hM₁
        have hx_abs : |x| ≤ |c₁| + r₁ := abs_le.mpr ⟨by linarith [hx1.1, neg_abs_le c₁], by linarith [hx1.2, le_abs_self c₁]⟩
        have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
        have hfl2 : x - 1 < (⌊x⌋ : ℝ) := Int.sub_one_lt_floor x
        have h1 : (-(M₁ : ℤ) : ℝ) ≤ (-⌊x⌋ : ℝ) := by
          simp only [Int.cast_natCast]; linarith [(abs_le.mp hx_abs).2]
        have h2 : (-⌊x⌋ : ℝ) ≤ (M₁ : ℝ) := by linarith [(abs_le.mp hx_abs).1]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · simp only [Set.mem_Ico, Int.cast_neg, neg_neg]
        exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  rw [hunion]
  have hphi := phi_eq_measureReal_Icc (r₁ := r₁) (r₂ := r₂) c₁ (c₂ + (n : ℝ))
  have hsub : c₁ - (c₂ + (n : ℝ)) = c₁ - c₂ - (n : ℝ) := by ring
  rw [hsub] at hphi
  exact hphi

/-! ## 4. Integral of `phi` and grid sum bounds -/

theorem continuous_phi (r₁ r₂ : ℝ) : Continuous (phi r₁ r₂) := by
  unfold phi
  fun_prop

theorem integral_phi_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ∫ Δ in (0 : ℝ)..(r₁ + r₂), phi r₁ r₂ Δ = 2 * r₁ * r₂ := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · push Not at hle
    have h := this hr₂ hr₁ hle.le
    have hcomm : (fun Δ => phi r₁ r₂ Δ) = fun Δ => phi r₂ r₁ Δ := funext (phi_comm r₁ r₂)
    rw [hcomm, add_comm r₁ r₂, h]; ring
  have hint : ∀ a b : ℝ, IntervalIntegrable (phi r₁ r₂) volume a b :=
    fun a b => (continuous_phi r₁ r₂).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (r₂ - r₁)) (hint (r₂ - r₁) (r₁ + r₂))]
  have h1 : ∫ Δ in (0 : ℝ)..(r₂ - r₁), phi r₁ r₂ Δ = 2 * r₁ * (r₂ - r₁) := by
    have heq : EqOn (phi r₁ r₂) (fun _ => 2 * r₁) (uIcc 0 (r₂ - r₁)) := by
      intro Δ hΔ
      rw [Set.uIcc_of_le (by linarith)] at hΔ
      unfold phi
      rw [abs_of_nonneg hΔ.1, min_eq_left hle, min_eq_left (by linarith [hΔ.2]),
          max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 : ∫ Δ in (r₂ - r₁)..(r₁ + r₂), phi r₁ r₂ Δ = 2 * r₁ ^ 2 := by
    have heq : EqOn (phi r₁ r₂) (fun Δ => r₁ + r₂ - Δ) (uIcc (r₂ - r₁) (r₁ + r₂)) := by
      intro Δ hΔ
      rw [Set.uIcc_of_le (by linarith)] at hΔ
      unfold phi
      rw [abs_of_nonneg (by linarith [hΔ.1]), min_eq_left hle, min_eq_right (by linarith [hΔ.1]),
          max_eq_right (by linarith [hΔ.2])]
    rw [intervalIntegral.integral_congr heq]
    have hsub : ∫ Δ in (r₂ - r₁)..(r₁ + r₂), (r₁ + r₂ - Δ) =
        (∫ _Δ in (r₂ - r₁)..(r₁ + r₂), (r₁ + r₂)) - ∫ Δ in (r₂ - r₁)..(r₁ + r₂), Δ :=
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [h1, h2]; ring

theorem sum_phi_grid_pos {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {M : ℕ} (hM : 0 < M) (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, phi r₁ r₂ ((h : ℝ) / (M : ℝ)) ≤ (M : ℝ) * (2 * r₁ * r₂) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hint : ∀ a b : ℝ, IntervalIntegrable (phi r₁ r₂) volume a b :=
    fun a b => (continuous_phi r₁ r₂).intervalIntegrable a b
  have hstep : ∀ h : ℕ, 1 ≤ h →
      (1 / (M : ℝ)) * phi r₁ r₂ ((h : ℝ) / (M : ℝ)) ≤
        ∫ x in (((h - 1 : ℕ) : ℝ) / (M : ℝ))..((h : ℝ) / (M : ℝ)), phi r₁ r₂ x := by
    intro h hh
    have hle : (((h - 1 : ℕ) : ℝ) / (M : ℝ)) ≤ ((h : ℝ) / (M : ℝ)) := by
      gcongr; exact_mod_cast Nat.sub_le h 1
    have hconst : (1 / (M : ℝ)) * phi r₁ r₂ ((h : ℝ) / (M : ℝ)) =
        ∫ _x in (((h - 1 : ℕ) : ℝ) / (M : ℝ))..((h : ℝ) / (M : ℝ)),
          phi r₁ r₂ ((h : ℝ) / (M : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hsub : ((h : ℝ) / (M : ℝ)) - (((h - 1 : ℕ) : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
        rw [Nat.cast_sub hh, Nat.cast_one]; ring
      rw [hsub]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint _ _) fun x hx => ?_
    exact phi_antitone_nonneg (by positivity |> fun h0 => le_trans h0 hx.1) hx.2
  have hsum_le : (1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 H, phi r₁ r₂ ((h : ℝ) / (M : ℝ)) ≤
      ∫ x in (0 : ℝ)..((H : ℝ) / (M : ℝ)), phi r₁ r₂ x := by
    rw [Finset.mul_sum]
    have h1 : ∑ h ∈ Finset.Icc 1 H, (1 / (M : ℝ)) * phi r₁ r₂ ((h : ℝ) / (M : ℝ)) ≤
        ∑ h ∈ Finset.Icc 1 H, ∫ x in (((h - 1 : ℕ) : ℝ) / (M : ℝ))..((h : ℝ) / (M : ℝ)),
          phi r₁ r₂ x :=
      Finset.sum_le_sum fun h hh => hstep h (Finset.mem_Icc.mp hh).1
    have h2 : ∑ h ∈ Finset.Icc 1 H,
        ∫ x in (((h - 1 : ℕ) : ℝ) / (M : ℝ))..((h : ℝ) / (M : ℝ)), phi r₁ r₂ x =
        ∫ x in (0 : ℝ)..((H : ℝ) / (M : ℝ)), phi r₁ r₂ x := by
      clear h1
      induction H with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, add_comm]
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]
        exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
    exact h1.trans_eq h2
  -- Compare ∫_0^{H/M} phi ≤ ∫_0^{r₁ + r₂} phi = 2 r₁ r₂
  have hint_le : ∫ x in (0 : ℝ)..((H : ℝ) / (M : ℝ)), phi r₁ r₂ x ≤ 2 * r₁ * r₂ := by
    rw [← integral_phi_nonneg hr₁ hr₂]
    rcases le_total ((H : ℝ) / (M : ℝ)) (r₁ + r₂) with hHM | hHM
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 ((H : ℝ) / (M : ℝ)))
            (hint ((H : ℝ) / (M : ℝ)) (r₁ + r₂))]
      have hnn : 0 ≤ ∫ x in ((H : ℝ) / (M : ℝ))..(r₁ + r₂), phi r₁ r₂ x :=
        intervalIntegral.integral_nonneg hHM fun x _ => phi_nonneg _ _ _
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (r₁ + r₂))
            (hint (r₁ + r₂) ((H : ℝ) / (M : ℝ)))]
      have hzero : ∫ x in (r₁ + r₂)..((H : ℝ) / (M : ℝ)), phi r₁ r₂ x = 0 := by
        have heq : EqOn (phi r₁ r₂) (fun _ => 0) (uIcc (r₁ + r₂) ((H : ℝ) / (M : ℝ))) := by
          intro x hx
          rw [Set.uIcc_of_le hHM] at hx
          exact phi_eq_zero_of_le (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1)
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      linarith
  have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans hint_le) hMR.le
  have hcancel : (M : ℝ) * ((1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 H, phi r₁ r₂ ((h : ℝ) / (M : ℝ))) =
      ∑ h ∈ Finset.Icc 1 H, phi r₁ r₂ ((h : ℝ) / (M : ℝ)) := by field_simp
  linarith

theorem sum_phi_grid_ne_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {M : ℕ} (hM : 0 < M) (H : ℕ) :
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, phi r₁ r₂ ((h : ℝ) / (M : ℝ)) ≤
      (M : ℝ) * (4 * r₁ * r₂) := by
  have hsplit : (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 =
      ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ))) ∪
      ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ))) := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hne, hlo, hhi⟩
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · right; refine ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
  have hdisj : Disjoint ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k2, hk2, hk⟩
    rw [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by omega)]
  have hneg_eq : ∑ k ∈ Finset.Icc 1 H, phi r₁ r₂ (((-(k : ℤ) : ℤ) : ℝ) / (M : ℝ)) =
      ∑ k ∈ Finset.Icc 1 H, phi r₁ r₂ ((k : ℝ) / (M : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Int.cast_neg, Int.cast_natCast, neg_div, phi_even]
  rw [hneg_eq]
  have hpos_eq : ∑ k ∈ Finset.Icc 1 H, phi r₁ r₂ (((k : ℤ) : ℝ) / (M : ℝ)) =
      ∑ k ∈ Finset.Icc 1 H, phi r₁ r₂ ((k : ℝ) / (M : ℝ)) := by
    simp only [Int.cast_natCast]
  rw [hpos_eq]
  have hpos := sum_phi_grid_pos hr₁ hr₂ hM H
  linarith

/-! ## 5. Full-grid pair off-diagonal bound -/

theorem full_grid_pair_offdiag {u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ∑ z₁ ∈ Finset.range u, ∑ z₂ ∈ Finset.range w,
      ∑' n : ℤ, (if (z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ) ≠ 0
                 then phi r₁ r₂ ((z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ)) else 0) ≤
      ((u : ℝ) * (2 * r₁)) * ((w : ℝ) * (2 * r₂)) := by
  let g : ℕ := Nat.gcd u w
  let M : ℕ := Nat.lcm u w
  have hg : 0 < g := Nat.gcd_pos_of_pos_left w hu
  have hM : 0 < M := Nat.lcm_pos hu hw
  let u' : ℕ := u / g
  let w' : ℕ := w / g
  have hu_eq : g * u' = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u w)
  have hw_eq : g * w' = w := Nat.mul_div_cancel' (Nat.gcd_dvd_right u w)
  have hcop : Nat.Coprime u' w' := Nat.coprime_div_gcd_div_gcd hg
  have hgm : g * M = u * w := Nat.gcd_mul_lcm u w
  have hu'w : u' * w = M := by
    have : g * (u' * w) = g * M := by rw [← mul_assoc, hu_eq, hgm]
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hw'u : w' * u = M := by
    have : g * (w' * u) = g * M := by rw [← mul_assoc, hw_eq, mul_comm w u, hgm]
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Choose H large enough that phi r₁ r₂ (h / M) = 0 for |h| > H
  let H : ℕ := ⌈(M : ℝ) * (r₁ + r₂) + 2⌉₊
  let S_h := (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0
  let N_bound : ℕ := ⌈r₁ + r₂ + 4⌉₊
  -- Express each inner tsum as a finite sum over n ∈ Icc (-N_bound) N_bound
  have hinner : ∀ z₁ ∈ Finset.range u, ∀ z₂ ∈ Finset.range w,
      (∑' n : ℤ, if (z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ) ≠ 0
                  then phi r₁ r₂ ((z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ)) else 0) =
      ∑ n ∈ Finset.Icc (-(N_bound : ℤ)) (N_bound : ℤ),
        if (z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ) ≠ 0
        then phi r₁ r₂ ((z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ)) else 0 := by
    intro z₁ hz₁ z₂ hz₂
    refine tsum_eq_sum fun n hn => ?_
    split_ifs with hne
    · apply phi_eq_zero_of_le
      by_contra hlt; push Not at hlt; apply hn
      have hz₁_lt : (z₁ : ℝ) / (u : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr hu)]; exact_mod_cast Finset.mem_range.mp hz₁
      have hz₂_lt : (z₂ : ℝ) / (w : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr hw)]; exact_mod_cast Finset.mem_range.mp hz₂
      have hz₁_nn : (0 : ℝ) ≤ (z₁ : ℝ) / (u : ℝ) := by positivity
      have hz₂_nn : (0 : ℝ) ≤ (z₂ : ℝ) / (w : ℝ) := by positivity
      have hdiff_abs : |(z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hn_abs : |(n : ℝ)| ≤ 1 + (r₁ + r₂) := by
        have hs : (n : ℝ) = ((z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ)) -
            ((z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ)) := by ring
        have htri : |(n : ℝ)| ≤ |(z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ)| +
            |(z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ)| := by
          conv_lhs => rw [hs]
          exact abs_sub _ _
        linarith
      have hNb : r₁ + r₂ + 4 ≤ (N_bound : ℝ) := Nat.le_ceil _
      have hle : -(N_bound : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N_bound : ℝ) := abs_le.mp (by linarith)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
    · rfl
  rw [Finset.sum_congr rfl fun z₁ hz₁ => Finset.sum_congr rfl fun z₂ hz₂ => hinner z₁ hz₁ z₂ hz₂]
  -- Group triples (z₁, z₂, n) by h = z₁ * w' - z₂ * u' - n * M
  let T := (Finset.range u ×ˢ Finset.range w) ×ˢ Finset.Icc (-(N_bound : ℤ)) (N_bound : ℤ)
  let f : (ℕ × ℕ) × ℤ → ℤ := fun t => (t.1.1 : ℤ) * (w' : ℤ) - (t.1.2 : ℤ) * (u' : ℤ) - t.2 * (M : ℤ)
  have hval : ∀ t : (ℕ × ℕ) × ℤ,
      (t.1.1 : ℝ) / (u : ℝ) - (t.1.2 : ℝ) / (w : ℝ) - (t.2 : ℝ) = ((f t : ℤ) : ℝ) / (M : ℝ) := by
    intro t
    have huR : (u : ℝ) ≠ 0 := (Nat.cast_pos.mpr hu).ne'
    have hwR : (w : ℝ) ≠ 0 := (Nat.cast_pos.mpr hw).ne'
    have hMR' : (M : ℝ) ≠ 0 := hMR.ne'
    have h1 : (u' : ℝ) * (w : ℝ) = (M : ℝ) := by exact_mod_cast hu'w
    have h2 : (w' : ℝ) * (u : ℝ) = (M : ℝ) := by exact_mod_cast hw'u
    dsimp only [f]; push_cast
    field_simp
    calc ((t.1.1 : ℝ) * (w : ℝ) - (u : ℝ) * (t.1.2 : ℝ) - (u : ℝ) * (w : ℝ) * (t.2 : ℝ)) * (M : ℝ)
        = (t.1.1 : ℝ) * (w : ℝ) * (M : ℝ) - (u : ℝ) * (t.1.2 : ℝ) * (M : ℝ) -
          (u : ℝ) * (w : ℝ) * (t.2 : ℝ) * (M : ℝ) := by ring
      _ = (t.1.1 : ℝ) * (w : ℝ) * ((w' : ℝ) * (u : ℝ)) -
          (u : ℝ) * (t.1.2 : ℝ) * ((u' : ℝ) * (w : ℝ)) -
          (u : ℝ) * (w : ℝ) * (t.2 : ℝ) * (M : ℝ) := by rw [h2, h1]
      _ = (u : ℝ) * (w : ℝ) * ((t.1.1 : ℝ) * (w' : ℝ) - (t.1.2 : ℝ) * (u' : ℝ) - (t.2 : ℝ) * (M : ℝ)) := by
            ring
  have hlhs_T : ∑ z₁ ∈ Finset.range u, ∑ z₂ ∈ Finset.range w,
      ∑ n ∈ Finset.Icc (-(N_bound : ℤ)) (N_bound : ℤ),
        (if (z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ) ≠ 0
         then phi r₁ r₂ ((z₁ : ℝ) / (u : ℝ) - (z₂ : ℝ) / (w : ℝ) - (n : ℝ)) else 0) =
      ∑ t ∈ T, if f t ∈ S_h then phi r₁ r₂ ((f t : ℝ) / (M : ℝ)) else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hval t]
    by_cases h0 : f t = 0
    · simp [h0, S_h]
    · have hne : ((f t : ℤ) : ℝ) / (M : ℝ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr h0) hMR.ne'
      by_cases hmem : f t ∈ S_h
      · simp [hne, hmem]
      · rw [ite_eq_left_iff.mpr (fun h => (h hne).elim), ite_eq_right_iff.mpr (fun h => (hmem h).elim)]
        apply phi_eq_zero_of_le
        by_contra hlt; push Not at hlt; apply hmem
        have hHge : (M : ℝ) * (r₁ + r₂) + 2 ≤ (H : ℝ) := Nat.le_ceil _
        rw [abs_div, abs_of_pos hMR, div_lt_iff₀ hMR] at hlt
        have hle : -(H : ℝ) ≤ (f t : ℝ) ∧ (f t : ℝ) ≤ (H : ℝ) := abs_le.mp (by linarith)
        exact Finset.mem_erase.mpr ⟨h0, Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩⟩
  rw [hlhs_T]
  -- Fiber bound: for each k ∈ S_h, at most g elements t ∈ T have f t = k
  have hfiber : ∀ k ∈ S_h, (T.filter (fun t => f t = k)).card ≤ g := by
    intro k _
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × ℤ => t.1.1 / u') (T.filter (fun t => f t = k)) := by
      intro t₁ ht₁ t₂ ht₂ hq
      simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_product, Finset.mem_range] at ht₁ ht₂
      obtain ⟨⟨⟨hz₁, hw₁⟩, _⟩, hf₁⟩ := ht₁
      obtain ⟨⟨⟨hz₂, hw₂⟩, _⟩, hf₂⟩ := ht₂
      have hdiff : ((t₁.1.1 : ℤ) - (t₂.1.1 : ℤ)) * (w' : ℤ) -
          ((t₁.1.2 : ℤ) - (t₂.1.2 : ℤ)) * (u' : ℤ) = (t₁.2 - t₂.2) * (M : ℤ) := by
        dsimp only [f] at hf₁ hf₂; linarith
      -- Step 1: u' ∣ (t₁.1.1 - t₂.1.1) * w', so u' ∣ t₁.1.1 - t₂.1.1
      have hu'_dvd_M : (u' : ℤ) ∣ (M : ℤ) := ⟨(w : ℤ), by exact_mod_cast hu'w.symm⟩
      have hu'_dvd_mul : (u' : ℤ) ∣ ((t₁.1.1 : ℤ) - (t₂.1.1 : ℤ)) * (w' : ℤ) := by
        obtain ⟨c, hc⟩ := hu'_dvd_M
        refine ⟨(t₁.1.2 : ℤ) - (t₂.1.2 : ℤ) + (t₁.2 - t₂.2) * c, ?_⟩
        rw [hc] at hdiff
        linarith
      have hcopZ : IsCoprime (u' : ℤ) (w' : ℤ) := hcop.isCoprime
      have hu'_dvd_z1 : (u' : ℤ) ∣ (t₁.1.1 : ℤ) - (t₂.1.1 : ℤ) :=
        hcopZ.dvd_of_dvd_mul_right hu'_dvd_mul
      have hmod_z1 : t₁.1.1 % u' = t₂.1.1 % u' := by
        have h1 : (t₁.1.1 : ℤ) ≡ (t₂.1.1 : ℤ) [ZMOD (u' : ℤ)] := Int.modEq_iff_dvd.mpr (by
          obtain ⟨c, hc⟩ := hu'_dvd_z1; exact ⟨-c, by linarith⟩)
        exact_mod_cast h1
      have hz1_eq : t₁.1.1 = t₂.1.1 := by
        dsimp only at hq
        rw [← Nat.div_add_mod t₁.1.1 u', ← Nat.div_add_mod t₂.1.1 u', hq, hmod_z1]
      -- Step 2: w ∣ t₁.1.2 - t₂.1.2, so t₁.1.2 = t₂.1.2
      have hu'_pos : 0 < u' := Nat.div_pos (Nat.gcd_le_left w hu) hg
      have hsub2 : -((t₁.1.2 : ℤ) - (t₂.1.2 : ℤ)) * (u' : ℤ) = (t₁.2 - t₂.2) * ((u' : ℤ) * (w : ℤ)) := by
        rw [hz1_eq] at hdiff
        have hM_eq : (M : ℤ) = (u' : ℤ) * (w : ℤ) := by exact_mod_cast hu'w.symm
        rw [hM_eq] at hdiff; linarith
      have hw_dvd : (w : ℤ) ∣ (t₁.1.2 : ℤ) - (t₂.1.2 : ℤ) := by
        have hu'Z : (u' : ℤ) ≠ 0 := by omega
        have hcancel : -((t₁.1.2 : ℤ) - (t₂.1.2 : ℤ)) = (t₁.2 - t₂.2) * (w : ℤ) :=
          mul_right_cancel₀ hu'Z (by linarith)
        exact ⟨-(t₁.2 - t₂.2), by linarith⟩
      have hz2_eq : t₁.1.2 = t₂.1.2 := by
        obtain ⟨c, hc⟩ := hw_dvd
        have hlt : -(w : ℤ) < (t₁.1.2 : ℤ) - (t₂.1.2 : ℤ) ∧ (t₁.1.2 : ℤ) - (t₂.1.2 : ℤ) < (w : ℤ) := by
          omega
        have hc0 : c = 0 := by nlinarith
        rw [hc0, mul_zero] at hc
        omega
      -- Step 3: t₁.2 = t₂.2
      have hn_eq : t₁.2 = t₂.2 := by
        rw [hz1_eq, hz2_eq] at hdiff
        have hMZ : (M : ℤ) ≠ 0 := by omega
        have : (t₁.2 - t₂.2) * (M : ℤ) = 0 := by linarith
        have := mul_eq_zero.mp this
        omega
      ext <;> assumption
    have hmaps : Set.MapsTo (fun t : (ℕ × ℕ) × ℤ => t.1.1 / u')
        (T.filter (fun t => f t = k)) (Finset.range g) := by
      intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_product, Finset.mem_range] at ht ⊢
      have hu'_pos : 0 < u' := Nat.div_pos (Nat.gcd_le_left w hu) hg
      exact (Nat.div_lt_iff_lt_mul hu'_pos).mpr (by rw [mul_comm]; linarith [ht.1.1.1, hu_eq])
    calc (T.filter (fun t => f t = k)).card
        ≤ (Finset.range g).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = g := Finset.card_range g
  -- Group the sum over T by k = f t ∈ S_h
  have hgroup : ∑ t ∈ T, (if f t ∈ S_h then phi r₁ r₂ ((f t : ℝ) / (M : ℝ)) else 0) =
      ∑ k ∈ S_h, ((T.filter (fun t => f t = k)).card : ℝ) * phi r₁ r₂ ((k : ℝ) / (M : ℝ)) := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S_h) (fun t ht => (Finset.mem_filter.mp ht).2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hfilt : (T.filter (fun t => f t ∈ S_h)).filter (fun t => f t = k) =
        T.filter (fun t => f t = k) := by
      ext t; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hT, _⟩, rfl⟩; exact ⟨hT, rfl⟩
      · rintro ⟨hT, rfl⟩; exact ⟨⟨hT, hk⟩, rfl⟩
    rw [hfilt]
    calc ∑ t ∈ T.filter (fun t => f t = k), phi r₁ r₂ ((f t : ℝ) / (M : ℝ))
        = ∑ _t ∈ T.filter (fun t => f t = k), phi r₁ r₂ ((k : ℝ) / (M : ℝ)) :=
            Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      _ = ((T.filter (fun t => f t = k)).card : ℝ) * phi r₁ r₂ ((k : ℝ) / (M : ℝ)) := by
            simp [nsmul_eq_mul]
  rw [hgroup]
  calc ∑ k ∈ S_h, ((T.filter (fun t => f t = k)).card : ℝ) * phi r₁ r₂ ((k : ℝ) / (M : ℝ))
      ≤ ∑ k ∈ S_h, (g : ℝ) * phi r₁ r₂ ((k : ℝ) / (M : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber k hk) (phi_nonneg _ _ _)
    _ = (g : ℝ) * ∑ k ∈ S_h, phi r₁ r₂ ((k : ℝ) / (M : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ (g : ℝ) * ((M : ℝ) * (4 * r₁ * r₂)) :=
          mul_le_mul_of_nonneg_left (sum_phi_grid_ne_zero hr₁ hr₂ hM H) (Nat.cast_nonneg g)
    _ = ((u : ℝ) * (2 * r₁)) * ((w : ℝ) * (2 * r₂)) := by
          have hgmR : (g : ℝ) * (M : ℝ) = (u : ℝ) * (w : ℝ) := by exact_mod_cast hgm
          rw [← mul_assoc, hgmR]; ring

end DoublingChainsN13
