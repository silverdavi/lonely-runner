import Periodized

open Filter Topology Set MeasureTheory
open scoped BigOperators

namespace DoublingChainsN13

/-! ## 1. Elementary Cauchy–Schwarz on `[0, 1)` -/

theorem sq_integral_mul_le_Ico {f g : ℝ → ℝ}
    (hf2 : IntegrableOn (fun t => f t ^ 2) (Ico (0 : ℝ) 1) volume)
    (hfg : IntegrableOn (fun t => f t * g t) (Ico (0 : ℝ) 1) volume)
    (hg2 : IntegrableOn (fun t => g t ^ 2) (Ico (0 : ℝ) 1) volume) :
    (∫ t in Ico (0 : ℝ) 1, f t * g t) ^ 2 ≤
      (∫ t in Ico (0 : ℝ) 1, f t ^ 2) * (∫ t in Ico (0 : ℝ) 1, g t ^ 2) := by
  set A := ∫ t in Ico (0 : ℝ) 1, f t ^ 2
  set B := ∫ t in Ico (0 : ℝ) 1, f t * g t
  set C := ∫ t in Ico (0 : ℝ) 1, g t ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ A - 2 * lam * B + lam ^ 2 * C := by
    intro lam
    have hnn : 0 ≤ ∫ t in Ico (0 : ℝ) 1, (f t - lam * g t) ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ico fun t _ => sq_nonneg _
    have hexp : (fun t => (f t - lam * g t) ^ 2) =
        fun t => f t ^ 2 - (2 * lam) * (f t * g t) + lam ^ 2 * g t ^ 2 := by
      funext t; ring
    rw [hexp] at hnn
    have h1 : IntegrableOn (fun t => f t ^ 2 - (2 * lam) * (f t * g t)) (Ico (0 : ℝ) 1) volume :=
      hf2.sub (hfg.const_mul (2 * lam))
    rw [MeasureTheory.integral_add h1 (hg2.const_mul (lam ^ 2)),
        MeasureTheory.integral_sub hf2 (hfg.const_mul (2 * lam)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    exact hnn
  have hC_nn : 0 ≤ C := MeasureTheory.setIntegral_nonneg measurableSet_Ico fun t _ => sq_nonneg _
  rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad (B⁻¹ * (A + 1))
      rw [← hC0] at h
      have hmul : 2 * (B⁻¹ * (A + 1)) * B = 2 * (A + 1) := by field_simp
      have hA_nn : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Ico fun t _ => sq_nonneg _
      linarith
    rw [hB0, ← hC0]; norm_num
  · have h := hquad (B / C)
    have hmul : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp; ring
    have hprod : 0 ≤ (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C :=
      mul_nonneg h hCpos.le
    linarith

/-! ## 2. Odd part, 2-adic splitting, and retained centers -/

def oddPart (v : ℕ) : ℕ := v / 2 ^ (v2 v)

theorem two_pow_v2_dvd (v : ℕ) : 2 ^ (v2 v) ∣ v := by
  unfold v2
  exact Nat.ordProj_dvd v 2

theorem two_pow_v2_mul_oddPart (v : ℕ) : 2 ^ (v2 v) * oddPart v = v :=
  Nat.mul_div_cancel' (two_pow_v2_dvd v)

theorem oddPart_pos {v : ℕ} (hv : 0 < v) : 0 < oddPart v := by
  have h := two_pow_v2_mul_oddPart v
  by_contra h0; push Not at h0
  have : oddPart v = 0 := by omega
  rw [this, mul_zero] at h; omega

theorem oddPart_mod_two {v : ℕ} (hv : 0 < v) : oddPart v % 2 = 1 := by
  by_contra hne
  have h2 : 2 ∣ oddPart v := by omega
  obtain ⟨k, hk⟩ := h2
  have hv_eq : v = 2 ^ (v2 v + 1) * k := by
    calc v = 2 ^ (v2 v) * oddPart v := (two_pow_v2_mul_oddPart v).symm
      _ = 2 ^ (v2 v) * (2 * k) := by rw [hk]
      _ = 2 ^ (v2 v + 1) * k := by ring
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hv_eq; omega
  have hv2_ge : v2 v + 1 ≤ v2 v := by
    have h1 : v2 v = v2 (2 ^ (v2 v + 1) * k) := by rw [← hv_eq]
    have h2 : v2 (k * 2 ^ (v2 v + 1)) = v2 k + (v2 v + 1) := v2_mul_two_pow hk_pos (v2 v + 1)
    rw [mul_comm] at h1
    omega
  omega

theorem v2_of_odd {n : ℕ} (hn : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem v2_mul_odd {a u : ℕ} (ha : 0 < a) (hu : u % 2 = 1) : v2 (a * u) = v2 a := by
  unfold v2
  rw [Nat.factorization_mul ha.ne' (by omega), Finsupp.add_apply]
  have h0 : u.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  omega

theorem v2_two_pow (a : ℕ) : v2 (2 ^ a) = a := by
  have h := v2_mul_two_pow one_pos a
  rw [one_mul, v2_of_odd (by norm_num : 1 % 2 = 1), zero_add] at h
  exact h

/-- Retained center predicate: on marked speeds keep only odd `j`; on unmarked speeds keep all `j < v`. -/
def isRetained (V : Finset ℕ) (v j : ℕ) : Prop :=
  j < v ∧ (isMarked V v → j % 2 = 1)

instance (V : Finset ℕ) (v j : ℕ) : Decidable (isRetained V v j) :=
  inferInstanceAs (Decidable (j < v ∧ (isMarked V v → j % 2 = 1)))

/-- Deleting even centers on marked speeds preserves the union of excluded intervals. -/
theorem covered_by_retained {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    {t : ℝ} {v : ℕ} (hv : v ∈ V) (hcov : d ((v : ℝ) * t) ≤ 1 / L) :
    ∃ w ∈ V, ∃ j ∈ Finset.range w, isRetained V w j ∧
      d (t - (j : ℝ) / (w : ℝ)) ≤ 1 / (L * (w : ℝ)) := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    have hv_pos : 0 < v := hpos v hv
    obtain ⟨⟨j, hj⟩, n, hn⟩ := (d_mul_le_iff hv_pos).mp hcov
    have hdist : d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ)) := by
      rw [d_le_iff]
      refine ⟨n, ?_⟩
      rwa [show 1 / (L * (v : ℝ)) = (1 / L) / (v : ℝ) by ring]
    by_cases hret : isRetained V v j
    · exact ⟨v, hv, j, Finset.mem_range.mpr hj, hret, hdist⟩
    · have hmark : isMarked V v := by
        by_contra hnm; exact hret ⟨hj, fun h => (hnm h).elim⟩
      have heven : j % 2 = 0 := by
        have hnot1 : j % 2 ≠ 1 := fun h1 => hret ⟨hj, fun _ => h1⟩
        omega
      obtain ⟨w, hwV, hvw⟩ := hmark
      have hw_pos : 0 < w := hpos w hwV
      have hw_lt : w < v := by omega
      have hcov_w : d ((w : ℝ) * t) ≤ 1 / L := by
        rw [d_mul_le_iff hw_pos]
        refine ⟨⟨j / 2, by omega⟩, n, ?_⟩
        have hfrac : ((j / 2 : ℕ) : ℝ) / (w : ℝ) = (j : ℝ) / (v : ℝ) := by
          have hj2 : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j = 2 * (j / 2))
          have hv2 : (v : ℝ) = 2 * (w : ℝ) := by exact_mod_cast hvw
          rw [hj2, hv2]; field_simp
        rw [hfrac]
        calc |t - (j : ℝ) / (v : ℝ) - (n : ℝ)|
            ≤ (1 / L) / (v : ℝ) := hn
          _ ≤ (1 / L) / (w : ℝ) := by gcongr
      exact ih w hw_lt hwV hcov_w

/-- The 2-adic level of center `j / v`: `0` if `j = 0` or `2^(v2 v) ∣ j`, else `v2 v - v2 j`. -/
def centerLevel (v j : ℕ) : ℕ :=
  if j = 0 then 0 else v2 v - v2 j

theorem centerLevel_eq_zero_iff (v j : ℕ) :
    centerLevel v j = 0 ↔ 2 ^ (v2 v) ∣ j := by
  unfold centerLevel
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte, Nat.sub_eq_zero_iff_le]
    constructor
    · intro hle
      have hdvd : 2 ^ (v2 j) ∣ j := two_pow_v2_dvd j
      exact (Nat.pow_dvd_pow 2 hle).trans hdvd
    · intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hk_pos : 0 < k := by
        by_contra h0; push Not at h0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk; exact hj hk
      have h := v2_mul_two_pow hk_pos (v2 v)
      rw [mul_comm, ← hk] at h
      omega

theorem centerLevel_eq_pos_iff {v j i : ℕ} (hi : 1 ≤ i) :
    centerLevel v j = i ↔
      i ≤ v2 v ∧ ∃ z : ℕ, z % 2 = 1 ∧ j = 2 ^ (v2 v - i) * z := by
  unfold centerLevel
  constructor
  · intro h
    have hj : j ≠ 0 := by
      intro h0; simp [h0] at h; omega
    simp only [hj, ↓reduceIte] at h
    have hi_le : i ≤ v2 v := by omega
    have hv2j : v2 j = v2 v - i := by omega
    refine ⟨hi_le, oddPart j, oddPart_mod_two (Nat.pos_of_ne_zero hj), ?_⟩
    rw [← hv2j]
    exact (two_pow_v2_mul_oddPart j).symm
  · rintro ⟨hi_le, z, hz_odd, rfl⟩
    have hz_pos : 0 < z := by omega
    have hj_ne : 2 ^ (v2 v - i) * z ≠ 0 := by positivity
    simp only [hj_ne, ↓reduceIte]
    have hv2j : v2 (2 ^ (v2 v - i) * z) = v2 v - i := by
      rw [mul_comm, v2_mul_two_pow hz_pos, v2_of_odd hz_odd, zero_add]
    rw [hv2j]; omega

theorem centerLevel_eq_rat_den_v2 {v j : ℕ} (hv : 0 < v) :
    centerLevel v j = v2 (((j : ℚ) / (v : ℚ)).den) := by
  by_cases hj : j = 0
  · simp [centerLevel, hj, v2]
  · have hg_pos : 0 < Nat.gcd j v := Nat.gcd_pos_of_pos_right j hv
    have hd_pos : 0 < ((j : ℚ) / (v : ℚ)).den := Rat.den_pos _
    have hmul : ((j : ℚ) / (v : ℚ)).den * Nat.gcd j v = v := by
      have hcop := ((j : ℚ) / (v : ℚ)).reduced
      have hcross : ((j : ℚ) / (v : ℚ)).num * (v : ℤ) = (j : ℤ) * (((j : ℚ) / (v : ℚ)).den : ℤ) := by
        have hvQ : (v : ℚ) ≠ 0 := by positivity
        have hdQ : (((j : ℚ) / (v : ℚ)).den : ℚ) ≠ 0 := by positivity
        have h2 : (((j : ℚ) / (v : ℚ)).num : ℚ) / (((j : ℚ) / (v : ℚ)).den : ℚ) = (j : ℚ) / (v : ℚ) :=
          Rat.num_div_den _
        have h3 : (((j : ℚ) / (v : ℚ)).num : ℚ) * (v : ℚ) = (j : ℚ) * (((j : ℚ) / (v : ℚ)).den : ℚ) := by
          field_simp at h2; linarith
        exact_mod_cast h3
      have hnum_nn : 0 ≤ ((j : ℚ) / (v : ℚ)).num :=
        Rat.num_nonneg.mpr (by positivity)
      let a : ℕ := ((j : ℚ) / (v : ℚ)).num.toNat
      have ha_eq : (a : ℤ) = ((j : ℚ) / (v : ℚ)).num := Int.toNat_of_nonneg hnum_nn
      have hcrossN : a * v = j * ((j : ℚ) / (v : ℚ)).den := by
        have : (a : ℤ) * (v : ℤ) = (j : ℤ) * (((j : ℚ) / (v : ℚ)).den : ℤ) := by
          rw [ha_eq]; exact hcross
        exact_mod_cast this
      have hcopN : Nat.Coprime a ((j : ℚ) / (v : ℚ)).den := by
        have hnatAbs : ((j : ℚ) / (v : ℚ)).num.natAbs = a := by omega
        rwa [hnatAbs] at hcop
      have hd_dvd_v : ((j : ℚ) / (v : ℚ)).den ∣ v :=
        hcopN.symm.dvd_of_dvd_mul_left ⟨j, by linarith⟩
      obtain ⟨k, hk⟩ := hd_dvd_v
      have hj_eq : j = k * a := by
        have : a * (((j : ℚ) / (v : ℚ)).den * k) = j * ((j : ℚ) / (v : ℚ)).den := by
          rw [← hk]; exact hcrossN
        have : (k * a) * ((j : ℚ) / (v : ℚ)).den = j * ((j : ℚ) / (v : ℚ)).den := by linarith
        exact (Nat.mul_right_cancel hd_pos this).symm
      have hgcd_k : Nat.gcd j v = k := by
        have hk' : v = k * ((j : ℚ) / (v : ℚ)).den := by linarith
        conv_lhs => rw [hj_eq, hk']
        rw [Nat.gcd_mul_left, hcopN.gcd_eq_one, mul_one]
      rw [hgcd_k, ← hk]
    have hv2_mul : v2 (((j : ℚ) / (v : ℚ)).den) + v2 (Nat.gcd j v) = v2 v := by
      unfold v2
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hd_pos.ne' hg_pos.ne', hmul]
    have hv2_gcd : v2 (Nat.gcd j v) = min (v2 j) (v2 v) := by
      unfold v2
      rw [Nat.factorization_gcd (Nat.pos_of_ne_zero hj).ne' hv.ne', Finsupp.inf_apply]
    unfold centerLevel
    simp only [hj, ↓reduceIte]
    omega

/-! ## 3. Raw level mass, total mass, and level-0 bound -/

noncomputable def levelMass (V : Finset ℕ) (L : ℝ) (i : ℕ) : ℝ :=
  levelCount V i / L

theorem levelMass_nonneg (V : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) (i : ℕ) :
    0 ≤ levelMass V L i := by
  unfold levelMass levelCount
  apply div_nonneg _ hL
  apply add_nonneg (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Speeds in `V` that retain centers at level `i` (`i ≥ 1`). -/
def activeAt (V : Finset ℕ) (i : ℕ) : Finset ℕ :=
  V.filter (fun v => if isMarked V v then v2 v = i else i ≤ v2 v)

theorem activeAt_mass_eq {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    {i : ℕ} (hi : 1 ≤ i) :
    ∑ v ∈ activeAt V i, ((2 : ℝ) ^ (i - 1) / (L * (v : ℝ))) * (2 * (oddPart v : ℝ)) =
      levelMass V L i := by
  have hterm : ∀ v ∈ activeAt V i,
      ((2 : ℝ) ^ (i - 1) / (L * (v : ℝ))) * (2 * (oddPart v : ℝ)) =
        (((2 : ℝ) ^ (v2 v - i))⁻¹) / L := by
    intro v hv
    have hv_mem : v ∈ V := (Finset.mem_filter.mp hv).1
    have hv_pos : 0 < v := hpos v hv_mem
    have hi_le : i ≤ v2 v := by
      have hc := (Finset.mem_filter.mp hv).2
      split_ifs at hc <;> omega
    have hv_eq : (v : ℝ) = (2 : ℝ) ^ (v2 v) * (oddPart v : ℝ) := by
      exact_mod_cast (two_pow_v2_mul_oddPart v).symm
    have hodd_ne : (oddPart v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (oddPart_pos hv_pos)).ne'
    have hpow : (2 : ℝ) ^ (v2 v) = (2 : ℝ) ^ (i - 1) * 2 * (2 : ℝ) ^ (v2 v - i) := by
      rw [← pow_succ, ← pow_add]
      congr 1; omega
    rw [hv_eq, hpow]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  unfold levelMass levelCount
  congr 1
  have hsplit : activeAt V i =
      (V.filter (fun v => v2 v = i)) ∪ ((unmarkedSet V).filter (fun v => i < v2 v)) := by
    ext v
    simp only [activeAt, unmarkedSet, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvV, hc⟩
      by_cases hm : isMarked V v
      · rw [ite_eq_left_iff.mpr fun h => (h hm).elim] at hc
        left; exact ⟨hvV, hc⟩
      · rw [ite_eq_right_iff.mpr fun h => (hm h).elim] at hc
        rcases eq_or_lt_of_le hc with heq | hlt
        · left; exact ⟨hvV, heq.symm⟩
        · right; exact ⟨⟨hvV, hm⟩, hlt⟩
    · rintro (⟨hvV, heq⟩ | ⟨⟨hvV, hm⟩, hlt⟩)
      · refine ⟨hvV, ?_⟩; split_ifs <;> omega
      · refine ⟨hvV, ?_⟩
        rw [ite_eq_right_iff.mpr fun h => (hm h).elim]; omega
  have hdisj : Disjoint (V.filter (fun v => v2 v = i))
      ((unmarkedSet V).filter (fun v => i < v2 v)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  calc ∑ v ∈ V.filter (fun v => v2 v = i), ((2 : ℝ) ^ (v2 v - i))⁻¹
      = ∑ _v ∈ V.filter (fun v => v2 v = i), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [(Finset.mem_filter.mp hv).2]; simp
    _ = ((V.filter (fun v => v2 v = i)).card : ℝ) := by simp

/-- Number of retained centers on speed `v` at level `i ≥ 1`. -/
theorem card_retained_at_level {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {v : ℕ} (hv : v ∈ V)
    {i : ℕ} (hi : 1 ≤ i) :
    ((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i)).card =
      if v ∈ activeAt V i then 2 ^ (i - 1) * oddPart v else 0 := by
  have hv_pos : 0 < v := hpos v hv
  by_cases hact : v ∈ activeAt V i
  · rw [ite_eq_left_iff.mpr fun h => (h hact).elim]
    have hi_le : i ≤ v2 v := by
      have hc := (Finset.mem_filter.mp hact).2
      split_ifs at hc <;> omega
    let g : ℕ → ℕ := fun s => 2 ^ (v2 v - i) * (2 * s + 1)
    have hbij : (Finset.range (2 ^ (i - 1) * oddPart v)).image g =
        (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, g]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hlt : 2 ^ (v2 v - i) * (2 * s + 1) < v := by
          have h2s : 2 * s + 1 < 2 ^ i * oddPart v := by
            have h2i : 2 ^ i = 2 * 2 ^ (i - 1) := by
              conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, mul_comm]
            rw [h2i, mul_assoc]; omega
          calc 2 ^ (v2 v - i) * (2 * s + 1)
              < 2 ^ (v2 v - i) * (2 ^ i * oddPart v) := Nat.mul_lt_mul_of_pos_left h2s (by positivity)
            _ = (2 ^ (v2 v - i) * 2 ^ i) * oddPart v := by ring
            _ = 2 ^ (v2 v) * oddPart v := by rw [← pow_add, Nat.sub_add_cancel hi_le]
            _ = v := two_pow_v2_mul_oddPart v
        have hlev : centerLevel v (2 ^ (v2 v - i) * (2 * s + 1)) = i :=
          (centerLevel_eq_pos_iff hi).mpr ⟨hi_le, 2 * s + 1, by omega, rfl⟩
        refine ⟨hlt, ⟨hlt, fun hm => ?_⟩, hlev⟩
        have hc := (Finset.mem_filter.mp hact).2
        rw [ite_eq_left_iff.mpr fun h => (h hm).elim] at hc
        rw [hc, Nat.sub_self, pow_zero, one_mul]; omega
      · rintro ⟨hj_lt, _, hlev⟩
        obtain ⟨_, z, hz_odd, rfl⟩ := (centerLevel_eq_pos_iff hi).mp hlev
        refine ⟨z / 2, ?_, by congr 1; omega⟩
        have hz_lt : z < 2 ^ i * oddPart v := by
          by_contra hge; push Not at hge
          have : v ≤ 2 ^ (v2 v - i) * z := by
            calc v = 2 ^ (v2 v) * oddPart v := (two_pow_v2_mul_oddPart v).symm
              _ = 2 ^ (v2 v - i) * (2 ^ i * oddPart v) := by
                  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi_le]
              _ ≤ 2 ^ (v2 v - i) * z := Nat.mul_le_mul_left _ hge
          omega
        have h2i : 2 ^ i = 2 * 2 ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, mul_comm]
        rw [h2i, mul_assoc] at hz_lt
        omega
    rw [← hbij, Finset.card_image_of_injective _ (fun s₁ s₂ h => by
      dsimp only [g] at h
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (v2 v - i)) h
      omega), Finset.card_range]
  · rw [ite_eq_right_iff.mpr fun h => (hact h).elim]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hret, hlev⟩
    obtain ⟨hi_le, z, hz_odd, rfl⟩ := (centerLevel_eq_pos_iff hi).mp hlev
    apply hact
    refine Finset.mem_filter.mpr ⟨hv, ?_⟩
    by_cases hm : isMarked V v
    · rw [ite_eq_left_iff.mpr fun h => (h hm).elim]
      have hodd := hret.2 hm
      by_contra hne
      have hgt : 1 ≤ v2 v - i := by omega
      have h2dvd : 2 ∣ 2 ^ (v2 v - i) * z := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) z
      omega
    · rw [ite_eq_right_iff.mpr fun h => (hm h).elim]
      exact hi_le

/-- Level-0 raw mass of retained centers. -/
noncomputable def level0Mass (V : Finset ℕ) (L : ℝ) : ℝ :=
  ∑ v ∈ V, (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0)).card : ℝ) *
    (2 / (L * (v : ℝ)))

theorem level0Mass_nonneg (V : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ level0Mass V L := by
  unfold level0Mass
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem level0Mass_le {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    {R : ℕ} (hR : ∀ v ∈ V, R ≤ v2 v) :
    level0Mass V L ≤ (2 * (V.card : ℝ)) / (L * (2 : ℝ) ^ R) := by
  unfold level0Mass
  calc ∑ v ∈ V, (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0)).card : ℝ) *
          (2 / (L * (v : ℝ)))
      ≤ ∑ _v ∈ V, (2 / (L * (2 : ℝ) ^ R)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv_pos : 0 < v := hpos v hv
          have hsub : (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0) ⊆
              (Finset.range (oddPart v)).image (fun q => 2 ^ (v2 v) * q) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            obtain ⟨q, rfl⟩ := (centerLevel_eq_zero_iff v j).mp hj.2.2
            refine Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr ?_, rfl⟩
            have hv_eq := two_pow_v2_mul_oddPart v
            by_contra hge; push Not at hge
            have hle : v ≤ 2 ^ (v2 v) * q :=
              (hv_eq.symm).trans_le (Nat.mul_le_mul_left (2 ^ (v2 v)) hge)
            omega
          have hcard : ((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0)).card ≤
              oddPart v := by
            calc _ ≤ ((Finset.range (oddPart v)).image (fun q => 2 ^ (v2 v) * q)).card :=
                  Finset.card_le_card hsub
              _ ≤ (Finset.range (oddPart v)).card := Finset.card_image_le
              _ = oddPart v := Finset.card_range _
          have hv_eq : (v : ℝ) = (2 : ℝ) ^ (v2 v) * (oddPart v : ℝ) := by
            exact_mod_cast (two_pow_v2_mul_oddPart v).symm
          have hodd_pos : (0 : ℝ) < (oddPart v : ℝ) := Nat.cast_pos.mpr (oddPart_pos hv_pos)
          calc (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0)).card : ℝ) *
                (2 / (L * (v : ℝ)))
              ≤ (oddPart v : ℝ) * (2 / (L * (v : ℝ))) := by gcongr
            _ = 2 / (L * (2 : ℝ) ^ (v2 v)) := by rw [hv_eq]; field_simp
            _ ≤ 2 / (L * (2 : ℝ) ^ R) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hR v hv)) hL.le)
    _ = (2 * (V.card : ℝ)) / (L * (2 : ℝ) ^ R) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Total raw mass of all retained centers equals `(2 / L) * (|V| - |markedSet V| / 2)`. -/
theorem total_retained_mass {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    (E : ℕ) (hE : ∀ v ∈ V, v2 v ≤ E) :
    level0Mass V L + ∑ i ∈ Finset.Icc 1 E, levelMass V L i =
      (2 / L) * ((V.card : ℝ) - ((markedSet V).card : ℝ) / 2) := by
  have hpos_sum : ∑ i ∈ Finset.Icc 1 E, levelMass V L i =
      ∑ v ∈ V, ∑ i ∈ Finset.Icc 1 E,
        (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i)).card : ℝ) *
          (2 / (L * (v : ℝ))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [← activeAt_mass_eq hpos hL hi1]
    have h1 : ∑ v ∈ V,
        (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i)).card : ℝ) *
          (2 / (L * (v : ℝ))) =
        ∑ v ∈ V, if v ∈ activeAt V i then
          ((2 : ℝ) ^ (i - 1) / (L * (v : ℝ))) * (2 * (oddPart v : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [card_retained_at_level hpos hv hi1]
      by_cases hact : v ∈ activeAt V i
      · simp only [hact, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      · simp [hact]
    rw [h1, ← Finset.sum_filter]
    have hfilt : V.filter (fun v => v ∈ activeAt V i) = activeAt V i := by
      ext v; simp [activeAt]
    rw [hfilt]
  rw [hpos_sum, level0Mass, ← Finset.sum_add_distrib]
  have hv_sum : ∀ v ∈ V,
      (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0)).card : ℝ) *
        (2 / (L * (v : ℝ))) +
      ∑ i ∈ Finset.Icc 1 E,
        (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i)).card : ℝ) *
          (2 / (L * (v : ℝ))) =
      (2 / L) * (if isMarked V v then (1 / 2 : ℝ) else 1) := by
    intro v hv
    have hv_pos : 0 < v := hpos v hv
    have hIcc : Finset.Icc 0 E = insert 0 (Finset.Icc 1 E) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← Finset.sum_mul, ← add_mul]
    have hins : (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0)).card : ℝ) +
        ∑ i ∈ Finset.Icc 1 E,
          (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i)).card : ℝ) =
        ∑ i ∈ Finset.Icc 0 E,
          (((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i)).card : ℝ) := by
      rw [hIcc, Finset.sum_insert (by simp)]
    rw [hins]
    have hpart_card : ∑ i ∈ Finset.Icc 0 E,
        ((Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i)).card =
        ((Finset.range v).filter (fun j => isRetained V v j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, _, hj, hret, _⟩; exact ⟨hj, hret⟩
        · rintro ⟨hj, hret⟩
          refine ⟨centerLevel v j, ⟨Nat.zero_le _, ?_⟩, hj, hret, rfl⟩
          unfold centerLevel
          split_ifs
          · exact Nat.zero_le _
          · exact (Nat.sub_le _ _).trans (hE v hv)
      · intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro j h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [← Nat.cast_sum, hpart_card]
    by_cases hm : isMarked V v
    · have hm' := hm
      obtain ⟨w, _, hvw⟩ := hm'
      have hcard_odd : ((Finset.range v).filter (fun j => isRetained V v j)).card = w := by
        have hbij : (Finset.range w).image (fun s => 2 * s + 1) =
            (Finset.range v).filter (fun j => isRetained V v j) := by
          ext j
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨s, hs, rfl⟩; exact ⟨by omega, ⟨by omega, fun _ => by omega⟩⟩
          · rintro ⟨hj, hret⟩
            have hodd := hret.2 hm
            exact ⟨j / 2, by omega, by omega⟩
        rw [← hbij, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      rw [hcard_odd, ite_eq_left_iff.mpr fun h => (h hm).elim]
      have hvR : (v : ℝ) = 2 * (w : ℝ) := by exact_mod_cast hvw
      have hw_ne : (w : ℝ) ≠ 0 := by
        have : 0 < w := by omega
        exact (Nat.cast_pos.mpr this).ne'
      rw [hvR]; field_simp
    · have hcard_all : ((Finset.range v).filter (fun j => isRetained V v j)).card = v := by
        have heq : (Finset.range v).filter (fun j => isRetained V v j) = Finset.range v := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => h.1, fun hj => ⟨hj, ⟨hj, fun h => (hm h).elim⟩⟩⟩
        rw [heq, Finset.card_range]
      rw [hcard_all, ite_eq_right_iff.mpr fun h => (hm h).elim]
      have hv_ne : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv_pos).ne'
      field_simp
  rw [Finset.sum_congr rfl hv_sum, ← Finset.mul_sum]
  congr 1
  have hsum_split : ∑ v ∈ V, (if isMarked V v then (1 / 2 : ℝ) else 1) =
      ∑ v ∈ V, ((1 : ℝ) - if isMarked V v then (1 / 2 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> ring
  rw [hsum_split, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Finset.sum_filter]
  simp only [markedSet, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## 4. High-level clear set `F` and its `1 / 2^a`-periodicity -/

def highBad (V : Finset ℕ) (L : ℝ) (a : ℕ) : Set ℝ :=
  ⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ a < centerLevel v j),
    {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}

def highClear (V : Finset ℕ) (L : ℝ) (a : ℕ) : Set ℝ := (highBad V L a)ᶜ

theorem measurableSet_highBad (V : Finset ℕ) (L : ℝ) (a : ℕ) :
    MeasurableSet (highBad V L a) := by
  refine MeasurableSet.biUnion V.countable_toSet fun v _ =>
    MeasurableSet.biUnion ((Finset.range v).filter _).countable_toSet fun j _ => ?_
  exact measurableSet_le (d_measurable.comp (measurable_id.sub measurable_const)) measurable_const

theorem measurableSet_highClear (V : Finset ℕ) (L : ℝ) (a : ℕ) :
    MeasurableSet (highClear V L a) := (measurableSet_highBad V L a).compl

theorem highBad_periodic_one (V : Finset ℕ) (L : ℝ) (a : ℕ) (t : ℝ) :
    t + 1 ∈ highBad V L a ↔ t ∈ highBad V L a := by
  simp only [highBad, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨v, hv, j, hj, hdist⟩ <;> refine ⟨v, hv, j, hj, ?_⟩
  · rwa [show t + 1 - (j : ℝ) / (v : ℝ) = (t - (j : ℝ) / (v : ℝ)) + ((1 : ℤ) : ℝ) by norm_num; ring,
      d_shift] at hdist
  · rwa [show t + 1 - (j : ℝ) / (v : ℝ) = (t - (j : ℝ) / (v : ℝ)) + ((1 : ℤ) : ℝ) by norm_num; ring,
      d_shift]

theorem highClear_periodic_dyadic {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) (L : ℝ) (a k : ℕ)
    (t : ℝ) :
    t + (k : ℝ) / ((2 : ℝ) ^ a) ∈ highClear V L a ↔ t ∈ highClear V L a := by
  suffices h : ∀ s : ℝ, s + (k : ℝ) / ((2 : ℝ) ^ a) ∈ highBad V L a ↔ s ∈ highBad V L a by
    simp [highClear, h]
  intro s
  have hshift : ∀ (m : ℤ) (x : ℝ), x + (m : ℝ) / ((2 : ℝ) ^ a) ∈ highBad V L a →
      x ∈ highBad V L a := by
    intro m x hx
    simp only [highBad, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨v, hv, j, ⟨hj_lt, hret, hlev⟩, hdist⟩ := hx
    have hv_pos : 0 < v := hpos v hv
    set i := centerLevel v j with hi_def
    have hi1 : 1 ≤ i := by omega
    obtain ⟨hi_le, z, hz_odd, hj_eq⟩ := (centerLevel_eq_pos_iff hi1).mp hi_def.symm
    have ha_lt : a < v2 v := by omega
    let step : ℤ := (2 ^ (v2 v - a) * oddPart v : ℕ)
    let raw : ℤ := (j : ℤ) - m * step
    let j' : ℕ := (raw % (v : ℤ)).toNat
    have hj'_lt : j' < v := by
      have hnn : 0 ≤ raw % (v : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : raw % (v : ℤ) < (v : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    have hj'_mod : (j' : ℤ) = raw % (v : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hstep_dvd : (2 ^ (v2 v - i + 1) : ℤ) ∣ step := by
      dsimp only [step]
      have h1 : 2 ^ (v2 v - i + 1) ∣ 2 ^ (v2 v - a) := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast dvd_mul_of_dvd_left h1 (oddPart v)
    have hv_dvd : (2 ^ (v2 v - i + 1) : ℤ) ∣ (v : ℤ) := by
      have h1 : 2 ^ (v2 v - i + 1) ∣ 2 ^ (v2 v) := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast h1.trans (two_pow_v2_dvd v)
    have hcong : (2 ^ (v2 v - i + 1) : ℤ) ∣ (j' : ℤ) - (j : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv raw (v : ℤ)
      have hsub : (j' : ℤ) - (j : ℤ) = -m * step - (v : ℤ) * (raw / (v : ℤ)) := by
        dsimp only [raw] at hdiv; linarith
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_right hstep_dvd (-m)) (dvd_mul_of_dvd_left hv_dvd _)
    have hpow_dvd_j' : 2 ^ (v2 v - i) ∣ j' := by
      have h1 : (2 ^ (v2 v - i) : ℤ) ∣ (2 ^ (v2 v - i + 1) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
      have h2 : (2 ^ (v2 v - i) : ℤ) ∣ (j : ℤ) := by
        have h2N : 2 ^ (v2 v - i) ∣ j := ⟨z, hj_eq⟩
        exact_mod_cast h2N
      have h3 : (2 ^ (v2 v - i) : ℤ) ∣ (j' : ℤ) := by
        have := dvd_add (h1.trans hcong) h2
        simpa using this
      exact_mod_cast h3
    have hnot_dvd_j' : ¬ 2 ^ (v2 v - i + 1) ∣ j' := by
      intro hdvd
      have h1 : (2 ^ (v2 v - i + 1) : ℤ) ∣ (j : ℤ) := by
        have hdvdZ : (2 ^ (v2 v - i + 1) : ℤ) ∣ (j' : ℤ) := by exact_mod_cast hdvd
        have := dvd_sub hdvdZ hcong
        simpa using this
      have h1N : 2 ^ (v2 v - i + 1) ∣ j := by exact_mod_cast h1
      have h2 : 2 ^ (v2 v - i + 1) ∣ 2 ^ (v2 v - i) * z := by rwa [← hj_eq]
      have h3 : 2 ∣ z := by
        rw [pow_succ] at h2
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (v2 v - i))).mp h2
      omega
    obtain ⟨z', hz'⟩ := hpow_dvd_j'
    have hz'_odd : z' % 2 = 1 := by
      by_contra hne
      have h2z : 2 ∣ z' := by omega
      apply hnot_dvd_j'
      rw [hz', pow_succ]
      exact Nat.mul_dvd_mul_left _ h2z
    have hlev' : centerLevel v j' = i := (centerLevel_eq_pos_iff hi1).mpr ⟨hi_le, z', hz'_odd, hz'⟩
    have hret' : isRetained V v j' := by
      refine ⟨hj'_lt, fun hm => ?_⟩
      have h2_dvd : (2 : ℤ) ∣ (2 ^ (v2 v - i + 1) : ℤ) := by
        exact_mod_cast dvd_pow_self 2 (by omega : v2 v - i + 1 ≠ 0)
      have h2_diff : (2 : ℤ) ∣ (j' : ℤ) - (j : ℤ) := h2_dvd.trans hcong
      have hj_odd := hret.2 hm
      obtain ⟨c, hc⟩ := h2_diff
      omega
    have hfrac_diff : (x + (m : ℝ) / ((2 : ℝ) ^ a) - (j : ℝ) / (v : ℝ)) =
        (x - (j' : ℝ) / (v : ℝ)) + ((-(raw / (v : ℤ)) : ℤ) : ℝ) := by
      have hdiv := Int.emod_add_mul_ediv raw (v : ℤ)
      have hstep_eq : (step : ℝ) / (v : ℝ) = 1 / ((2 : ℝ) ^ a) := by
        have hv_eq : (v : ℝ) = (2 : ℝ) ^ (v2 v) * (oddPart v : ℝ) := by
          exact_mod_cast (two_pow_v2_mul_oddPart v).symm
        have hstepR : (step : ℝ) = (2 : ℝ) ^ (v2 v - a) * (oddPart v : ℝ) := by
          dsimp only [step]; push_cast; rfl
        have hpow : (2 : ℝ) ^ (v2 v) = (2 : ℝ) ^ (v2 v - a) * (2 : ℝ) ^ a := by
          rw [← pow_add, Nat.sub_add_cancel ha_lt.le]
        have hodd_ne : (oddPart v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (oddPart_pos hv_pos)).ne'
        rw [hv_eq, hstepR, hpow]; field_simp
      have hrawR : (j' : ℝ) + (v : ℝ) * ((raw / (v : ℤ) : ℤ) : ℝ) = (j : ℝ) - (m : ℝ) * (step : ℝ) := by
        have : (j' : ℤ) + (v : ℤ) * (raw / (v : ℤ)) = (j : ℤ) - m * step := by
          rw [hj'_mod]; exact hdiv
        exact_mod_cast this
      have hv_ne : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv_pos).ne'
      have hm_step : (m : ℝ) / ((2 : ℝ) ^ a) = (m : ℝ) * ((step : ℝ) / (v : ℝ)) := by
        rw [hstep_eq]; ring
      rw [hm_step]
      push_cast
      field_simp
      linarith
    rw [hfrac_diff, d_shift] at hdist
    exact ⟨v, hv, j', ⟨hj'_lt, hret', by omega⟩, hdist⟩
  constructor
  · exact hshift (k : ℤ) s
  · intro hs
    have h1 := hshift (-(k : ℤ)) (s + (k : ℝ) / ((2 : ℝ) ^ a))
    have h2 : s + (k : ℝ) / ((2 : ℝ) ^ a) + ((-(k : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ a) = s := by
      push_cast; ring
    rw [h2] at h1
    exact h1 hs

/-! ## 5. Merged lower-level projection `Y`, physical `X`, and `X_avg = Y` -/

/-- Projected grid on `[0, 1)` for speed `v`: `{k / oddPart v | k < oddPart v}`. -/
def projGrid (v : ℕ) : Finset ℚ :=
  (Finset.range (oddPart v)).image (fun k : ℕ => (k : ℚ) / (oddPart v : ℚ))

theorem projGrid_mem_nonneg {v : ℕ} (hv : 0 < v) {q : ℚ} (hq : q ∈ projGrid v) :
    0 ≤ q ∧ q < 1 := by
  rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  have hu : (0 : ℚ) < (oddPart v : ℚ) := Nat.cast_pos.mpr (oddPart_pos hv)
  exact ⟨by positivity, (div_lt_one hu).mpr (by exact_mod_cast hk)⟩

theorem projGrid_den_odd {v : ℕ} (hv : 0 < v) {q : ℚ} (hq : q ∈ projGrid v) : q.den % 2 = 1 := by
  rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
  have h0 : centerLevel (oddPart v) k = v2 (((k : ℚ) / (oddPart v : ℚ)).den) :=
    centerLevel_eq_rat_den_v2 (oddPart_pos hv)
  have hv2_odd : v2 (oddPart v) = 0 := v2_of_odd (oddPart_mod_two hv)
  have hcl : centerLevel (oddPart v) k = 0 := by
    rw [centerLevel_eq_zero_iff, hv2_odd, pow_zero]; exact one_dvd k
  have hv2_den : v2 (((k : ℚ) / (oddPart v : ℚ)).den) = 0 := by omega
  by_contra hne
  have h2dvd : 2 ∣ ((k : ℚ) / (oddPart v : ℚ)).den := by omega
  obtain ⟨m, hm⟩ := h2dvd
  have hm_pos : 0 < m := by
    have := Rat.den_pos ((k : ℚ) / (oddPart v : ℚ)); omega
  have := v2_mul_two_pow hm_pos 1
  rw [pow_one, mul_comm, ← hm] at this
  omega

/-- All projected centers at level `i`. -/
def projCenters (V : Finset ℕ) (i : ℕ) : Finset ℚ :=
  (activeAt V i).biUnion projGrid

/-- Merged projected radius at level `i` and projected center `q ∈ projCenters V i`. -/
noncomputable def mergedRadius (V : Finset ℕ) (L : ℝ) (a i : ℕ) (q : ℚ) : ℝ :=
  if h : ((activeAt V i).filter (fun v => q ∈ projGrid v)).Nonempty then
    ((activeAt V i).filter (fun v => q ∈ projGrid v)).sup' h (fun v : ℕ => (2 : ℝ) ^ a / (L * (v : ℝ)))
  else 0

theorem mergedRadius_nonneg (V : Finset ℕ) {L : ℝ} (hL : 0 < L) (a i : ℕ) (q : ℚ) :
    0 ≤ mergedRadius V L a i q := by
  unfold mergedRadius
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ a / (L * (v : ℝ)) := by positivity
    exact hnn.trans (Finset.le_sup' (f := fun v : ℕ => (2 : ℝ) ^ a / (L * (v : ℝ))) hv)
  · exact le_rfl

theorem mergedRadius_ge_of_mem {V : Finset ℕ} {L : ℝ} {a i v : ℕ} {q : ℚ}
    (hv : v ∈ activeAt V i) (hq : q ∈ projGrid v) :
    (2 : ℝ) ^ a / (L * (v : ℝ)) ≤ mergedRadius V L a i q := by
  have hmem : v ∈ (activeAt V i).filter (fun w => q ∈ projGrid w) :=
    Finset.mem_filter.mpr ⟨hv, hq⟩
  have hne : ((activeAt V i).filter (fun w => q ∈ projGrid w)).Nonempty := ⟨v, hmem⟩
  unfold mergedRadius
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun w : ℕ => (2 : ℝ) ^ a / (L * (w : ℝ))) hmem

theorem mergedRadius_attained {V : Finset ℕ} {L : ℝ} {a i : ℕ} {q : ℚ}
    (hq : q ∈ projCenters V i) :
    ∃ v ∈ activeAt V i, q ∈ projGrid v ∧ mergedRadius V L a i q = (2 : ℝ) ^ a / (L * (v : ℝ)) := by
  rcases Finset.mem_biUnion.mp hq with ⟨v₀, hv₀, hqv₀⟩
  have hne : ((activeAt V i).filter (fun w => q ∈ projGrid w)).Nonempty :=
    ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hqv₀⟩⟩
  obtain ⟨v, hv, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun w : ℕ => (2 : ℝ) ^ a / (L * (w : ℝ)))
  rcases Finset.mem_filter.mp hv with ⟨hv_act, hqv⟩
  refine ⟨v, hv_act, hqv, ?_⟩
  unfold mergedRadius
  simp only [hne, ↓reduceDIte]
  exact hsup

/-- Preimages of `q ∈ [0, 1)` (with odd denominator) under `t ↦ 2^a t mod 1` of exact level `i`. -/
def preimages (a i : ℕ) (q : ℚ) : Finset ℚ :=
  ((Finset.range (2 ^ a)).image (fun m : ℕ => (q + (m : ℚ)) / ((2 ^ a : ℕ) : ℚ))).filter
    (fun t => v2 t.den = i)

theorem card_preimages {a i : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) {q : ℚ}
    (hq0 : 0 ≤ q) (hodd : q.den % 2 = 1) :
    (preimages a i q).card = 2 ^ (i - 1) := by
  have h2a_pos : 0 < 2 ^ a := by positivity
  have h2aQ : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
  let f : ℕ → ℚ := fun m => (q + (m : ℚ)) / ((2 ^ a : ℕ) : ℚ)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    dsimp only [f] at h
    have h1 : q + (m₁ : ℚ) = q + (m₂ : ℚ) := (div_left_inj₀ h2aQ).mp h
    have h2 : (m₁ : ℚ) = (m₂ : ℚ) := add_left_cancel h1
    exact_mod_cast h2
  have hcard1 : (preimages a i q).card =
      ((Finset.range (2 ^ a)).filter (fun m => v2 (f m).den = i)).card := by
    unfold preimages
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
  rw [hcard1]
  let a_q : ℕ := q.num.toNat
  let u : ℕ := q.den
  have hu_pos : 0 < u := Rat.den_pos q
  have ha_q : (a_q : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
  have hq_eq : q = (a_q : ℚ) / (u : ℚ) := by
    rw [← Rat.num_div_den q, ← ha_q]; push_cast; rfl
  have hf_eq : ∀ m : ℕ, f m = ((a_q + m * u : ℕ) : ℚ) / ((2 ^ a * u : ℕ) : ℚ) := by
    intro m
    dsimp only [f]
    rw [hq_eq]
    have huQ : (u : ℚ) ≠ 0 := by positivity
    push_cast; field_simp
  let P : ℕ → Prop := fun r => r ≠ 0 ∧ v2 r = a - i
  have hpred : ∀ m : ℕ, v2 (f m).den = i ↔ P ((a_q + m * u) % 2 ^ a) := by
    intro m
    rw [hf_eq m, ← centerLevel_eq_rat_den_v2 (Nat.mul_pos h2a_pos hu_pos)]
    have hv2_den : v2 (2 ^ a * u) = a := by rw [v2_mul_odd h2a_pos hodd, v2_two_pow]
    have hpow1 : 2 ^ (a - i) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    have hpow2 : 2 ^ (a - i + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    set N := a_q + m * u
    set r := N % 2 ^ a
    have hr_lt : r < 2 ^ a := Nat.mod_lt N h2a_pos
    have h1_iff : 2 ^ (a - i) ∣ N ↔ 2 ^ (a - i) ∣ r := (Nat.dvd_mod_iff hpow1).symm
    have h2_iff : 2 ^ (a - i + 1) ∣ N ↔ 2 ^ (a - i + 1) ∣ r := (Nat.dvd_mod_iff hpow2).symm
    rw [centerLevel_eq_pos_iff hi1, hv2_den]
    simp only [hia, true_and, P]
    constructor
    · rintro ⟨z, hz_odd, hN⟩
      have hd1 : 2 ^ (a - i) ∣ r := h1_iff.mp ⟨z, hN⟩
      have hd2 : ¬ 2 ^ (a - i + 1) ∣ r := by
        intro hc
        have hN2 := h2_iff.mpr hc
        rw [hN, pow_succ] at hN2
        have h2z : 2 ∣ z := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (a - i))).mp hN2
        omega
      have hr_ne : r ≠ 0 := fun h0 => hd2 (h0 ▸ dvd_zero _)
      obtain ⟨s, hs⟩ := hd1
      have hs_odd : s % 2 = 1 := by
        by_contra hne
        have h2s : 2 ∣ s := by omega
        apply hd2; rw [hs, pow_succ]; exact Nat.mul_dvd_mul_left _ h2s
      refine ⟨hr_ne, ?_⟩
      rw [hs, v2_mul_odd (by positivity) hs_odd, v2_two_pow]
    · rintro ⟨hr_ne, hv2r⟩
      have hd1 : 2 ^ (a - i) ∣ N := h1_iff.mpr (hv2r ▸ two_pow_v2_dvd r)
      have hd2 : ¬ 2 ^ (a - i + 1) ∣ N := by
        intro hc
        have hr2 := h2_iff.mp hc
        obtain ⟨k, hk⟩ := hr2
        have hk_pos : 0 < k := by
          by_contra h0; push Not at h0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk; exact hr_ne hk
        have := v2_mul_two_pow hk_pos (a - i + 1)
        rw [mul_comm, ← hk] at this
        omega
      obtain ⟨z, hz⟩ := hd1
      have hz_odd : z % 2 = 1 := by
        by_contra hne
        have h2z : 2 ∣ z := by omega
        apply hd2; rw [hz, pow_succ]; exact Nat.mul_dvd_mul_left _ h2z
      exact ⟨z, hz_odd, hz⟩
  -- Bijection g : m ↦ (a_q + m * u) % 2^a on range (2^a)
  let g : ℕ → ℕ := fun m => (a_q + m * u) % 2 ^ a
  have hg_maps : ∀ m ∈ Finset.range (2 ^ a), g m ∈ Finset.range (2 ^ a) :=
    fun m _ => Finset.mem_range.mpr (Nat.mod_lt _ h2a_pos)
  have hg_inj : Set.InjOn g (Finset.range (2 ^ a)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    dsimp only [g] at heq
    have hcop : Nat.Coprime u (2 ^ a) :=
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right a
    have hcong : ((m₁ : ℤ) - (m₂ : ℤ)) * (u : ℤ) ≡ 0 [ZMOD (2 ^ a : ℤ)] := by
      have h1 : (a_q + m₁ * u : ℤ) ≡ (a_q + m₂ * u : ℤ) [ZMOD (2 ^ a : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast heq
      have hsub := h1.sub_right (a_q + m₂ * u : ℤ)
      have hl : (a_q + m₁ * u : ℤ) - (a_q + m₂ * u : ℤ) = ((m₁ : ℤ) - (m₂ : ℤ)) * (u : ℤ) := by ring
      rw [hl, sub_self] at hsub
      exact hsub
    have hdvd : (2 ^ a : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ)) * (u : ℤ) := by
      have := Int.modEq_zero_iff_dvd.mp hcong; exact this
    have hdvd_diff : (2 ^ a : ℤ) ∣ (m₁ : ℤ) - (m₂ : ℤ) :=
      hcop.symm.isCoprime.dvd_of_dvd_mul_right hdvd
    obtain ⟨c, hc⟩ := hdvd_diff
    have hm1Z : (m₁ : ℤ) < (2 ^ a : ℤ) := by exact_mod_cast hm₁
    have hm2Z : (m₂ : ℤ) < (2 ^ a : ℤ) := by exact_mod_cast hm₂
    have hlt : -(2 ^ a : ℤ) < (m₁ : ℤ) - (m₂ : ℤ) ∧ (m₁ : ℤ) - (m₂ : ℤ) < (2 ^ a : ℤ) := by omega
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    omega
  have hg_bij : (Finset.range (2 ^ a)).image g = Finset.range (2 ^ a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hg_maps m hm
    · rw [Finset.card_image_of_injOn hg_inj]
  have hcard2 : ((Finset.range (2 ^ a)).filter (fun m => v2 (f m).den = i)).card =
      ((Finset.range (2 ^ a)).filter P).card := by
    have h1 : (Finset.range (2 ^ a)).filter (fun m => v2 (f m).den = i) =
        (Finset.range (2 ^ a)).filter (fun m => P (g m)) := by
      ext m; simp only [Finset.mem_filter, hpred, g]
    rw [h1]
    have himg : ((Finset.range (2 ^ a)).filter (fun m => P (g m))).image g =
        (Finset.range (2 ^ a)).filter P := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨m, ⟨hm, hPm⟩, rfl⟩
        exact ⟨hg_maps m hm, hPm⟩
      · rintro ⟨hx, hPx⟩
        have hx' : x ∈ (Finset.range (2 ^ a)).image g := by rwa [hg_bij]
        rcases Finset.mem_image.mp hx' with ⟨m, hm, rfl⟩
        exact ⟨m, ⟨hm, hPx⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn (hg_inj.mono (by
      intro m hm; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1))]
  rw [hcard2]
  have hbij2 : (Finset.range (2 ^ (i - 1))).image (fun s : ℕ => 2 ^ (a - i) * (2 * s + 1)) =
      (Finset.range (2 ^ a)).filter P := by
    ext r
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, P]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h2i : 2 ^ i = 2 * 2 ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, mul_comm]
      have hlt : 2 ^ (a - i) * (2 * s + 1) < 2 ^ a := by
        calc 2 ^ (a - i) * (2 * s + 1) < 2 ^ (a - i) * 2 ^ i :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
          _ = 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel hia]
      exact ⟨hlt, by positivity, by rw [v2_mul_odd (by positivity) (by omega), v2_two_pow]⟩
    · rintro ⟨hr_lt, hr_ne, hv2r⟩
      have hr_eq : r = 2 ^ (a - i) * oddPart r := by
        rw [← hv2r]; exact (two_pow_v2_mul_oddPart r).symm
      have hodd_r : oddPart r % 2 = 1 := oddPart_mod_two (Nat.pos_of_ne_zero hr_ne)
      refine ⟨oddPart r / 2, ?_, ?_⟩
      · have h2i : 2 ^ i = 2 * 2 ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, mul_comm]
        have hodd_lt : oddPart r < 2 ^ i := by
          by_contra hge; push Not at hge
          have : 2 ^ a ≤ r := by
            calc 2 ^ a = 2 ^ (a - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hia]
              _ ≤ 2 ^ (a - i) * oddPart r := Nat.mul_le_mul_left _ hge
              _ = r := hr_eq.symm
          omega
        omega
      · have h2odd : 2 * (oddPart r / 2) + 1 = oddPart r := by omega
        rw [h2odd, ← hr_eq]
  rw [← hbij2, Finset.card_image_of_injective _ (fun s₁ s₂ h => by
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a - i)) h
    omega), Finset.card_range]

noncomputable def alpha (a i : ℕ) : ℝ := (2 : ℝ) ^ (i - 1) / (2 : ℝ) ^ a

noncomputable def projY (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (a - d_gap), ∑ q ∈ projCenters V i,
    alpha a i * chi (q : ℝ) (mergedRadius V L a i q) y

noncomputable def physX (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (a - d_gap), ∑ q ∈ projCenters V i,
    ∑ t₀ ∈ preimages a i q,
      chi (t₀ : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a) t

theorem physX_nonneg (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) (t : ℝ) :
    0 ≤ physX V L a d_gap t := by
  unfold physX
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => chi_nonneg _ _ _

theorem projY_periodic (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) :
    Function.Periodic (projY V L a d_gap) 1 := by
  intro y
  unfold projY
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  rw [chi_periodic]

theorem physX_periodic (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) :
    Function.Periodic (physX V L a d_gap) 1 := by
  intro t
  unfold physX
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun t₀ _ => ?_
  rw [chi_periodic]

theorem physX_avg_eq_projY {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) (L : ℝ)
    {a d_gap : ℕ} (hd : d_gap ≤ a) (t : ℝ) :
    ((2 : ℝ) ^ a)⁻¹ * ∑ k ∈ Finset.range (2 ^ a),
        physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a)) =
      projY V L a d_gap ((2 : ℝ) ^ a * t) := by
  unfold physX projY
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm]
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi_le⟩
  have hia : i ≤ a := by omega
  rcases Finset.mem_biUnion.mp hq with ⟨v₀, hv₀, hqv₀⟩
  have hv₀_pos : 0 < v₀ := hpos v₀ (Finset.mem_filter.mp hv₀).1
  have hq0 : 0 ≤ q := (projGrid_mem_nonneg hv₀_pos hqv₀).1
  have hqodd : q.den % 2 = 1 := projGrid_den_odd hv₀_pos hqv₀
  have hinner : ∀ t₀ ∈ preimages a i q,
      ∑ k ∈ Finset.range (2 ^ a),
        chi (t₀ : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a) (t + (k : ℝ) / ((2 : ℝ) ^ a)) =
      chi (q : ℝ) (mergedRadius V L a i q) ((2 : ℝ) ^ a * t) := by
    intro t₀ ht₀
    rw [chi_sum_dyadic]
    have hrad : (2 : ℝ) ^ a * (mergedRadius V L a i q / (2 : ℝ) ^ a) = mergedRadius V L a i q := by
      field_simp
    rw [hrad]
    have ht₀_img := (Finset.mem_filter.mp ht₀).1
    rcases Finset.mem_image.mp ht₀_img with ⟨m, _, rfl⟩
    have h2a_t₀ : (2 : ℝ) ^ a * (((q + (m : ℚ)) / ((2 ^ a : ℕ) : ℚ) : ℚ) : ℝ) =
        (q : ℝ) + ((m : ℤ) : ℝ) := by
      push_cast; field_simp
    rw [h2a_t₀, chi_center_shift]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_preimages hi1 hia hq0 hqodd,
      nsmul_eq_mul]
  unfold alpha
  push_cast
  ring

theorem physX_ge_one_of_lower {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    {a d_gap : ℕ} (hd : d_gap ≤ a) {t : ℝ} {v j : ℕ} (hv : v ∈ V)
    (hret : isRetained V v j) (hi1 : 1 ≤ centerLevel v j) (hile : centerLevel v j ≤ a - d_gap)
    (hdist : d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))) :
    1 ≤ physX V L a d_gap t := by
  have hv_pos : 0 < v := hpos v hv
  set i := centerLevel v j with hi_def
  have hia : i ≤ a := by omega
  obtain ⟨hi_v2, z, hz_odd, hj_eq⟩ := (centerLevel_eq_pos_iff hi1).mp hi_def.symm
  -- v ∈ activeAt V i
  have hv_act : v ∈ activeAt V i := by
    refine Finset.mem_filter.mpr ⟨hv, ?_⟩
    by_cases hm : isMarked V v
    · rw [ite_eq_left_iff.mpr fun h => (h hm).elim]
      have hj_odd := hret.2 hm
      by_contra hne
      have : 2 ∣ 2 ^ (v2 v - i) * z := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) z
      omega
    · rw [ite_eq_right_iff.mpr fun h => (hm h).elim]
      exact hi_v2
  -- Construct q ∈ projGrid v and m < 2^a such that t₀ = (j : ℚ) / v = (q + m) / 2^a
  let t₀ : ℚ := (j : ℚ) / (v : ℚ)
  let N_num : ℕ := 2 ^ (a - i) * z
  let r : ℕ := N_num % oddPart v
  let m : ℕ := N_num / oddPart v
  have hodd_pos : 0 < oddPart v := oddPart_pos hv_pos
  have hr_lt : r < oddPart v := Nat.mod_lt N_num hodd_pos
  let q : ℚ := (r : ℚ) / (oddPart v : ℚ)
  have hq_grid : q ∈ projGrid v := Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, rfl⟩
  have hq_cent : q ∈ projCenters V i := Finset.mem_biUnion.mpr ⟨v, hv_act, hq_grid⟩
  have h2a_t₀ : ((2 ^ a : ℕ) : ℚ) * t₀ = q + (m : ℚ) := by
    have hpow_nat : 2 ^ a * 2 ^ (v2 v - i) = 2 ^ (a - i) * 2 ^ (v2 v) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hnat : 2 ^ a * j = (r + oddPart v * m) * 2 ^ (v2 v) := by
      have hdiv : r + oddPart v * m = 2 ^ (a - i) * z := Nat.mod_add_div N_num (oddPart v)
      calc 2 ^ a * j = 2 ^ a * (2 ^ (v2 v - i) * z) := by rw [hj_eq]
        _ = (2 ^ a * 2 ^ (v2 v - i)) * z := by ring
        _ = (2 ^ (a - i) * 2 ^ (v2 v)) * z := by rw [hpow_nat]
        _ = (2 ^ (a - i) * z) * 2 ^ (v2 v) := by ring
        _ = (r + oddPart v * m) * 2 ^ (v2 v) := by rw [← hdiv]
    have hv_eq : (v : ℚ) = (2 ^ (v2 v) : ℕ) * (oddPart v : ℚ) := by
      exact_mod_cast (two_pow_v2_mul_oddPart v).symm
    have hnatQ : ((2 ^ a : ℕ) : ℚ) * (j : ℚ) =
        ((r : ℚ) + (oddPart v : ℚ) * (m : ℚ)) * ((2 ^ (v2 v) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    have hoddQ : (oddPart v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hodd_pos.ne'
    have h2vQ : ((2 ^ (v2 v) : ℕ) : ℚ) ≠ 0 := by positivity
    dsimp only [t₀, q]
    rw [mul_div_assoc', div_eq_iff hvQ]
    calc ((2 ^ a : ℕ) : ℚ) * (j : ℚ)
        = ((r : ℚ) + (oddPart v : ℚ) * (m : ℚ)) * ((2 ^ (v2 v) : ℕ) : ℚ) := hnatQ
      _ = (((r : ℚ) / (oddPart v : ℚ) + (m : ℚ)) * (oddPart v : ℚ)) * ((2 ^ (v2 v) : ℕ) : ℚ) := by
          have hdiv : ((r : ℚ) / (oddPart v : ℚ) + (m : ℚ)) * (oddPart v : ℚ) =
              (r : ℚ) + (oddPart v : ℚ) * (m : ℚ) := by
            rw [add_mul, div_mul_cancel₀ _ hoddQ, mul_comm (m : ℚ)]
          rw [hdiv]
      _ = ((r : ℚ) / (oddPart v : ℚ) + (m : ℚ)) * (v : ℚ) := by
          rw [mul_assoc, mul_comm (oddPart v : ℚ), ← hv_eq]
  have hm_lt : m < 2 ^ a := by
    have hmul_lt : m * oddPart v < 2 ^ a * oddPart v := by
      have h1 : m * oddPart v ≤ N_num := by
        rw [mul_comm]; exact Nat.mul_div_le N_num (oddPart v)
      have hz_lt : z < 2 ^ i * oddPart v := by
        by_contra hge; push Not at hge
        have hle : v ≤ j := by
          calc v = 2 ^ (v2 v) * oddPart v := (two_pow_v2_mul_oddPart v).symm
            _ = 2 ^ (v2 v - i) * (2 ^ i * oddPart v) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi_v2]
            _ ≤ 2 ^ (v2 v - i) * z := Nat.mul_le_mul_left _ hge
            _ = j := hj_eq.symm
        have := hret.1; omega
      have h2 : N_num < 2 ^ a * oddPart v := by
        calc N_num = 2 ^ (a - i) * z := rfl
          _ < 2 ^ (a - i) * (2 ^ i * oddPart v) := Nat.mul_lt_mul_of_pos_left hz_lt (by positivity)
          _ = (2 ^ (a - i) * 2 ^ i) * oddPart v := by ring
          _ = 2 ^ a * oddPart v := by rw [← pow_add, Nat.sub_add_cancel hia]
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have ht₀_eq : (q + (m : ℚ)) / ((2 ^ a : ℕ) : ℚ) = t₀ := by
    rw [← h2a_t₀, mul_div_cancel_left₀ _ (by positivity)]
  have ht₀_pre : t₀ ∈ preimages a i q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, ht₀_eq⟩, ?_⟩
    exact (centerLevel_eq_rat_den_v2 hv_pos).symm
  have hrad_le : 1 / (L * (v : ℝ)) ≤ mergedRadius V L a i q / (2 : ℝ) ^ a := by
    have h1 := mergedRadius_ge_of_mem (L := L) (a := a) hv_act hq_grid
    have h2 : (2 : ℝ) ^ a / (L * (v : ℝ)) / (2 : ℝ) ^ a = 1 / (L * (v : ℝ)) := by field_simp
    rw [← h2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have ht₀_real : (t₀ : ℝ) = (j : ℝ) / (v : ℝ) := by dsimp only [t₀]; push_cast; rfl
  have hchi1 : 1 ≤ chi (t₀ : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a) t := by
    apply chi_ge_one_of_dist
    rw [ht₀_real]
    exact hdist.trans hrad_le
  unfold physX
  have hle3 : chi (t₀ : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a) t ≤
      ∑ t' ∈ preimages a i q, chi (t' : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a) t :=
    Finset.single_le_sum (f := fun t' : ℚ => chi (t' : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a) t)
      (fun _ _ => chi_nonneg _ _ _) ht₀_pre
  have hle2 : ∑ t' ∈ preimages a i q, chi (t' : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a) t ≤
      ∑ q' ∈ projCenters V i, ∑ t' ∈ preimages a i q',
        chi (t' : ℝ) (mergedRadius V L a i q' / (2 : ℝ) ^ a) t :=
    Finset.single_le_sum (f := fun q' : ℚ => ∑ t' ∈ preimages a i q',
        chi (t' : ℝ) (mergedRadius V L a i q' / (2 : ℝ) ^ a) t)
      (fun _ _ => Finset.sum_nonneg fun _ _ => chi_nonneg _ _ _) hq_cent
  have hle1 : ∑ q' ∈ projCenters V i, ∑ t' ∈ preimages a i q',
        chi (t' : ℝ) (mergedRadius V L a i q' / (2 : ℝ) ^ a) t ≤
      ∑ i' ∈ Finset.Icc 1 (a - d_gap), ∑ q' ∈ projCenters V i', ∑ t' ∈ preimages a i' q',
        chi (t' : ℝ) (mergedRadius V L a i' q' / (2 : ℝ) ^ a) t :=
    Finset.single_le_sum (f := fun i' : ℕ => ∑ q' ∈ projCenters V i', ∑ t' ∈ preimages a i' q',
        chi (t' : ℝ) (mergedRadius V L a i' q' / (2 : ℝ) ^ a) t)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => chi_nonneg _ _ _)
      (Finset.mem_Icc.mpr ⟨hi1, hile⟩)
  exact hchi1.trans (hle3.trans (hle2.trans hle1))

theorem integrableOn_projY (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) :
    IntegrableOn (projY V L a d_gap) (Ico (0 : ℝ) 1) volume := by
  unfold projY
  refine integrableOn_finset_sum_Ico _ _ fun i _ => integrableOn_finset_sum_Ico _ _ fun q _ => ?_
  exact (integrableOn_chi _ _).const_mul _

theorem integrableOn_physX (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) :
    IntegrableOn (physX V L a d_gap) (Ico (0 : ℝ) 1) volume := by
  unfold physX
  refine integrableOn_finset_sum_Ico _ _ fun i _ => integrableOn_finset_sum_Ico _ _ fun q _ =>
    integrableOn_finset_sum_Ico _ _ fun t₀ _ => integrableOn_chi _ _

theorem integrableOn_projY_sq (V : Finset ℕ) (L : ℝ) (a d_gap : ℕ) :
    IntegrableOn (fun y => projY V L a d_gap y ^ 2) (Ico (0 : ℝ) 1) volume := by
  have hexp : (fun y => projY V L a d_gap y ^ 2) =
      fun y => ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
        ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            (chi (q₁ : ℝ) (mergedRadius V L a i₁ q₁) y *
             chi (q₂ : ℝ) (mergedRadius V L a i₂ q₂) y) := by
    funext y
    unfold projY
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
  rw [hexp]
  refine integrableOn_finset_sum_Ico _ _ fun i₁ _ => integrableOn_finset_sum_Ico _ _ fun i₂ _ =>
    integrableOn_finset_sum_Ico _ _ fun q₁ _ => integrableOn_finset_sum_Ico _ _ fun q₂ _ => ?_
  exact (integrableOn_chi_mul_chi _ _ _ _).const_mul _

theorem integral_projY_sq_le {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    {a d_gap : ℕ} (hd : d_gap ≤ a) {m : ℝ} (hm_nn : 0 ≤ m)
    (hm : ∀ i, 1 ≤ i → levelMass V L i ≤ m) :
    ∫ y in Ico (0 : ℝ) 1, projY V L a d_gap y ^ 2 ≤
      (∑ i ∈ Finset.Icc 1 (a - d_gap), levelMass V L i) ^ 2 + (3 / (2 : ℝ) ^ d_gap) * m := by
  -- Expand ∫ Y^2 using integral_chi_mul_chi
  have hexp : (fun y => projY V L a d_gap y ^ 2) =
      fun y => ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
        ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            (chi (q₁ : ℝ) (mergedRadius V L a i₁ q₁) y *
             chi (q₂ : ℝ) (mergedRadius V L a i₂ q₂) y) := by
    funext y
    unfold projY
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
  rw [hexp]
  have hint1 : ∀ i₁ ∈ Finset.Icc 1 (a - d_gap), ∀ i₂ ∈ Finset.Icc 1 (a - d_gap),
      ∀ q₁ ∈ projCenters V i₁, ∀ q₂ ∈ projCenters V i₂,
      IntegrableOn (fun y => (alpha a i₁ * alpha a i₂) *
        (chi (q₁ : ℝ) (mergedRadius V L a i₁ q₁) y *
         chi (q₂ : ℝ) (mergedRadius V L a i₂ q₂) y)) (Ico (0 : ℝ) 1) volume :=
    fun _ _ _ _ _ _ _ _ => (integrableOn_chi_mul_chi _ _ _ _).const_mul _
  rw [integral_finset_sum_Ico _ _ fun i₁ hi₁ =>
        integrableOn_finset_sum_Ico _ _ fun i₂ hi₂ =>
        integrableOn_finset_sum_Ico _ _ fun q₁ hq₁ =>
        integrableOn_finset_sum_Ico _ _ fun q₂ hq₂ => hint1 i₁ hi₁ i₂ hi₂ q₁ hq₁ q₂ hq₂]
  have hint_eq : ∀ i₁ ∈ Finset.Icc 1 (a - d_gap),
      (∫ y in Ico (0 : ℝ) 1, ∑ i₂ ∈ Finset.Icc 1 (a - d_gap), ∑ q₁ ∈ projCenters V i₁,
        ∑ q₂ ∈ projCenters V i₂, (alpha a i₁ * alpha a i₂) *
          (chi (q₁ : ℝ) (mergedRadius V L a i₁ q₁) y *
           chi (q₂ : ℝ) (mergedRadius V L a i₂ q₂) y)) =
      ∑ i₂ ∈ Finset.Icc 1 (a - d_gap), ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
        (alpha a i₁ * alpha a i₂) *
          ∑' n : ℤ, phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂)
            ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ)) := by
    intro i₁ hi₁
    rw [integral_finset_sum_Ico _ _ fun i₂ hi₂ =>
          integrableOn_finset_sum_Ico _ _ fun q₁ hq₁ =>
          integrableOn_finset_sum_Ico _ _ fun q₂ hq₂ => hint1 i₁ hi₁ i₂ hi₂ q₁ hq₁ q₂ hq₂]
    refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
    rw [integral_finset_sum_Ico _ _ fun q₁ hq₁ =>
          integrableOn_finset_sum_Ico _ _ fun q₂ hq₂ => hint1 i₁ hi₁ i₂ hi₂ q₁ hq₁ q₂ hq₂]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [integral_finset_sum_Ico _ _ fun q₂ hq₂ => hint1 i₁ hi₁ i₂ hi₂ q₁ hq₁ q₂ hq₂]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    rw [MeasureTheory.integral_const_mul,
        integral_chi_mul_chi _ _ (mergedRadius_nonneg V hL a i₁ q₁) (mergedRadius_nonneg V hL a i₂ q₂)]
  rw [Finset.sum_congr rfl hint_eq]
  -- Split each tsum into off-diagonal (q₁ - q₂ - n ≠ 0) and diagonal (q₁ = q₂ ∧ n = 0)
  let offDiag (r₁ r₂ c₁ c₂ : ℝ) : ℝ :=
    ∑' n : ℤ, if c₁ - c₂ - (n : ℝ) ≠ 0 then phi r₁ r₂ (c₁ - c₂ - (n : ℝ)) else 0
  have hsplit_tsum : ∀ i₁ ∈ Finset.Icc 1 (a - d_gap), ∀ i₂ ∈ Finset.Icc 1 (a - d_gap),
      ∀ q₁ ∈ projCenters V i₁, ∀ q₂ ∈ projCenters V i₂,
      (∑' n : ℤ, phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂)
        ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ))) =
      offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ) +
        (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0) := by
    intro i₁ _ i₂ _ q₁ hq₁ q₂ hq₂
    rcases Finset.mem_biUnion.mp hq₁ with ⟨v₁, hv₁, hqv₁⟩
    rcases Finset.mem_biUnion.mp hq₂ with ⟨v₂, hv₂, hqv₂⟩
    have hq₁_b := projGrid_mem_nonneg (hpos v₁ (Finset.mem_filter.mp hv₁).1) hqv₁
    have hq₂_b := projGrid_mem_nonneg (hpos v₂ (Finset.mem_filter.mp hv₂).1) hqv₂
    have hzero_iff : ∀ n : ℤ, (q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ) = 0 ↔ q₁ = q₂ ∧ n = 0 := by
      intro n
      constructor
      · intro h0
        have hn_eq : (n : ℝ) = (q₁ : ℝ) - (q₂ : ℝ) := by linarith
        have hq1R : (0 : ℝ) ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) < 1 := ⟨by exact_mod_cast hq₁_b.1, by exact_mod_cast hq₁_b.2⟩
        have hq2R : (0 : ℝ) ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) < 1 := ⟨by exact_mod_cast hq₂_b.1, by exact_mod_cast hq₂_b.2⟩
        have hn_lt : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
        have hn0 : n = 0 := by
          have : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hn_lt.1, by exact_mod_cast hn_lt.2⟩
          omega
        subst hn0
        have hqeqR : (q₁ : ℝ) = (q₂ : ℝ) := by simp at hn_eq; linarith
        exact ⟨by exact_mod_cast hqeqR, rfl⟩
      · rintro ⟨rfl, rfl⟩; simp
    have hsum1 : Summable (fun n : ℤ => if (q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ) ≠ 0 then
        phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ)) else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact phi_nonneg _ _ _; exact le_rfl)
        (fun n => by split_ifs; exact le_rfl; exact phi_nonneg _ _ _)
        (phi_summable_shift _ _ _)
    have hsum2 : Summable (fun n : ℤ => if (q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ) = 0 then
        phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ)) else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact phi_nonneg _ _ _; exact le_rfl)
        (fun n => by split_ifs; exact le_rfl; exact phi_nonneg _ _ _)
        (phi_summable_shift _ _ _)
    have hpt : (fun n : ℤ => phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂)
        ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ))) =
        fun n : ℤ =>
          (if (q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ) ≠ 0 then
            phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ)) else 0) +
          (if (q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ) = 0 then
            phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ)) else 0) := by
      funext n; by_cases h : (q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ) = 0 <;> simp [h]
    rw [hpt, Summable.tsum_add hsum1 hsum2]
    congr 1
    rw [tsum_eq_single (0 : ℤ) (fun n hn => by
      have hne : (q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ) ≠ 0 := fun h0 => hn ((hzero_iff n).mp h0).2
      simp [hne])]
    by_cases hqeq : q₁ = q₂
    · subst hqeq; simp [phi_zero (mergedRadius_nonneg V hL a i₁ q₁) (mergedRadius_nonneg V hL a i₂ q₁)]
    · have hne : (q₁ : ℝ) - (q₂ : ℝ) ≠ 0 := by
        intro h0; exact hqeq ((hzero_iff 0).mp (by simpa using h0)).1
      simp [hne, hqeq]
  have hsum_split :
      (∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
        ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            ∑' n : ℤ, phi (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂)
              ((q₁ : ℝ) - (q₂ : ℝ) - (n : ℝ))) =
      (∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
        ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)) +
      (∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
        ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₁ hi₁ => Finset.sum_congr rfl fun i₂ hi₂ =>
      Finset.sum_congr rfl fun q₁ hq₁ => Finset.sum_congr rfl fun q₂ hq₂ => ?_
    rw [hsplit_tsum i₁ hi₁ i₂ hi₂ q₁ hq₁ q₂ hq₂, mul_add]
  rw [hsum_split]
  -- Bound Part A (off-diagonal) by b^2
  have hPartA :
      (∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
        ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)) ≤
      (∑ i ∈ Finset.Icc 1 (a - d_gap), levelMass V L i) ^ 2 := by
    have hoff_nn : ∀ r₁ r₂ c₁ c₂, 0 ≤ offDiag r₁ r₂ c₁ c₂ := fun r₁ r₂ c₁ c₂ =>
      tsum_nonneg fun n => by split_ifs; exact phi_nonneg _ _ _; exact le_rfl
    have hstep1 : ∀ i₁ ∈ Finset.Icc 1 (a - d_gap), ∀ i₂ ∈ Finset.Icc 1 (a - d_gap),
        (∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)) ≤
        ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
          ∑ z₁ ∈ Finset.range (oddPart v₁), ∑ z₂ ∈ Finset.range (oddPart v₂),
            offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ)))
              ((z₁ : ℝ) / (oddPart v₁ : ℝ)) ((z₂ : ℝ) / (oddPart v₂ : ℝ)) := by
      intro i₁ _ i₂ _
      -- For each q₁ ∈ projCenters V i₁, pick supplying v₁ ∈ activeAt V i₁; sum over all v₁ is ≥
      have hq1_le : ∀ q₁ ∈ projCenters V i₁, ∀ q₂ ∈ projCenters V i₂,
          offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ) ≤
          ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
            if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
              offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
            else 0 := by
        intro q₁ hq₁ q₂ hq₂
        obtain ⟨v₁, hv₁, hqv₁, hr₁⟩ := mergedRadius_attained (L := L) (a := a) hq₁
        obtain ⟨v₂, hv₂, hqv₂, hr₂⟩ := mergedRadius_attained (L := L) (a := a) hq₂
        calc offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)
            = (if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
                offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
              else 0) := by simp [hqv₁, hqv₂, hr₁, hr₂]
          _ ≤ ∑ v₂' ∈ activeAt V i₂, if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂' then
                offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂' : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
              else 0 :=
              Finset.single_le_sum (f := fun v₂' : ℕ => if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂' then
                offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂' : ℝ))) (q₁ : ℝ) (q₂ : ℝ) else 0)
                (fun _ _ => by split_ifs; exact hoff_nn _ _ _ _; exact le_rfl) hv₂
          _ ≤ ∑ v₁' ∈ activeAt V i₁, ∑ v₂' ∈ activeAt V i₂,
                if q₁ ∈ projGrid v₁' ∧ q₂ ∈ projGrid v₂' then
                  offDiag ((2 : ℝ) ^ a / (L * (v₁' : ℝ))) ((2 : ℝ) ^ a / (L * (v₂' : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
                else 0 :=
              Finset.single_le_sum (f := fun v₁' : ℕ => ∑ v₂' ∈ activeAt V i₂,
                if q₁ ∈ projGrid v₁' ∧ q₂ ∈ projGrid v₂' then
                  offDiag ((2 : ℝ) ^ a / (L * (v₁' : ℝ))) ((2 : ℝ) ^ a / (L * (v₂' : ℝ))) (q₁ : ℝ) (q₂ : ℝ) else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs; exact hoff_nn _ _ _ _; exact le_rfl) hv₁
      have hswap :
          (∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
            ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
              if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
                offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
              else 0) =
          ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
            ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
              if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
                offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
              else 0 := by
        calc _ = ∑ q₁ ∈ projCenters V i₁, ∑ v₁ ∈ activeAt V i₁, ∑ q₂ ∈ projCenters V i₂, ∑ v₂ ∈ activeAt V i₂,
                  if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
                    offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
                  else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ v₁ ∈ activeAt V i₁, ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂, ∑ v₂ ∈ activeAt V i₂,
                  if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
                    offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
                  else 0 := Finset.sum_comm
          _ = ∑ v₁ ∈ activeAt V i₁, ∑ q₁ ∈ projCenters V i₁, ∑ v₂ ∈ activeAt V i₂, ∑ q₂ ∈ projCenters V i₂,
                  if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
                    offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
                  else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hgrid : ∀ v₁ ∈ activeAt V i₁, ∀ v₂ ∈ activeAt V i₂,
          (∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
            if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
              offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
            else 0) =
          ∑ z₁ ∈ Finset.range (oddPart v₁), ∑ z₂ ∈ Finset.range (oddPart v₂),
            offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ)))
              ((z₁ : ℝ) / (oddPart v₁ : ℝ)) ((z₂ : ℝ) / (oddPart v₂ : ℝ)) := by
        intro v₁ hv₁ v₂ hv₂
        have hv₁_pos : 0 < v₁ := hpos v₁ (Finset.mem_filter.mp hv₁).1
        have hv₂_pos : 0 < v₂ := hpos v₂ (Finset.mem_filter.mp hv₂).1
        have hsub1 : projGrid v₁ ⊆ projCenters V i₁ := Finset.subset_biUnion_of_mem projGrid hv₁
        have hsub2 : projGrid v₂ ⊆ projCenters V i₂ := Finset.subset_biUnion_of_mem projGrid hv₂
        have hfilt1 : ∀ q₁, (∑ q₂ ∈ projCenters V i₂,
            if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
              offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
            else 0) =
            if q₁ ∈ projGrid v₁ then
              ∑ q₂ ∈ projGrid v₂,
                offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
            else 0 := by
          intro q₁
          by_cases h1 : q₁ ∈ projGrid v₁
          · simp only [h1, true_and, ↓reduceIte]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub2]
          · simp [h1]
        simp_rw [hfilt1]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub1]
        have hinj1 : Function.Injective (fun z : ℕ => (z : ℚ) / (oddPart v₁ : ℚ)) := by
          intro a₁ a₂ h
          have hu : (oddPart v₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (oddPart_pos hv₁_pos).ne'
          exact_mod_cast (div_left_inj₀ hu).mp h
        have hinj2 : Function.Injective (fun z : ℕ => (z : ℚ) / (oddPart v₂ : ℚ)) := by
          intro a₁ a₂ h
          have hu : (oddPart v₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (oddPart_pos hv₂_pos).ne'
          exact_mod_cast (div_left_inj₀ hu).mp h
        unfold projGrid
        rw [Finset.sum_image (fun _ _ _ _ h => hinj1 h)]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        push_cast; rfl
      calc ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
              offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)
          ≤ ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
              ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
                if q₁ ∈ projGrid v₁ ∧ q₂ ∈ projGrid v₂ then
                  offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ))) (q₁ : ℝ) (q₂ : ℝ)
                else 0 :=
              Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => hq1_le q₁ hq₁ q₂ hq₂
        _ = _ := hswap
        _ = ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
              ∑ z₁ ∈ Finset.range (oddPart v₁), ∑ z₂ ∈ Finset.range (oddPart v₂),
                offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ)))
                  ((z₁ : ℝ) / (oddPart v₁ : ℝ)) ((z₂ : ℝ) / (oddPart v₂ : ℝ)) :=
              Finset.sum_congr rfl fun v₁ hv₁ => Finset.sum_congr rfl fun v₂ hv₂ => hgrid v₁ hv₁ v₂ hv₂
    -- Apply full_grid_pair_offdiag to each (v₁, v₂) pair
    have hstep2 : ∀ i₁ ∈ Finset.Icc 1 (a - d_gap), ∀ i₂ ∈ Finset.Icc 1 (a - d_gap),
        (alpha a i₁ * alpha a i₂) *
          (∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
            offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)) ≤
        levelMass V L i₁ * levelMass V L i₂ := by
      intro i₁ hi₁ i₂ hi₂
      have hi1_1 : 1 ≤ i₁ := (Finset.mem_Icc.mp hi₁).1
      have hi2_1 : 1 ≤ i₂ := (Finset.mem_Icc.mp hi₂).1
      have hα_nn : 0 ≤ alpha a i₁ * alpha a i₂ := by unfold alpha; positivity
      calc (alpha a i₁ * alpha a i₂) * _
          ≤ (alpha a i₁ * alpha a i₂) *
              ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
                ∑ z₁ ∈ Finset.range (oddPart v₁), ∑ z₂ ∈ Finset.range (oddPart v₂),
                  offDiag ((2 : ℝ) ^ a / (L * (v₁ : ℝ))) ((2 : ℝ) ^ a / (L * (v₂ : ℝ)))
                    ((z₁ : ℝ) / (oddPart v₁ : ℝ)) ((z₂ : ℝ) / (oddPart v₂ : ℝ)) :=
              mul_le_mul_of_nonneg_left (hstep1 i₁ hi₁ i₂ hi₂) hα_nn
        _ ≤ (alpha a i₁ * alpha a i₂) *
              ∑ v₁ ∈ activeAt V i₁, ∑ v₂ ∈ activeAt V i₂,
                ((oddPart v₁ : ℝ) * (2 * ((2 : ℝ) ^ a / (L * (v₁ : ℝ))))) *
                ((oddPart v₂ : ℝ) * (2 * ((2 : ℝ) ^ a / (L * (v₂ : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v₁ hv₁ =>
                Finset.sum_le_sum fun v₂ hv₂ => ?_) hα_nn
              exact full_grid_pair_offdiag (oddPart_pos (hpos v₁ (Finset.mem_filter.mp hv₁).1))
                (oddPart_pos (hpos v₂ (Finset.mem_filter.mp hv₂).1)) (by positivity) (by positivity)
        _ = (∑ v₁ ∈ activeAt V i₁, ((2 : ℝ) ^ (i₁ - 1) / (L * (v₁ : ℝ))) * (2 * (oddPart v₁ : ℝ))) *
            (∑ v₂ ∈ activeAt V i₂, ((2 : ℝ) ^ (i₂ - 1) / (L * (v₂ : ℝ))) * (2 * (oddPart v₂ : ℝ))) := by
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v₂ _ => ?_
              unfold alpha
              have h2a_ne : ((2 : ℝ) ^ a) ≠ 0 := by positivity
              field_simp
        _ = levelMass V L i₁ * levelMass V L i₂ := by
              rw [activeAt_mass_eq hpos hL hi1_1, activeAt_mass_eq hpos hL hi2_1]
    calc ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
            ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
              (alpha a i₁ * alpha a i₂) *
                offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)
        = ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
            (alpha a i₁ * alpha a i₂) *
              (∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
                offDiag (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) (q₁ : ℝ) (q₂ : ℝ)) := by
            refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ => by rw [Finset.mul_sum]
      _ ≤ ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
            levelMass V L i₁ * levelMass V L i₂ :=
            Finset.sum_le_sum fun i₁ hi₁ => Finset.sum_le_sum fun i₂ hi₂ => hstep2 i₁ hi₁ i₂ hi₂
      _ = (∑ i ∈ Finset.Icc 1 (a - d_gap), levelMass V L i) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
  -- Bound Part B (diagonal) by (3 / 2^d_gap) * m
  have hPartB :
      (∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
        ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0)) ≤
      (3 / (2 : ℝ) ^ d_gap) * m := by
    -- Helper: for each j ≥ 1, alpha a j * ∑ q ∈ projCenters V j, 2 * mergedRadius V L a j q ≤ m
    have hlevel_merged : ∀ j ∈ Finset.Icc 1 (a - d_gap),
        alpha a j * ∑ q ∈ projCenters V j, (2 * mergedRadius V L a j q) ≤ m := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hq_le : ∑ q ∈ projCenters V j, (2 * mergedRadius V L a j q) ≤
          ∑ v ∈ activeAt V j, (oddPart v : ℝ) * (2 * ((2 : ℝ) ^ a / (L * (v : ℝ)))) := by
        have h1 : ∀ q ∈ projCenters V j, 2 * mergedRadius V L a j q ≤
            ∑ v ∈ activeAt V j, if q ∈ projGrid v then 2 * ((2 : ℝ) ^ a / (L * (v : ℝ))) else 0 := by
          intro q hq
          obtain ⟨v, hv, hqv, hrad⟩ := mergedRadius_attained (L := L) (a := a) hq
          calc 2 * mergedRadius V L a j q
              = (if q ∈ projGrid v then 2 * ((2 : ℝ) ^ a / (L * (v : ℝ))) else 0) := by simp [hqv, hrad]
            _ ≤ ∑ v' ∈ activeAt V j, if q ∈ projGrid v' then 2 * ((2 : ℝ) ^ a / (L * (v' : ℝ))) else 0 :=
                Finset.single_le_sum (f := fun v' : ℕ => if q ∈ projGrid v' then 2 * ((2 : ℝ) ^ a / (L * (v' : ℝ))) else 0)
                  (fun _ _ => by split_ifs <;> positivity) hv
        calc ∑ q ∈ projCenters V j, (2 * mergedRadius V L a j q)
            ≤ ∑ q ∈ projCenters V j, ∑ v ∈ activeAt V j,
                if q ∈ projGrid v then 2 * ((2 : ℝ) ^ a / (L * (v : ℝ))) else 0 :=
                Finset.sum_le_sum h1
          _ = ∑ v ∈ activeAt V j, ∑ q ∈ projCenters V j,
                if q ∈ projGrid v then 2 * ((2 : ℝ) ^ a / (L * (v : ℝ))) else 0 := Finset.sum_comm
          _ ≤ ∑ v ∈ activeAt V j, (oddPart v : ℝ) * (2 * ((2 : ℝ) ^ a / (L * (v : ℝ)))) := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hsub : projGrid v ⊆ projCenters V j := Finset.subset_biUnion_of_mem projGrid hv
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                    Finset.inter_eq_right.mpr hsub,
                    Finset.sum_const, nsmul_eq_mul]
                have hcard : (projGrid v).card ≤ oddPart v := by
                  unfold projGrid
                  exact Finset.card_image_le.trans (by rw [Finset.card_range])
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      calc alpha a j * ∑ q ∈ projCenters V j, (2 * mergedRadius V L a j q)
          ≤ alpha a j * ∑ v ∈ activeAt V j, (oddPart v : ℝ) * (2 * ((2 : ℝ) ^ a / (L * (v : ℝ)))) :=
              mul_le_mul_of_nonneg_left hq_le (by unfold alpha; positivity)
        _ = ∑ v ∈ activeAt V j, ((2 : ℝ) ^ (j - 1) / (L * (v : ℝ))) * (2 * (oddPart v : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              unfold alpha; field_simp
        _ = levelMass V L j := activeAt_mass_eq hpos hL hj1
        _ ≤ m := hm j hj1
    -- For each pair (i₁, i₂), bound the inner sum by alpha a (min i₁ i₂) * m
    have hpair : ∀ i₁ ∈ Finset.Icc 1 (a - d_gap), ∀ i₂ ∈ Finset.Icc 1 (a - d_gap),
        (∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
          (alpha a i₁ * alpha a i₂) *
            (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0)) ≤
        alpha a (min i₁ i₂) * m := by
      intro i₁ hi₁ i₂ hi₂
      rcases le_total i₁ i₂ with hle | hle
      · rw [min_eq_left hle]
        have h1 : ∀ q₂ ∈ projCenters V i₂,
            (∑ q₁ ∈ projCenters V i₁,
              if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0) ≤
            2 * mergedRadius V L a i₂ q₂ := by
          intro q₂ _
          have hle_ite : ∀ q₁ ∈ projCenters V i₁,
              (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0) ≤
              if q₁ = q₂ then 2 * mergedRadius V L a i₂ q₂ else 0 := fun q₁ _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
            · exact le_rfl
          calc _ ≤ ∑ q₁ ∈ projCenters V i₁, if q₁ = q₂ then 2 * mergedRadius V L a i₂ q₂ else 0 :=
                Finset.sum_le_sum hle_ite
            _ ≤ 2 * mergedRadius V L a i₂ q₂ := by
                rw [Finset.sum_ite_eq']
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (by norm_num) (mergedRadius_nonneg V hL a i₂ q₂)
        calc ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
                (alpha a i₁ * alpha a i₂) *
                  (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0)
            = alpha a i₁ * (alpha a i₂ * ∑ q₂ ∈ projCenters V i₂, ∑ q₁ ∈ projCenters V i₁,
                if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0) := by
                rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q₂ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q₁ _ => by ring
          _ ≤ alpha a i₁ * (alpha a i₂ * ∑ q₂ ∈ projCenters V i₂, (2 * mergedRadius V L a i₂ q₂)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1)
                  (by unfold alpha; positivity)) (by unfold alpha; positivity)
          _ ≤ alpha a i₁ * m :=
                mul_le_mul_of_nonneg_left (hlevel_merged i₂ hi₂) (by unfold alpha; positivity)
      · rw [min_eq_right hle]
        have h1 : ∀ q₁ ∈ projCenters V i₁,
            (∑ q₂ ∈ projCenters V i₂,
              if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0) ≤
            2 * mergedRadius V L a i₁ q₁ := by
          intro q₁ _
          have hle_ite : ∀ q₂ ∈ projCenters V i₂,
              (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0) ≤
              if q₁ = q₂ then 2 * mergedRadius V L a i₁ q₁ else 0 := fun q₂ _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            · exact le_rfl
          calc _ ≤ ∑ q₂ ∈ projCenters V i₂, if q₁ = q₂ then 2 * mergedRadius V L a i₁ q₁ else 0 :=
                Finset.sum_le_sum hle_ite
            _ ≤ 2 * mergedRadius V L a i₁ q₁ := by
                rw [Finset.sum_ite_eq]
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (by norm_num) (mergedRadius_nonneg V hL a i₁ q₁)
        calc ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
                (alpha a i₁ * alpha a i₂) *
                  (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0)
            = alpha a i₂ * (alpha a i₁ * ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
                if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q₂ _ => by ring
          _ ≤ alpha a i₂ * (alpha a i₁ * ∑ q₁ ∈ projCenters V i₁, (2 * mergedRadius V L a i₁ q₁)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1)
                  (by unfold alpha; positivity)) (by unfold alpha; positivity)
          _ ≤ alpha a i₂ * m :=
                mul_le_mul_of_nonneg_left (hlevel_merged i₁ hi₁) (by unfold alpha; positivity)
    -- Sum alpha a (min i₁ i₂) over i₁, i₂ ∈ Icc 1 (a - d_gap) ≤ 3 / 2^d_gap
    have hsum_alpha : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hdouble_alpha :
        ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap), alpha a (min i₁ i₂) ≤
          3 / (2 : ℝ) ^ d_gap := by
      -- For each j, split i₁ < j, i₁ = j, i₁ > j; even simpler:
      -- ∑_{i₁, i₂ ∈ Icc 1 N} 2^(min i₁ i₂ - 1) ≤ 3 * ∑_{j=1}^N 2^(j - 1)
      have hmin_le : ∀ N : ℕ,
          ∑ i₁ ∈ Finset.Icc 1 N, ∑ i₂ ∈ Finset.Icc 1 N, (2 : ℝ) ^ (min i₁ i₂ - 1) ≤
            3 * ((2 : ℝ) ^ N - 1) := by
        intro N
        induction N with
        | zero => simp
        | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
          rw [hIcc, Finset.sum_insert hnot]
          simp_rw [Finset.sum_insert hnot]
          rw [Finset.sum_add_distrib]
          have hrow : ∑ x ∈ Finset.Icc 1 k, (2 : ℝ) ^ (min (k + 1) x - 1) = (2 : ℝ) ^ k - 1 := by
            have h1 : ∑ x ∈ Finset.Icc 1 k, (2 : ℝ) ^ (min (k + 1) x - 1) =
                ∑ x ∈ Finset.Icc 1 k, (2 : ℝ) ^ (x - 1) :=
              Finset.sum_congr rfl fun x hx => by
                rw [min_eq_right (by have := (Finset.mem_Icc.mp hx).2; omega)]
            rw [h1, hsum_alpha]
          have hcol : ∑ x ∈ Finset.Icc 1 k, (2 : ℝ) ^ (min x (k + 1) - 1) = (2 : ℝ) ^ k - 1 := by
            have h1 : ∑ x ∈ Finset.Icc 1 k, (2 : ℝ) ^ (min x (k + 1) - 1) =
                ∑ x ∈ Finset.Icc 1 k, (2 : ℝ) ^ (x - 1) :=
              Finset.sum_congr rfl fun x hx => by
                rw [min_eq_left (by have := (Finset.mem_Icc.mp hx).2; omega)]
            rw [h1, hsum_alpha]
          rw [min_self, Nat.add_sub_cancel, hrow, hcol]
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
          linarith
      calc ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap), alpha a (min i₁ i₂)
          = (∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
              (2 : ℝ) ^ (min i₁ i₂ - 1)) / (2 : ℝ) ^ a := by
              unfold alpha; simp_rw [← Finset.sum_div]
        _ ≤ (3 * ((2 : ℝ) ^ (a - d_gap) - 1)) / (2 : ℝ) ^ a :=
              div_le_div_of_nonneg_right (hmin_le (a - d_gap)) (by positivity)
        _ ≤ (3 * (2 : ℝ) ^ (a - d_gap)) / (2 : ℝ) ^ a := by gcongr; linarith
        _ = 3 / (2 : ℝ) ^ d_gap := by
              have hpow : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - d_gap) * (2 : ℝ) ^ d_gap := by
                rw [← pow_add, Nat.sub_add_cancel hd]
              rw [hpow]; field_simp
    calc ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
            ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
              (alpha a i₁ * alpha a i₂) *
                (if q₁ = q₂ then 2 * min (mergedRadius V L a i₁ q₁) (mergedRadius V L a i₂ q₂) else 0)
        ≤ ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
            alpha a (min i₁ i₂) * m :=
            Finset.sum_le_sum fun i₁ hi₁ => Finset.sum_le_sum fun i₂ hi₂ => hpair i₁ hi₁ i₂ hi₂
      _ = (∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
            alpha a (min i₁ i₂)) * m := by simp_rw [← Finset.sum_mul]
      _ ≤ (3 / (2 : ℝ) ^ d_gap) * m := mul_le_mul_of_nonneg_right hdouble_alpha hm_nn
  linarith

/-! ## 7. Union bounds and the finite projection inequality -/

theorem volume_dist_le_Ico (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ({t : ℝ | d (t - c) ≤ r} ∩ Ico (0 : ℝ) 1) ≤ 2 * r := by
  have hmeas : MeasurableSet {t : ℝ | d (t - c) ≤ r} :=
    measurableSet_le (d_measurable.comp (measurable_id.sub measurable_const)) measurable_const
  calc volume.real ({t : ℝ | d (t - c) ≤ r} ∩ Ico (0 : ℝ) 1)
      = ∫ t in Ico (0 : ℝ) 1, ({t : ℝ | d (t - c) ≤ r}).indicator (fun _ => (1 : ℝ)) t := by
          rw [MeasureTheory.integral_indicator hmeas, MeasureTheory.setIntegral_const,
              smul_eq_mul, mul_one]
          simp only [Measure.real, Measure.restrict_apply hmeas]
    _ ≤ ∫ t in Ico (0 : ℝ) 1, chi c r t := by
          refine MeasureTheory.setIntegral_mono_on
            ((integrableOn_const (by simp [Real.volume_Ico])).indicator hmeas)
            (integrableOn_chi c r) measurableSet_Ico fun t _ => ?_
          by_cases ht : t ∈ {t : ℝ | d (t - c) ≤ r}
          · rw [Set.indicator_of_mem ht]
            exact chi_ge_one_of_dist ht
          · rw [Set.indicator_of_notMem ht]
            exact chi_nonneg c r t
    _ = 2 * r := integral_chi c hr

theorem volume_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set ℝ) :
    volume.real ((⋃ i ∈ s, f i) ∩ Ico (0 : ℝ) 1) ≤ ∑ i ∈ s, volume.real (f i ∩ Ico (0 : ℝ) 1) := by
  have hsub : (⋃ i ∈ s, f i) ∩ Ico (0 : ℝ) 1 = ⋃ i ∈ s, (f i ∩ Ico (0 : ℝ) 1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi, hx⟩, hI⟩; exact ⟨i, hi, hx, hI⟩
    · rintro ⟨i, hi, hx, hI⟩; exact ⟨⟨i, hi, hx⟩, hI⟩
  rw [hsub]
  exact MeasureTheory.measureReal_biUnion_finset_le s (fun i => f i ∩ Ico (0 : ℝ) 1)

theorem volume_retained_level_le {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    {i : ℕ} (hi : 1 ≤ i) :
    volume.real ((⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
      {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}) ∩ Ico (0 : ℝ) 1) ≤
      levelMass V L i := by
  calc _ ≤ ∑ v ∈ V, volume.real ((⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
              {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}) ∩ Ico (0 : ℝ) 1) :=
          volume_biUnion_finset_le V _
    _ ≤ ∑ v ∈ V, ∑ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
          volume.real ({t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))} ∩ Ico (0 : ℝ) 1) :=
          Finset.sum_le_sum fun v _ => volume_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ V, ∑ _j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
          (2 * (1 / (L * (v : ℝ)))) :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j _ =>
            volume_dist_le_Ico _ (by have := hpos v hv; positivity)
    _ = ∑ v ∈ activeAt V i, ((2 : ℝ) ^ (i - 1) / (L * (v : ℝ))) * (2 * (oddPart v : ℝ)) := by
          have h1 : ∀ v ∈ V,
              (∑ _j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
                (2 * (1 / (L * (v : ℝ))))) =
              if v ∈ activeAt V i then
                ((2 : ℝ) ^ (i - 1) / (L * (v : ℝ))) * (2 * (oddPart v : ℝ))
              else 0 := by
            intro v hv
            rw [Finset.sum_const, nsmul_eq_mul, card_retained_at_level hpos hv hi]
            split_ifs
            · push_cast; ring
            · simp
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
          have hfilt : V.filter (fun v => v ∈ activeAt V i) = activeAt V i := by
            ext v; simp [activeAt]
          rw [hfilt]
    _ = levelMass V L i := activeAt_mass_eq hpos hL hi

theorem highClear_measure_ge {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    (a E : ℕ) (hE : ∀ v ∈ V, v2 v ≤ E) :
    1 - ∑ i ∈ Finset.Icc (a + 1) E, levelMass V L i ≤
      volume.real (highClear V L a ∩ Ico (0 : ℝ) 1) := by
  have hsub : highBad V L a ⊆
      ⋃ i ∈ Finset.Icc (a + 1) E,
        ⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
          {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))} := by
    intro t ht
    simp only [highBad, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨v, hv, j, ⟨hj_lt, hret, hlev⟩, hdist⟩ := ht
    refine ⟨centerLevel v j, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, v, hv, j, ⟨hj_lt, hret, rfl⟩, hdist⟩
    unfold centerLevel
    split_ifs
    · exact Nat.zero_le _
    · exact (Nat.sub_le _ _).trans (hE v hv)
  have hbad_le : volume.real (highBad V L a ∩ Ico (0 : ℝ) 1) ≤
      ∑ i ∈ Finset.Icc (a + 1) E, levelMass V L i := by
    calc volume.real (highBad V L a ∩ Ico (0 : ℝ) 1)
        ≤ volume.real ((⋃ i ∈ Finset.Icc (a + 1) E,
            ⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
              {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}) ∩ Ico (0 : ℝ) 1) := by
            exact MeasureTheory.measureReal_mono (Set.inter_subset_inter_left _ hsub)
              (ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right))
      _ ≤ ∑ i ∈ Finset.Icc (a + 1) E,
            volume.real ((⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
              {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}) ∩ Ico (0 : ℝ) 1) :=
            volume_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.Icc (a + 1) E, levelMass V L i :=
            Finset.sum_le_sum fun i hi => volume_retained_level_le hpos hL (by have := (Finset.mem_Icc.mp hi).1; omega)
  -- volume.real (highClear ∩ Ico 0 1) + volume.real (highBad ∩ Ico 0 1) = 1
  have hcompl : volume.real (highClear V L a ∩ Ico (0 : ℝ) 1) +
      volume.real (highBad V L a ∩ Ico (0 : ℝ) 1) = 1 := by
    have hdisj : Disjoint (highClear V L a ∩ Ico (0 : ℝ) 1) (highBad V L a ∩ Ico (0 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro t h1 h2; exact h1.1 h2.1
    have hunion : (highClear V L a ∩ Ico (0 : ℝ) 1) ∪ (highBad V L a ∩ Ico (0 : ℝ) 1) = Ico (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_union, Set.mem_inter_iff, highClear, Set.mem_compl_iff]
      tauto
    rw [← MeasureTheory.measureReal_union hdisj ((measurableSet_highBad V L a).inter measurableSet_Ico)
          (ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right))
          (ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right)),
        hunion, Measure.real, Real.volume_Ico]
    norm_num
  linarith

/-- **Finite Projection Inequality (eq. 3 of PRIME_LAYERS.md for p = 2).** -/
theorem projection_inequality {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) {L : ℝ} (hL : 0 < L)
    {a d_gap : ℕ} (hd : d_gap ≤ a) {m : ℝ} (hm_nn : 0 ≤ m)
    (hm : ∀ i, 1 ≤ i → levelMass V L i ≤ m) :
    let x := volume.real (highClear V L a ∩ Ico (0 : ℝ) 1)
    let b := ∑ i ∈ Finset.Icc 1 (a - d_gap), levelMass V L i
    let M := ∑ i ∈ Finset.Icc (a - d_gap + 1) a, levelMass V L i
    x - M - Real.sqrt (x * (b ^ 2 + (3 / (2 : ℝ) ^ d_gap) * m)) - level0Mass V L ≤
      clearMeasure V L := by
  intro x b M
  -- Define bad sets for levels 0, lower (1..a-d_gap), and mid (a-d_gap+1..a)
  let E0 : Set ℝ := ⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0),
    {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}
  let Elow : Set ℝ := ⋃ i ∈ Finset.Icc 1 (a - d_gap),
    ⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
      {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}
  let Emid : Set ℝ := ⋃ i ∈ Finset.Icc (a - d_gap + 1) a,
    ⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
      {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}
  -- Every point in highClear ∩ Ico 0 1 is either in clearSet V L or in E0 ∪ Elow ∪ Emid
  have hcover : highClear V L a ∩ Ico (0 : ℝ) 1 ⊆
      clearSet V L ∪ (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) ∪
      (Emid ∩ Ico (0 : ℝ) 1) ∪ (E0 ∩ Ico (0 : ℝ) 1) := by
    intro t ⟨ht_high, ht_Ico⟩
    by_cases hclr : t ∈ clearSet V L
    · left; left; left; exact hclr
    · -- Some v ∈ V has d (v * t) ≤ 1 / L
      simp only [clearSet, Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hclr
      obtain ⟨v, hv, hle⟩ := hclr ht_Ico
      obtain ⟨w, hw, j, hj, hret, hdist⟩ := covered_by_retained hpos hL hv hle
      set lvl := centerLevel w j with hlvl_def
      by_cases h0 : lvl = 0
      · right
        refine ⟨?_, ht_Ico⟩
        simp only [E0, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq]
        exact ⟨w, hw, j, ⟨hj, hret, h0⟩, hdist⟩
      · by_cases hlow : lvl ≤ a - d_gap
        · left; left; right
          refine ⟨⟨ht_high, ?_⟩, ht_Ico⟩
          simp only [Elow, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Set.mem_ofPred_eq]
          exact ⟨lvl, ⟨by omega, hlow⟩, w, hw, j, ⟨hj, hret, rfl⟩, hdist⟩
        · by_cases hmid : lvl ≤ a
          · left; right
            refine ⟨?_, ht_Ico⟩
            simp only [Emid, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Set.mem_ofPred_eq]
            exact ⟨lvl, ⟨by omega, hmid⟩, w, hw, j, ⟨hj, hret, rfl⟩, hdist⟩
          · -- Contradicts ht_high!
            exfalso
            apply ht_high
            simp only [highBad, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq]
            exact ⟨w, hw, j, ⟨hj, hret, by omega⟩, hdist⟩
  -- Subadditivity of volume.real
  have hsubadd : x ≤ clearMeasure V L + volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) +
      volume.real (Emid ∩ Ico (0 : ℝ) 1) + volume.real (E0 ∩ Ico (0 : ℝ) 1) := by
    have hne : ∀ s : Set ℝ, s ⊆ Ico (0 : ℝ) 1 → volume s ≠ ⊤ := fun s hs =>
      ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono hs)
    have h1 : x ≤ volume.real (clearSet V L ∪ (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) ∪
        (Emid ∩ Ico (0 : ℝ) 1) ∪ (E0 ∩ Ico (0 : ℝ) 1)) := by
      refine MeasureTheory.measureReal_mono hcover ?_
      apply hne
      intro t ht
      rcases ht with ((h | h) | h) | h
      · exact h.1
      · exact h.2
      · exact h.2
      · exact h.2
    have h2 : volume.real (clearSet V L ∪ (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) ∪
        (Emid ∩ Ico (0 : ℝ) 1) ∪ (E0 ∩ Ico (0 : ℝ) 1)) ≤
        volume.real (clearSet V L) + volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) +
        volume.real (Emid ∩ Ico (0 : ℝ) 1) + volume.real (E0 ∩ Ico (0 : ℝ) 1) := by
      calc _ ≤ volume.real (clearSet V L ∪ (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) ∪ (Emid ∩ Ico (0 : ℝ) 1)) +
               volume.real (E0 ∩ Ico (0 : ℝ) 1) := MeasureTheory.measureReal_union_le (μ := volume) _ _
        _ ≤ volume.real (clearSet V L ∪ (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1)) +
            volume.real (Emid ∩ Ico (0 : ℝ) 1) + volume.real (E0 ∩ Ico (0 : ℝ) 1) := by
              linarith [MeasureTheory.measureReal_union_le (μ := volume)
                (clearSet V L ∪ (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1)) (Emid ∩ Ico (0 : ℝ) 1)]
        _ ≤ _ := by
              linarith [MeasureTheory.measureReal_union_le (μ := volume)
                (clearSet V L) (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1)]
    have hclr_eq : volume.real (clearSet V L) = clearMeasure V L := rfl
    linarith
  -- Bound Emid by M
  have hEmid : volume.real (Emid ∩ Ico (0 : ℝ) 1) ≤ M := by
    calc volume.real (Emid ∩ Ico (0 : ℝ) 1)
        ≤ ∑ i ∈ Finset.Icc (a - d_gap + 1) a,
            volume.real ((⋃ v ∈ V, ⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = i),
              {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}) ∩ Ico (0 : ℝ) 1) :=
            volume_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.Icc (a - d_gap + 1) a, levelMass V L i :=
            Finset.sum_le_sum fun i hi => volume_retained_level_le hpos hL (by have := (Finset.mem_Icc.mp hi).1; omega)
  -- Bound E0 by level0Mass V L
  have hE0 : volume.real (E0 ∩ Ico (0 : ℝ) 1) ≤ level0Mass V L := by
    calc volume.real (E0 ∩ Ico (0 : ℝ) 1)
        ≤ ∑ v ∈ V, volume.real ((⋃ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0),
            {t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))}) ∩ Ico (0 : ℝ) 1) :=
            volume_biUnion_finset_le V _
      _ ≤ ∑ v ∈ V, ∑ j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0),
            volume.real ({t : ℝ | d (t - (j : ℝ) / (v : ℝ)) ≤ 1 / (L * (v : ℝ))} ∩ Ico (0 : ℝ) 1) :=
            Finset.sum_le_sum fun v _ => volume_biUnion_finset_le _ _
      _ ≤ ∑ v ∈ V, ∑ _j ∈ (Finset.range v).filter (fun j => isRetained V v j ∧ centerLevel v j = 0),
            (2 * (1 / (L * (v : ℝ)))) :=
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j _ =>
              volume_dist_le_Ico _ (by have := hpos v hv; positivity)
      _ = level0Mass V L := by
            unfold level0Mass
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Bound highClear ∩ Elow ∩ Ico 0 1 by √(x * (b^2 + (3 / 2^d_gap) * m))
  have hElow : volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) ≤
      Real.sqrt (x * (b ^ 2 + (3 / (2 : ℝ) ^ d_gap) * m)) := by
    have hmeas_Elow : MeasurableSet Elow := by
      refine MeasurableSet.biUnion (Finset.Icc 1 (a - d_gap)).countable_toSet fun i _ =>
        MeasurableSet.biUnion V.countable_toSet fun v _ =>
          MeasurableSet.biUnion ((Finset.range v).filter _).countable_toSet fun j _ =>
            measurableSet_le (d_measurable.comp (measurable_id.sub measurable_const)) measurable_const
    have hmeas_F : MeasurableSet (highClear V L a) := measurableSet_highClear V L a
    have hmeas_FE : MeasurableSet (highClear V L a ∩ Elow) := hmeas_F.inter hmeas_Elow
    let indF : ℝ → ℝ := (highClear V L a).indicator (fun _ => (1 : ℝ))
    have hindF_per : Function.Periodic indF 1 := by
      intro t
      have hiff : t + 1 ∈ highClear V L a ↔ t ∈ highClear V L a := by
        simp [highClear, highBad_periodic_one]
      by_cases ht : t ∈ highClear V L a
      · simp [indF, ht, hiff.mpr ht]
      · simp [indF, ht, mt hiff.mp ht]
    have hindF_dyadic : ∀ k : ℕ, ∀ t : ℝ, indF (t + (k : ℝ) / ((2 : ℝ) ^ a)) = indF t := by
      intro k t
      have hiff := highClear_periodic_dyadic hpos L a k t
      by_cases ht : t ∈ highClear V L a
      · simp [indF, ht, hiff.mpr ht]
      · simp [indF, ht, mt hiff.mp ht]
    -- Step A: volume.real (highClear ∩ Elow ∩ Ico 0 1) ≤ ∫ indF * physX
    have hle_intX : volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) ≤
        ∫ t in Ico (0 : ℝ) 1, indF t * physX V L a d_gap t := by
      have hvol_eq : volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) =
          ∫ t in Ico (0 : ℝ) 1, (highClear V L a ∩ Elow).indicator (fun _ => (1 : ℝ)) t := by
        rw [MeasureTheory.integral_indicator hmeas_FE, MeasureTheory.setIntegral_const,
            smul_eq_mul, mul_one]
        simp only [Measure.real, Measure.restrict_apply hmeas_FE]
      rw [hvol_eq]
      have hint_indX : IntegrableOn (fun t => indF t * physX V L a d_gap t) (Ico (0 : ℝ) 1) volume := by
        have heq : (fun t => indF t * physX V L a d_gap t) =
            (highClear V L a).indicator (physX V L a d_gap) := by
          funext t; by_cases ht : t ∈ highClear V L a <;> simp [indF, ht]
        rw [heq]
        exact (integrableOn_physX V L a d_gap).indicator hmeas_F
      refine MeasureTheory.setIntegral_mono_on
        ((integrableOn_const (by simp [Real.volume_Ico])).indicator hmeas_FE)
        hint_indX measurableSet_Ico fun t _ => ?_
      by_cases ht : t ∈ highClear V L a ∩ Elow
      · rw [Set.indicator_of_mem ht]
        have hF1 : indF t = 1 := Set.indicator_of_mem ht.1 _
        rw [hF1, one_mul]
        have htE := ht.2
        simp only [Elow, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range,
          Set.mem_ofPred_eq] at htE
        obtain ⟨i, ⟨hi1, hile⟩, v, hv, j, ⟨_, hret, hlev⟩, hdist⟩ := htE
        exact physX_ge_one_of_lower hpos hL hd hv hret (by omega) (by omega) hdist
      · rw [Set.indicator_of_notMem ht]
        have hFnn : 0 ≤ indF t := Set.indicator_nonneg (fun _ _ => by norm_num) t
        exact mul_nonneg hFnn (physX_nonneg V L a d_gap t)
    -- Step B: ∫ indF * physX = ∫ indF * projY (2^a * t)
    have hint_eq_Y : (∫ t in Ico (0 : ℝ) 1, indF t * physX V L a d_gap t) =
        ∫ t in Ico (0 : ℝ) 1, indF t * projY V L a d_gap ((2 : ℝ) ^ a * t) := by
      have hshift_int : ∀ k : ℕ,
          (∫ t in Ico (0 : ℝ) 1, indF t * physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a))) =
          ∫ t in Ico (0 : ℝ) 1, indF t * physX V L a d_gap t := by
        intro k
        have hrew : (fun t => indF t * physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a))) =
            fun t => (fun s => indF s * physX V L a d_gap s) (t + (k : ℝ) / ((2 : ℝ) ^ a)) := by
          funext t; dsimp only; rw [hindF_dyadic k t]
        rw [hrew]
        exact integral_Ico_periodic_add (hindF_per.mul (physX_periodic V L a d_gap)) _
      have havg_int : ∀ k : ℕ,
          IntegrableOn (fun t => indF t * physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a)))
            (Ico (0 : ℝ) 1) volume := by
        intro k
        have heq : (fun t => indF t * physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a))) =
            (highClear V L a).indicator (fun t => physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a))) := by
          funext t; by_cases ht : t ∈ highClear V L a <;> simp [indF, ht]
        rw [heq]
        apply IntegrableOn.indicator _ hmeas_F
        unfold physX
        refine integrableOn_finset_sum_Ico _ _ fun i _ => integrableOn_finset_sum_Ico _ _ fun q _ =>
          integrableOn_finset_sum_Ico _ _ fun t₀ _ => ?_
        have hchi_shift : (fun t => chi (t₀ : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a)
            (t + (k : ℝ) / ((2 : ℝ) ^ a))) =
            chi ((t₀ : ℝ) - (k : ℝ) / ((2 : ℝ) ^ a)) (mergedRadius V L a i q / (2 : ℝ) ^ a) := by
          funext t; unfold chi; congr 1; funext n
          have : t + (k : ℝ) / ((2 : ℝ) ^ a) - (t₀ : ℝ) - (n : ℝ) =
              t - ((t₀ : ℝ) - (k : ℝ) / ((2 : ℝ) ^ a)) - (n : ℝ) := by ring
          rw [this]
        rw [hchi_shift]
        exact integrableOn_chi _ _
      calc ∫ t in Ico (0 : ℝ) 1, indF t * physX V L a d_gap t
          = ((2 : ℝ) ^ a)⁻¹ * ∑ k ∈ Finset.range (2 ^ a),
              ∫ t in Ico (0 : ℝ) 1, indF t * physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a)) := by
              rw [Finset.sum_congr rfl fun k _ => hshift_int k, Finset.sum_const, Finset.card_range,
                  nsmul_eq_mul]; push_cast; field_simp
        _ = ((2 : ℝ) ^ a)⁻¹ * ∫ t in Ico (0 : ℝ) 1,
              ∑ k ∈ Finset.range (2 ^ a), indF t * physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a)) := by
              rw [integral_finset_sum_Ico _ _ fun k _ => havg_int k]
        _ = ∫ t in Ico (0 : ℝ) 1, ((2 : ℝ) ^ a)⁻¹ *
              ∑ k ∈ Finset.range (2 ^ a), indF t * physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a)) := by
              rw [← MeasureTheory.integral_const_mul]
        _ = ∫ t in Ico (0 : ℝ) 1, indF t * projY V L a d_gap ((2 : ℝ) ^ a * t) := by
              congr 1; funext t
              rw [← Finset.mul_sum, mul_left_comm, physX_avg_eq_projY hpos L hd t]
    -- Step C: Cauchy–Schwarz
    have hY2a_sq_int : IntegrableOn (fun t => projY V L a d_gap ((2 : ℝ) ^ a * t) ^ 2)
        (Ico (0 : ℝ) 1) volume := by
      have heq : (fun t => projY V L a d_gap ((2 : ℝ) ^ a * t) ^ 2) =
          fun t => (((2 : ℝ) ^ a)⁻¹ * ∑ k ∈ Finset.range (2 ^ a),
            physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a))) ^ 2 := by
        funext t; rw [physX_avg_eq_projY hpos L hd t]
      -- Even simpler: projY (2^a * t) is a finite sum of chi (q / 2^a) (R / 2^a) (t + j / 2^a)!
      -- Actually, use integrability of chi (q) R (2^a * t):
      have hchi_2a : ∀ c r : ℝ, IntegrableOn (fun t => chi c r ((2 : ℝ) ^ a * t)) (Ico (0 : ℝ) 1) volume := by
        intro c r
        have h1 : (fun t => chi c r ((2 : ℝ) ^ a * t)) =
            fun t => ∑ j ∈ Finset.range (2 ^ a),
              chi (c / (2 : ℝ) ^ a) (r / (2 : ℝ) ^ a) (t + (j : ℝ) / ((2 : ℝ) ^ a)) := by
          funext t
          rw [chi_sum_dyadic]
          have hc : (2 : ℝ) ^ a * (c / (2 : ℝ) ^ a) = c := by field_simp
          have hr : (2 : ℝ) ^ a * (r / (2 : ℝ) ^ a) = r := by field_simp
          rw [hc, hr]
        rw [h1]
        refine integrableOn_finset_sum_Ico _ _ fun j _ => ?_
        have hshift : (fun t => chi (c / (2 : ℝ) ^ a) (r / (2 : ℝ) ^ a) (t + (j : ℝ) / ((2 : ℝ) ^ a))) =
            chi (c / (2 : ℝ) ^ a - (j : ℝ) / ((2 : ℝ) ^ a)) (r / (2 : ℝ) ^ a) := by
          funext t; unfold chi; congr 1; funext n
          have : t + (j : ℝ) / ((2 : ℝ) ^ a) - c / (2 : ℝ) ^ a - (n : ℝ) =
              t - (c / (2 : ℝ) ^ a - (j : ℝ) / ((2 : ℝ) ^ a)) - (n : ℝ) := by ring
          rw [this]
        rw [hshift]; exact integrableOn_chi _ _
      have hchi_mul_2a : ∀ c₁ r₁ c₂ r₂ : ℝ,
          IntegrableOn (fun t => chi c₁ r₁ ((2 : ℝ) ^ a * t) * chi c₂ r₂ ((2 : ℝ) ^ a * t))
            (Ico (0 : ℝ) 1) volume := by
        intro c₁ r₁ c₂ r₂
        have h1 : (fun t => chi c₁ r₁ ((2 : ℝ) ^ a * t) * chi c₂ r₂ ((2 : ℝ) ^ a * t)) =
            fun t => ∑ j₁ ∈ Finset.range (2 ^ a), ∑ j₂ ∈ Finset.range (2 ^ a),
              chi (c₁ / (2 : ℝ) ^ a - (j₁ : ℝ) / ((2 : ℝ) ^ a)) (r₁ / (2 : ℝ) ^ a) t *
              chi (c₂ / (2 : ℝ) ^ a - (j₂ : ℝ) / ((2 : ℝ) ^ a)) (r₂ / (2 : ℝ) ^ a) t := by
          funext t
          have hx1 : chi c₁ r₁ ((2 : ℝ) ^ a * t) =
              ∑ j₁ ∈ Finset.range (2 ^ a),
                chi (c₁ / (2 : ℝ) ^ a - (j₁ : ℝ) / ((2 : ℝ) ^ a)) (r₁ / (2 : ℝ) ^ a) t := by
            have h := (chi_sum_dyadic (c₁ / (2 : ℝ) ^ a) (r₁ / (2 : ℝ) ^ a) t a).symm
            have hc : (2 : ℝ) ^ a * (c₁ / (2 : ℝ) ^ a) = c₁ := by field_simp
            have hr : (2 : ℝ) ^ a * (r₁ / (2 : ℝ) ^ a) = r₁ := by field_simp
            rw [hc, hr] at h; rw [h]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold chi; congr 1; funext n
            have : t + (j : ℝ) / ((2 : ℝ) ^ a) - c₁ / (2 : ℝ) ^ a - (n : ℝ) =
                t - (c₁ / (2 : ℝ) ^ a - (j : ℝ) / ((2 : ℝ) ^ a)) - (n : ℝ) := by ring
            rw [this]
          have hx2 : chi c₂ r₂ ((2 : ℝ) ^ a * t) =
              ∑ j₂ ∈ Finset.range (2 ^ a),
                chi (c₂ / (2 : ℝ) ^ a - (j₂ : ℝ) / ((2 : ℝ) ^ a)) (r₂ / (2 : ℝ) ^ a) t := by
            have h := (chi_sum_dyadic (c₂ / (2 : ℝ) ^ a) (r₂ / (2 : ℝ) ^ a) t a).symm
            have hc : (2 : ℝ) ^ a * (c₂ / (2 : ℝ) ^ a) = c₂ := by field_simp
            have hr : (2 : ℝ) ^ a * (r₂ / (2 : ℝ) ^ a) = r₂ := by field_simp
            rw [hc, hr] at h; rw [h]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold chi; congr 1; funext n
            have : t + (j : ℝ) / ((2 : ℝ) ^ a) - c₂ / (2 : ℝ) ^ a - (n : ℝ) =
                t - (c₂ / (2 : ℝ) ^ a - (j : ℝ) / ((2 : ℝ) ^ a)) - (n : ℝ) := by ring
            rw [this]
          rw [hx1, hx2, Finset.sum_mul_sum]
        rw [h1]
        exact integrableOn_finset_sum_Ico _ _ fun j₁ _ => integrableOn_finset_sum_Ico _ _ fun j₂ _ =>
          integrableOn_chi_mul_chi _ _ _ _
      have hexp2 : (fun t => projY V L a d_gap ((2 : ℝ) ^ a * t) ^ 2) =
          fun t => ∑ i₁ ∈ Finset.Icc 1 (a - d_gap), ∑ i₂ ∈ Finset.Icc 1 (a - d_gap),
            ∑ q₁ ∈ projCenters V i₁, ∑ q₂ ∈ projCenters V i₂,
              (alpha a i₁ * alpha a i₂) *
                (chi (q₁ : ℝ) (mergedRadius V L a i₁ q₁) ((2 : ℝ) ^ a * t) *
                 chi (q₂ : ℝ) (mergedRadius V L a i₂ q₂) ((2 : ℝ) ^ a * t)) := by
        funext t; unfold projY; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
      rw [hexp2]
      exact integrableOn_finset_sum_Ico _ _ fun _ _ => integrableOn_finset_sum_Ico _ _ fun _ _ =>
        integrableOn_finset_sum_Ico _ _ fun _ _ => integrableOn_finset_sum_Ico _ _ fun _ _ =>
          (hchi_mul_2a _ _ _ _).const_mul _
    have hindF_sq : (fun t => indF t ^ 2) = indF := by
      funext t; by_cases ht : t ∈ highClear V L a <;> simp [indF, ht]
    have hindF_int : IntegrableOn indF (Ico (0 : ℝ) 1) volume :=
      (integrableOn_const (by simp [Real.volume_Ico])).indicator hmeas_F
    have hFY_int : IntegrableOn (fun t => indF t * projY V L a d_gap ((2 : ℝ) ^ a * t))
        (Ico (0 : ℝ) 1) volume := by
      have heq : (fun t => indF t * projY V L a d_gap ((2 : ℝ) ^ a * t)) =
          (highClear V L a).indicator (fun t => projY V L a d_gap ((2 : ℝ) ^ a * t)) := by
        funext t; by_cases ht : t ∈ highClear V L a <;> simp [indF, ht]
      rw [heq]
      apply IntegrableOn.indicator _ hmeas_F
      have hrew : (fun t => projY V L a d_gap ((2 : ℝ) ^ a * t)) =
          fun t => ((2 : ℝ) ^ a)⁻¹ * ∑ k ∈ Finset.range (2 ^ a),
            physX V L a d_gap (t + (k : ℝ) / ((2 : ℝ) ^ a)) := by
        funext t; exact (physX_avg_eq_projY hpos L hd t).symm
      rw [hrew]
      apply Integrable.const_mul
      refine integrableOn_finset_sum_Ico _ _ fun k _ => ?_
      unfold physX
      refine integrableOn_finset_sum_Ico _ _ fun i _ => integrableOn_finset_sum_Ico _ _ fun q _ =>
        integrableOn_finset_sum_Ico _ _ fun t₀ _ => ?_
      have hshift : (fun t => chi (t₀ : ℝ) (mergedRadius V L a i q / (2 : ℝ) ^ a)
          (t + (k : ℝ) / ((2 : ℝ) ^ a))) =
          chi ((t₀ : ℝ) - (k : ℝ) / ((2 : ℝ) ^ a)) (mergedRadius V L a i q / (2 : ℝ) ^ a) := by
        funext t; unfold chi; congr 1; funext n
        have : t + (k : ℝ) / ((2 : ℝ) ^ a) - (t₀ : ℝ) - (n : ℝ) =
            t - ((t₀ : ℝ) - (k : ℝ) / ((2 : ℝ) ^ a)) - (n : ℝ) := by ring
        rw [this]
      rw [hshift]; exact integrableOn_chi _ _
    have hCS := sq_integral_mul_le_Ico (hindF_sq.symm ▸ hindF_int) hFY_int hY2a_sq_int
    rw [hindF_sq] at hCS
    have hintF_eq_x : ∫ t in Ico (0 : ℝ) 1, indF t = x := by
      dsimp only [indF, x]
      rw [MeasureTheory.integral_indicator hmeas_F, MeasureTheory.setIntegral_const,
          smul_eq_mul, mul_one]
      simp only [Measure.real, Measure.restrict_apply hmeas_F]
    have hintY2a_eq : ∫ t in Ico (0 : ℝ) 1, projY V L a d_gap ((2 : ℝ) ^ a * t) ^ 2 =
        ∫ y in Ico (0 : ℝ) 1, projY V L a d_gap y ^ 2 := by
      have hper_sq : Function.Periodic (fun y => projY V L a d_gap y ^ 2) 1 :=
        fun y => by dsimp only; rw [projY_periodic V L a d_gap y]
      have hcast : (fun t => projY V L a d_gap ((2 : ℝ) ^ a * t) ^ 2) =
          fun t => (fun y => projY V L a d_gap y ^ 2) (((2 ^ a : ℕ) : ℝ) * t) := by
        funext t; push_cast; rfl
      rw [hcast]
      exact integral_Ico_periodic_nat_mul hper_sq (integrableOn_projY_sq V L a d_gap) (by positivity)
    rw [hintF_eq_x, hintY2a_eq] at hCS
    have hY2_le := integral_projY_sq_le hpos hL hd hm_nn hm
    have hx_nn : 0 ≤ x := ENNReal.toReal_nonneg
    have hsq_le : (volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1)) ^ 2 ≤
        x * (b ^ 2 + (3 / (2 : ℝ) ^ d_gap) * m) := by
      have hvol_nn : 0 ≤ volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1) := ENNReal.toReal_nonneg
      calc (volume.real (highClear V L a ∩ Elow ∩ Ico (0 : ℝ) 1)) ^ 2
          ≤ (∫ t in Ico (0 : ℝ) 1, indF t * projY V L a d_gap ((2 : ℝ) ^ a * t)) ^ 2 := by
              rw [← hint_eq_Y]
              exact pow_le_pow_left₀ hvol_nn hle_intX 2
        _ ≤ x * (∫ y in Ico (0 : ℝ) 1, projY V L a d_gap y ^ 2) := hCS
        _ ≤ x * (b ^ 2 + (3 / (2 : ℝ) ^ d_gap) * m) := mul_le_mul_of_nonneg_left hY2_le hx_nn
    exact Real.le_sqrt_of_sq_le hsq_le
  linarith

end DoublingChainsN13
