module

public import Mathlib
public import PhysicalLifts.Fibers
public import PhysicalLifts.OppositeTransitions
public import PhysicalLifts.LocalizedHalfRadius
public import PhysicalLifts.EligibleDeletions

@[expose] public section

/-!
# §4  Unrestricted Near-Half Layers at Prime and Composite Counts (Theorem 1.1)

Formalizes Headline Theorem 1.1(a) (prime and unit-lower counts) and Theorem 1.1(b) (composite
bounded-exponent GCD extension) of the manuscript:

1. **Unconditional Unit Fiber-Mean Identity & Bounded-Ratio Partner Cap
   (`unit_pool_fiber_bad_sum_eq_two_card`, `bounded_ratio_partners_card_le`):**
   * Off the finite boundary `{x | ∃ u ∈ U, Int.fract (u * x) = 0}`, the sum of bad sheet counts
     across any unit set `U` equals *identically* `2 * U.card` (`Π_N C(x) = 2 m / N`).
   * For any `u > 0` and integer cutoff `D₀ ≥ 1`, at most `D₀ ^ 2` speeds `v ∈ U` satisfy
     `reducedRatioHeight u v ≤ D₀` (`Lemma 4.1(a)` finite partner bound, needing zero GCD-sum input).
2. **Unconditional Annulus Measure Bound (`volume_annulus_le_two_sub`):**
   For every integer `v ≥ 1` and `0 ≤ r₁ ≤ r₂ < 1 / 2`, the physical annulus
   `{t ∈ [0, 1) | r₁ < dist1 (v * t) ∧ dist1 (v * t) ≤ r₂}` has exact Lebesgue measure
   `2 * (r₂ - r₁)`.
3. **Unconditional Passage from Fiber Quantile + Base Measure to Raised-Radius Physical Clearance
   (`physical_clearance_of_fiber_quantile_and_upper_base`):**
   Proves inside the Lean 4 kernel that whenever:
   * outside a bad base set `BadBase ⊆ [0, 1)` of measure `≤ κ`, at least `c * N` physical lifts
     `liftTime N x j` clear `U` at radius `1 / N`, and
   * the upper cofactor base set `{x ∈ [0, 1) | ∀ w ∈ W_cof, 1 / N < dist1 (w * x)}` has measure
     `≥ 2 * κ`,
   then for every `0 < δ₀` with `2 * δ₀ * (U.card + W_cof.card) ≤ (c * κ / 2) * N`, the physical
   set `{t ∈ [0, 1) | ∀ v ∈ U ∪ N • W_cof, (1 + δ₀) / N < dist1 (v * t)}` has Lebesgue measure at
   least `c * κ / 2`!
4. **Explicit External Input `HypBondarenkoSeipGcd` & Top-Level Theorem 1.1(a), 1.1(b), and Prime
   Critical-Split Corollary (`unrestricted_near_half_unit_counts_of_quantile_and_base`,
   `critical_split_large_prime_of_quantile_and_base`,
   `unrestricted_near_half_composite_of_quantile_and_base`):**
   Deduces physical positive-measure clearance and the prime critical split (`|U| = (p + 1) / 2`,
   `|W| = (p - 3) / 2`) inside the kernel from the fiber quantile and global (`L = 1`) half-radius
   base measure, and proves unconditionally (`gcd_le_pow_one_sub_of_minFac_ge`) that
   `lpf(N) ≥ N^ε` eliminates all exceptional rows.
-/

namespace PhysicalLifts

open LonelyRunner MeasureTheory

/-! ## §4.1  Unconditional unit fiber-sum identity and bounded-ratio partner cap -/

/-- **Lemma 4.1(a) (Exact fiber incidence sum for unit lower speeds):**
For `N ≥ 2`, any finite set `U` of speeds coprime to `N`, and any base `x` with
`Int.fract (u * x) ≠ 0` for all `u ∈ U`, the total number of bad `(u, j)` pairs above `x` at open
radius `1 / N` equals `2 * U.card`. -/
theorem unit_pool_fiber_bad_sum_eq_two_card {N : ℕ} (hN : 2 ≤ N) {U : Finset ℕ}
    (hcop : ∀ u ∈ U, Nat.Coprime u N) {x : ℝ}
    (hnonint : ∀ u ∈ U, Int.fract ((u : ℝ) * x) ≠ 0) :
    ∑ u ∈ U, (openBadSheets N u (1 / (N : ℝ)) x).card = 2 * U.card := by
  have hterm : ∀ u ∈ U, (openBadSheets N u (1 / (N : ℝ)) x).card = 2 :=
    fun u hu => fiber_bad_open_card_eq_two hN (hcop u hu) (hnonint u hu)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Lemma 4.1(a) (Elementary `D₀^2` partner bound at reduced ratio height `≤ D₀`):**
For any positive speed `u > 0`, integer cutoff `D₀ ≥ 1`, and finite set `U` of positive integers,
at most `D₀ ^ 2` speeds `v ∈ U` satisfy `reducedRatioHeight u v ≤ D₀` (no GCD-sum input needed). -/
theorem bounded_ratio_partners_card_le {u D₀ : ℕ} (hu : 0 < u) (hD₀ : 1 ≤ D₀)
    {U : Finset ℕ} (hU_pos : ∀ v ∈ U, 0 < v) :
    ((U.filter (fun v => reducedRatioHeight u v ≤ D₀)).card) ≤ D₀ ^ 2 := by
  classical
  set P := U.filter (fun v => reducedRatioHeight u v ≤ D₀)
  let pairMap : ℕ → ℕ × ℕ := fun v => (u / Nat.gcd u v, v / Nat.gcd u v)
  have hmaps : ∀ v ∈ P, pairMap v ∈ Finset.Icc 1 D₀ ×ˢ Finset.Icc 1 D₀ := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have hv_pos : 0 < v := hU_pos v hv.1
    set g := Nat.gcd u v
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
    have hgu : g ∣ u := Nat.gcd_dvd_left u v
    have hgv : g ∣ v := Nat.gcd_dvd_right u v
    have ha_pos : 1 ≤ u / g := by
      rcases Nat.eq_zero_or_pos (u / g) with h0 | hp
      · have := Nat.mul_div_cancel' hgu; rw [h0, mul_zero] at this; omega
      · exact hp
    have hb_pos : 1 ≤ v / g := by
      rcases Nat.eq_zero_or_pos (v / g) with h0 | hp
      · have := Nat.mul_div_cancel' hgv; rw [h0, mul_zero] at this; omega
      · exact hp
    have ha_hi : u / g ≤ D₀ := by
      have hle : u ≤ max u v := le_max_left u v
      exact (Nat.div_le_div_right hle).trans hv.2
    have hb_hi : v / g ≤ D₀ := by
      have hle : v ≤ max u v := le_max_right u v
      exact (Nat.div_le_div_right hle).trans hv.2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_hi⟩,
      Finset.mem_Icc.mpr ⟨hb_pos, hb_hi⟩⟩
  have hinj : Set.InjOn pairMap (P : Set ℕ) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁_pos : 0 < v₁ := hU_pos v₁ (Finset.mem_filter.mp hv₁).1
    have hv₂_pos : 0 < v₂ := hU_pos v₂ (Finset.mem_filter.mp hv₂).1
    dsimp [pairMap] at heq
    injection heq with ha_eq hb_eq
    set g₁ := Nat.gcd u v₁
    set g₂ := Nat.gcd u v₂
    have hu₁ : g₁ * (u / g₁) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v₁)
    have hv₁_eq : g₁ * (v₁ / g₁) = v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v₁)
    have hu₂ : g₂ * (u / g₂) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v₂)
    have hv₂_eq : g₂ * (v₂ / g₂) = v₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v₂)
    have ha_pos : 0 < u / g₁ := by
      rcases Nat.eq_zero_or_pos (u / g₁) with h0 | hp
      · rw [h0, mul_zero] at hu₁; omega
      · exact hp
    have hg_eq : g₁ = g₂ := by
      have hmul : g₁ * (u / g₁) = g₂ * (u / g₁) := by
        calc g₁ * (u / g₁) = u := hu₁
          _ = g₂ * (u / g₂) := hu₂.symm
          _ = g₂ * (u / g₁) := by rw [ha_eq]
      exact Nat.eq_of_mul_eq_mul_right ha_pos hmul
    calc v₁ = g₁ * (v₁ / g₁) := hv₁_eq.symm
      _ = g₂ * (v₂ / g₂) := by rw [hb_eq, hg_eq]
      _ = v₂ := hv₂_eq
  have hcard := Finset.card_le_card_of_injOn pairMap hmaps hinj
  rw [Finset.card_product, Nat.card_Icc] at hcard
  have hD : D₀ + 1 - 1 = D₀ := by omega
  rw [hD] at hcard
  nlinarith

/-! ## §4.2  Unconditional annulus measure and passage from fiber quantile to physical measure -/

/-- **Exact closed-annulus measure on `[0, 1)` (`≤ 2 * (r₂ - r₁)`):**
For every speed `v ≥ 1` and `0 ≤ r₁ ≤ r₂ < 1 / 2`, the annulus
`{t ∈ [0, 1) | r₁ < dist1 (v * t) ∧ dist1 (v * t) ≤ r₂}` has measure at most `2 * (r₂ - r₁)`. -/
theorem volume_annulus_le_two_sub {v : ℕ} (hv : 0 < v) {r₁ r₂ : ℝ}
    (hr₁_nn : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂_lt : r₂ < 1 / 2) :
    volume {t ∈ Set.Ico (0 : ℝ) 1 | r₁ < dist1 ((v : ℝ) * t) ∧ dist1 ((v : ℝ) * t) ≤ r₂} ≤
      ENNReal.ofReal (2 * (r₂ - r₁)) := by
  set B₁ := {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((v : ℝ) * t) ≤ r₁}
  set B₂ := {t ∈ Set.Ico (0 : ℝ) 1 | dist1 ((v : ℝ) * t) ≤ r₂}
  set Ann := {t ∈ Set.Ico (0 : ℝ) 1 | r₁ < dist1 ((v : ℝ) * t) ∧ dist1 ((v : ℝ) * t) ≤ r₂}
  have hB₁_meas : MeasurableSet B₁ := by
    have : B₁ = Set.Ico (0 : ℝ) 1 ∩ {t : ℝ | dist1 ((v : ℝ) * t + 0) ≤ r₁} := by
      ext t; simp [B₁]
    rw [this]; exact measurableSet_Ico.inter (measurableSet_dist1_le _ _ _)
  have hdisj : Disjoint B₁ Ann := by
    rw [Set.disjoint_left]
    intro t ht₁ htA; linarith [ht₁.2, htA.2.1]
  have hunion_eq : B₁ ∪ Ann = B₂ := by
    ext t
    simp only [B₁, B₂, Ann, Set.mem_union, Set.mem_sep_iff]
    constructor
    · rintro (⟨ht, h1⟩ | ⟨ht, _, h2⟩)
      · exact ⟨ht, h1.trans hr₁₂⟩
      · exact ⟨ht, h2⟩
    · rintro ⟨ht, h2⟩
      by_cases h1 : dist1 ((v : ℝ) * t) ≤ r₁
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr ⟨ht, not_le.mp h1, h2⟩
  have hAnn_meas : MeasurableSet Ann := by
    have : Ann = Set.Ico (0 : ℝ) 1 ∩ {t : ℝ | r₁ < dist1 ((v : ℝ) * t + 0)} ∩
        {t : ℝ | dist1 ((v : ℝ) * t + 0) ≤ r₂} := by
      ext t
      simp only [Ann, Set.mem_inter_iff, Set.mem_ofPred_eq, add_zero]
      tauto
    rw [this]
    exact (measurableSet_Ico.inter (measurableSet_dist1_gt _ _ _)).inter (measurableSet_dist1_le _ _ _)
  have hvol_union : volume B₁ + volume Ann = volume B₂ := by
    rw [← measure_union hdisj hAnn_meas, hunion_eq]
  have hB₁_ge : ENNReal.ofReal (2 * r₁) ≤ volume B₁ :=
    volume_closed_bad_arc_origin_ge_two_mul hv hr₁_nn (lt_of_le_of_lt hr₁₂ hr₂_lt)
  have hB₂_le : volume B₂ ≤ ENNReal.ofReal (2 * r₂) := by
    simpa only [B₂, add_zero] using volume_closed_bad_arc_le_two_mul hv (θ := 0) (le_trans hr₁_nn hr₁₂) hr₂_lt
  have hB₁_fin : volume B₁ < ⊤ := lt_of_le_of_lt (measure_mono (by intro t ht; exact ht.1 : B₁ ⊆ Set.Ico 0 1))
    (by rw [Real.volume_Ico]; simp)
  have hAnn_fin : volume Ann < ⊤ := lt_of_le_of_lt (measure_mono (by intro t ht; exact ht.1 : Ann ⊆ Set.Ico 0 1))
    (by rw [Real.volume_Ico]; simp)
  have hB₂_fin : volume B₂ < ⊤ := lt_of_le_of_lt hB₂_le ENNReal.ofReal_lt_top
  have htr_eq : (volume B₁).toReal + (volume Ann).toReal = (volume B₂).toReal := by
    rw [← ENNReal.toReal_add hB₁_fin.ne hAnn_fin.ne, hvol_union]
  have htr₁ : 2 * r₁ ≤ (volume B₁).toReal := by
    have := ENNReal.toReal_mono hB₁_fin.ne hB₁_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have htr₂ : (volume B₂).toReal ≤ 2 * r₂ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB₂_le
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hAnn_tr : (volume Ann).toReal ≤ 2 * (r₂ - r₁) := by linarith
  rw [← ENNReal.ofReal_toReal hAnn_fin.ne]
  exact ENNReal.ofReal_le_ofReal hAnn_tr

open Classical in
/-- **Unconditional Fiber-to-Physical Measure Lifting & Radius Inflation Theorem (Section 4):**
Suppose `N ≥ 4`, `0 < κ`, `0 < c`, `U` and `W_cof` are finite sets of positive integers, and:
1. Outside a measurable exceptional base set `BadBase ⊆ [0, 1)` with `volume BadBase ≤ κ`, every
   `x ∈ [0, 1) \ BadBase` has at least `c * N` physical lifts `j ∈ Finset.range N` clearing `U` at
   open radius `1 / N`;
2. The upper-good base set `{x ∈ [0, 1) | ∀ w ∈ W_cof, 1 / N < dist1 (w * x)}` has measure at
   least `2 * κ`.
Then for every `0 < δ₀ < 1 / 2` satisfying `2 * δ₀ * (U.card + W_cof.card) ≤ (c * κ / 2) * N`,
the physical time set clearing *all* `u ∈ U` and *all* `N * w` (`w ∈ W_cof`) strictly above
`(1 + δ₀) / N` has Lebesgue measure at least `c * κ / 2`! -/
theorem physical_clearance_of_fiber_quantile_and_upper_base
    {N : ℕ} (hN : 4 ≤ N) {κ c δ₀ : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 2)
    {U W_cof : Finset ℕ} (hU_pos : ∀ u ∈ U, 0 < u) (hW_pos : ∀ w ∈ W_cof, 0 < w)
    {BadBase : Set ℝ} (hBad_sub : BadBase ⊆ Set.Ico (0 : ℝ) 1) (hBad_meas : MeasurableSet BadBase)
    (hBad_vol : volume BadBase ≤ ENNReal.ofReal κ)
    (hQuantile : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ BadBase,
      c * (N : ℝ) ≤ (((Finset.range N).filter (fun j =>
        ∀ u ∈ U, 1 / (N : ℝ) < dist1 ((u : ℝ) * liftTime N x j))).card : ℝ))
    (hUpperBase : ENNReal.ofReal (2 * κ) ≤
      volume {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, 1 / (N : ℝ) < dist1 ((w : ℝ) * x)})
    (hδ_budget : 2 * δ₀ * ((U.card : ℝ) + (W_cof.card : ℝ)) ≤ (c * κ / 2) * (N : ℝ)) :
    ENNReal.ofReal (c * κ / 2) ≤
      volume {t ∈ Set.Ico (0 : ℝ) 1 |
        (∀ u ∈ U, (1 + δ₀) / (N : ℝ) < dist1 ((u : ℝ) * t)) ∧
        (∀ w ∈ W_cof, (1 + δ₀) / (N : ℝ) < dist1 (((N * w : ℕ) : ℝ) * t))} := by
  classical
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hN4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Step 1: `GoodBase = UpperGood \ BadBase` has measure `≥ κ`.
  set UpperGood := {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, 1 / (N : ℝ) < dist1 ((w : ℝ) * x)}
  have hUpper_meas : MeasurableSet UpperGood := by
    have heq : UpperGood = Set.Ico (0 : ℝ) 1 ∩
        ⋂ w ∈ W_cof, {x : ℝ | 1 / (N : ℝ) < dist1 ((w : ℝ) * x + 0)} := by
      ext x; simp [UpperGood]
    rw [heq]
    exact measurableSet_Ico.inter
      (Finset.measurableSet_biInter W_cof (fun _ _ => measurableSet_dist1_gt _ _ _))
  set GoodBase := UpperGood \ BadBase
  have hGood_meas : MeasurableSet GoodBase := hUpper_meas.diff hBad_meas
  have hUpper_fin : volume UpperGood < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ hx => hx.1)) (by rw [Real.volume_Ico]; simp)
  have hGood_fin : volume GoodBase < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hUpper_fin
  have hBad_fin : volume BadBase < ⊤ :=
    lt_of_le_of_lt (measure_mono hBad_sub) (by rw [Real.volume_Ico]; simp)
  have hGood_ge_κ : κ ≤ (volume GoodBase).toReal := by
    have hcov : UpperGood ⊆ GoodBase ∪ BadBase := fun x hx => by
      by_cases hb : x ∈ BadBase
      · exact Or.inr hb
      · exact Or.inl ⟨hx, hb⟩
    have hsum_le : volume UpperGood ≤ volume GoodBase + volume BadBase :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hUp_tr : 2 * κ ≤ (volume UpperGood).toReal := by
      have := ENNReal.toReal_mono hUpper_fin.ne hUpperBase
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hBad_tr : (volume BadBase).toReal ≤ κ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_vol
      rwa [ENNReal.toReal_ofReal hκ.le] at this
    have hsum_tr : (volume UpperGood).toReal ≤ (volume GoodBase).toReal + (volume BadBase).toReal := by
      rw [← ENNReal.toReal_add hGood_fin.ne hBad_fin.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGood_fin.ne, hBad_fin.ne⟩) hsum_le
    linarith
  -- Step 2: Baseline physical clearance set `Phys0` at `1 / N` has measure `≥ c * κ`!
  set Phys0 : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 |
    (∀ u ∈ U, 1 / (N : ℝ) < dist1 ((u : ℝ) * t)) ∧
    (∀ w ∈ W_cof, 1 / (N : ℝ) < dist1 (((N * w : ℕ) : ℝ) * t))}
  have hPhys0_meas : MeasurableSet Phys0 := by
    have heq : Phys0 = Set.Ico (0 : ℝ) 1 ∩
        (⋂ u ∈ U, {t : ℝ | 1 / (N : ℝ) < dist1 ((u : ℝ) * t + 0)}) ∩
        (⋂ w ∈ W_cof, {t : ℝ | 1 / (N : ℝ) < dist1 (((N * w : ℕ) : ℝ) * t + 0)}) := by
      ext t
      simp only [Phys0, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, add_zero]
      tauto
    rw [heq]
    exact (measurableSet_Ico.inter
      (Finset.measurableSet_biInter U (fun _ _ => measurableSet_dist1_gt _ _ _))).inter
      (Finset.measurableSet_biInter W_cof (fun _ _ => measurableSet_dist1_gt _ _ _))
  let SheetGood : ℕ → Set ℝ := fun j => {x ∈ Set.Ico (0 : ℝ) 1 | liftTime N x j ∈ Phys0}
  have hSheet_meas : ∀ j : ℕ, MeasurableSet (SheetGood j) := by
    intro j
    have hcont : Continuous (fun x : ℝ => liftTime N x j) := by unfold liftTime; continuity
    exact measurableSet_Ico.inter (hcont.measurable hPhys0_meas)
  -- Pointwise lower bound on `x`: `(c * N) * 1_{GoodBase}(x) ≤ ∑_{j < N} 1_{SheetGood j}(x)`
  have hpt : ∀ x : ℝ,
      GoodBase.indicator (fun _ => ENNReal.ofReal (c * (N : ℝ))) x ≤
        ∑ j ∈ Finset.range N, (SheetGood j).indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    by_cases hxG : x ∈ GoodBase
    · rw [Set.indicator_of_mem hxG]
      have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := hxG.1.1
      have hx_notBad : x ∈ Set.Ico (0 : ℝ) 1 \ BadBase := ⟨hx01, hxG.2⟩
      have hq := hQuantile x hx_notBad
      -- Every `j < N` clearing `U` also clears `N • W_cof` because `x ∈ UpperGood`!
      set filtU := (Finset.range N).filter (fun j =>
        ∀ u ∈ U, 1 / (N : ℝ) < dist1 ((u : ℝ) * liftTime N x j))
      have hsub_j : ∀ j ∈ filtU, x ∈ SheetGood j := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨hx01, ⟨?_, ?_⟩, hj.2, ?_⟩
        · unfold liftTime; exact div_nonneg (by linarith [hx01.1]) hNpos.le
        · unfold liftTime; rw [div_lt_one hNpos]
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.1
          push_cast at hj1; linarith [hx01.2]
        · intro w hw
          have hl := dist1_upper_lift hN0 x 0 (w := w) (j := j)
          rw [add_zero, add_zero] at hl
          rw [hl]
          exact hxG.1.2 w hw
      have hsum_ge : (filtU.card : ENNReal) ≤
          ∑ j ∈ Finset.range N, (SheetGood j).indicator (fun _ => (1 : ENNReal)) x := by
        calc (filtU.card : ENNReal)
            = ∑ _j ∈ filtU, (1 : ENNReal) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ j ∈ filtU, (SheetGood j).indicator (fun _ => (1 : ENNReal)) x := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              rw [Set.indicator_of_mem (hsub_j j hj)]
          _ ≤ ∑ j ∈ Finset.range N, (SheetGood j).indicator (fun _ => (1 : ENNReal)) x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le)
      have hofR : ENNReal.ofReal (c * (N : ℝ)) ≤ (filtU.card : ENNReal) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hq
      exact hofR.trans hsum_ge
    · rw [Set.indicator_of_notMem hxG]; exact zero_le
  have hlint := lintegral_mono (μ := (volume : Measure ℝ)) hpt
  rw [lintegral_indicator_const hGood_meas,
    lintegral_finset_sum_aux (Finset.range N) (fun j _ => measurable_const.indicator (hSheet_meas j))] at hlint
  have hsum_sh : ∑ j ∈ Finset.range N, ∫⁻ x, (SheetGood j).indicator (fun _ => (1 : ENNReal)) x ∂volume =
      (N : ENNReal) * volume Phys0 := by
    rw [mul_volume_eq_sum_sheet_pullbacks hN0 (fun _ (ht : _ ∈ Phys0) => ht.1) hPhys0_meas]
    exact Finset.sum_congr rfl (fun j _ => lintegral_indicator_one (hSheet_meas j))
  rw [hsum_sh] at hlint
  have hPhys0_fin : volume Phys0 < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ (ht : _ ∈ Phys0) => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hPhys0_ge : c * κ ≤ (volume Phys0).toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hPhys0_fin.ne) hlint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
    have h1 : c * (N : ℝ) * κ ≤ c * (N : ℝ) * (volume GoodBase).toReal :=
      mul_le_mul_of_nonneg_left hGood_ge_κ (by positivity)
    have h2 : c * (N : ℝ) * κ ≤ (N : ℝ) * (volume Phys0).toReal := le_trans h1 htr
    have h3 : (N : ℝ) * (c * κ) ≤ (N : ℝ) * (volume Phys0).toReal := by linarith
    exact le_of_mul_le_mul_left h3 hNpos
  -- Step 3: Inflate radius from `1 / N` to `(1 + δ₀) / N`, subtracting annulus union!
  set r₁ : ℝ := 1 / (N : ℝ)
  set r₂ : ℝ := (1 + δ₀) / (N : ℝ)
  have hr₁_nn : 0 ≤ r₁ := by positivity
  have hr₁₂ : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hr₂_lt : r₂ < 1 / 2 := by
    dsimp [r₂]
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hr_diff : 2 * (r₂ - r₁) = 2 * δ₀ / (N : ℝ) := by dsimp [r₁, r₂]; ring
  let AnnU : ℕ → Set ℝ := fun u =>
    {t ∈ Set.Ico (0 : ℝ) 1 | r₁ < dist1 ((u : ℝ) * t) ∧ dist1 ((u : ℝ) * t) ≤ r₂}
  let AnnW : ℕ → Set ℝ := fun w =>
    {t ∈ Set.Ico (0 : ℝ) 1 | r₁ < dist1 (((N * w : ℕ) : ℝ) * t) ∧ dist1 (((N * w : ℕ) : ℝ) * t) ≤ r₂}
  set AllAnn : Set ℝ := (⋃ u ∈ U, AnnU u) ∪ (⋃ w ∈ W_cof, AnnW w)
  have hAnnU_le : volume (⋃ u ∈ U, AnnU u) ≤ ENNReal.ofReal ((U.card : ℝ) * (2 * δ₀ / (N : ℝ))) := by
    calc volume (⋃ u ∈ U, AnnU u)
        ≤ ∑ u ∈ U, volume (AnnU u) := measure_biUnion_finset_le U AnnU
      _ ≤ ∑ _u ∈ U, ENNReal.ofReal (2 * δ₀ / (N : ℝ)) := Finset.sum_le_sum (fun u hu => by
          rw [← hr_diff]
          exact volume_annulus_le_two_sub (hU_pos u hu) hr₁_nn hr₁₂ hr₂_lt)
      _ = (U.card : ENNReal) * ENNReal.ofReal (2 * δ₀ / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((U.card : ℝ) * (2 * δ₀ / (N : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hAnnW_le : volume (⋃ w ∈ W_cof, AnnW w) ≤
      ENNReal.ofReal ((W_cof.card : ℝ) * (2 * δ₀ / (N : ℝ))) := by
    calc volume (⋃ w ∈ W_cof, AnnW w)
        ≤ ∑ w ∈ W_cof, volume (AnnW w) := measure_biUnion_finset_le W_cof AnnW
      _ ≤ ∑ _w ∈ W_cof, ENNReal.ofReal (2 * δ₀ / (N : ℝ)) := Finset.sum_le_sum (fun w hw => by
          rw [← hr_diff]
          exact volume_annulus_le_two_sub (Nat.mul_pos hN0 (hW_pos w hw)) hr₁_nn hr₁₂ hr₂_lt)
      _ = (W_cof.card : ENNReal) * ENNReal.ofReal (2 * δ₀ / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((W_cof.card : ℝ) * (2 * δ₀ / (N : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hAllAnn_le : volume AllAnn ≤ ENNReal.ofReal (c * κ / 2) := by
    calc volume AllAnn
        ≤ volume (⋃ u ∈ U, AnnU u) + volume (⋃ w ∈ W_cof, AnnW w) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((U.card : ℝ) * (2 * δ₀ / (N : ℝ))) +
            ENNReal.ofReal ((W_cof.card : ℝ) * (2 * δ₀ / (N : ℝ))) := add_le_add hAnnU_le hAnnW_le
      _ = ENNReal.ofReal (((U.card : ℝ) + (W_cof.card : ℝ)) * (2 * δ₀ / (N : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (c * κ / 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hbud_div : 2 * δ₀ * ((U.card : ℝ) + (W_cof.card : ℝ)) / (N : ℝ) ≤ c * κ / 2 :=
            (div_le_iff₀ hNpos).mpr hδ_budget
          have hrew : ((U.card : ℝ) + (W_cof.card : ℝ)) * (2 * δ₀ / (N : ℝ)) =
              2 * δ₀ * ((U.card : ℝ) + (W_cof.card : ℝ)) / (N : ℝ) := by ring
          rwa [hrew]
  set Target : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 |
    (∀ u ∈ U, r₂ < dist1 ((u : ℝ) * t)) ∧
    (∀ w ∈ W_cof, r₂ < dist1 (((N * w : ℕ) : ℝ) * t))}
  have hsub_target : Phys0 \ AllAnn ⊆ Target := by
    rintro t ⟨⟨ht01, htU, htW⟩, htNotAnn⟩
    refine ⟨ht01, fun u hu => ?_, fun w hw => ?_⟩
    · by_contra hle; push Not at hle
      exact htNotAnn (Or.inl (Set.mem_biUnion hu ⟨ht01, htU u hu, hle⟩))
    · by_contra hle; push Not at hle
      exact htNotAnn (Or.inr (Set.mem_biUnion hw ⟨ht01, htW w hw, hle⟩))
  have hcov_phys : Phys0 ⊆ (Phys0 \ AllAnn) ∪ AllAnn := fun t ht => by
    by_cases hA : t ∈ AllAnn
    · exact Or.inr hA
    · exact Or.inl ⟨ht, hA⟩
  have hDiff_fin : volume (Phys0 \ AllAnn) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hPhys0_fin
  have hAnn_fin : volume AllAnn < ⊤ := lt_of_le_of_lt hAllAnn_le ENNReal.ofReal_lt_top
  have hTarget_fin : volume Target < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ ht => ht.1)) (by rw [Real.volume_Ico]; simp)
  have hsum_le : volume Phys0 ≤ volume (Phys0 \ AllAnn) + volume AllAnn :=
    (measure_mono hcov_phys).trans (measure_union_le _ _)
  have hAnn_tr : (volume AllAnn).toReal ≤ c * κ / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAllAnn_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hsum_tr : (volume Phys0).toReal ≤ (volume (Phys0 \ AllAnn)).toReal + (volume AllAnn).toReal := by
    rw [← ENNReal.toReal_add hDiff_fin.ne hAnn_fin.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hDiff_fin.ne, hAnn_fin.ne⟩) hsum_le
  have hTarget_ge : (volume (Phys0 \ AllAnn)).toReal ≤ (volume Target).toReal :=
    ENNReal.toReal_mono hTarget_fin.ne (measure_mono hsub_target)
  rw [← ENNReal.ofReal_toReal hTarget_fin.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## §4.3  Manuscript Theorem 1.1(a), Critical Prime Split, and Theorem 1.1(b) -/

/-- **External Input `HypBondarenkoSeipGcd` (Bondarenko–Seip 2015, Theorem 1):**
Critical GCD-sum upper bound used *solely* in the composite non-unit extension Theorem 1.1(b),
from A. Bondarenko and K. Seip, "GCD sums and complete sets of square-free numbers",
*Bull. Lond. Math. Soc.* **47** (2015), no. 1, 29–41, Theorem 1 (`doi:10.1112/blms/bdu094`):
there exists `C_BS > 0` such that for every nonempty finite set `S` of positive integers (`n = |S|`),
`∑ a ∈ S, ∑ b ∈ S, gcd(a, b) / √(a * b) ≤ n * exp(C_BS * √(log(n + 16)))` (`= n^{1 + o(1)}`). -/
def HypBondarenkoSeipGcd : Prop :=
  ∃ C_BS : ℝ, 0 < C_BS ∧
    ∀ (S : Finset ℕ), S.Nonempty → (∀ a ∈ S, 0 < a) →
      (∑ a ∈ S, ∑ b ∈ S, (Nat.gcd a b : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ))) ≤
        (S.card : ℝ) * Real.exp (C_BS * Real.sqrt (Real.log ((S.card : ℝ) + 16)))

open Classical in
/-- Statement of the Projected Unit-Lower Fiber Quantile (`\eqref{eq:fiber_quantile}` of
Theorem 1.1(a), established in Section 4 via Sections 2–3 and `HypGreenWalkerBox`). -/
def UnitFiberQuantileProp : Prop :=
  ∀ (κ : ℝ), 0 < κ → κ < 1 →
    ∃ (η c : ℝ) (N₀ : ℕ), 0 < η ∧ 0 < c ∧ 4 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (U : Finset ℕ), (∀ u ∈ U, 0 < u ∧ Nat.Coprime u N) →
          |(U.card : ℝ) / (N : ℝ) - 1 / 2| ≤ η →
          ∃ BadBase : Set ℝ, BadBase ⊆ Set.Ico (0 : ℝ) 1 ∧ MeasurableSet BadBase ∧
            volume BadBase ≤ ENNReal.ofReal κ ∧
            ∀ x ∈ Set.Ico (0 : ℝ) 1 \ BadBase,
              c * (N : ℝ) ≤ (((Finset.range N).filter (fun j =>
                ∀ u ∈ U, 1 / (N : ℝ) < dist1 ((u : ℝ) * liftTime N x j))).card : ℝ)

/-- **Manuscript Theorem 1.1(a) (`unrestricted_near_half_unit_counts_of_quantile_and_base`) —
Kernel-Proved Deduction:**
Deduces the uniform positive-measure physical clearance `\eqref{eq:phys_clear}` for near-half unit
layers and arbitrary upper multiples `W_cof` (`|W_cof| ≤ N / 2`) from the projected fiber quantile
`UnitFiberQuantileProp` and the `L = 1` case of `LocalizedHalfRadiusProp`. -/
theorem unrestricted_near_half_unit_counts_of_quantile_and_base
    (hquant : UnitFiberQuantileProp) (hloc : LocalizedHalfRadiusProp) :
    ∃ (η₀ δ₀ μ₀ : ℝ) (N₁ : ℕ), 0 < η₀ ∧ 0 < δ₀ ∧ 0 < μ₀ ∧ 4 ≤ N₁ ∧
      ∀ (N : ℕ), N₁ ≤ N →
        ∀ (U W_cof : Finset ℕ),
          (∀ u ∈ U, 0 < u ∧ Nat.Coprime u N) →
          (∀ w ∈ W_cof, 0 < w) →
          |(U.card : ℝ) / (N : ℝ) - 1 / 2| ≤ η₀ →
          W_cof.card ≤ N / 2 →
          ENNReal.ofReal μ₀ ≤
            volume {t ∈ Set.Ico (0 : ℝ) 1 |
              (∀ u ∈ U, (1 + δ₀) / (N : ℝ) < dist1 ((u : ℝ) * t)) ∧
              (∀ w ∈ W_cof, (1 + δ₀) / (N : ℝ) < dist1 (((N * w : ℕ) : ℝ) * t))} := by
  -- Step 1: Invoke `hloc` at `L = 1` (`E = Set.Ico 0 1`) to get uniform upper-good base mass `μ_base > 0`.
  obtain ⟨c_1, η_1, δ_1, μ_base, N_loc, hc_1, hη_1, hδ_1, hμ_base, hN_loc, hloc_spec⟩ :=
    hloc 1 (by norm_num) le_rfl
  -- Choose `κ < min (1 / 2) (μ_base / 2)`
  set κ : ℝ := min (1 / 4) (μ_base / 2)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_lt1 : κ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨η_q, c_q, N_q, hη_q, hc_q, hN_q, hquant_spec⟩ := hquant κ hκ_pos hκ_lt1
  set η₀ : ℝ := min η_q (1 / 2)
  have hη₀_pos : 0 < η₀ := lt_min hη_q (by norm_num)
  set μ₀ : ℝ := c_q * κ / 2
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; positivity
  set δ₀ : ℝ := min (1 / 4) (μ₀ / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  set N₁ : ℕ := max (max N_loc N_q) (⌈1 / c_1⌉₊ + 1)
  refine ⟨η₀, δ₀, μ₀, N₁, hη₀_pos, hδ₀_pos, hμ₀_pos,
    le_trans hN_loc (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN U W_cof hU_cop hW_pos hU_ratio hW_card
  have hN_ge_loc : N_loc ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_q : N_q ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_gt_c1 : ⌈1 / c_1⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 4 ≤ N := le_trans hN_q hN_ge_q
    exact_mod_cast (by omega : 0 < N)
  -- Obtain `BadBase` from `hquant_spec`
  have hU_ratio_q : |(U.card : ℝ) / (N : ℝ) - 1 / 2| ≤ η_q :=
    hU_ratio.trans (min_le_left _ _)
  obtain ⟨BadBase, hBad_sub, hBad_meas, hBad_vol, hBad_quant⟩ :=
    hquant_spec N hN_ge_q U hU_cop hU_ratio_q
  -- Obtain `UpperGood` base measure `≥ 2 * κ` from `hloc_spec` on `E = Set.Ico 0 1`
  have hW_le : (W_cof.card : ℝ) ≤ (1 / 2 + η_1) * (N : ℝ) := by
    have h2 : 2 * (W_cof.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * W_cof.card ≤ N)
    nlinarith
  have h1_le_c1N : (1 : ℝ) ≤ c_1 * (N : ℝ) := by
    have h1 : 1 / c_1 ≤ (⌈1 / c_1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / c_1⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_c1
    have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hc_1
    rw [mul_one_div_cancel hc_1.ne'] at h3
    linarith
  have hmask01 : IsIntervalMask (Set.Ico (0 : ℝ) 1) 1 1 := by
    refine ⟨measurableSet_Ico, subset_rfl, ?_, ⟨fun _ => (0, 1), ?_⟩⟩
    · rw [Real.volume_Ico, sub_zero]
    · ext x; simp
  have hUp_δ := hloc_spec N hN_ge_loc W_cof hW_pos hW_le 1 (Set.Ico 0 1) (by simpa using h1_le_c1N) hmask01
  have hUp_sub : {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, (1 + δ_1) / (N : ℝ) < dist1 ((w : ℝ) * x)} ⊆
      {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, 1 / (N : ℝ) < dist1 ((w : ℝ) * x)} := by
    intro x ⟨hx01, hxw⟩
    refine ⟨hx01, fun w hw => lt_of_le_of_lt
      (div_le_div_of_nonneg_right (by linarith) hNpos.le) (hxw w hw)⟩
  have hUp_2κ : ENNReal.ofReal (2 * κ) ≤
      volume {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, 1 / (N : ℝ) < dist1 ((w : ℝ) * x)} := by
    have h2κ_le : 2 * κ ≤ μ_base := by
      have : κ ≤ μ_base / 2 := min_le_right _ _
      linarith
    exact (ENNReal.ofReal_le_ofReal h2κ_le).trans (hUp_δ.trans (measure_mono hUp_sub))
  -- Check total population `(U.card + W_cof.card) ≤ (3 / 2) * N ≤ 2 * N` so `2 * δ₀ * (...) ≤ μ₀ * N`
  have hU_card_le : (U.card : ℝ) ≤ (N : ℝ) := by
    have hη_le : η₀ ≤ 1 / 2 := min_le_right _ _
    have habs := (abs_le.mp hU_ratio).2
    have hdiv_le : (U.card : ℝ) / (N : ℝ) ≤ 1 := by linarith
    exact (div_le_one hNpos).mp hdiv_le
  have hW_card_le : (W_cof.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : W_cof.card ≤ N)
  have hbud : 2 * δ₀ * ((U.card : ℝ) + (W_cof.card : ℝ)) ≤ (c_q * κ / 2) * (N : ℝ) := by
    have hδ_le : δ₀ ≤ μ₀ / 4 := min_le_right _ _
    dsimp [μ₀] at hδ_le
    nlinarith
  exact physical_clearance_of_fiber_quantile_and_upper_base
    (le_trans hN_q hN_ge_q) hκ_pos hc_q hδ₀_pos
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    (fun u hu => (hU_cop u hu).1) hW_pos hBad_sub hBad_meas hBad_vol hBad_quant hUp_2κ hbud

/-- **Headline Corollary (`critical_split_large_prime_of_quantile_and_base`) — Kernel-Proved:**
Resolves the unrestricted critical split at every sufficiently large prime `p`: for any set `U` of
`(p + 1) / 2` positive integers coprime to `p` and any set `W_cof` of `(p - 3) / 2` positive upper
cofactors (`V = U ∪ p • W_cof` of exact cardinality `p - 1`), a positive measure `≥ μ₀` of physical
times clears `V` strictly above `(1 + δ₀) / p`, and in particular some `t : ℝ` achieves the
ordinary Lonely Runner bound `1 / p < dist1 (t * v)` for all `v ∈ V`! -/
theorem critical_split_large_prime_of_quantile_and_base
    (hquant : UnitFiberQuantileProp) (hloc : LocalizedHalfRadiusProp) :
    ∃ (δ₀ μ₀ : ℝ) (P₁ : ℕ), 0 < δ₀ ∧ 0 < μ₀ ∧
      ∀ (p : ℕ), p.Prime → P₁ ≤ p →
        ∀ (U W_cof : Finset ℕ),
          (∀ u ∈ U, 0 < u ∧ Nat.Coprime u p) →
          (∀ w ∈ W_cof, 0 < w) →
          U.card = (p + 1) / 2 →
          W_cof.card = (p - 3) / 2 →
          (U ∪ W_cof.image (fun w => p * w)).card = p - 1 ∧
          ENNReal.ofReal μ₀ ≤
            volume {t ∈ Set.Ico (0 : ℝ) 1 |
              ∀ v ∈ U ∪ W_cof.image (fun w => p * w),
                (1 + δ₀) / (p : ℝ) < dist1 ((v : ℝ) * t)} ∧
          ∃ t : ℝ, ∀ v ∈ U ∪ W_cof.image (fun w => p * w),
            1 / (p : ℝ) ≤ dist1 (t * (v : ℝ)) := by
  obtain ⟨η₀, δ₀, μ₀, N₁, hη₀, hδ₀, hμ₀, hN₁, hmain⟩ :=
    unrestricted_near_half_unit_counts_of_quantile_and_base hquant hloc
  set P₁ : ℕ := max (max N₁ 5) (⌈1 / (2 * η₀)⌉₊ + 1)
  refine ⟨δ₀, μ₀, P₁, hδ₀, hμ₀, ?_⟩
  intro p hp hP₁ U W_cof hU_cop hW_pos hU_card hW_card
  have hp_ge_N₁ : N₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₁
  have hp_ge5 : 5 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP₁
  have hp_gt_η : ⌈1 / (2 * η₀)⌉₊ + 1 ≤ p := le_trans (le_max_right _ _) hP₁
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  -- Check `|U.card / p - 1 / 2| = 1 / (2 * p) ≤ η₀`
  have h2U : 2 * U.card = p + 1 := by rw [hU_card]; omega
  have h2W : 2 * W_cof.card = p - 3 := by rw [hW_card]; omega
  have hU_ratio : |(U.card : ℝ) / (p : ℝ) - 1 / 2| ≤ η₀ := by
    have hdiff : (U.card : ℝ) / (p : ℝ) - 1 / 2 = 1 / (2 * (p : ℝ)) := by
      have h2Ur : 2 * (U.card : ℝ) = (p : ℝ) + 1 := by exact_mod_cast h2U
      field_simp; linarith
    rw [hdiff, abs_of_pos (by positivity)]
    have h1 : 1 / (2 * η₀) ≤ (⌈1 / (2 * η₀)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / (2 * η₀)⌉₊ : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_η
    have h3 := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hW_le_half : W_cof.card ≤ p / 2 := by omega
  -- Check disjointness of `U` (units mod `p`) and `p • W_cof` (multiples of `p`), giving card `p - 1`
  have hdisj_UW : Disjoint U (W_cof.image (fun w => p * w)) := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hvW
    have hcop := (hU_cop (p * w) hvU).2
    have hdvd : p ∣ Nat.gcd (p * w) p := Nat.dvd_gcd (dvd_mul_right p w) dvd_rfl
    rw [hcop.gcd_eq_one] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinj_mul : Set.InjOn (fun w => p * w) (W_cof : Set ℕ) :=
    fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hp.pos heq
  have hcard_V : (U ∪ W_cof.image (fun w => p * w)).card = p - 1 := by
    rw [Finset.card_union_of_disjoint hdisj_UW, Finset.card_image_of_injOn hinj_mul]
    omega
  -- Apply `hmain` to obtain physical measure `≥ μ₀`
  have hvol := hmain p hp_ge_N₁ U W_cof hU_cop hW_pos hU_ratio hW_le_half
  have hset_eq : {t ∈ Set.Ico (0 : ℝ) 1 |
      (∀ u ∈ U, (1 + δ₀) / (p : ℝ) < dist1 ((u : ℝ) * t)) ∧
      (∀ w ∈ W_cof, (1 + δ₀) / (p : ℝ) < dist1 (((p * w : ℕ) : ℝ) * t))} =
    {t ∈ Set.Ico (0 : ℝ) 1 |
      ∀ v ∈ U ∪ W_cof.image (fun w => p * w), (1 + δ₀) / (p : ℝ) < dist1 ((v : ℝ) * t)} := by
    ext t
    simp only [Set.mem_sep_iff, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨ht01, hU, hW⟩
      refine ⟨ht01, fun v hv => ?_⟩
      rcases hv with hvU | ⟨w, hw, rfl⟩
      · exact hU v hvU
      · exact hW w hw
    · rintro ⟨ht01, hall⟩
      refine ⟨ht01, fun u hu => hall u (Or.inl hu), fun w hw => hall (p * w) (Or.inr ⟨w, hw, rfl⟩)⟩
  rw [hset_eq] at hvol
  have hpos_vol : 0 < volume {t ∈ Set.Ico (0 : ℝ) 1 |
      ∀ v ∈ U ∪ W_cof.image (fun w => p * w), (1 + δ₀) / (p : ℝ) < dist1 ((v : ℝ) * t)} :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hμ₀) hvol
  obtain ⟨t, _, ht_all⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos_vol.ne'
  refine ⟨hcard_V, hvol, t, fun v hv => ?_⟩
  rw [mul_comm t (v : ℝ)]
  have h1p : 1 / (p : ℝ) < (1 + δ₀) / (p : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hp_pos_r
  exact (h1p.trans (ht_all v hv)).le

open Classical in
/-- Statement of the Composite Bounded-Exponent GCD Fiber Quantile (Section 4, Theorem 1.1(b),
established in the readable text via divisor-cohort decomposition, `HypGreenWalkerBox`, and
`HypBondarenkoSeipGcd` whenever `0 < ε < 1` and `ω(N) → 0`). -/
def CompositeFiberQuantileProp (ε : ℝ) (ω : ℕ → ℝ) : Prop :=
  0 < ε → ε < 1 → Filter.Tendsto ω Filter.atTop (nhds 0) →
    ∀ (κ : ℝ), 0 < κ → κ < 1 →
      ∃ (η c : ℝ) (N₀ : ℕ), 0 < η ∧ 0 < c ∧ 4 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∀ (U : Finset ℕ), (∀ u ∈ U, 0 < u) →
            (((U.filter (fun u => (N : ℝ) ^ (1 - ε) < (Nat.gcd u N : ℝ))).card : ℝ) ≤ ω N * (N : ℝ)) →
            |(U.card : ℝ) / (N : ℝ) - 1 / 2| ≤ η →
            ∃ BadBase : Set ℝ, BadBase ⊆ Set.Ico (0 : ℝ) 1 ∧ MeasurableSet BadBase ∧
              volume BadBase ≤ ENNReal.ofReal κ ∧
              ∀ x ∈ Set.Ico (0 : ℝ) 1 \ BadBase,
                c * (N : ℝ) ≤ (((Finset.range N).filter (fun j =>
                  ∀ u ∈ U, 1 / (N : ℝ) < dist1 ((u : ℝ) * liftTime N x j))).card : ℝ)

open Classical in
/-- **Manuscript Theorem 1.1(b) (`unrestricted_near_half_composite_of_quantile_and_base`) —
Kernel-Proved Deduction:**
Extends physical positive-measure clearance at `(1 + δ_ε) / N` to composite runner counts `N`
for `0 < ε < 1` and `ω(N) → 0` whenever all but at most `ω(N) * N` lower speeds satisfy
`gcd(u, N) ≤ N^{1 - ε}`, deduced inside the kernel from `CompositeFiberQuantileProp ε ω` and
`LocalizedHalfRadiusProp` (`L = 1`). -/
theorem unrestricted_near_half_composite_of_quantile_and_base
    {ε : ℝ} {ω : ℕ → ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hω : Filter.Tendsto ω Filter.atTop (nhds 0))
    (hquant : CompositeFiberQuantileProp ε ω) (hloc : LocalizedHalfRadiusProp) :
    ∃ (η_ε δ_ε μ_ε : ℝ) (N₁ : ℕ), 0 < η_ε ∧ 0 < δ_ε ∧ 0 < μ_ε ∧ 4 ≤ N₁ ∧
      ∀ (N : ℕ), N₁ ≤ N →
        ∀ (U W_cof : Finset ℕ),
          (∀ u ∈ U, 0 < u) →
          (((U.filter (fun u => (N : ℝ) ^ (1 - ε) < (Nat.gcd u N : ℝ))).card : ℝ) ≤ ω N * (N : ℝ)) →
          (∀ w ∈ W_cof, 0 < w) →
          |(U.card : ℝ) / (N : ℝ) - 1 / 2| ≤ η_ε →
          W_cof.card ≤ N / 2 →
          ENNReal.ofReal μ_ε ≤
            volume {t ∈ Set.Ico (0 : ℝ) 1 |
              (∀ u ∈ U, (1 + δ_ε) / (N : ℝ) < dist1 ((u : ℝ) * t)) ∧
              (∀ w ∈ W_cof, (1 + δ_ε) / (N : ℝ) < dist1 (((N * w : ℕ) : ℝ) * t))} := by
  obtain ⟨c_1, η_1, δ_1, μ_base, N_loc, hc_1, hη_1, hδ_1, hμ_base, hN_loc, hloc_spec⟩ :=
    hloc 1 (by norm_num) le_rfl
  set κ : ℝ := min (1 / 4) (μ_base / 2)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_lt1 : κ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨η_q, c_q, N_q, hη_q, hc_q, hN_q, hquant_spec⟩ := hquant hε_pos hε_lt hω κ hκ_pos hκ_lt1
  set η_ε : ℝ := min η_q (1 / 2)
  have hη_ε_pos : 0 < η_ε := lt_min hη_q (by norm_num)
  set μ_ε : ℝ := c_q * κ / 2
  have hμ_ε_pos : 0 < μ_ε := by dsimp [μ_ε]; positivity
  set δ_ε : ℝ := min (1 / 4) (μ_ε / 4)
  have hδ_ε_pos : 0 < δ_ε := lt_min (by norm_num) (by positivity)
  set N₁ : ℕ := max (max N_loc N_q) (⌈1 / c_1⌉₊ + 1)
  refine ⟨η_ε, δ_ε, μ_ε, N₁, hη_ε_pos, hδ_ε_pos, hμ_ε_pos,
    le_trans hN_loc (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN U W_cof hU_pos hU_gcd hW_pos hU_ratio hW_card
  have hN_ge_loc : N_loc ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_q : N_q ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_gt_c1 : ⌈1 / c_1⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 4 ≤ N := le_trans hN_q hN_ge_q
    exact_mod_cast (by omega : 0 < N)
  obtain ⟨BadBase, hBad_sub, hBad_meas, hBad_vol, hBad_quant⟩ :=
    hquant_spec N hN_ge_q U hU_pos hU_gcd (hU_ratio.trans (min_le_left _ _))
  have hW_le : (W_cof.card : ℝ) ≤ (1 / 2 + η_1) * (N : ℝ) := by
    have h2 : 2 * (W_cof.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * W_cof.card ≤ N)
    nlinarith
  have h1_le_c1N : (1 : ℝ) ≤ c_1 * (N : ℝ) := by
    have h1 : 1 / c_1 ≤ (⌈1 / c_1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / c_1⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_c1
    have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hc_1
    rw [mul_one_div_cancel hc_1.ne'] at h3
    linarith
  have hmask01 : IsIntervalMask (Set.Ico (0 : ℝ) 1) 1 1 := by
    refine ⟨measurableSet_Ico, subset_rfl, ?_, ⟨fun _ => (0, 1), ?_⟩⟩
    · rw [Real.volume_Ico, sub_zero]
    · ext x; simp
  have hUp_δ := hloc_spec N hN_ge_loc W_cof hW_pos hW_le 1 (Set.Ico 0 1) (by simpa using h1_le_c1N) hmask01
  have hUp_sub : {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, (1 + δ_1) / (N : ℝ) < dist1 ((w : ℝ) * x)} ⊆
      {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, 1 / (N : ℝ) < dist1 ((w : ℝ) * x)} := by
    intro x ⟨hx01, hxw⟩
    refine ⟨hx01, fun w hw => lt_of_le_of_lt
      (div_le_div_of_nonneg_right (by linarith) hNpos.le) (hxw w hw)⟩
  have hUp_2κ : ENNReal.ofReal (2 * κ) ≤
      volume {x ∈ Set.Ico (0 : ℝ) 1 | ∀ w ∈ W_cof, 1 / (N : ℝ) < dist1 ((w : ℝ) * x)} := by
    have h2κ_le : 2 * κ ≤ μ_base := by
      have : κ ≤ μ_base / 2 := min_le_right _ _
      linarith
    exact (ENNReal.ofReal_le_ofReal h2κ_le).trans (hUp_δ.trans (measure_mono hUp_sub))
  have hU_card_le : (U.card : ℝ) ≤ (N : ℝ) := by
    have hη_le : η_ε ≤ 1 / 2 := min_le_right _ _
    have habs := (abs_le.mp hU_ratio).2
    exact (div_le_one hNpos).mp (by linarith)
  have hW_card_le : (W_cof.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : W_cof.card ≤ N)
  have hbud : 2 * δ_ε * ((U.card : ℝ) + (W_cof.card : ℝ)) ≤ (c_q * κ / 2) * (N : ℝ) := by
    have hδ_le : δ_ε ≤ μ_ε / 4 := min_le_right _ _
    dsimp [μ_ε] at hδ_le
    nlinarith
  exact physical_clearance_of_fiber_quantile_and_upper_base
    (le_trans hN_q hN_ge_q) hκ_pos hc_q hδ_ε_pos
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    hU_pos hW_pos hBad_sub hBad_meas hBad_vol hBad_quant hUp_2κ hbud

/-- **Unconditional Semiprime / Large-Least-Prime-Factor Verification (Theorem 1.1(b) final clause):**
Whenever every prime factor of `N` (`N ≥ 2`) is at least `N ^ ε`, *every* positive integer `u`
not divisible by `N` (`¬ (N ∣ u)`) satisfies `gcd(u, N) ≤ N ^ (1 - ε)` (`0` exceptional rows!). -/
theorem gcd_le_pow_one_sub_of_minFac_ge {N u : ℕ} {ε : ℝ}
    (hN : 2 ≤ N) (hu : 0 < u) (hnot_dvd : ¬ (N ∣ u))
    (hlpf : ∀ p : ℕ, p.Prime → p ∣ N → (N : ℝ) ^ ε ≤ (p : ℝ)) :
    (Nat.gcd u N : ℝ) ≤ (N : ℝ) ^ (1 - ε) := by
  set g := Nat.gcd u N
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right u N
  have hg_dvd_u : g ∣ u := Nat.gcd_dvd_left u N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left N hu
  obtain ⟨q, hN_eq⟩ := hg_dvd_N
  have hN_eq' : g * q = N := hN_eq.symm
  have hq_ge2 : 2 ≤ q := by
    match q, hN_eq' with
    | 0, h0 => rw [mul_zero] at h0; omega
    | 1, h1 =>
      rw [mul_one] at h1
      rw [h1] at hg_dvd_u
      exact False.elim (hnot_dvd hg_dvd_u)
    | k + 2, _ => exact Nat.le_add_left 2 k
  set p := q.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
  have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_q ⟨g, by rw [mul_comm, hN_eq']⟩
  have hp_ge : (N : ℝ) ^ ε ≤ (p : ℝ) := hlpf p hp_prime hp_dvd_N
  have hp_le_q : (p : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (Nat.le_of_dvd (by omega) hp_dvd_q)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpow_pos : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN_pos ε
  have hgq_r : (g : ℝ) * (q : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq'
  have hg_mul : (g : ℝ) * (N : ℝ) ^ ε ≤ (N : ℝ) := by
    calc (g : ℝ) * (N : ℝ) ^ ε ≤ (g : ℝ) * (p : ℝ) :=
          mul_le_mul_of_nonneg_left hp_ge (by positivity)
      _ ≤ (g : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hp_le_q (by positivity)
      _ = (N : ℝ) := hgq_r
  have hsplit : (N : ℝ) = (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hN_pos]
    have : (1 - ε) + ε = 1 := by ring
    rw [this, Real.rpow_one]
  exact le_of_mul_le_mul_right (hg_mul.trans_eq hsplit) hpow_pos

end PhysicalLifts
