import Projection

open Filter Topology Set MeasureTheory
open scoped BigOperators

namespace DoublingChainsN13

/-! ## 1. Elementary algebraic margin for `c = 1/13` -/

theorem sqrt_sub_mono {Q x₁ x₂ : ℝ} (hQ : 0 ≤ Q) (hQx₁ : Q ≤ x₁) (hx : x₁ ≤ x₂) :
    x₁ - Real.sqrt (x₁ * Q) ≤ x₂ - Real.sqrt (x₂ * Q) := by
  have hx₁ : 0 ≤ x₁ := hQ.trans hQx₁
  have hx₂ : 0 ≤ x₂ := hx₁.trans hx
  rw [Real.sqrt_mul hx₁, Real.sqrt_mul hx₂]
  have hs1 : Real.sqrt x₁ ^ 2 = x₁ := Real.sq_sqrt hx₁
  have hs2 : Real.sqrt x₂ ^ 2 = x₂ := Real.sq_sqrt hx₂
  have hle_s : Real.sqrt x₁ ≤ Real.sqrt x₂ := Real.sqrt_le_sqrt hx
  have hQ_s : Real.sqrt Q ≤ Real.sqrt x₁ := Real.sqrt_le_sqrt hQx₁
  have hnn_s2 : 0 ≤ Real.sqrt x₂ := Real.sqrt_nonneg _
  nlinarith

/-- Uniform margin on `[42/100, 1/2]` with `c = 1/13` and `δ₀ = 49/30000 = 1/625 + 1/30000`. -/
theorem doubling_margin {b : ℝ} (hlo : (42 : ℝ) / 100 ≤ b) (hhi : b ≤ 1 / 2) :
    let c : ℝ := 1 / 13
    let Q : ℝ := b ^ 2 + 3 * c / 4
    Q ≤ b - c ∧ (49 : ℝ) / 30000 < b - c - Real.sqrt ((b + c) * Q) := by
  intro c Q
  have hQ_le : Q ≤ b - c := by
    dsimp only [Q, c]
    nlinarith
  refine ⟨hQ_le, ?_⟩
  have hpos_lhs : (0 : ℝ) < b - c - (49 : ℝ) / 30000 := by dsimp only [c]; linarith
  have hQ_nn : 0 ≤ Q := by dsimp only [Q, c]; positivity
  have hbc_nn : 0 ≤ b + c := by dsimp only [c]; linarith
  -- Cubic concavity identity on [42/100, 1/2]
  set u : ℝ := 42 / 100
  set v : ℝ := 1 / 2
  set δ₀ : ℝ := 49 / 30000
  let P : ℝ → ℝ := fun t => (t - c - δ₀) ^ 2 - (t + c) * (t ^ 2 + 3 * c / 4)
  have hPu : 0 < P u := by dsimp only [P, u, c, δ₀]; norm_num
  have hPv : 0 < P v := by dsimp only [P, v, c, δ₀]; norm_num
  have hconc : P b = ((v - b) / (v - u)) * P u + ((b - u) / (v - u)) * P v +
      (b - u) * (v - b) * (b + u + v - (1 - c)) := by
    dsimp only [P, u, v, c, δ₀]; ring
  have hPb_pos : 0 < P b := by
    rw [hconc]
    have hvu : (0 : ℝ) < v - u := by dsimp only [u, v]; norm_num
    have h1 : 0 ≤ ((v - b) / (v - u)) * P u :=
      mul_nonneg (div_nonneg (by linarith) hvu.le) hPu.le
    have h2 : 0 ≤ ((b - u) / (v - u)) * P v :=
      mul_nonneg (div_nonneg (by linarith) hvu.le) hPv.le
    have h3 : 0 ≤ (b - u) * (v - b) * (b + u + v - (1 - c)) := by
      have hlin : 0 ≤ b + u + v - (1 - c) := by dsimp only [u, v, c] at hlo ⊢; linarith
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hlin
    have h12 : 0 < ((v - b) / (v - u)) * P u + ((b - u) / (v - u)) * P v := by
      by_cases hbv : b < v
      · have : 0 < ((v - b) / (v - u)) * P u := mul_pos (div_pos (by linarith) hvu) hPu
        linarith
      · have : 0 < ((b - u) / (v - u)) * P v := mul_pos (div_pos (by linarith) hvu) hPv
        linarith
    exact add_pos_of_pos_of_nonneg h12 h3
  have hsq_lt : (b + c) * Q < (b - c - δ₀) ^ 2 := by
    dsimp only [P, Q] at hPb_pos ⊢; linarith
  have hsqrt_lt : Real.sqrt ((b + c) * Q) < b - c - δ₀ := by
    rw [Real.sqrt_lt' hpos_lhs]
    exact hsq_lt
  linarith

/-! ## 2. Prefix selection lemma -/

theorem exists_prefix_in_band {f : ℕ → ℝ} {E : ℕ} {lo hi step : ℝ}
    (hstep : ∀ i, 1 ≤ i → f i ≤ step)
    (hlo_pos : 0 < lo) (hband : lo + step ≤ hi)
    (htot : lo ≤ ∑ i ∈ Finset.Icc 1 E, f i) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a₀ ≤ E ∧ lo ≤ ∑ i ∈ Finset.Icc 1 a₀, f i ∧
      ∑ i ∈ Finset.Icc 1 a₀, f i ≤ hi := by
  let S := (Finset.Icc 1 E).filter (fun n => lo ≤ ∑ i ∈ Finset.Icc 1 n, f i)
  have hE_ge1 : 1 ≤ E := by
    by_contra h0; push Not at h0
    have : E = 0 := by omega
    subst this; simp at htot; linarith
  have hSne : S.Nonempty := ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hE_ge1, le_rfl⟩, htot⟩⟩
  let a₀ := S.min' hSne
  have ha₀_mem : a₀ ∈ S := Finset.min'_mem S hSne
  rcases Finset.mem_filter.mp ha₀_mem with ⟨ha₀_Icc, ha₀_ge⟩
  rcases Finset.mem_Icc.mp ha₀_Icc with ⟨ha₀_1, ha₀_E⟩
  refine ⟨a₀, ha₀_1, ha₀_E, ha₀_ge, ?_⟩
  have hIcc_split : Finset.Icc 1 a₀ = insert a₀ (Finset.Icc 1 (a₀ - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hprev_lt : ∑ i ∈ Finset.Icc 1 (a₀ - 1), f i < lo := by
    by_cases h1 : a₀ = 1
    · rw [h1]; simp [hlo_pos]
    · by_contra hge; push Not at hge
      have hmem_prev : a₀ - 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have hle := Finset.min'_le S (a₀ - 1) hmem_prev
      change a₀ ≤ a₀ - 1 at hle
      omega
  have hf_le := hstep a₀ ha₀_1
  linarith

/-! ## 3. Scaling a doubling partition by `2^R` -/

def NatDoublingChain.scale (R : ℕ) (ch : NatDoublingChain) : NatDoublingChain where
  head := 2 ^ R * ch.head
  len := ch.len
  head_pos := Nat.mul_pos (by positivity) ch.head_pos
  len_pos := ch.len_pos

theorem NatDoublingChain.toFinset_scale (R : ℕ) (ch : NatDoublingChain) :
    (ch.scale R).toFinset = ch.toFinset.image (2 ^ R * ·) := by
  unfold NatDoublingChain.toFinset NatDoublingChain.scale
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨ch.head * 2 ^ j, ⟨j, hj, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, by ring⟩

theorem isNatDoublingPartition_scale {V : Finset ℕ} {chains : Finset NatDoublingChain}
    (hpart : IsNatDoublingPartition V chains) (R : ℕ) :
    IsNatDoublingPartition (V.image (2 ^ R * ·)) (chains.image (NatDoublingChain.scale R)) := by
  have hmul_inj : Function.Injective (fun x : ℕ => 2 ^ R * x) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ R) h
  refine ⟨?_, ?_, ?_⟩
  · intro ch' hch'
    rcases Finset.mem_image.mp hch' with ⟨ch, hch, rfl⟩
    rw [NatDoublingChain.toFinset_scale]
    exact Finset.image_subset_image (hpart.1 ch hch)
  · intro v' hv'
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    have hvU := hpart.2.1 hv
    rcases Finset.mem_biUnion.mp hvU with ⟨ch, hch, hvch⟩
    refine Finset.mem_biUnion.mpr ⟨ch.scale R, Finset.mem_image_of_mem _ hch, ?_⟩
    rw [NatDoublingChain.toFinset_scale]
    exact Finset.mem_image_of_mem _ hvch
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₁) with ⟨ch₁, hch₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₂) with ⟨ch₂, hch₂, rfl⟩
    have hch_ne : ch₁ ≠ ch₂ := fun h => hne (by rw [h])
    have hdisj := hpart.2.2 (Finset.mem_coe.mpr hch₁) (Finset.mem_coe.mpr hch₂) hch_ne
    rw [Function.onFun, NatDoublingChain.toFinset_scale, NatDoublingChain.toFinset_scale,
        Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, hb, hab⟩
    have heq : a = b := hmul_inj hab.symm
    subst heq
    exact Finset.disjoint_left.mp hdisj ha hb

/-! ## 4. Main Integer Speeds Theorem (`N / 13` Doubling Chains) -/

/-- **Main Integer Speeds Theorem:**
    Any set `V` of `k = N - 1` distinct positive integer speeds partitioned into at most `⌊N / 13⌋`
    doubling chains clears strictly above `1 / N` on a set of times in `[0, 1)` of Lebesgue measure
    strictly greater than `1 / 625`. -/
theorem doubling_chains_int_measure {N : ℕ} (hN : 1 ≤ N)
    {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) (hcard : V.card = N - 1)
    {chains : Finset NatDoublingChain} (hpart : IsNatDoublingPartition V chains)
    (hchains : chains.card ≤ N / 13) :
    (1 : ℝ) / 625 < clearMeasure V (N : ℝ) := by
  by_cases hN1 : N = 1
  · -- Empty set of speeds: every t ∈ [0, 1) clears
    subst hN1
    have hV0 : V = ∅ := Finset.card_eq_zero.mp hcard
    subst hV0
    have hset : clearSet ∅ (1 : ℝ) = Ico (0 : ℝ) 1 := by ext t; simp [clearSet]
    unfold clearMeasure
    rw [Nat.cast_one, hset, Real.volume_Ico]
    norm_num
  · -- Since V.card = N - 1 ≥ 1, there must be at least 1 chain, so N ≥ 13
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    have hchains_pos : 1 ≤ chains.card := by
      obtain ⟨v, hv⟩ := hVne
      rcases Finset.mem_biUnion.mp (hpart.2.1 hv) with ⟨ch, hch, _⟩
      exact Finset.card_pos.mpr ⟨ch, hch⟩
    have hN13 : 13 ≤ N := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Scale all speeds by 2^17
    let R : ℕ := 17
    let V' := V.image (2 ^ R * ·)
    let chains' := chains.image (NatDoublingChain.scale R)
    have hmul_inj : Function.Injective (fun x : ℕ => 2 ^ R * x) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ R) h
    have hpart' : IsNatDoublingPartition V' chains' := isNatDoublingPartition_scale hpart R
    have hcard' : V'.card = N - 1 := by
      rw [Finset.card_image_of_injective _ hmul_inj, hcard]
    have hchains' : chains'.card ≤ N / 13 := Finset.card_image_le.trans hchains
    have hpos' : ∀ v ∈ V', 0 < v := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      exact Nat.mul_pos (by positivity) (hpos w hw)
    have hR' : ∀ v ∈ V', R ≤ v2 v := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      rw [mul_comm, v2_mul_two_pow (hpos w hw)]
      omega
    -- Equal clearMeasure after scaling
    rw [← clearMeasure_scale V (N : ℝ) (by positivity : 0 < 2 ^ R)]
    -- Constants
    set c : ℝ := 1 / 13
    have hC_le : (chains'.card : ℝ) / (N : ℝ) ≤ c := by
      dsimp only [c]
      rw [div_le_div_iff₀ hNR_pos (by norm_num : (0 : ℝ) < 13)]
      have h13 : chains'.card * 13 ≤ N := by omega
      have h13R : (chains'.card : ℝ) * 13 ≤ (N : ℝ) := by exact_mod_cast h13
      linarith
    have hm_bound : ∀ i : ℕ, 1 ≤ i → levelMass V' (N : ℝ) i ≤ c := by
      intro i _
      unfold levelMass
      calc levelCount V' i / (N : ℝ)
          ≤ (chains'.card : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right (levelCount_le_chains hpart' i) hNR_pos.le
        _ ≤ c := hC_le
    -- Level-0 bound: level0Mass V' N < 1 / 30000
    have hm0_lt : level0Mass V' (N : ℝ) < 1 / 30000 := by
      have h1 := level0Mass_le hpos' hNR_pos hR'
      have hVlt : (V'.card : ℝ) ≤ (N : ℝ) := by
        rw [hcard']; exact_mod_cast Nat.sub_le N 1
      calc level0Mass V' (N : ℝ)
          ≤ (2 * (V'.card : ℝ)) / ((N : ℝ) * (2 : ℝ) ^ R) := h1
        _ ≤ (2 * (N : ℝ)) / ((N : ℝ) * (2 : ℝ) ^ R) := by gcongr
        _ = 2 / (2 : ℝ) ^ R := by field_simp
        _ < 1 / 30000 := by dsimp only [R]; norm_num
    -- Total positive mass
    let E : ℕ := V'.sup v2
    have hE : ∀ v ∈ V', v2 v ≤ E := fun v hv => Finset.le_sup (f := v2) hv
    have htot_eq := total_retained_mass hpos' hNR_pos E hE
    have htot_ge : (42 : ℝ) / 100 ≤ ∑ i ∈ Finset.Icc 1 E, levelMass V' (N : ℝ) i := by
      have hmark_le : (markedSet V').card ≤ V'.card := Finset.card_filter_le _ _
      have hmark_R : ((markedSet V').card : ℝ) ≤ (V'.card : ℝ) := by exact_mod_cast hmark_le
      have hV_ge : (12 : ℝ) / 13 * (N : ℝ) ≤ (V'.card : ℝ) := by
        rw [hcard']
        have h1 : 12 * N ≤ 13 * (N - 1) := by omega
        have h1R : (12 : ℝ) * (N : ℝ) ≤ 13 * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hs_ge : (12 : ℝ) / 13 ≤ (2 / (N : ℝ)) * ((V'.card : ℝ) - ((markedSet V').card : ℝ) / 2) := by
        have h1 : (V'.card : ℝ) / 2 ≤ (V'.card : ℝ) - ((markedSet V').card : ℝ) / 2 := by linarith
        have h2 : (2 / (N : ℝ)) * ((V'.card : ℝ) / 2) = (V'.card : ℝ) / (N : ℝ) := by field_simp
        calc (12 : ℝ) / 13
            ≤ (V'.card : ℝ) / (N : ℝ) := by rw [le_div_iff₀ hNR_pos]; linarith
          _ = (2 / (N : ℝ)) * ((V'.card : ℝ) / 2) := h2.symm
          _ ≤ (2 / (N : ℝ)) * ((V'.card : ℝ) - ((markedSet V').card : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    -- Select prefix a₀ ∈ [1, E] with 42/100 ≤ b ≤ 1/2
    obtain ⟨a₀, ha₀_1, ha₀_E, hb_lo, hb_hi⟩ := exists_prefix_in_band
      (f := levelMass V' (N : ℝ)) (E := E) (lo := 42 / 100) (hi := 1 / 2) (step := c)
      hm_bound
      (by norm_num) (by dsimp only [c]; norm_num) htot_ge
    -- Apply projection_inequality with a = a₀ + 2, d_gap = 2
    let a : ℕ := a₀ + 2
    have hproj := projection_inequality hpos' hNR_pos (a := a) (d_gap := 2) (by omega)
      (by dsimp only [c]; norm_num) hm_bound
    dsimp only at hproj
    have ha_sub : a - 2 = a₀ := by omega
    rw [ha_sub] at hproj
    set x := volume.real (highClear V' (N : ℝ) a ∩ Ico (0 : ℝ) 1)
    set b := ∑ i ∈ Finset.Icc 1 a₀, levelMass V' (N : ℝ) i
    set M := ∑ i ∈ Finset.Icc (a₀ + 1) a, levelMass V' (N : ℝ) i
    -- Bound M ≤ 2 * c
    have hM_le : M ≤ 2 * c := by
      have hIccM : Finset.Icc (a₀ + 1) a = {a₀ + 1, a₀ + 2} := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      dsimp only [M]
      rw [hIccM, Finset.sum_pair (by omega)]
      linarith [hm_bound (a₀ + 1) (by omega), hm_bound (a₀ + 2) (by omega)]
    -- Lower bound x ≥ b + M - c using union bound on high levels
    have hx_ge : b + M - c ≤ x := by
      let E' := max E a
      have hE' : ∀ v ∈ V', v2 v ≤ E' := fun v hv => (hE v hv).trans (le_max_left E a)
      have hhigh := highClear_measure_ge hpos' hNR_pos a E' hE'
      have htot' := total_retained_mass hpos' hNR_pos E' hE'
      -- Split ∑_{i=1}^{E'} = b + M + ∑_{i=a+1}^{E'}
      have hsplit_E' : ∑ i ∈ Finset.Icc 1 E', levelMass V' (N : ℝ) i =
          b + M + ∑ i ∈ Finset.Icc (a + 1) E', levelMass V' (N : ℝ) i := by
        have hdisj1 : Disjoint (Finset.Icc 1 a₀) (Finset.Icc (a₀ + 1) a) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
        have hu1 : Finset.Icc 1 a₀ ∪ Finset.Icc (a₀ + 1) a = Finset.Icc 1 a := by
          ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj2 : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) E') := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
        have hu2 : Finset.Icc 1 a ∪ Finset.Icc (a + 1) E' = Finset.Icc 1 E' := by
          ext i; simp only [Finset.mem_union, Finset.mem_Icc]
          have : a ≤ E' := le_max_right E a
          omega
        rw [← hu2, Finset.sum_union hdisj2, ← hu1, Finset.sum_union hdisj1]
      -- Total retained mass ≤ 1 + c
      have hs_le : (2 / (N : ℝ)) * ((V'.card : ℝ) - ((markedSet V').card : ℝ) / 2) ≤ 1 + c := by
        have hmark_ge := card_marked_ge hpart'
        have hmark_R : (V'.card : ℝ) ≤ ((markedSet V').card : ℝ) + (chains'.card : ℝ) := by
          exact_mod_cast hmark_ge
        have hV_le : (V'.card : ℝ) ≤ (N : ℝ) := by
          rw [hcard']; exact_mod_cast Nat.sub_le N 1
        calc (2 / (N : ℝ)) * ((V'.card : ℝ) - ((markedSet V').card : ℝ) / 2)
            ≤ (2 / (N : ℝ)) * (((V'.card : ℝ) + (chains'.card : ℝ)) / 2) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
          _ = (V'.card : ℝ) / (N : ℝ) + (chains'.card : ℝ) / (N : ℝ) := by field_simp
          _ ≤ 1 + c := by
                have h1 : (V'.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR_pos).mpr hV_le
                linarith
      have hm0_nn : 0 ≤ level0Mass V' (N : ℝ) := level0Mass_nonneg V' hNR_pos.le
      rw [hsplit_E'] at htot'
      have hle_tot : level0Mass V' (N : ℝ) + (b + M + ∑ i ∈ Finset.Icc (a + 1) E', levelMass V' (N : ℝ) i) ≤ 1 + c :=
        htot'.le.trans hs_le
      have hhigh' : 1 - ∑ i ∈ Finset.Icc (a + 1) E', levelMass V' (N : ℝ) i ≤ x := hhigh
      linarith
    -- Apply monotonicity of t - √(t * Q) and doubling_margin
    set Q : ℝ := b ^ 2 + 3 * c / 4
    have hQ_eq : b ^ 2 + (3 / (2 : ℝ) ^ 2) * c = Q := by dsimp only [Q]; ring
    rw [hQ_eq] at hproj
    have hmargin := doubling_margin hb_lo hb_hi
    have hm1 : Q ≤ b - c := hmargin.1
    have hm2 : (49 : ℝ) / 30000 < b - c - Real.sqrt ((b + c) * Q) := hmargin.2
    have hQ_nn : 0 ≤ Q := by dsimp only [Q, c]; positivity
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => levelMass_nonneg V' hNR_pos.le i
    have hmono := sqrt_sub_mono hQ_nn (by linarith) hx_ge
    have hsqrt_M : Real.sqrt ((b + M - c) * Q) ≤ Real.sqrt ((b + c) * Q) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hQ_nn)
    calc (1 : ℝ) / 625
        = 49 / 30000 - 1 / 30000 := by norm_num
      _ < (b - c - Real.sqrt ((b + c) * Q)) - level0Mass V' (N : ℝ) := by linarith
      _ ≤ (b - c - Real.sqrt ((b + M - c) * Q)) - level0Mass V' (N : ℝ) := by linarith
      _ = ((b + M - c) - Real.sqrt ((b + M - c) * Q)) - M - level0Mass V' (N : ℝ) := by ring
      _ ≤ (x - Real.sqrt (x * Q)) - M - level0Mass V' (N : ℝ) := by linarith
      _ = x - M - Real.sqrt (x * Q) - level0Mass V' (N : ℝ) := by ring
      _ ≤ clearMeasure V' (N : ℝ) := hproj

/-- **Strict clearance existence for integer speeds:**
    Any set `V` of `k = N - 1` distinct positive integer speeds partitioned into at most `⌊N / 13⌋`
    doubling chains admits a time `t ∈ [0, 1)` with `d (v * t) > 1 / N` for all `v ∈ V`. -/
theorem doubling_chains_int_exists {N : ℕ} (hN : 1 ≤ N)
    {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v) (hcard : V.card = N - 1)
    {chains : Finset NatDoublingChain} (hpart : IsNatDoublingPartition V chains)
    (hchains : chains.card ≤ N / 13) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / (N : ℝ) < d ((v : ℝ) * t) := by
  have hmeas := doubling_chains_int_measure hN hpos hcard hpart hchains
  have hne : (clearSet V (N : ℝ)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    unfold clearMeasure at hmeas
    rw [hempty, measure_empty, ENNReal.toReal_zero] at hmeas
    norm_num at hmeas
  obtain ⟨t, ht⟩ := hne
  exact ⟨t, ht.2⟩

end DoublingChainsN13
