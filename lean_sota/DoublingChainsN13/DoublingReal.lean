import DoublingInt
import Mathlib.Data.Fintype.Pigeonhole

open Filter Topology Set MeasureTheory
open scoped BigOperators

namespace DoublingChainsN13

/-! ## Elementary Pigeonhole Extension to Arbitrary Positive Real Speeds -/

private theorem volume_real_strip_le {a ε : ℝ} (hε : 0 ≤ ε) :
    volume.real ({u ∈ Ico (0 : ℝ) 1 | a < d u ∧ d u ≤ a + ε}) ≤ 2 * ε := by
  have hsub : {u ∈ Ico (0 : ℝ) 1 | a < d u ∧ d u ≤ a + ε} ⊆
      Icc a (a + ε) ∪ Icc (1 - a - ε) (1 - a) := by
    intro u ⟨⟨hu0, hu1⟩, ha_lt, hle⟩
    have hdu : d u = min u (1 - u) := by
      rw [d_fract, Int.fract_eq_self.mpr ⟨hu0, hu1⟩]
    rw [hdu] at ha_lt hle
    rcases le_total u (1 - u) with hhalf | hhalf
    · rw [min_eq_left hhalf] at ha_lt hle
      left; exact ⟨ha_lt.le, hle⟩
    · rw [min_eq_right hhalf] at ha_lt hle
      right; exact ⟨by linarith, by linarith⟩
  have hne : volume (Icc a (a + ε) ∪ Icc (1 - a - ε) (1 - a)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    simp [Real.volume_Icc]
  calc volume.real ({u ∈ Ico (0 : ℝ) 1 | a < d u ∧ d u ≤ a + ε})
      ≤ volume.real (Icc a (a + ε) ∪ Icc (1 - a - ε) (1 - a)) :=
          MeasureTheory.measureReal_mono hsub hne
    _ ≤ volume.real (Icc a (a + ε)) + volume.real (Icc (1 - a - ε) (1 - a)) :=
          MeasureTheory.measureReal_union_le (μ := volume) _ _
    _ = 2 * ε := by
          simp only [Measure.real, Real.volume_Icc]
          rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
          ring

/-- **Main Real Speeds Theorem:**
    Any set `V` of `k = N - 1` distinct positive real speeds partitioned into at most `⌊N / 13⌋`
    doubling chains admits a real time `t` clearing strictly above `1 / N`:
    `∀ v ∈ V, 1 / N < d (v * t)`. -/
theorem doubling_chains_real_exists {N : ℕ} (hN : 1 ≤ N)
    {V : Finset ℝ} (hpos : ∀ v ∈ V, 0 < v) (hcard : V.card = N - 1)
    {chains : Finset RealDoublingChain} (hpart : IsRealDoublingPartition V chains)
    (hchains : chains.card ≤ N / 13) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / (N : ℝ) < d (v * t) := by
  classical
  by_cases hN1 : N = 1
  · subst hN1
    have hV0 : V = ∅ := Finset.card_eq_zero.mp hcard
    subst hV0
    exact ⟨0, by simp⟩
  · -- N ≥ 13 since V is nonempty
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    have hchains_pos : 1 ≤ chains.card := by
      obtain ⟨v, hv⟩ := hVne
      rcases Finset.mem_biUnion.mp (hpart.2.1 hv) with ⟨ch, hch, _⟩
      exact Finset.card_pos.mpr ⟨ch, hch⟩
    have hN13 : 13 ≤ N := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let k : ℕ := V.card
    let Q : ℕ := 1250 * k + 1
    have hQ_pos : 0 < Q := by omega
    have hQ_ge5 : 5 ≤ Q := by dsimp only [Q, k]; omega
    have hQR_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    let ε : ℝ := 1 / (Q : ℝ)
    have hε_pos : 0 < ε := by positivity
    have h2kε : 2 * (k : ℝ) * ε < 1 / 625 := by
      dsimp only [ε, Q]
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 625)]
      push_cast; linarith
    have h3ε : 3 * ε < 1 := by
      dsimp only [ε]
      rw [mul_one_div, div_lt_one hQR_pos]
      have : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge5
      linarith
    have hhalf : 1 / (N : ℝ) + ε < 1 / 2 := by
      have hN_ge : (13 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN13
      have h1N : 1 / (N : ℝ) ≤ 1 / 13 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge
      have hQ5 : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge5
      have hε5 : ε ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ5
      linarith
    -- Choose positive integer B with B * v > 2 and |B * v - B * w| > 2
    let B₁ : ℕ := V.sup (fun v => ⌈2 / v⌉₊ + 1)
    let B₂ : ℕ := ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).sup (fun p => ⌈2 / |p.1 - p.2|⌉₊ + 1)
    let B : ℕ := max 1 (max B₁ B₂)
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 _)
    have hBv_gt2 : ∀ v ∈ V, 2 < (B : ℝ) * v := by
      intro v hv
      have hv_pos : 0 < v := hpos v hv
      have hle : ⌈2 / v⌉₊ + 1 ≤ B :=
        (Finset.le_sup (f := fun v => ⌈2 / v⌉₊ + 1) hv).trans
          ((le_max_left B₁ B₂).trans (le_max_right 1 _))
      have hlt : 2 / v < (B : ℝ) := by
        have h1 : 2 / v ≤ (⌈2 / v⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 / v⌉₊ : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hle
        linarith
      exact (div_lt_iff₀ hv_pos).mp hlt
    have hBsep_gt2 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 2 < |(B : ℝ) * v - (B : ℝ) * w| := by
      intro v hv w hw hne
      have hd_pos : 0 < |v - w| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hmem : (v, w) ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hne⟩
      have hle : ⌈2 / |v - w|⌉₊ + 1 ≤ B :=
        (Finset.le_sup (f := fun p : ℝ × ℝ => ⌈2 / |p.1 - p.2|⌉₊ + 1) hmem).trans
          ((le_max_right B₁ B₂).trans (le_max_right 1 _))
      have hlt : 2 / |v - w| < (B : ℝ) := by
        have h1 : 2 / |v - w| ≤ (⌈2 / |v - w|⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 / |v - w|⌉₊ : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hle
        linarith
      have hmul : 2 < (B : ℝ) * |v - w| := (div_lt_iff₀ hd_pos).mp hlt
      have heq : |(B : ℝ) * v - (B : ℝ) * w| = (B : ℝ) * |v - w| := by
        rw [← mul_sub, abs_mul, abs_of_pos (Nat.cast_pos.mpr hB_pos)]
      linarith
    -- Pigeonhole on {0, ..., Q^k} → (V → Fin Q)
    let box : Fin (Q ^ k + 1) → ({v : ℝ // v ∈ V} → Fin Q) := fun j v =>
      ⟨⌊(Q : ℝ) * Int.fract ((j.1 : ℝ) * (B : ℝ) * v.1)⌋.toNat, by
        have hfr0 : 0 ≤ Int.fract ((j.1 : ℝ) * (B : ℝ) * v.1) := Int.fract_nonneg _
        have hfr1 : Int.fract ((j.1 : ℝ) * (B : ℝ) * v.1) < 1 := Int.fract_lt_one _
        have hfl_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((j.1 : ℝ) * (B : ℝ) * v.1)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hQR_pos.le hfr0)
        have hfl_lt : ⌊(Q : ℝ) * Int.fract ((j.1 : ℝ) * (B : ℝ) * v.1)⌋ < (Q : ℤ) := by
          rw [Int.floor_lt]
          calc (Q : ℝ) * Int.fract ((j.1 : ℝ) * (B : ℝ) * v.1) < (Q : ℝ) * 1 := by gcongr
            _ = ((Q : ℤ) : ℝ) := by simp
        omega⟩
    have hcard_lt : Fintype.card ({v : ℝ // v ∈ V} → Fin Q) < Fintype.card (Fin (Q ^ k + 1)) := by
      simp [k]
    obtain ⟨i₁, i₂, hine, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
    -- Order j₁ < j₂
    obtain ⟨j₁, j₂, hj_lt, hbox_j⟩ : ∃ j₁ j₂ : Fin (Q ^ k + 1), j₁.1 < j₂.1 ∧ box j₁ = box j₂ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hine) with h | h
      · exact ⟨i₁, i₂, h, hbox_eq⟩
      · exact ⟨i₂, i₁, h, hbox_eq.symm⟩
    -- Define T = (j₂ - j₁) * B and integer approximations n_v
    let T : ℕ := (j₂.1 - j₁.1) * B
    have hT_ge_B : B ≤ T := by
      dsimp only [T]
      exact Nat.le_mul_of_pos_left B (by omega)
    have hT_pos : 0 < T := lt_of_lt_of_le hB_pos hT_ge_B
    let nInt : ℝ → ℤ := fun v => ⌊(j₂.1 : ℝ) * (B : ℝ) * v⌋ - ⌊(j₁.1 : ℝ) * (B : ℝ) * v⌋
    let nNat : ℝ → ℕ := fun v => (nInt v).toNat
    have happrox_int : ∀ v ∈ V, |(T : ℝ) * v - (nInt v : ℝ)| < ε := by
      intro v hv
      have hTv : (T : ℝ) * v = (j₂.1 : ℝ) * (B : ℝ) * v - (j₁.1 : ℝ) * (B : ℝ) * v := by
        dsimp only [T]
        rw [Nat.cast_mul, Nat.cast_sub hj_lt.le]; ring
      have hdiff : (T : ℝ) * v - (nInt v : ℝ) =
          Int.fract ((j₂.1 : ℝ) * (B : ℝ) * v) - Int.fract ((j₁.1 : ℝ) * (B : ℝ) * v) := by
        dsimp only [nInt]; rw [hTv, Int.cast_sub, Int.fract, Int.fract]; ring
      rw [hdiff]
      have hbox_v : (box j₁ ⟨v, hv⟩).1 = (box j₂ ⟨v, hv⟩).1 := congrArg (fun f => (f ⟨v, hv⟩).1) hbox_j
      dsimp only [box] at hbox_v
      have hfl1_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((j₁.1 : ℝ) * (B : ℝ) * v)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hQR_pos.le (Int.fract_nonneg _))
      have hfl2_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((j₂.1 : ℝ) * (B : ℝ) * v)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hQR_pos.le (Int.fract_nonneg _))
      have hfl_eq : ⌊(Q : ℝ) * Int.fract ((j₁.1 : ℝ) * (B : ℝ) * v)⌋ =
          ⌊(Q : ℝ) * Int.fract ((j₂.1 : ℝ) * (B : ℝ) * v)⌋ := by omega
      set q₀ := ⌊(Q : ℝ) * Int.fract ((j₁.1 : ℝ) * (B : ℝ) * v)⌋
      have h1lo : (q₀ : ℝ) ≤ (Q : ℝ) * Int.fract ((j₁.1 : ℝ) * (B : ℝ) * v) := Int.floor_le _
      have h1hi : (Q : ℝ) * Int.fract ((j₁.1 : ℝ) * (B : ℝ) * v) < (q₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2lo : (q₀ : ℝ) ≤ (Q : ℝ) * Int.fract ((j₂.1 : ℝ) * (B : ℝ) * v) := by
        rw [hfl_eq]; exact Int.floor_le _
      have h2hi : (Q : ℝ) * Int.fract ((j₂.1 : ℝ) * (B : ℝ) * v) < (q₀ : ℝ) + 1 := by
        rw [hfl_eq]; exact Int.lt_floor_add_one _
      have hQdiff : |(Q : ℝ) * (Int.fract ((j₂.1 : ℝ) * (B : ℝ) * v) -
          Int.fract ((j₁.1 : ℝ) * (B : ℝ) * v))| < 1 := by
        rw [mul_sub, abs_lt]; constructor <;> linarith
      rw [abs_mul, abs_of_pos hQR_pos] at hQdiff
      dsimp only [ε]
      rwa [lt_div_iff₀' hQR_pos]
    have hnNat_eq : ∀ v ∈ V, ((nNat v : ℕ) : ℝ) = (nInt v : ℝ) ∧ 0 < nNat v := by
      intro v hv
      have hTv_gt2 : 2 < (T : ℝ) * v := by
        have hTB : (B : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_B
        calc (2 : ℝ) < (B : ℝ) * v := hBv_gt2 v hv
          _ ≤ (T : ℝ) * v := mul_le_mul_of_nonneg_right hTB (hpos v hv).le
      have happrox := happrox_int v hv
      have hgt1 : (1 : ℝ) < (nInt v : ℝ) := by
        have := (abs_lt.mp happrox).2
        linarith
      have hposZ : (1 : ℤ) < nInt v := by exact_mod_cast hgt1
      have hto : ((nNat v : ℕ) : ℤ) = nInt v := Int.toNat_of_nonneg (by omega)
      exact ⟨by exact_mod_cast hto, by dsimp only [nNat]; omega⟩
    have happrox : ∀ v ∈ V, |(T : ℝ) * v - (nNat v : ℝ)| < ε := by
      intro v hv
      rw [(hnNat_eq v hv).1]
      exact happrox_int v hv
    have hnNat_inj : Set.InjOn nNat V := by
      intro v hv w hw heq
      by_contra hne
      have hsep : 2 < |(T : ℝ) * v - (T : ℝ) * w| := by
        have hTB : (B : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_B
        have h1 : |(B : ℝ) * v - (B : ℝ) * w| = (B : ℝ) * |v - w| := by
          rw [← mul_sub, abs_mul, abs_of_pos (Nat.cast_pos.mpr hB_pos)]
        have h2 : |(T : ℝ) * v - (T : ℝ) * w| = (T : ℝ) * |v - w| := by
          rw [← mul_sub, abs_mul, abs_of_pos (Nat.cast_pos.mpr hT_pos)]
        have h3 := hBsep_gt2 v hv w hw hne
        have h4 : (B : ℝ) * |v - w| ≤ (T : ℝ) * |v - w| :=
          mul_le_mul_of_nonneg_right hTB (abs_nonneg _)
        linarith
      have h1 := happrox v hv
      have h2 := happrox w hw
      have h0 : (nNat v : ℝ) = (nNat w : ℝ) := by exact_mod_cast heq
      have htri : |(T : ℝ) * v - (T : ℝ) * w| ≤
          |(T : ℝ) * v - (nNat v : ℝ)| + |(T : ℝ) * w - (nNat w : ℝ)| := by
        have hs : (T : ℝ) * v - (T : ℝ) * w =
            ((T : ℝ) * v - (nNat v : ℝ)) - ((T : ℝ) * w - (nNat w : ℝ)) := by rw [h0]; ring
        rw [hs]; exact abs_sub _ _
      linarith
    have hnNat_double : ∀ v ∈ V, ∀ w ∈ V, w = 2 * v → nNat w = 2 * nNat v := by
      intro v hv w hw h2
      have h1 := happrox v hv
      have h2a := happrox w hw
      have hdiff : |(nNat w : ℝ) - 2 * (nNat v : ℝ)| < 1 := by
        have hs : (nNat w : ℝ) - 2 * (nNat v : ℝ) =
            -((T : ℝ) * w - (nNat w : ℝ)) + 2 * ((T : ℝ) * v - (nNat v : ℝ)) := by
          rw [h2]; ring
        have htri : |(nNat w : ℝ) - 2 * (nNat v : ℝ)| ≤
            |(T : ℝ) * w - (nNat w : ℝ)| + 2 * |(T : ℝ) * v - (nNat v : ℝ)| := by
          rw [hs]
          calc |-((T : ℝ) * w - (nNat w : ℝ)) + 2 * ((T : ℝ) * v - (nNat v : ℝ))|
              ≤ |-((T : ℝ) * w - (nNat w : ℝ))| + |2 * ((T : ℝ) * v - (nNat v : ℝ))| := abs_add_le _ _
            _ = |(T : ℝ) * w - (nNat w : ℝ)| + 2 * |(T : ℝ) * v - (nNat v : ℝ)| := by
                rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h1R : (-1 : ℝ) < (((nNat w : ℤ) - 2 * (nNat v : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith [(abs_lt.mp hdiff).1]
      have h2R : (((nNat w : ℤ) - 2 * (nNat v : ℤ) : ℤ) : ℝ) < 1 := by
        push_cast; linarith [(abs_lt.mp hdiff).2]
      have h1Z : (-1 : ℤ) < (nNat w : ℤ) - 2 * (nNat v : ℤ) := by exact_mod_cast h1R
      have h2Z : (nNat w : ℤ) - 2 * (nNat v : ℤ) < 1 := by exact_mod_cast h2R
      omega
    -- Build integer set V_int and integer chains chains_int
    let V_int : Finset ℕ := V.image nNat
    have hV_int_pos : ∀ n ∈ V_int, 0 < n := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩
      exact (hnNat_eq v hv).2
    have hV_int_card : V_int.card = N - 1 := by
      rw [Finset.card_image_of_injOn hnNat_inj, hcard]
    have hchain_head_mem : ∀ ch ∈ chains, ch.head ∈ V := by
      intro ch hch
      apply hpart.1 ch hch
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ch.len_pos, by simp⟩
    let mkChain : {ch : RealDoublingChain // ch ∈ chains} → NatDoublingChain := fun ⟨ch, hch⟩ =>
      ⟨nNat ch.head, ch.len, (hnNat_eq ch.head (hchain_head_mem ch hch)).2, ch.len_pos⟩
    let chains_int : Finset NatDoublingChain := chains.attach.image mkChain
    have hchain_image : ∀ (ch : RealDoublingChain) (hch : ch ∈ chains),
        (mkChain ⟨ch, hch⟩).toFinset = ch.toFinset.image nNat := by
      intro ch hch
      have hpow : ∀ j < ch.len, nNat (ch.head * (2 : ℝ) ^ j) = nNat ch.head * 2 ^ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ m ih =>
          have hm_mem : ch.head * (2 : ℝ) ^ m ∈ V :=
            hpart.1 ch hch (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
          have hm1_mem : ch.head * (2 : ℝ) ^ (m + 1) ∈ V :=
            hpart.1 ch hch (Finset.mem_image.mpr ⟨m + 1, Finset.mem_range.mpr hj, rfl⟩)
          have h2 : ch.head * (2 : ℝ) ^ (m + 1) = 2 * (ch.head * (2 : ℝ) ^ m) := by
            rw [pow_succ]; ring
          rw [hnNat_double _ hm_mem _ hm1_mem h2, ih (by omega), pow_succ]
          ring
      ext n
      simp only [NatDoublingChain.toFinset, RealDoublingChain.toFinset, mkChain,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨ch.head * (2 : ℝ) ^ j, ⟨j, hj, rfl⟩, hpow j hj⟩
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨j, hj, (hpow j hj).symm⟩
    have hpart_int : IsNatDoublingPartition V_int chains_int := by
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_image.mp hc with ⟨⟨ch, hch⟩, _, rfl⟩
        rw [hchain_image ch hch]
        exact Finset.image_subset_image (hpart.1 ch hch)
      · intro n hn
        rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩
        rcases Finset.mem_biUnion.mp (hpart.2.1 hv) with ⟨ch, hch, hvch⟩
        refine Finset.mem_biUnion.mpr ⟨mkChain ⟨ch, hch⟩,
          Finset.mem_image.mpr ⟨⟨ch, hch⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        rw [hchain_image ch hch]
        exact Finset.mem_image_of_mem _ hvch
      · intro c₁ hc₁ c₂ hc₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₁) with ⟨⟨ch₁, hch₁⟩, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₂) with ⟨⟨ch₂, hch₂⟩, _, rfl⟩
        have hch_ne : ch₁ ≠ ch₂ := fun h => hne (by subst h; rfl)
        have hdisj := hpart.2.2 (Finset.mem_coe.mpr hch₁) (Finset.mem_coe.mpr hch₂) hch_ne
        rw [Function.onFun, hchain_image ch₁ hch₁, hchain_image ch₂ hch₂, Finset.disjoint_left]
        intro n hn1 hn2
        rcases Finset.mem_image.mp hn1 with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hn2 with ⟨v₂, hv₂, hv_eq⟩
        have heq : v₁ = v₂ := hnNat_inj (hpart.1 ch₁ hch₁ hv₁) (hpart.1 ch₂ hch₂ hv₂) hv_eq.symm
        subst heq
        exact Finset.disjoint_left.mp hdisj hv₁ hv₂
    have hchains_int_card : chains_int.card ≤ N / 13 := by
      calc chains_int.card ≤ chains.attach.card := Finset.card_image_le
        _ = chains.card := Finset.card_attach
        _ ≤ N / 13 := hchains
    -- Apply the Integer Speeds Theorem to V_int!
    have hmeas_int : (1 : ℝ) / 625 < clearMeasure V_int (N : ℝ) :=
      doubling_chains_int_measure hN hV_int_pos hV_int_card hpart_int hchains_int_card
    -- Discard the boundary strips 1/N < d(n_v * t) ≤ 1/N + ε
    let strip : ℝ → Set ℝ := fun v =>
      {t ∈ Ico (0 : ℝ) 1 | 1 / (N : ℝ) < d ((nNat v : ℝ) * t) ∧
        d ((nNat v : ℝ) * t) ≤ 1 / (N : ℝ) + ε}
    have hstrip_meas : ∀ v ∈ V, volume.real (strip v) ≤ 2 * ε := by
      intro v hv
      let A : Set ℝ := {u : ℝ | 1 / (N : ℝ) < d u} ∩ {u : ℝ | d u ≤ 1 / (N : ℝ) + ε}
      have hA : MeasurableSet A :=
        (measurableSet_lt measurable_const d_measurable).inter
          (measurableSet_le d_measurable measurable_const)
      have hper : ∀ x, x + 1 ∈ A ↔ x ∈ A := by
        intro x; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, d_periodic x]
      have hvol := volume_preimage_nat_mul_Ico hA hper (hnNat_eq v hv).2
      have heq1 : strip v = {t ∈ Ico (0 : ℝ) 1 | ((nNat v : ℕ) : ℝ) * t ∈ A} := by
        ext t; simp [strip, A]
      have heq2 : A ∩ Ico (0 : ℝ) 1 = {u ∈ Ico (0 : ℝ) 1 | 1 / (N : ℝ) < d u ∧ d u ≤ 1 / (N : ℝ) + ε} := by
        ext u; simp [A, and_comm]
      rw [Measure.real, heq1, hvol, heq2]
      exact volume_real_strip_le hε_pos.le
    have hunion_lt : volume.real (⋃ v ∈ V, strip v) < clearMeasure V_int (N : ℝ) := by
      have h1 : volume.real (⋃ v ∈ V, strip v) ≤ ∑ v ∈ V, volume.real (strip v) :=
        MeasureTheory.measureReal_biUnion_finset_le V strip
      have h2 : ∑ v ∈ V, volume.real (strip v) ≤ (k : ℝ) * (2 * ε) := by
        calc ∑ v ∈ V, volume.real (strip v)
            ≤ ∑ _v ∈ V, (2 * ε) := Finset.sum_le_sum hstrip_meas
          _ = (k : ℝ) * (2 * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    -- Therefore clearSet V_int N \ (⋃ v ∈ V, strip v) is nonempty!
    have hex_t0 : ∃ t₀, t₀ ∈ clearSet V_int (N : ℝ) ∧ t₀ ∉ ⋃ v ∈ V, strip v := by
      by_contra hall
      push Not at hall
      have hsub : clearSet V_int (N : ℝ) ⊆ ⋃ v ∈ V, strip v := fun t ht => hall t ht
      have hne_top : volume (⋃ v ∈ V, strip v) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (by simp [Real.volume_Ico] : volume (Ico (0 : ℝ) 1) ≠ ⊤) (measure_mono ?_)
        intro t ht
        simp only [Set.mem_iUnion] at ht
        rcases ht with ⟨_, _, ht_s⟩
        exact ht_s.1
      have hle := MeasureTheory.measureReal_mono hsub hne_top
      change clearMeasure V_int (N : ℝ) ≤ volume.real (⋃ v ∈ V, strip v) at hle
      linarith
    obtain ⟨t₀, ht₀_clr, ht₀_not⟩ := hex_t0
    -- Physical time t = T * t₀ clears every real speed v ∈ V strictly above 1 / N!
    refine ⟨(T : ℝ) * t₀, fun v hv => ?_⟩
    have hn_mem : nNat v ∈ V_int := Finset.mem_image_of_mem nNat hv
    have hgt_N : 1 / (N : ℝ) < d ((nNat v : ℝ) * t₀) := ht₀_clr.2 (nNat v) hn_mem
    have hgt_Nε : 1 / (N : ℝ) + ε < d ((nNat v : ℝ) * t₀) := by
      by_contra hle; push Not at hle
      apply ht₀_not
      exact Set.mem_biUnion hv ⟨ht₀_clr.1, hgt_N, hle⟩
    have hpert : |d (v * ((T : ℝ) * t₀)) - d ((nNat v : ℝ) * t₀)| < ε := by
      have h1 : |d (v * ((T : ℝ) * t₀)) - d ((nNat v : ℝ) * t₀)| ≤
          d (((T : ℝ) * v - (nNat v : ℝ)) * t₀) := by
        have hs : v * ((T : ℝ) * t₀) - (nNat v : ℝ) * t₀ = ((T : ℝ) * v - (nNat v : ℝ)) * t₀ := by ring
        rw [← hs]; exact d_sub_le _ _
      have h2 : d (((T : ℝ) * v - (nNat v : ℝ)) * t₀) ≤ |((T : ℝ) * v - (nNat v : ℝ)) * t₀| :=
        d_le_abs _
      have h3 : |((T : ℝ) * v - (nNat v : ℝ)) * t₀| < ε := by
        rw [abs_mul, abs_of_nonneg ht₀_clr.1.1]
        calc |(T : ℝ) * v - (nNat v : ℝ)| * t₀
            ≤ |(T : ℝ) * v - (nNat v : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left ht₀_clr.1.2.le (abs_nonneg _)
          _ = |(T : ℝ) * v - (nNat v : ℝ)| := mul_one _
          _ < ε := happrox v hv
      linarith
    have hlow := (abs_lt.mp hpert).1
    linarith

end DoublingChainsN13
