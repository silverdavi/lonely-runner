import Exception
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter

theorem d_natAbs (n : ℤ) (t : ℝ) : d (n.natAbs*t) = d (n*t) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  rcases le_total 0 (n:ℝ) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mul,d_neg]

theorem integer_pair (C : Core) (a b : ℤ) {y t : ℝ} (hy : 0 < y)
    (hc : y ≤ f C t) (ha : y ≤ d (a*t)) (hb : y ≤ d (b*t))
    (bad : ∀ x, y < f C x → y < d (a*x) → y < d (b*x) → False) :
    y ∈ spectrum C 2 := by
  let s := ({a.natAbs,b.natAbs} : Finset ℕ) \ C.speeds
  have card : s.card ≤ 2 := by
    apply le_trans (Finset.card_le_card (Finset.sdiff_subset : s ⊆ {a.natAbs,b.natAbs}))
    by_cases eq : a.natAbs=b.natAbs
    · simp [eq]
    · simp [eq]
  have hit (n : ℕ) (h : n ∈ ({a.natAbs,b.natAbs} : Finset ℕ)) : y ≤ d (n*t) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · rwa [d_natAbs]
    · rwa [d_natAbs]
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let w := fun i : Fin s.card => (e i).val
  have hw (i : Fin s.card) : w i ∈ s := (e i).property
  apply Window.spectrum_mono C card
  refine ⟨w,⟨Subtype.val_injective.comp e.injective,?_⟩,Submodule.mem_top,⟨t,?_⟩,?_⟩
  · intro i
    have h := Finset.mem_sdiff.mp (hw i)
    refine ⟨?_,h.2⟩
    have h' := hit (w i) h.1
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at h'
    simp [d] at h'
    linarith
  · simp only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one]
    exact ⟨hc, fun i => by rw [mul_comm]; exact hit _ (Finset.mem_sdiff.mp (hw i)).1⟩
  · intro x z hz
    simp only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one] at hz
    have all (n : ℕ) (hn : n ∈ ({a.natAbs,b.natAbs} : Finset ℕ)) : z ≤ d (n*x) := by
      by_cases h : n ∈ C.speeds
      · exact hz.1.trans (f_le _ _ h)
      · have hs : n ∈ s := Finset.mem_sdiff.mpr ⟨hn,h⟩
        simpa [w,mul_comm] using hz.2 (e.symm ⟨n,hs⟩)
    by_contra! h
    apply bad _ (h.trans_le hz.1)
    · rw [← d_natAbs]; exact h.trans_le (all _ (by simp))
    · rw [← d_natAbs]; exact h.trans_le (all _ (by simp))

theorem band {z x : ℝ} (h : z ≤ d x) {k : ℤ}
    (lo : (k:ℝ)-z < x) (hi : x < k+1+z) :
    k+z ≤ x ∧ x ≤ k+1-z := by
  rw [d_fract,le_min_iff] at h
  unfold Int.fract at h
  rcases lt_trichotomy ⌊x⌋ k with a|a|a
  · have : (⌊x⌋:ℝ)+1 ≤ k := by exact_mod_cast (show ⌊x⌋+1 ≤ k by omega)
    exfalso; linarith
  · rw [a] at h; constructor <;> linarith
  · have : (k:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast (show k+1 ≤ ⌊x⌋ by omega)
    exfalso; linarith

theorem d_strict {x y : ℝ} (hl : y < x) (hu : x < 1-y) : y < d x :=
  (lt_min hl (show y < 1-x by linarith)).trans_le
    (d_lower (min_le_left _ _) (by linarith [min_le_right x (1-x)]))

theorem quarter_triple (x : ℝ) (h : 1/4 < d x) (h2 : 1/4 < d (2*x)) (h3 : 1/4 < d (3*x)) :
    False := by
  let z := x - (round x:ℝ)
  have hz : 1/4 < |z| := by rwa [d_eq] at h
  have hz' : |z| ≤ 1/2 := abs_sub_round x
  have eq (n : ℤ) : d (n*x) = d (n*|z|) := by
    rw [show (n:ℝ)*x = n*z + ((n*round x:ℤ):ℝ) by unfold z; push_cast; ring,d_shift]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,d_neg]
  have ha := eq 2
  have hb := eq 3
  norm_num at ha hb
  rw [ha] at h2
  rw [hb] at h3
  have dd (u : ℝ) : d u ≤ |u-1| := by
    simpa [d_eq] using round_le u 1
  have hhi : 2*|z| < 3/4 := by
    by_contra! he
    have h4 : |2*|z|-1| ≤ 1/4 := abs_le.mpr (by constructor <;> linarith)
    linarith [dd (2*|z|)]
  have h4 : |3*|z|-1| ≤ 1/4 := abs_le.mpr (by constructor <;> linarith)
  linarith [dd (3*|z|)]

theorem endpoint (C : Core) {r j : ℕ}
    (hy : (1/4:ℝ) ∈ deriv (spectrum C r) j) :
    (1/4:ℝ) ∈ spectrum C 2 := by
  obtain ⟨z,hz,u,hu⟩ := exists_opt (f_cont C) (f_period C)
  have hi : 1/4 ≤ z := by
    apply deriv_bound _ j hy
    rintro w ⟨v,_,_,⟨t,ht⟩,_⟩
    exact ht.1.trans (by simpa [vec] using hz t)
  have hl : 1/4 ≤ f C |u| := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]; exact hi.trans hu
    · rw [abs_of_nonpos h,f_neg]; exact hi.trans hu
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (abs_nonneg u) (f_cont C).continuousOn
    (show (1/4:ℝ) ∈ Icc (f C 0) (f C |u|) from ⟨by rw [f_zero];norm_num,hl⟩)
  obtain ⟨c,hc,h⟩ := Finset.exists_mem_eq_inf' C.ne (fun v : ℕ => d (v*t))
  change f C t = d (c*t) at h
  have he : d (c*t) = 1/4 := h.symm.trans ht
  have good (n : ℤ) (hu : (n:ℝ) = 2 ∨ (n:ℝ) = 3) : 1/4 ≤ d (((n*c:ℤ):ℝ)*t) := by
    let z := c*t - (round (c*t):ℝ)
    have h' : |z| = 1/4 := (d_eq _).symm.trans he
    rw [show ((n*c:ℤ):ℝ)*t = n*z + ((n*round (c*t):ℤ):ℝ) by unfold z; push_cast;ring, d_shift]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h] at h'
      rw [h']; rcases hu with h|h <;> rw [h] <;> apply d_lower <;> norm_num
    · rw [abs_of_nonpos h] at h'
      rw [← d_neg,← mul_neg,h']; rcases hu with h|h <;> rw [h] <;> apply d_lower <;> norm_num
  apply integer_pair C _ _ (by norm_num) ht.ge (good 2 (by norm_num)) (good 3 (by norm_num))
  intro x h0 h2 h3
  push_cast at h2 h3
  rw [mul_assoc] at h2 h3
  exact quarter_triple _ (h0.trans_le (f_le C x hc)) h2 h3

#print axioms endpoint
end FixedCore.Quarter
