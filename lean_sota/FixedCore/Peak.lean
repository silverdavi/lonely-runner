import Base
open Filter Topology Set
noncomputable section
namespace FixedCore

theorem peak_side (C : Core) {t y : ℝ} (h : ∀ s, f C s ≤ y) (ht : y ≤ f C t) :
    ∃ v ∈ C.speeds, ∃ j : ℤ, v*t + y = j := by
  by_contra! bad
  have ev : ∀ᶠ s in 𝓝[>] t, ∀ v ∈ C.speeds, y < d (v*s) := by
    apply (eventually_all_finset _).mpr
    intro v hv
    have h₁ := ht.trans (f_le C t hv)
    rw [d_fract, le_min_iff] at h₁
    let j := ⌊(v:ℝ)*t⌋
    change y ≤ (v:ℝ)*t - j ∧ y ≤ 1 - ((v:ℝ)*t - j) at h₁
    have h₂ : (v:ℝ)*t - j < 1-y := by
      have h₃ := bad v hv (j+1)
      push_cast at h₃
      by_contra! hn
      exact h₃ (by linarith)
    have hc : Continuous (fun s : ℝ => (v:ℝ)*s-j) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have he : ∀ᶠ s in 𝓝[>] t, (v:ℝ)*s-j < 1-y :=
      (hc.continuousAt.tendsto.eventually (eventually_lt_nhds h₂)).filter_mono nhdsWithin_le_nhds
    filter_upwards [he, self_mem_nhdsWithin] with s hs hst
    have hlt := mul_lt_mul_of_pos_left (show t < s from hst)
      (show (0:ℝ) < v by exact_mod_cast C.pos v hv)
    rw [show (v:ℝ)*s = (v*s-j)+(j:ℝ) by ring, d_shift]
    let x := (v:ℝ)*s-j
    have hleft : y < x := by dsimp [x]; linarith
    have hright : y < 1-x := by dsimp [x]; linarith
    exact lt_of_lt_of_le (lt_min hleft hright) (d_lower (min_le_left _ _) (by linarith [min_le_right x (1-x)]))
  obtain ⟨s,hs⟩ := ev.exists
  exact (h s).not_gt ((Finset.lt_inf'_iff _).mpr hs)

theorem peak_denom (C : Core) {t y : ℝ} (h : ∀ s, f C s ≤ y) (ht : y ≤ f C t) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2*C.speeds.max' C.ne ∧ ∃ j : ℤ, q*t = (j:ℝ) := by
  obtain ⟨v,hv,j,hj⟩ := peak_side C h ht
  obtain ⟨w,hw,k,hk⟩ := peak_side C h (show y ≤ f C (-t) by rwa [f_neg])
  refine ⟨v+w, Nat.add_pos_left (C.pos v hv) _, ?_, j-k, ?_⟩
  · have h₁ := Finset.le_max' _ v hv
    have h₂ := Finset.le_max' _ w hw
    omega
  · push_cast
    linarith

theorem pad (C : Core) {y : ℝ} (h : IsOpt (f C) y) : One C y := by
  obtain ⟨t,ht⟩ := h.2
  obtain ⟨q,hq,_,j,hj⟩ := peak_denom C h.1 ht
  let v := C.speeds.max' C.ne
  have hv := Finset.max'_mem C.speeds C.ne
  refine ⟨v+q, ⟨by omega, fun hn => ?_⟩, fun s => (min_le_left _ _).trans (h.1 s), t, le_min ht ?_⟩
  · have := Finset.le_max' _ _ hn
    change v+q ≤ v at this
    omega
  · rw [Nat.cast_add, add_mul, hj, d_shift]
    exact ht.trans (f_le C t hv)
end FixedCore
