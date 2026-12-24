import Fibre
open Set Filter Topology Module
noncomputable section
namespace FixedCore
variable {r : ℕ}

theorem deriv_nonempty {s : Set ℝ} {j : ℕ} {y : ℝ} (h : y ∈ deriv s j) : s.Nonempty := by
  by_contra! hn
  have : y ≤ y-1 := deriv_bound (by simp [hn]) j h
  linarith

theorem pos_time (C : Core) (v : Fin r → ℕ) (hv : Valid C v) :
    ∃ t e : ℝ, 0 < e ∧ Good C (t • vec v) e := by
  let B := C.speeds ∪ Finset.univ.image v
  have hpos : ∀ i ∈ B, (1:ℝ) ≤ (i:ℝ) := by
    intro i hi
    have h : 1 ≤ i := by
      rcases Finset.mem_union.mp hi with ht|ht
      · exact C.pos _ ht
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
        exact (hv.2 j).1
    exact_mod_cast h
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ B, t ≤ d (i*t) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hc : Continuous (fun t : ℝ => (i:ℝ)*t) := continuous_const.mul continuous_id
    have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), (i:ℝ)*t < 1/2 :=
      (hc.continuousAt.tendsto.eventually (eventually_lt_nhds
        (by norm_num : (i:ℝ)*0 < 1/2))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hl,self_mem_nhdsWithin] with t ht ht'
    have h := mul_le_mul_of_nonneg_right (hpos i hi) (show 0 < t from ht').le
    exact d_lower (by linarith) (by linarith)
  obtain ⟨t,ht,ht'⟩ := (ev.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨t,t,ht',?_,fun i => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,vec,mul_one,f]
    exact (Finset.le_inf'_iff _ _).mpr fun i hi => ht i (Finset.mem_union_left _ hi)
  · simpa only [Pi.smul_apply,smul_eq_mul,vec,mul_comm] using
      ht (v i) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem one_plane (C : Core) {a : Fin r → ℤ} (ha : 0 < size1 a)
    {p : Fin r → ℤ} (hp : ∑ i, a i * p i = 1) (K : ℤ) (V : Sub r)
    (hV : ∀ u, u ∈ V ↔ onPlane a K u) {j : ℕ} {y : ℝ}
    (hy : y ∈ deriv (S C V) j) (dim : finrank ℝ V ≤ j+1) : One C y := by
  obtain ⟨z,hz⟩ := envelope_opt C K (size1 a)
  have hu : y ≤ z := by
    refine deriv_bound ?_ j hy
    rintro w ⟨v,_,hv,⟨t,ht⟩,_⟩
    exact (fibre_upper ha ((hV _).mp (V.smul_mem t hv)) ht).trans (hz.1 _)
  have hl : z ≤ y := by
    obtain ⟨t,ht⟩ := hz.2
    obtain ⟨x,hx,hg⟩ := fibre_lower C ha hp K t
    exact ht.trans (saturated C V hy dim ((hV _).mpr hx) hg)
  have he := le_antisymm hl hu
  subst z
  by_cases hlarge : 2 ≤ size1 a
  · exact G1 C K (size1 a) hlarge y hz
  have h1 : size1 a = 1 := by omega
  have hf (t : ℝ) : psi K (size1 a) t = d (K.natAbs*t) := by
    rw [h1]
    unfold psi
    have hh := err_mid (K*t)
    rw [err_abs] at hh
    rw [show (K.natAbs:ℝ) = |(K:ℝ)| by simp]
    rcases le_total 0 (K:ℝ) with hk|hk
    · rw [abs_of_nonneg hk]
      norm_num; linarith
    · rw [abs_of_nonpos hk,neg_mul,d_neg]
      norm_num; linarith
  simp_rw [hf] at hz
  by_cases hmem : K.natAbs ∈ C.speeds
  · simp_rw [min_eq_left (f_le C _ hmem)] at hz
    exact pad C hz
  have hpos : 0 < K.natAbs := by
    by_contra! h0
    obtain ⟨w,v,hv,hv',_⟩ := deriv_nonempty hy
    obtain ⟨t,e,he,hg⟩ := pos_time C v hv
    have hp' := saturated C V hy dim (V.smul_mem t hv') hg
    obtain ⟨u,hu'⟩ := hz.2
    have hb := (le_min_iff.mp hu').2
    rw [Nat.eq_zero_of_le_zero h0] at hb
    simp [d] at hb
    linarith
  exact ⟨_,⟨hpos,hmem⟩,hz⟩

theorem upper (C : Core) (r : ℕ) {y : ℝ}
    (hy : y ∈ deriv (spectrum C (r+1)) r) : One C y := by
  obtain ⟨z,hz⟩ := exists_opt (f_cont C) (f_period C)
  have hu : y ≤ z := by
    refine deriv_bound ?_ r hy
    rintro w ⟨v,_,_,⟨t,ht⟩,_⟩
    exact ht.1.trans (hz.1 _)
  rcases hu.eq_or_lt with h|h
  · rw [h]; exact pad C hz
  obtain ⟨t,ht⟩ := hz.2
  let x : Space (r+1) := fun i => match i with
    | none => t
    | some _ => 1/2
  have hx : Good C x z := by
    refine ⟨ht, fun i => ?_⟩
    change z ≤ d (1/2)
    exact d_lower (ht.trans (f_half C _)) (by linarith [f_half C t])
  obtain ⟨m,hm,hmy⟩ := slice C ⊤ hy (Submodule.mem_top (x := x)) hx h
  rw [top_inf_eq] at hmy
  obtain ⟨_,v,_,hv,_⟩ := deriv_nonempty hmy
  obtain ⟨a,K,ha,⟨p,hp⟩,hker⟩ := normalize hm (v := v) hv
  apply one_plane C ha hp K (LinearMap.ker (row m)) hker hmy
  have hlt : LinearMap.ker (row m) < ⊤ := lt_of_le_not_ge le_top
    (fun hl => hm (hl (Submodule.mem_top (x := x))))
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top, finrank_pi, Fintype.card_option,Fintype.card_fin] at hd
  exact Nat.le_of_lt_succ hd

#print axioms upper
end FixedCore
