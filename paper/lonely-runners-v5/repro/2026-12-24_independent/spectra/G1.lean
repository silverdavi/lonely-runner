import Peak
open Filter Topology Set
noncomputable section
namespace FixedCore

def psi (K A : ℤ) (t : ℝ) := 1/2 - d (K*t - A/2) / (A:ℝ)

theorem touch (C : Core) {K A : ℤ} (hA : 2 ≤ A) {y : ℝ}
    (h : IsOpt (fun t => min (f C t) (psi K A t)) y) (hg : ∃ s, y < f C s) :
    ∃ t, f C t = y ∧ y ≤ psi K A t := by
  obtain ⟨s,hs⟩ := hg
  have hy : y < 1/2 := hs.trans_le (f_half C s)
  obtain ⟨t,ht⟩ := h.2
  obtain ⟨hf,hp⟩ := le_min_iff.mp ht
  rcases hf.eq_or_lt with he|hlt
  · exact ⟨t, he.symm, hp⟩
  have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
  have ha' : (0:ℝ) < A := by linarith
  by_cases hk : K = 0
  · have hp0 : 0 ≤ y := by
      have hx : d (K*0-A/2)/A ≤ 1/2 := (div_le_iff₀ ha').mpr (by linarith [d_le (K*0-A/2)])
      exact le_trans (le_min (f_zero C).ge (by unfold psi; linarith)) (h.1 0)
    obtain ⟨u,hu⟩ := intermediate_value_univ 0 s (f_cont C) (show y ∈ Icc _ _ from
      ⟨(f_zero C).trans_le hp0,hs.le⟩)
    exact ⟨u,hu,by simpa [psi,hk] using hp⟩
  let x := (K:ℝ)*t-A/2
  let j := round x
  let g := fun u : ℝ => t - u * (x-j) / K
  have cg : Continuous g := by unfold g; fun_prop
  have eg : ∀ᶠ u in 𝓝[>] (0:ℝ), y < f C (g u) := by
    have h0 : y < f C (g 0) := by simpa [g] using hlt
    exact ((f_cont C |>.comp cg).continuousAt.tendsto.eventually
      (eventually_gt_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,glo,ghi⟩ := (eg.and ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from
    self_mem_nhdsWithin).and ((eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      nhdsWithin_le_nhds))).exists
  have eq : psi K A t = y := le_antisymm ((min_le_iff.mp (h.1 t)).resolve_left hlt.not_ge) hp
  have le : psi K A (g u) ≤ y := (min_le_iff.mp (h.1 (g u))).resolve_left hu.not_ge
  have ek : (K:ℝ) ≠ 0 := by exact_mod_cast hk
  have hx : (K:ℝ)*g u - A/2 = (1-u)*(x-j) + (j:ℝ) := by
    unfold g x
    field_simp
    ring
  have hh : d (K*g u - A/2) ≤ (1-u)*d x := by
    rw [hx,d_shift,d_eq x]
    exact (d_le_abs _).trans (by rw [abs_mul,abs_of_pos (sub_pos.mpr ghi)])
  have hd : 0 < d x / (A:ℝ) := by change 1/2 - d x / (A:ℝ) = y at eq; linarith
  have hd' := (div_le_div_of_nonneg_right hh ha'.le)
  rw [mul_div_assoc] at hd'
  change 1/2 - d x / (A:ℝ) = y at eq
  unfold psi at le
  exfalso
  linarith [mul_pos glo hd]

theorem tile_pos {A : ℤ} (ha : 2 ≤ A) {η u : ℝ} (he : 0 < η) (hu : |u| ≤ A*η) :
    ∃ i : ℤ, 0 ≤ i ∧ i < A ∧ |(2*(i:ℝ)+1-A)*η-u| ≤ η := by
  let r := (u + A*η)/(2*η)
  have h0 : 0 ≤ r := div_nonneg (by linarith [(abs_le.mp hu).1]) (by positivity)
  have h1 : r ≤ A := (div_le_iff₀ (by positivity : 0 < 2*η)).mpr (by linarith [(abs_le.mp hu).2])
  let i := min ⌊r⌋ (A-1)
  have hi : 0 ≤ i := le_min (Int.floor_nonneg.mpr h0) (by omega)
  have hi' : i < A := by unfold i; omega
  have hl : (i:ℝ) ≤ r := le_trans (by exact_mod_cast min_le_left ⌊r⌋ (A-1)) (Int.floor_le r)
  have hr : r ≤ i+1 := by
    rcases le_total ⌊r⌋ (A-1) with le|le
    · simpa [i,min_eq_left le] using (Int.lt_floor_add_one r).le
    · simp only [i,min_eq_right le,Int.cast_sub,Int.cast_one]; linarith
  have l := (le_div_iff₀ (by positivity : 0 < 2*η)).mp hl
  have r' := (div_le_iff₀ (by positivity : 0 < 2*η)).mp hr
  exact ⟨i,hi,hi',abs_le.mpr (by constructor <;> linarith)⟩

def err (x : ℝ) := x - round x

theorem err_abs (x : ℝ) : |err x| = d x := (d_eq x).symm
theorem err_mid (x : ℝ) : |err (x-1/2)| = 1/2 - d x := by
  have h := d_flip (x-1/2)
  rw [show 1/2 + (x - 1/2) = x by ring] at h
  rw [err_abs]; linarith

theorem err_psi (K A : ℤ) (t : ℝ) :
    |err (K*t - (A+1)/2)| = 1/2 - d (K*t - A/2) := by
  rw [show K*t - ((A:ℝ)+1)/2 = (K*t - A/2) - 1/2 by ring, err_mid]

theorem tile {A : ℤ} (ha : 2 ≤ A) {η x z : ℝ} (he : 0 < η) (hx : |x| = η)
    (hz : 1/2 - A*η ≤ |z|) (hz' : |z| ≤ 1/2) :
    ∃ i : ℤ, 0 ≤ i ∧ i < A ∧ 1/2-η ≤ d ((2*(i:ℝ)+1-A)*x+z) := by
  suffices hh : ∀ u : ℝ, |u| ≤ A*η → ∃ i : ℤ, 0 ≤ i ∧ i < A ∧ |(2*(i:ℝ)+1-A)*x-u| ≤ η by
    rcases le_total 0 z with pos|neg
    · rw [abs_of_nonneg pos] at hz hz'
      obtain ⟨i,hi,hi',hb⟩ := hh (1/2-z) (by rw [abs_of_nonneg (by linarith : 0 ≤ 1/2-z)]; linarith)
      exact ⟨i,hi,hi',d_lower (by linarith [(abs_le.mp hb).1]) (by linarith [(abs_le.mp hb).2])⟩
    · rw [abs_of_nonpos neg] at hz hz'
      obtain ⟨i,hi,hi',hb⟩ := hh (-1/2-z) (by rw [abs_of_nonpos (by linarith : -1/2-z ≤ 0)]; linarith)
      refine ⟨i,hi,hi',?_⟩
      rw [← d_neg]
      exact d_lower (by linarith [(abs_le.mp hb).2]) (by linarith [(abs_le.mp hb).1])
  intro u hu
  rcases (abs_eq he.le).mp hx with h|h
  · rw [h]; exact tile_pos ha he hu
  · obtain ⟨i,hi,hi',hb⟩ := tile_pos ha he (show |-u| ≤ A*η by rwa [abs_neg])
    refine ⟨i,hi,hi',?_⟩
    rw [h,← abs_neg,show -((2*(i:ℝ)+1-A)* -η - u) = (2*(i:ℝ)+1-A)*η - -u by ring]
    exact hb

theorem d_realizer (K A i : ℤ) (v : ℕ) (t : ℝ) :
    d ((((2*i+1-A)*(v:ℤ)+K).natAbs:ℝ)*t) =
      d ((2*(i:ℝ)+1-A)*err (v*t-1/2)+err (K*t-(A+1)/2)) := by
  let n := 2*i+1-A
  let w := n*(v:ℤ)+K
  have hw : d ((w.natAbs:ℝ)*t) = d ((w:ℝ)*t) := by
    rw [show (w.natAbs:ℝ) = |(w:ℝ)| by simp]
    rcases le_total 0 (w:ℝ) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_mul,d_neg]
  rw [hw]
  let j : ℤ := i+1+n*round (v*t-1/2)+round (K*t-((A:ℝ)+1)/2)
  conv_rhs => rw [← d_shift _ j]
  congr 1
  unfold w j n err
  push_cast
  ring

/-- Every rank-one envelope of the fixed core is realized by one fresh positive speed. -/
theorem G1 (C : Core) (K A : ℤ) (hA : 2 ≤ A) (y : ℝ)
    (h : IsOpt (fun t => min (f C t) (psi K A t)) y) : One C y := by
  by_cases hg : ∃ s, y < f C s
  · obtain ⟨t,ht,hp⟩ := touch C hA h hg
    obtain ⟨s,hs⟩ := hg
    let η := 1/2-y
    have he : 0 < η := sub_pos.mpr (hs.trans_le (f_half C s))
    have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
    have ha' : (0:ℝ) < A := by linarith
    have high : ∀ u, y < f C u → |err (K*u - (A+1)/2)| ≤ 1/2 - A*η := by
      intro u hu
      have hψ : psi K A u ≤ y := (min_le_iff.mp (h.1 u)).resolve_left hu.not_ge
      unfold psi at hψ
      have hb : η ≤ d (K*u-A/2) / A := by unfold η; linarith
      rw [err_psi]
      linarith [(le_div_iff₀ ha').mp hb]
    have ypos : 0 < y := by
      have hb := (abs_nonneg _).trans (high s hs)
      have hc := mul_le_mul_of_nonneg_right ha he.le
      unfold η at hb hc
      linarith
    obtain ⟨v,hv,hf⟩ := Finset.exists_mem_eq_inf' C.ne (fun v : ℕ => d (v*t))
    change f C t = d (v*t) at hf
    have hx : |err (v*t-1/2)| = η := by rw [err_mid, ← hf, ht]
    have hz : 1/2 - A*η ≤ |err (K*t - (A+1)/2)| := by
      rw [err_psi]
      unfold psi at hp
      have hb : d (K*t-A/2) / A ≤ η := by unfold η; linarith
      linarith [(div_le_iff₀ ha').mp hb]
    obtain ⟨i,hi,hi',hh⟩ := tile hA he hx hz (by rw [err_abs]; exact d_le _)
    let w := ((2*i+1-A)*(v:ℤ)+K).natAbs
    have hw : y ≤ d (w*t) := by
      rw [d_realizer]
      unfold η at hh
      linarith
    have hu : ∀ u, y < f C u → d (w*u) ≤ y := by
      intro u hgu
      have hi0 : (0:ℝ) ≤ i := by exact_mod_cast hi
      have hi1 : (i:ℝ)+1 ≤ A := by exact_mod_cast (show i+1 ≤ A by omega)
      have hn : |2*(i:ℝ)+1-A| ≤ A-1 := abs_le.mpr (by constructor <;> linarith)
      have hb : |err (v*u-1/2)| ≤ η := by
        rw [err_mid]; unfold η; linarith [f_le C u hv]
      rw [d_realizer]
      apply (d_le_abs _).trans
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      have hd := mul_le_mul hn hb (abs_nonneg _) (by linarith)
      have ha₁ := high u hgu
      unfold η at hd ha₁
      linarith
    have hw0 : 0 < w := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0] at hw
      simp [d] at hw
      exact ypos.not_ge hw
    have hw' : w ∉ C.speeds := fun hmem => hs.not_ge ((f_le C s hmem).trans (hu s hs))
    refine ⟨w,⟨hw0,hw'⟩,?_,t,le_min ht.ge hw⟩
    intro u
    exact min_le_iff.mpr (or_iff_not_imp_left.mpr fun h' => hu u (lt_of_not_ge h'))
  · push Not at hg
    obtain ⟨t,ht⟩ := h.2
    exact pad C ⟨hg,t,(le_min_iff.mp ht).1⟩

#print axioms G1
end FixedCore
