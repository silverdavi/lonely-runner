import Window
open Set Module
noncomputable section
namespace FixedCore.Window
variable {r j : ℕ} {V : Sub r} {T : Finset (Fin r)}

/-- On an exceptional obstruction one can prescribe any d+1 rows
and find a direction moving exactly those rows. -/
theorem full_support (hd : j < finrank ℝ V) (hm : Distance V T (r-j))
    (A : Finset (Fin r)) (hs : A ⊆ T) (ha : A.card = r-j+1) :
    ∃ p ∈ V, p none = 0 ∧ ∀ i, p (some i) ≠ 0 ↔ i ∈ A := by
  obtain ⟨p,hp,ht,⟨i,hi,hpi⟩,ho⟩ := direction V hd A (by omega)
  let B := T.filter (fun k => p (some k) ≠ 0)
  have hbig : r-j < B.card := hm p hp ht ⟨i,hs hi,hpi⟩
  have hba : B ⊆ A := by
    intro k hk
    by_contra hk'
    exact (Finset.mem_filter.mp hk).2 (ho k hk')
  have he : B = A := Finset.eq_of_subset_of_card_le hba (by omega)
  refine ⟨p,hp,ht,fun k => ⟨fun hk => Classical.byContradiction fun hk' => hk (ho k hk'),fun hk => ?_⟩⟩
  rw [← he] at hk
  exact (Finset.mem_filter.mp hk).2

/-- The band just above the equality theorem. A nonrepresentable value
requires a slice of exact dimension j+1 and an obstructing subsystem
where every d+1 coordinates occur as an exact support. -/
theorem exceptional (C : Core) (hj : j+2 ≤ r) {y : ℝ}
    (height : y ≤ 1 / (2 * ((r-j:ℕ):ℝ)))
    (hy : y ∈ deriv (spectrum C r) j) (hne : y ∉ spectrum C (r-j)) :
    ∃ (V : Sub r) (T : Finset (Fin r)), y ∈ deriv (S C V) j ∧ finrank ℝ V = j+1 ∧
      r-j < T.card ∧ (¬∃ x ∈ V, Clean C y T x) ∧ Distance V T (r-j) ∧
      ∀ A ⊆ T, A.card = r-j+1 → ∃ p ∈ V, p none = 0 ∧ ∀ i, p (some i) ≠ 0 ↔ i ∈ A := by
  have hnat : 2 ≤ r-j := by omega
  have hr : (2:ℝ) ≤ (r-j:ℕ) := by exact_mod_cast hnat
  have h1 : 2*y*((r-j:ℕ):ℝ) ≤ 1 := by
    have he := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * ((r-j:ℕ):ℝ))).mp height
    linarith
  have h2 : 2*y < 1 := by by_contra! he; nlinarith
  obtain ⟨V,hV,hu⟩ := minimal_slice C r j hy
  obtain ⟨_,v,hv,hv',_⟩ := deriv_nonempty hV
  have hd := dimension C V hV
  obtain ⟨T,hT,hm⟩ := obstruction (show 0 < r-j by omega) h1 h2 hv hv' hu
  have hbig : r-j < T.card := by
    by_contra! hsm
    apply hne
    apply spectrum_mono C hsm
    refine realize_fixed hV hv hv' ?_ hT
    intro p hp ht i hi
    by_contra hn
    exact (hm p hp ht ⟨i,hi,hn⟩).not_ge ((Finset.card_filter_le _ _).trans hsm)
  have hrank : finrank ℝ V = j+1 := by
    by_contra hn
    obtain ⟨p,hp,ht,he,hl⟩ := sparse V (show j+1 < finrank ℝ V by omega) T (by omega)
    have := hm p hp ht he
    omega
  exact ⟨V,T,hV,hrank,hbig,hT,hm,full_support hd hm⟩

#print axioms exceptional
end FixedCore.Window
