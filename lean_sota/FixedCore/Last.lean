import Counterexample
open Set Module
noncomputable section
namespace FixedCore

theorem no_additions (C : Core) {y : ℝ} (h : IsOpt (f C) y) : y ∈ spectrum C 0 := by
  let v := fun i : Fin 0 => (Fin.elim0 i : ℕ)
  obtain ⟨t,ht⟩ := h.2
  refine ⟨v,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,Submodule.mem_top,?_,?_⟩
  · exact ⟨t,by simpa [Good,vec] using ht⟩
  · intro s z hz
    exact hz.1.trans (h.1 _)

/-- The final nonempty derivative is the singleton containing the optimum of the core. -/
theorem last_level (C : Core) (r : ℕ) {y : ℝ} (h : IsOpt (f C) y) :
    deriv (spectrum C r) r = {y} := by
  apply Set.Subset.antisymm
  · intro z hz
    have le : z ≤ y := by
      apply deriv_bound _ _ hz
      rintro u ⟨v,_,_,⟨t,ht⟩,_⟩
      exact ht.1.trans (h.1 _)
    obtain ⟨t,ht⟩ := h.2
    let x : Space r := fun i => match i with
      | none => t
      | some _ => 1/2
    have hx : Good C x y :=
      ⟨ht,fun _ => d_lower (ht.trans (f_half C _)) (by change 1/2 ≤ 1-y; linarith [f_half C t])⟩
    have hd : finrank ℝ (⊤ : Sub r) ≤ r+1 := by
      rw [finrank_top,finrank_pi,Fintype.card_option,Fintype.card_fin]
    exact le_antisymm le (saturated C ⊤ hz hd Submodule.mem_top hx)
  · exact singleton_subset_iff.mpr (by simpa using lower_all C r 0 (no_additions C h))

theorem exhausted (C : Core) (r : ℕ) : deriv (spectrum C r) (r+1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hd := dimension C ⊤ hy
  rw [finrank_top,finrank_pi,Fintype.card_option,Fintype.card_fin] at hd
  exact lt_irrefl _ hd

#print axioms last_level
#print axioms exhausted
end FixedCore
