import CapsOnly

/- Uniform core bound, built with only the tagged baseline and two modules
   from the high-side proof. No lower-window declarations are imported. -/
open Module Set
noncomputable section
namespace FixedCore.GlobalAudit

def single : Core where
  speeds := {1}
  ne := by simp
  pos := by simp

/-- No unit-speed constraint. This uses an arbitrary real vector. -/
theorem finite_spaces (r : ℕ) (y : ℝ) :
    ∃ S : Finset (Sub r), ∀ v : Option (Fin r) → ℝ,
      ((∀ t z : ℝ, (∀ i, z ≤ d (t * v i)) → z ≤ y) ↔ ∃ V ∈ S, v ∈ V) := by
  have eq (v : Space r) (z : ℝ) : Good single v z ↔ ∀ i, z ≤ d (v i) := by
    simp [Good,f,single,Option.forall]
  obtain ⟨S,hS,hc⟩ := Third.finite_caps single y r
  refine ⟨S,fun v => ⟨fun h => ?_,?_⟩⟩
  · have ce : Third.Ceiling single (Submodule.span ℝ {v}) y := by
      intro x hx z hg
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact h t z ((eq _ _).mp hg)
    obtain ⟨V,hV,hv⟩ := hc _ ce
    exact ⟨V,hV,hv (Submodule.subset_span (by simp))⟩
  · rintro ⟨V,hV,hv⟩ t z hz
    exact hS V hV _ (V.smul_mem t hv) z ((eq _ _).mpr hz)

#print axioms finite_spaces
end FixedCore.GlobalAudit
