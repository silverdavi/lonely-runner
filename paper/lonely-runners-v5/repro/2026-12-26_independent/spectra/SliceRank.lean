import Main
open Module Set
noncomputable section
namespace FixedCore.Window
variable {r : ℕ}

def Frozen (V : Sub r) (s : Finset (Fin r)) :=
  ∀ p ∈ V, p none = 0 → ∀ i ∈ s, p (some i) = 0

/-- In a slice of dimension greater than j, every j-1 coordinate prescription
together with the core time leaves a nonzero direction. -/
theorem direction {j : ℕ} (V : Sub r) (hd : j < finrank ℝ V)
    (A : Finset (Fin r)) (h : r-j < A.card) :
    ∃ p ∈ V, p none = 0 ∧ (∃ i ∈ A, p (some i) ≠ 0) ∧
      ∀ i ∉ A, p (some i) = 0 := by
  let F : V →ₗ[ℝ] (Option (↥(Aᶜ : Finset (Fin r))) → ℝ) :=
    { toFun := fun p i => (p : Space r) (i.map Subtype.val)
      map_add' := by intro a b;ext; rfl
      map_smul' := by intro a b;ext; rfl }
  have hn : ¬Function.Injective F := by
    intro hh
    have hm := LinearMap.finrank_le_finrank_of_injective hh
    rw [finrank_pi, Fintype.card_option,Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at hm
    have hhcard : A.card ≤ r := by simpa using Finset.card_le_univ A
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,he,hne⟩ := hn
  let p : Space r := a.val - b.val
  have ht : p none = 0 := sub_eq_zero.mpr (congrFun he none)
  have hout (i : Fin r) (hi : i ∉ A) : p (some i) = 0 :=
    sub_eq_zero.mpr (congrFun he (some ⟨i,Finset.mem_compl.mpr hi⟩))
  refine ⟨p,V.sub_mem a.property b.property,ht,?_,hout⟩
  · by_contra! hb
    apply hne
    apply Subtype.ext
    ext i
    apply sub_eq_zero.mp
    change p i = 0
    cases i with
    | none => exact ht
    | some i =>
      by_cases hi : i ∈ A
      · exact hb i hi
      · exact hout _ hi

theorem sparse {j : ℕ} (V : Sub r) (hd : j < finrank ℝ V)
    (s : Finset (Fin r)) (h : r-j < s.card) :
    ∃ p ∈ V, p none = 0 ∧ (∃ i ∈ s, p (some i) ≠ 0) ∧
      (s.filter (fun i => p (some i) ≠ 0)).card ≤ r-j+1 := by
  obtain ⟨A,hs,ha⟩ := Finset.exists_subset_card_eq (show r-j+1 ≤ s.card by omega)
  obtain ⟨p,hp,ht,⟨i,hi,hn⟩,hout⟩ := direction V hd A (by omega)
  refine ⟨p,hp,ht,⟨i,hs hi,hn⟩,?_⟩
  · rw [← ha]
    apply Finset.card_le_card
    intro i hi
    exact Classical.byContradiction fun h' => (Finset.mem_filter.mp hi).2 (hout i h')

theorem sparse_or_frozen {j : ℕ} (V : Sub r) (hd : j < finrank ℝ V) (s : Finset (Fin r)) :
    (Frozen V s ∧ s.card ≤ r-j) ∨
    ∃ p ∈ V, p none = 0 ∧ (∃ i ∈ s, p (some i) ≠ 0) ∧
      (s.filter (fun i => p (some i) ≠ 0)).card ≤ r-j+1 := by
  by_cases h : r-j < s.card
  · exact Or.inr (sparse V hd s h)
  by_cases hf : Frozen V s
  · exact Or.inl ⟨hf,by omega⟩
  unfold Frozen at hf
  push Not at hf
  obtain ⟨p,hp,ht,he⟩ := hf
  exact Or.inr ⟨p,hp,ht,he,(Finset.card_filter_le _ _).trans (by omega)⟩

theorem minimal_slice (C : Core) (r j : ℕ) {y : ℝ} (hy : y ∈ deriv (spectrum C r) j) :
    ∃ V : Sub r, y ∈ deriv (S C V) j ∧
      ∀ x ∈ V, ∀ z : ℝ, Good C x z → z ≤ y := by
  let P := fun n => ∃ V : Sub r, y ∈ deriv (S C V) j ∧ finrank ℝ V = n
  have hex : ∃ n, P n := ⟨_,⊤,hy,rfl⟩
  classical
  obtain ⟨V,hv,he⟩ := Nat.find_spec hex
  refine ⟨V,hv,fun x hx z hz => ?_⟩
  by_contra! h
  obtain ⟨m,hm,h'⟩ := slice C V hv hx hz h
  have low : V ⊓ LinearMap.ker (row m) < V :=
    lt_of_le_not_ge inf_le_left (fun hh => hm (hh hx).2)
  have hlt := Submodule.finrank_lt_finrank_of_lt low
  rw [he] at hlt
  exact (Nat.find_min hex hlt) ⟨_,h',rfl⟩
end FixedCore.Window
