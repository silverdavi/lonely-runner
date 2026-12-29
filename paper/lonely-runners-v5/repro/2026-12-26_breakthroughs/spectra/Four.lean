import Smaller
open Module Set
noncomputable section
namespace FixedCore.Third

variable {r : ℕ} {V : Sub r} {F A : Finset (Fin r)} {y : ℝ} {C : Core}

theorem Obstruction.four_direction (h : Obstruction C V y F) (hy : y < 1/8+1/1000000)
    (dim : r-3 < finrank ℝ V) (ha : A ⊆ F) (ca : A.card=4) :
    ∃ v ∈ V, v none=0 ∧ (∀ i ∈ A, v (some i) ≠ 0) ∧ ∀ i ∉ A, v (some i)=0 := by
  obtain ⟨v,hv,ht,⟨i,hi,ine⟩,off⟩ := Window.direction V dim A (by omega)
  have card := h.support hy hv ht ⟨i,ha hi,ine⟩
  have sub : F.filter (fun j => v (some j) ≠ 0) ⊆ A := by
    intro j hj
    exact Classical.byContradiction fun hn => (Finset.mem_filter.mp hj).2 (off j hn)
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨v,hv,ht,fun j hj => ?_,off⟩
  rw [← eq] at hj
  exact (Finset.mem_filter.mp hj).2

theorem Obstruction.pair (h : Obstruction C V y F) (hy : y < 1/8+1/1000000)
    (dim : r-3 < finrank ℝ V) (ha : A ⊆ F) (ca : A.card=5) :
    AllPairs (restricted V F A) A := by
  intro i hi j hj ij
  obtain ⟨u,hu,ut,ug,uo⟩ := h.four_direction hy dim
    (show A.erase j ⊆ F from (Finset.erase_subset _ _).trans ha)
    (by rw [Finset.card_erase_of_mem hj,ca])
  obtain ⟨v,hv,vt,vg,vo⟩ := h.four_direction hy dim
    (show A.erase i ⊆ F from (Finset.erase_subset _ _).trans ha)
    (by rw [Finset.card_erase_of_mem hi,ca])
  have uu : (fun i => u (some i)) ∈ restricted V F A :=
    restrict_mem hu ut fun k _ hk => uo k fun h => hk (Finset.mem_erase.mp h).2
  have vv : (fun i => v (some i)) ∈ restricted V F A :=
    restrict_mem hv vt fun k _ hk => vo k fun h => hk (Finset.mem_erase.mp h).2
  have ui := ug i (Finset.mem_erase.mpr ⟨ij,hi⟩)
  have vj := vg j (Finset.mem_erase.mpr ⟨ij.symm,hj⟩)
  have uj := uo j (by simp)
  have vi := vo i (by simp)
  intro a b
  refine ⟨_,(restricted V F A).add_mem
    ((restricted V F A).smul_mem (a/u (some i)) uu)
    ((restricted V F A).smul_mem (b/v (some j)) vv),?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vi,mul_zero,add_zero,div_mul_cancel₀ _ ui]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,uj,mul_zero,zero_add,div_mul_cancel₀ _ vj]

theorem Obstruction.size (h : Obstruction C V y F) (h0 : 1/8 ≤ y) (hy : y < 1/8+1/1000000)
    (dim : r-3 < finrank ℝ V) : F.card ≤ 4 := by
  by_contra! hn
  obtain ⟨A,ha,ca⟩ := Finset.exists_subset_card_eq (show 5 ≤ F.card by omega)
  exact h.blocked ha (Finset.card_pos.mp (by omega))
    (five_rows (h.pair hy dim ha ca) ca hy h0)

theorem Obstruction.rigid (h : Obstruction C V y F) (hy : y < 1/8+1/1000000)
    (small : F.card ≤ 4) {v : Space r} (hv : v ∈ V) (ht : v none=0)
    (hne : ∃ i ∈ F, v (some i) ≠ 0) : F.card=4 ∧ ∀ i ∈ F, v (some i) ≠ 0 := by
  have card := h.support hy hv ht hne
  have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun i => v (some i) ≠ 0) F)
    (small.trans card)
  rw [eq] at card
  refine ⟨by omega,fun i hi => ?_⟩
  have hh : i ∈ F.filter (fun j => v (some j) ≠ 0) := by rw [eq];exact hi
  exact (Finset.mem_filter.mp hh).2

def OneLine (V : Sub r) (F : Finset (Fin r)) : Prop :=
  ∃ v ∈ V, v none=0 ∧ (∀ i ∈ F, v (some i) ≠ 0) ∧
    ∀ p ∈ V, p none=0 → ∃ a : ℝ, ∀ i ∈ F, p (some i)=a*v (some i)

theorem Obstruction.classify (h : Obstruction C V y F) (h0 : 1/8 ≤ y) (hy : y < 1/8+1/1000000)
    (dim : r-3 < finrank ℝ V) :
    (F.card ≤ 3 ∧ Window.Frozen V F) ∨ (F.card=4 ∧ OneLine V F) := by
  have small := h.size h0 hy dim
  by_cases a : F.card ≤ 3
  · left
    refine ⟨a,fun p hp ht i hi => ?_⟩
    by_contra hn
    have := (h.rigid hy small hp ht ⟨i,hi,hn⟩).1
    omega
  have eq : F.card=4 := by omega
  obtain ⟨v,hv,vt,vg,_⟩ := h.four_direction hy dim (A:=F) (fun _ h => h) eq
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  refine Or.inr ⟨eq,v,hv,vt,vg,fun p hp ht => ?_⟩
  let b := p (some j)/v (some j)
  refine ⟨b,fun i hi => ?_⟩
  by_contra hn
  have w := V.sub_mem hp (V.smul_mem b hv)
  have t : (p - b • v) none=0 := by simp [vt,ht]
  have non := (h.rigid hy small w t ⟨i,hi,sub_ne_zero.mpr hn⟩).2 j hj
  exact non (sub_eq_zero.mpr (div_mul_cancel₀ _ (vg j hj)).symm)

#print axioms Obstruction.classify
end FixedCore.Third
