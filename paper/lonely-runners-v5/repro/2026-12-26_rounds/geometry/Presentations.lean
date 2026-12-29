import Directions
namespace Gale
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- A surviving Hermite-normal-form presentation in the combined census. -/
def Survivor (D a b c : ℕ) (s : Finset Pt) :=
  0 < D ∧ D ≤ 19 ∧ a*c=D ∧ b<a ∧ 4 ≤ s.card ∧ s.card ≤ cap D ∧
  ((D : ℤ),0) ∈ s ∧ (0,(D : ℤ)) ∈ s ∧ OnGrid D a b c s ∧
  Bounded s (D*D) ∧ ¬SingletonDirection s

instance (D a b c s) : Decidable (OnGrid D a b c s) := by
  unfold OnGrid; infer_instance

def off (r : Bool) := if r then 3 else 5

theorem sample_grids : ∀ (r : Bool) (a b c : Fin 9),
    a.val * c.val = 8 → b.val < a.val →
    (OnGrid 8 a b c (sample r) ↔ a.val=8 ∧ b.val=off r ∧ c.val=1) := by
  decide +kernel

theorem sample_valid (r : Bool) : Survivor 8 8 (off r) 1 (sample r) := by
  have all : ∀ r, off r < 8 ∧ (8,0) ∈ sample r ∧ (0,8) ∈ sample r ∧
      OnGrid 8 8 (off r) 1 (sample r) ∧ Bounded (sample r) (8*8) := by
    unfold Bounded; decide +kernel
  obtain ⟨hb,hx,hy,grid,bnd⟩ := all r
  refine ⟨by decide,by decide,by decide,hb,by rw [sample_card]; decide,
    by rw [sample_card]; decide,hx,hy,grid,bnd,?_⟩
  intro h
  obtain ⟨det8,eq⟩ := standard_pair r
  rw [singleton_iff,←eq] at h
  exact standard_hard (transport (by omega) standard_clean h)

theorem survivors_iff (D a b c : ℕ) (s : Finset Pt) :
    Survivor D a b c s ↔ D=8 ∧ a=8 ∧ c=1 ∧ ∃ r, b=off r ∧ s=sample r := by
  constructor
  · rintro ⟨hd,hi,prod,lt,_,sz,hx,hy,grid,bnd,no⟩
    have hard : ¬Single s := fun h => no ((singleton_iff _).mpr h)
    obtain ⟨rfl,r,rfl⟩ := (complete hd hi a b c prod lt s sz hx hy grid bnd).resolve_left hard
    have ha : a ≤ 8 := Nat.le_of_dvd (by decide) ⟨c,prod.symm⟩
    have hc : c ≤ 8 := Nat.le_of_dvd (by decide) ⟨a,by rw [mul_comm,prod]⟩
    obtain ⟨e,f,g⟩ := (sample_grids r ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ prod lt).mp grid
    exact ⟨rfl,e,g,r,f,rfl⟩
  · rintro ⟨rfl,rfl,rfl,r,rfl,rfl⟩
    exact sample_valid r

/-- Equality of sets of presentations, including the lattice parameters.
    The two tuples differ even before comparing the two point sets. -/
theorem two_presentations :
    {t : ℕ × ℕ × ℕ × ℕ × Finset Pt |
      Survivor t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2} =
    {(8,8,3,1,sample true),(8,8,5,1,sample false)} := by
  ext ⟨D,a,b,c,s⟩
  simp only [Set.mem_ofPred_eq,survivors_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl,rfl,rfl,r,rfl,rfl⟩
    cases r
    · exact .inr rfl
    exact .inl rfl
  rintro (h|h) <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  · exact ⟨rfl,rfl,rfl,true,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,false,rfl,rfl⟩

#print axioms two_presentations
end Gale
