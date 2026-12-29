import Cosimple
namespace Gale
open Finset

/-- Signed direction incidences. With p=q the only allowed sign is false
    and the condition is det h p = 0. For p≠q false means p+q and true
    means p−q, with reversed ordering counting as the same direction. -/
def Occurs (h p q : Pt) (b : Bool) :=
  (p ≠ q ∨ b = false) ∧ det h p = (if b then det h q else -det h q)

def SingletonDirection (s : Finset Pt) :=
  ∃ h : Pt, h ≠ (0,0) ∧ ∃ p ∈ s, ∃ q ∈ s, ∃ b,
    Occurs h p q b ∧ ∀ i ∈ s, ∀ j ∈ s, ∀ c, Occurs h i j c →
      Same p q i j ∧ b=c

theorem event_iff (h p q : Pt) : Event h p q ↔ ∃ b, Occurs h p q b := by
  by_cases e : p=q
  · subst q
    simp [Event,proj,Occurs]
    omega
  simp [Event,e,proj,Occurs,Bool.exists_bool,Int.natAbs_eq_natAbs_iff,or_comm]

theorem occur_comm {h p q b} (ev : Occurs h p q b) : Occurs h q p b := by
  rcases ev with ⟨a,w⟩
  refine ⟨a.imp_left Ne.symm,?_⟩
  cases b <;> simp at w ⊢ <;> omega

theorem singleton_iff (s : Finset Pt) :
    SingletonDirection s ↔ Single s := by
  constructor
  · rintro ⟨h,hn,p,hp,q,hq,b,hit,uniq⟩
    refine ⟨h,hn,p,hp,q,hq,(event_iff _ _ _).mpr ⟨b,hit⟩,?_⟩
    intro i hi j hj ev
    obtain ⟨c,hc⟩ := (event_iff _ _ _).mp ev
    exact (uniq _ hi _ hj _ hc).1
  rintro ⟨h,hn,p,hp,q,hq,hit,uniq⟩
  obtain ⟨b,hb⟩ := (event_iff _ _ _).mp hit
  refine ⟨h,hn,p,hp,q,hq,b,hb,?_⟩
  intro i hi j hj c hc
  have same := uniq _ hi _ hj ((event_iff _ _ _).mpr ⟨c,hc⟩)
  refine ⟨same,?_⟩
  have hc' : Occurs h p q c := by
    rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hc
    exact occur_comm hc
  by_cases e : p=q
  · exact (hb.1.resolve_left (not_not.mpr e)).trans (hc'.1.resolve_left (not_not.mpr e)).symm
  by_contra ne
  have hz : det h p = 0 := by
    have h1 := hb.2
    have h2 := hc'.2
    cases b <;> cases c <;> simp at ne h1 h2 <;> omega
  have same' := uniq _ hp _ hp (by simp [Event,proj,hz])
  exact e (by rcases same' with ⟨_,f⟩|⟨_,f⟩ <;> exact f.symm)

theorem no_survivor {s : Finset Pt} {D : ℕ} (hd : 0<D) (hi : D≤19)
    (size : s.card ≤ 11) (cs : Clean s) (mx : MaxDet s D) :
    SingletonDirection s :=
  (singleton_iff _).mpr (low_dimension hd hi size cs mx)

theorem unique_survivor {s : Finset Pt} {D : ℕ} (hd : 0<D) (hi : D≤12)
    (size : s.card ≤ 12) (cs : Clean s) (mx : MaxDet s D) :
    ¬SingletonDirection s ↔ D=8 ∧ s.card=12 ∧ Equivalent s standard := by
  rw [singleton_iff,twelve hd hi size cs mx]

/-- An actual scale-one failure in this range must have the exceptional
    diagram, for any choice of bounded Gale basis. -/
theorem failure_diagram {d : ℕ} {U : Fin (d+2) → Vec d} {s : Fin (d+2) → Pt}
    (dim : d ≤ 10) (co : Cosimple U) (ker : Kernel U s)
    (bnd : ∀ i j, proj (s i) (s j) ≤ 12) (bad : ¬Admits U 1) :
    d=10 ∧ MaxDet (rows s) 8 ∧ Equivalent (rows s) standard := by
  obtain ⟨inj,cs⟩ := cosimple_rows ker co
  have hard : ¬Single (rows s) := fun ok => bad (single_admits inj cs ker ok)
  obtain ⟨i,hi⟩ := rank_two ker cs
  obtain ⟨⟨k,l⟩,_,top⟩ := exists_max_image univ
    (fun z : Fin (d+2) × Fin (d+2) => proj (s z.1) (s z.2)) univ_nonempty
  have lo : 0 < proj (s k) (s l) :=
    lt_of_lt_of_le (show 0 < proj (s 0) (s i) by unfold proj; omega)
      (top (0,i) (mem_univ _))
  have mx : MaxDet (rows s) (proj (s k) (s l)) := by
    constructor
    · intro p hp q hq
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      obtain ⟨y,_,rfl⟩ := mem_image.mp hq
      exact top (x,y) (mem_univ _)
    rcases Int.natAbs_eq (det (s k) (s l)) with h|h
    · exact ⟨_,mem_rows s k,_,mem_rows s l,h⟩
    refine ⟨_,mem_rows s l,_,mem_rows s k,?_⟩
    rw [show det (s l) (s k) = -det (s k) (s l) by unfold det; ring]
    unfold proj; omega
  obtain ⟨e,n,r⟩ := (twelve lo (bnd k l) (by rw [rows_card inj]; omega) cs mx).mp hard
  rw [rows_card inj] at n
  exact ⟨by omega,e ▸ mx,r⟩

#print axioms no_survivor
#print axioms unique_survivor
#print axioms failure_diagram
end Gale
