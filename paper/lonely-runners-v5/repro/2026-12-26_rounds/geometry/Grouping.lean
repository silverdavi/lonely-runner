import General
namespace Gale
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {d : ℕ}

/-- With ε = 0 this simply deletes generator k. With ε = ±1 it groups it
    with generator k.succAbove l using the indicated sign. -/
def group (U : Fin (d+2) → Vec d) (k : Fin (d+2)) (l : Fin (d+1))
    (ε : ℤ) (i : Fin (d+1)) (j : Fin d) :=
  U (k.succAbove i) j + if i = l then ε * U k j else 0

theorem group_dep {U : Fin (d+2) → Vec d} {k : Fin (d+2)}
    {l : Fin (d+1)} {ε : ℤ} {x : Fin (d+1) → ℤ}
    (hx : Dep (group U k l ε) x) :
    Dep U (k.insertNth (ε*x l) x) := by
  intro j
  have he := hx j
  simp [group,mul_add,mul_ite,sum_add_distrib] at he
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  linear_combination he

theorem group_fits (U : Fin (d+2) → Vec d) (k : Fin (d+2))
    (l : Fin (d+1)) {ε : ℤ} (he : ε = 0 ∨ ε = 1 ∨ ε = -1) :
    Fits U (group U k l ε) 1 := by
  let t : ℝ := if ε = -1 then 1 else 0
  refine ⟨t • toR (U k),?_⟩
  rintro p ⟨c,hc,rfl⟩
  let a : Fin (d+2) → ℝ := k.insertNth (t+ε*c l) c
  refine ⟨_,⟨a,?_,rfl⟩,?_⟩
  · intro i
    by_cases h : i=k
    · subst i
      have := hc l
      rcases he with rfl | rfl | rfl <;> norm_num [a,t] <;> constructor <;> linarith
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    simpa [a] using hc j
  · rw [one_smul,Fin.sum_univ_succAbove (fun i => a i • toR (U i)) k]
    funext j
    simp [a,group,toR,mul_add,mul_ite,sum_add_distrib]
    ring

theorem select_event {s : Fin (d+2) → Pt} (inj : Function.Injective s)
    (ok : Single (rows s)) :
    ∃ (h : Pt) (k : Fin (d+2)) (l : Fin (d+1)) (ε : ℤ),
      h ≠ (0,0) ∧ (ε=0 ∨ ε=1 ∨ ε= -1) ∧
      det h (s k) = ε * det h (s (k.succAbove l)) ∧
      ∀ i j, ¬Event h (s (k.succAbove i)) (s (k.succAbove j)) := by
  obtain ⟨h,hn,x,hx,y,hy,ev,uniq⟩ := ok
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  have miss : ∀ i j, ¬Event h (s (k.succAbove i)) (s (k.succAbove j)) := by
    intro i j hit
    rcases uniq _ (mem_rows s _) _ (mem_rows s _) hit with ⟨e,_⟩|⟨e,_⟩
    · exact k.succAbove_ne i (inj e.symm)
    exact k.succAbove_ne j (inj e.symm)
  by_cases e : s k = y
  · subst y
    refine ⟨h,k,0,0,hn,.inl rfl,?_,miss⟩
    simpa [Event,proj] using ev
  obtain ⟨m,_,rfl⟩ := mem_image.mp hy
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show m ≠ k from fun eq => e (congrArg s eq.symm))
  have eq : proj h (s k) = proj h (s (k.succAbove l)) := by simpa [Event,e] using ev
  rcases Int.natAbs_eq_natAbs_iff.mp eq with he|he
  · exact ⟨h,k,l,1,hn,.inr (.inl rfl),by simpa using he,miss⟩
  exact ⟨h,k,l,-1,hn,.inr (.inr rfl),by simpa using he,miss⟩

theorem single_admits {s : Fin (d+2) → Pt} {U : Fin (d+2) → Vec d}
    (inj : Function.Injective s) (cs : Clean (rows s)) (ker : Kernel U s)
    (ok : Single (rows s)) : Admits U 1 := by
  obtain ⟨h,k,l,ε,hn,he,eq,miss⟩ := select_event inj ok
  refine ⟨_,strong_of_dep ?_,group_fits U k l he⟩
  intro x dep nx
  obtain ⟨f,hf⟩ := (ker _).mp (group_dep dep)
  have ev (i : Fin (d+1)) : x i = det f (s (k.succAbove i)) := by
    simpa using hf (k.succAbove i)
  have fnz : f ≠ (0,0) := by
    intro zer
    apply nx
    funext i
    simp [ev,zer,det]
  let v := s k - ε • s (k.succAbove l)
  have vn : v ≠ (0,0) := by
    change s k - ε • s (k.succAbove l) ≠ 0
    intro bad
    have b := sub_eq_zero.mp bad
    rcases he with rfl|rfl|rfl
    · exact clean_nonzero cs (mem_rows s k) (by change s k = 0; simpa using b)
    · exact k.succAbove_ne l (inj (by simpa using b.symm))
    · apply cs (s (k.succAbove l)) (mem_rows s _)
      rw [show -s (k.succAbove l) = s k by simpa using b.symm]
      exact mem_rows s k
  have lin (a : Pt) : det a v = det a (s k) - ε * det a (s (k.succAbove l)) := by
    simp [v,det]; ring
  have fv : det v f = 0 := by
    have e := hf k
    rw [Fin.insertNth_apply_same,ev] at e
    rw [show det v f = -det f v by unfold det; ring,lin,e,sub_self,neg_zero]
  have hf0 : det h f = 0 := parallel_zero vn (by rw [lin,eq,sub_self]) fv
  have no (i j) : ¬ Event f (s (k.succAbove i)) (s (k.succAbove j)) :=
    fun hit => miss i j (parallel_event fnz hf0 hit)
  constructor
  · intro i zero
    exact no i i (by simp [Event,proj,←ev,zero])
  intro i j nij same
  have ne : s (k.succAbove i) ≠ s (k.succAbove j) :=
    fun e => nij (Fin.succAbove_right_injective (inj e))
  apply no i j
  simp only [Event,ite_eq_right ne,proj,←ev]
  exact Int.natAbs_eq_natAbs_iff.mpr (abs_eq_abs.mp same)

/-- All integral presentations with excess two and admissible Gale rows
    in dimension at most nine satisfy translated containment at scale one. -/
theorem minimality {D : ℕ} {s : Fin (d+2) → Pt} {U : Fin (d+2) → Vec d}
    (dim : d ≤ 9) (hd : 0<D) (hi : D≤19)
    (ad : Admissible s D) (ker : Kernel U s) : Admits U 1 := by
  obtain ⟨inj,cs,mx⟩ := ad
  apply single_admits inj cs ker
  exact low_dimension hd hi (by rw [rows_card inj]; omega) cs mx

#print axioms minimality
end Gale
