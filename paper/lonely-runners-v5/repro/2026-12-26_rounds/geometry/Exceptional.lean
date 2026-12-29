import Equivalence
namespace Gale
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def delta (x y : Pt) (b : Bool) := if b then x-y else x+y

/-- A vanishing determinant at a nonzero normal d forces vanishing
    at every normal h parallel to d. -/
theorem parallel_zero {d h p : Pt} (dn : d ≠ (0,0)) (par : det h d = 0)
    (zero : det d p = 0) : det h p = 0 := by
  have f (j : Pt → ℤ)
      (id : j d * det h p = j h * det d p + j p * det h d)
      (nj : j d ≠ 0) : det h p = 0 := by
    rw [par,zero,mul_zero,mul_zero,add_zero] at id
    exact (mul_eq_zero.mp id).resolve_left nj
  by_cases e : d.1 = 0
  · apply f Prod.snd
    · unfold det; ring
    exact fun e' => dn (Prod.ext e e')
  exact f Prod.fst (by unfold det; ring) e

theorem collinear {d p q : Pt} (eq : proj d p = proj d q) :
    ∃ b, det d (delta p q b) = 0 := by
  unfold proj at eq
  rcases (show det d p = det d q ∨ det d p = -det d q by omega) with h|h
  · refine ⟨true,?_⟩
    rw [show det d (delta p q true) = det d p - det d q by simp [det,delta]; ring,h,sub_self]
  · refine ⟨false,?_⟩
    rw [show det d (delta p q false) = det d p + det d q by simp [det,delta]; ring,h,neg_add_cancel]

theorem parallel_event {d h p q : Pt} (dn : d ≠ (0,0)) (par : det h d = 0)
    (hit : Event d p q) : Event h p q := by
  unfold Event at *
  split at hit
  · rename_i eq
    rw [ite_eq_left eq]
    exact Int.natAbs_eq_zero.mpr (parallel_zero dn par (Int.natAbs_eq_zero.mp hit))
  rename_i ne
  rw [ite_eq_right ne]
  obtain ⟨b,hb⟩ := collinear hit
  have e := parallel_zero dn par hb
  cases b
  · rw [show det h (delta p q false) = det h p + det h q by simp [det,delta]; ring] at e
    unfold proj; omega
  · rw [show det h (delta p q true) = det h p - det h q by simp [det,delta]; ring] at e
    unfold proj; omega

instance (h x y : Pt) : Decidable (Event h x y) := by unfold Event; split <;> infer_instance
instance (x y u v : Pt) : Decidable (Same x y u v) := by unfold Same; infer_instance

theorem standard_obstructions :
    ∀ p ∈ standard, ∀ q ∈ standard, ∀ b,
      delta p q b ≠ (0,0) →
      ∃ x ∈ standard, ∃ y ∈ standard, Event (delta p q b) x y ∧ ¬Same p q x y := by
  decide +kernel

theorem standard_clean : Clean standard := by unfold Clean; decide +kernel
theorem standard_max : Bounded standard 8 ∧ ∃ p ∈ standard, ∃ q ∈ standard, det p q = 8 := by
  unfold Bounded
  decide +kernel
theorem standard_card : standard.card = 12 := by decide +kernel

theorem standard_hard : ¬Single standard := by
  rintro ⟨h,_,p,hp,q,hq,ev,uniq⟩
  have pick : ∃ b, delta p q b ≠ (0,0) ∧ det h (delta p q b) = 0 := by
    by_cases e : p=q
    · subst q
      have z : det h p = 0 := by simpa [Event,proj] using ev
      refine ⟨false,?_,?_⟩
      · intro ep
        apply clean_nonzero standard_clean hp
        have he1 := congrArg Prod.fst ep
        have he2 := congrArg Prod.snd ep
        simp [delta] at he1 he2
        apply Prod.ext <;> simp <;> omega
      · rw [show det h (delta p p false) = det h p + det h p by simp [det,delta]; ring,z,zero_add]
    obtain ⟨b,he⟩ := collinear (show proj h p = proj h q by simpa [Event,e] using ev)
    refine ⟨b,?_,he⟩
    intro hz
    cases b
    · have h0 : p + q = 0 := hz
      exact standard_clean q hq ((eq_neg_of_add_eq_zero_left h0) ▸ hp)
    exact e (sub_eq_zero.mp hz)
  obtain ⟨b,dn,par⟩ := pick
  obtain ⟨x,hx,y,hy,hxy,n⟩ := standard_obstructions _ hp _ hq b dn
  exact n (uniq x hx y hy (parallel_event dn par hxy))

#print axioms standard_hard
end Gale
