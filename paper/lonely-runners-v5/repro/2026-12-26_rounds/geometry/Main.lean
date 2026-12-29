import Exceptional
import Census
namespace Gale
open Finset

theorem fixSign_inj {s : Finset Pt} (cs : Clean s) :
    Set.InjOn fixSign (s : Set Pt) := by
  intro x hx y hy e
  rcases fixSign_eq e with h|h
  · exact h
  exact (cs y hy (h ▸ hx)).elim

theorem fixSign_single {s : Finset Pt} (cs : Clean s)
    (hs : Single s) : Single (s.image fixSign) := by
  obtain ⟨h,hn,x,hx,y,hy,hit,uniq⟩ := hs
  have ev {a b} (ha : a ∈ s) (hb : b ∈ s) :
      Event (fixSign h) (fixSign a) (fixSign b) ↔ Event h a b := by
    have inj : fixSign a = fixSign b ↔ a = b :=
      ⟨fun e => fixSign_inj cs ha hb e, congrArg _⟩
    simp only [Event,proj_fix,inj]
  have hn' : fixSign h ≠ (0,0) := by
    change fixSign h ≠ 0
    change h ≠ 0 at hn
    rcases fixSign_alt h with e|e <;> simpa [e] using hn
  refine ⟨_,hn',_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,(ev hx hy).mpr hit,?_⟩
  intro a ha b hb hhit
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rcases uniq u hu v hv ((ev hu hv).mp hhit) with ⟨e,f⟩|⟨e,f⟩
  · exact .inl ⟨congrArg _ e,congrArg _ f⟩
  · exact .inr ⟨congrArg _ e,congrArg _ f⟩

theorem equivalent_hard {s : Finset Pt} (cs : Clean s)
    (he : Equivalent s standard) : ¬Single s := by
  obtain ⟨x,y,det1,eq⟩ := he
  let u : Pt := (y.2,-x.2)
  let v : Pt := (-y.1,x.1)
  have hdet : det u v ≠ 0 := by
    rw [show det u v = det x y by simp only [u,v,det]; ring,det1]; decide
  have m : (fun p => fixSign (pull x y p)) = chart u v := by
    funext p
    unfold chart
    congr 1
    ext <;> simp only [raw,det,pull,u,v] <;> ring
  intro h
  have ok := fixSign_single cs h
  rw [eq,m] at ok
  exact standard_hard (transport hdet standard_clean ok)

/-- Unique exceptional row system up to permutation, signs and an
    integral determinant-one change of basis. No primitivity required. -/
theorem twelve {s : Finset Pt} {D : ℕ} (hd : 0<D) (hi : D ≤ 12)
    (size : s.card ≤ 12) (cs : Clean s) (mx : MaxDet s D) :
    ¬Single s ↔ D = 8 ∧ s.card = 12 ∧ Equivalent s standard := by
  refine ⟨?_,fun h => equivalent_hard cs h.2.2⟩
  intro hard
  obtain ⟨bounds,u,hu,v,hv,hdet⟩ := mx
  obtain ⟨e,c,r,chartEq⟩ := twelve_normalized hd hi size cs bounds hu hv hdet hard
  exact ⟨e,c,equivalent_of_chart (by omega) chartEq⟩

theorem attained : Clean standard ∧ MaxDet standard 8 ∧ standard.card = 12 ∧ ¬Single standard :=
  ⟨standard_clean, standard_max, standard_card, standard_hard⟩

#print axioms twelve
#print axioms attained
end Gale
