import Normalize
/-!
# An integral change of basis for both exceptional presentations

Two rows of the reference diagram form a unimodular pair. Lifting their
coordinates gives the integral change of basis, even if the input rows
were not assumed to generate the ambient lattice.
-/

namespace Gale
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- The twelve-point diagram with 1 < x² + xy + y² < 9, up to sign. -/
def standard : Finset Pt :=
  {(0,2),(1,-3),(1,-2),(1,1),(1,2),(2,-3),(2,-2),(2,-1),
   (2,0),(2,1),(3,-2),(3,-1)}

def a0 (r : Bool) : Pt := if r then (2,-3) else (1,-3)
def b0 (r : Bool) : Pt := if r then (2,1) else (3,-1)

theorem standard_pair : ∀ r, det (a0 r) (b0 r) = 8 ∧
    standard.image (chart (a0 r) (b0 r)) = sample r := by decide +kernel

/-- Equality of unordered rows after signs and a determinant-one integral change of basis. -/
def Equivalent (s t : Finset Pt) := ∃ x y : Pt, det x y = 1 ∧
  s.image fixSign = t.image (fun p => fixSign (pull x y p))

theorem fixSign_neg (p : Pt) : fixSign (-p) = fixSign p := by
  obtain ⟨x,y⟩ := p
  simp only [fixSign,right,Prod.fst_neg,Prod.snd_neg,neg_neg]
  split <;> split <;> simp <;> omega

theorem fixSign_chart_eq {u v p q : Pt} (h : det u v ≠ 0)
    (e : chart u v p = chart u v q) : fixSign p = fixSign q := by
  rcases fixSign_eq e with e|e
  · rw [raw_inj h e]
  rw [← raw_neg] at e
  rw [raw_inj h e,fixSign_neg]

theorem raw_pull_aux (u v x y p : Pt) :
    raw u v (pull x y p) = pull (raw u v x) (raw u v y) p := by
  ext <;> simp only [raw,pull,det] <;> ring

theorem equivalent_of_chart {s : Finset Pt} {u v : Pt} {r : Bool}
    (hd : det u v = 8) (e : s.image (chart u v) = sample r) :
    Equivalent s standard := by
  have hn : det u v ≠ 0 := by omega
  obtain ⟨h0,h1⟩ := standard_pair r
  have lift (p : Pt) (hp : p ∈ standard) :
      ∃ x : Pt, raw u v x = raw (a0 r) (b0 r) p := by
    have mem := mem_image_of_mem (chart (a0 r) (b0 r)) hp
    rw [h1,← e] at mem
    obtain ⟨q,_,eq⟩ := mem_image.mp mem
    rcases fixSign_eq eq with he|he
    · exact ⟨q,he⟩
    · exact ⟨-q,by rw [raw_neg,he,neg_neg]⟩
  obtain ⟨w,hw⟩ := lift (1,-3) (by decide +kernel)
  obtain ⟨z,hz⟩ := lift (1,-2) (by decide +kernel)
  let x := pull w z (-2,3)
  let y := pull w z (-1,1)
  have ar (p : Pt) : raw u v (pull x y p) = raw (a0 r) (b0 r) p := by
    simp only [x,y,raw_pull_aux,hw,hz]
    ext <;> simp only [pull,raw,det] <;> ring
  have wc (p q : Pt) :
      det (raw u v p) (raw u v q) = det u v * det p q := by
    simp only [det,raw]; ring
  have det1 : det x y = 1 := by
    have ex : raw u v x = raw (a0 r) (b0 r) (1,0) := by simpa [pull] using ar (1,0)
    have ey : raw u v y = raw (a0 r) (b0 r) (0,1) := by simpa [pull] using ar (0,1)
    have h := wc x y
    rw [ex,ey,hd] at h
    have e0 : det (raw (a0 r) (b0 r) (1,0)) (raw (a0 r) (b0 r) (0,1)) = 8 := by
      rw [← h0]
      simp only [det,raw]; ring
    omega
  have ech : s.image (chart u v) = standard.image (fun p => chart u v (pull x y p)) := by
    simp only [chart,ar] at e h1 ⊢
    exact e.trans h1.symm
  refine ⟨x,y,det1,?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have mem := mem_image_of_mem (chart u v) hq
    rw [ech] at mem
    obtain ⟨t,ht,eq⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨t,ht,fixSign_chart_eq hn eq⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have mem := mem_image_of_mem (fun p => chart u v (pull x y p)) hq
    rw [← ech] at mem
    obtain ⟨t,ht,eq⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨t,ht,fixSign_chart_eq hn eq⟩

end Gale
