import Grid
import Coverage

namespace Gale
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
open Finset

/-- Primary census. The rows are arbitrary integer pairs with no
    repeated or opposite elements. The bound D is attained. -/
theorem census {s : Finset Pt} {D : ℕ} {u v : Pt}
    (hd : 0<D) (hi : D ≤ 19) (hsize : s.card ≤ cap D)
    (cs : Clean s) (bounds : Bounded s D)
    (hu : u ∈ s) (hv : v ∈ s) (hdet : det u v = D) :
    Single s ∨ Special D (s.image (chart u v)) := by
  have hn : det u v ≠ 0 := by omega
  obtain ⟨a,b,c,hac,hb,hG⟩ := grid_exists hd hdet cs hu hv bounds
  obtain ⟨x,y⟩ := chart_anchors hd hdet
  have left : ((D : ℤ),0) ∈ s.image (chart u v) := x ▸ mem_image_of_mem (chart u v) hu
  have up : (0,(D : ℤ)) ∈ s.image (chart u v) := y ▸ mem_image_of_mem (chart u v) hv
  have result := complete hd hi a b c hac hb _ (card_image_le.trans hsize)
    left up hG (chart_bounded hdet bounds)
  exact result.imp_left (transport hn cs)

def MaxDet (s : Finset Pt) (D : ℕ) :=
  Bounded s D ∧ ∃ u ∈ s, ∃ v ∈ s, det u v = D

theorem low_dimension {s : Finset Pt} {D : ℕ}
    (hd : 0<D) (hi : D ≤ 19) (hsize : s.card ≤ 11)
    (cs : Clean s) (maximum : MaxDet s D) : Single s := by
  obtain ⟨hb,u,hu,v,hv,hdet⟩ := maximum
  have hs : s.card ≤ cap D := by unfold cap; split <;> omega
  rcases census hd hi hs cs hb hu hv hdet with h|⟨_,r,e⟩
  · exact h
  have count : (s.image (chart u v)).card ≤ 11 := card_image_le.trans hsize
  rw [e,sample_card] at count
  omega

theorem twelve_normalized {s : Finset Pt} {D : ℕ} {u v : Pt}
    (hd : 0<D) (hi : D ≤ 12) (hsize : s.card ≤ 12)
    (cs : Clean s) (bounds : Bounded s D)
    (hu : u ∈ s) (hv : v ∈ s) (hdet : det u v = D) (hard : ¬Single s) :
    D=8 ∧ s.card=12 ∧ ∃ r, s.image (chart u v) = sample r := by
  have hs : s.card ≤ cap D := by simpa [cap,hi] using hsize
  obtain ⟨e,r,q⟩ := (census hd (by omega) hs cs bounds hu hv hdet).resolve_left hard
  have cnt : (s.image (chart u v)).card ≤ s.card := card_image_le
  rw [q,sample_card] at cnt
  exact ⟨e,by omega,r,q⟩

#print axioms low_dimension
#print axioms twelve_normalized
end Gale
