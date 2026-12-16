import Eleven.Table
import Eleven.Gaps

/-!
The primitive two-gap theorem for the eleven-case family, in ordinary time.
Every longest gap works. One endpoint of a partner gap can be fixed before w.
-/
namespace Eleven

/-- The partner and its endpoint precede the universal quantifier on speeds.
If a faster runner blocks the first gap, the second alternative is forced.
In that case the endpoint is necessarily outside the first gap. -/
def Partner (a b : ℕ) (s t : ℝ) : Prop :=
  ∃ u v z : ℝ, Gap a b u v ∧ (z=u ∨ z=v) ∧
    ∀ w : ℕ, 4*a+2*b < w →
      (∃ x : ℝ, s ≤ x ∧ x ≤ t ∧ Away w x) ∨ Away w z

theorem defended_partner {a b : ℕ} {s t : ℝ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    (seg : Segment a b (8*s) (8*t)) (h : Defended a b (8*s) (8*t)) :
    Partner a b s t := by
  obtain ⟨z,e,ok⟩ := h
  obtain ⟨u,v,g,boundary⟩ := at_edge ha hb e
  refine ⟨u/8,v/8,z/8,?_,?_,?_⟩
  · apply (gap_iff ha hb _ _).mpr
    rwa [show 8*(u/8)=u by ring, show 8*(v/8)=v by ring]
  · rcases boundary with eq|eq <;> simp [eq]
  · intro w hw
    have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
    by_cases blk : Blocks w (8*s) (8*t)
    · right
      apply (away_iff _ _).mpr
      rw [show 8*(z/8)=z by ring]
      exact ok w (by exact_mod_cast hw) blk
    · left
      rw [blocks_iff wp seg.1,not_not] at blk
      obtain ⟨x,sx,xt,good⟩ := blk
      refine ⟨x/8,by linarith,by linarith,(away_iff _ _).mpr ?_⟩
      rwa [show 8*(x/8)=x by ring]

/-- S = {a,b,3a+b,2a+2b,3a+2b,4a+2b}, target 1/8.
The redundant-speed pair a=b=1 is also covered. -/
theorem primitive_two_gap (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (g : a.Coprime b) :
    (∃ s t, LongestGap a b s t) ∧
    ∀ s t, LongestGap a b s t → Partner a b s t := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨hne,all⟩ := settled a b ha hb g
  constructor
  · obtain ⟨s,t,long⟩ := longest_exists ha hb hne
    refine ⟨s/8,t/8,(longest_iff ap bp _ _).mpr ?_⟩
    rwa [show 8*(s/8)=s by ring, show 8*(t/8)=t by ring]
  · intro s t gap
    have long := (longest_iff ap bp s t).mp gap
    exact defended_partner ap bp long.1 (all _ _ long)

end Eleven

#print axioms Eleven.primitive_two_gap
#print axioms Eleven.long_transfer
