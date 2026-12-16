import Tie.Orientation

/-!
A single gap and point work even for the union of the blocker lists
over all tied longest intervals.
-/
namespace Eleven
namespace Tie
variable {a b w : ℕ} {s t u v : ℝ}

theorem one_class (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (ls : Longest a b s t) (lu : Longest a b u v)
    (hw : 4*a+2*b<w) (blk : Blocks w s t) : Same s t u v := by
  by_cases ex : Seven.Exceptional a b
  · by_cases h : a=1 ∧ b=2
    · obtain ⟨rfl,rfl⟩ := h
      have fixed := Seven.row_1_2.1.1
      exact (pin ha hb fixed ls).symm.trans (pin ha hb fixed lu)
    · obtain ⟨_,_,_,_,_,_,model,_⟩ := Seven.six_rows ex h
      exact (pin ha hb model.pin ls).symm.trans (pin ha hb model.pin lu)
  have eq : t-s=v-u := le_antisymm (lu.2 _ _ ls.1) (ls.2 _ _ lu.1)
  have wide := (Seven.needed ha hb cop ex ls hw blk).2
  have fast : 4*(a:ℝ)+2*b<w := by exact_mod_cast hw
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have cap : (4*(a:ℝ)+2*b)*(t-s)<2 := by
    linarith only [mul_le_mul_of_nonneg_right fast.le (sub_nonneg.mpr ls.1.1),block_length blk]
  obtain ⟨x,y,r₁,w₁,lo,i,p⟩ := center_lift ap bp ls wide cap
  obtain ⟨x',y',r₂,w₂,_,j,q⟩ := center_lift ap bp lu (by rwa [← eq]) (by rwa [← eq])
  have same : loss a b x' y'=loss a b x y := by unfold loss; rw [w₁,w₂,eq]
  rw [same] at q
  have hi : loss a b x y<1/4 := by
    unfold loss
    rw [w₁]
    linarith only [wide,mul_nonneg ap.le (sub_nonneg.mpr ls.1.1)]
  obtain ⟨k,h⟩ := same_lift cop lo hi p q
  have mid : Same x y x' y' := ⟨k,.inl ⟨h,by linarith⟩⟩
  exact r₁.trans (mid.trans r₂.symm)

end Tie

/-- In ordinary laps, whenever there is any blocker of a longest gap, the
longest gap is unique up to reflection and integer translation. -/
theorem unique_when_blocked {a b w : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    {s t u v : ℝ} (ls : LongestGap a b s t) (lu : LongestGap a b u v)
    (blk : Blocker a b w s t) :
    (∃ k : ℤ, (u=s+k ∧ v=t+k) ∨ (u= -t+k ∧ v= -s+k)) ∧
    ∀ j : ℕ, Blocker a b j s t ↔ Blocker a b j u v := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨hw,attack⟩ := (blocker_iff ls.1.1.1).mp blk
  have tie := Tie.one_class ha hb cop ((longest_iff ap bp _ _).mp ls)
    ((longest_iff ap bp _ _).mp lu) hw attack
  constructor
  · obtain ⟨k,h|h⟩ := tie
    · exact ⟨k,.inl (by constructor <;> linarith [h.1,h.2])⟩
    · exact ⟨k,.inr (by constructor <;> linarith [h.1,h.2])⟩
  · intro j
    rw [blocker_iff ls.1.1.1,blocker_iff lu.1.1.1,tie.block]

/-- Fix the partner and common time before choosing even the first longest
gap. For any blocked instance this gap is different from every longest one. -/
theorem common_partner (a b : ℕ) (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) :
    ∃ z v p : ℝ, Gap a b z v ∧ z≤p ∧ p≤v ∧
    ∀ s t : ℝ, LongestGap a b s t → ∀ w : ℕ, Blocker a b w s t → ∀ k : ℤ,
      5/16 < |w*z-k| ∧ 23/56 ≤ |w*p-k| ∧
      ∀ x, z≤x → x≤v → 7/24 < |w*x-k| := by
  by_cases has : ∃ s t : ℝ, LongestGap a b s t ∧ ∃ w, Blocker a b w s t
  · obtain ⟨s,t,ls,w,f⟩ := has
    have tr (u v : ℝ) (lu : LongestGap a b u v) (j : ℕ) (h : Blocker a b j u v) :=
      ((unique_when_blocked ha hb cop ls lu f).2 j).mpr h
    rcases adjacent_two_gap a b ha hb cop s t ls ⟨w,f⟩ with
      ⟨z,v,p,_,sg,_,_,l,r,ok⟩|⟨z,v,p,_,sg,_,_,l,r,ok⟩
    · exact ⟨z,v,p,sg,l,r,fun u y lu j h => ok j (tr u y lu j h)⟩
    · refine ⟨z,v,p,sg,l,r,?_⟩
      intro u y lu j h
      apply ok
      obtain ⟨fast,attack⟩ := (blocker_iff ls.1.1.1).mp (tr u y lu j h)
      rw [blocker_iff (neg_le_neg ls.1.1.1),mul_neg,mul_neg]
      exact ⟨fast,blocks_neg attack⟩
  · obtain ⟨s,t,g⟩ := (primitive_two_gap a b ha hb cop).1
    exact ⟨s,t,s,g.1,le_rfl,g.1.1.1,fun x y l w h => (has ⟨x,y,l,w,h⟩).elim⟩

end Eleven
#print axioms Eleven.unique_when_blocked
#print axioms Eleven.common_partner
