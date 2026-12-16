import Example.Optimum

/-! A kernel-checkable global maximin certificate for 49,704 blockers. -/
namespace Eleven.Large

/-- The two ordinary endpoints and the set of all faster speeds that fail
to clear even a single time between them. -/
noncomputable def left : ℝ := 162506009/208016008
noncomputable def right : ℝ := 287513519/368032016

theorem actual (w : ℕ) :
    w ∈ candidates ↔ 48004002 < w ∧ ¬∃ x, left ≤ x ∧ x ≤ right ∧ Away w x := by
  rw [mem_candidates]
  have el : 8*left=s := by norm_num [left,s]
  have er : 8*right=t := by norm_num [right,t]
  constructor
  · rintro ⟨hw,blk⟩
    have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0<w by unfold H at hw; omega)
    refine ⟨hw,?_⟩
    rintro ⟨x,l,r,g⟩
    exact (blocks_iff wp segment.1).mp blk ⟨8*x,by linarith,by linarith,(away_iff _ _).mp g⟩
  · rintro ⟨hw,h⟩
    have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0<w by omega)
    refine ⟨hw,(blocks_iff wp segment.1).mpr ?_⟩
    rintro ⟨x,l,r,g⟩
    apply h
    refine ⟨x/8,by linarith,by linarith,(away_iff _ _).mpr ?_⟩
    rwa [show 8*(x/8)=x by ring]

/-- All quantities here are ordinary times and distances in laps.
The final clause says no slower-safe point of the circle does better. -/
theorem example_49704 :
    LongestGap 2000000 20002001 left right ∧
    (∀ w, w ∈ candidates ↔ 48004002 < w ∧ ¬∃ x, left ≤ x ∧ x ≤ right ∧ Away w x) ∧
    candidates.card = 49704 ∧
    Attains (78575987/100581283) ∧
    (∀ x : ℝ, 0≤x → x≤1 →
      (Attains x ↔ x=78575987/100581283 ∨ x=22005296/100581283)) ∧
    ∀ x : ℝ, 0≤x → x≤1 → Safe 2000000 20002001 x →
      ∃ w ∈ candidates, ∃ k : ℤ, |(w:ℝ)*x-k| ≤ 47485943/100581283 := by
  refine ⟨?_,actual,number,best_attains,?_,upper⟩
  · rw [show left=s/8 by norm_num [s,left],show right=t/8 by norm_num [t,right]]
    exact ordinary_longest
  · intro x l r
    rw [unique x l r,show 1-best=22005296/100581283 by norm_num [best]]
    rfl

end Eleven.Large

#print axioms Eleven.Large.example_49704
