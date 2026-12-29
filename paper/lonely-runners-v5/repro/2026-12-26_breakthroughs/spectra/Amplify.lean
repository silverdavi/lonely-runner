import Collision
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 700000

/-- The gaps in cyclic order are 1/4 + a, 1/4 + b, 1/4 + c, 1/4 + e.
Multipliers equal to one modulo eight preserve the quarter-turn constants. -/
def unitGrid (a b c : ℝ) (j : ℕ) : Phase 4 :=
  let l : ℝ := 8*j+1
  ![0,-(1/4+l*a),-(1/2+l*(a+b)),-(3/4+l*(a+b+c))]

theorem amplify {M δ a : ℝ} (dp : 0 < δ) (mp : 0 < M) (big : 100 ≤ M*δ)
    (lower : 1 ≤ 4*M*a) (upper : a ≤ 2*δ) :
    ∃ j : ℕ, 8*(j:ℝ)+1 ≤ 8*M*(11*δ/10) ∧
      2*δ < (8*j+1)*a ∧ (8*j+1)*a ≤ 20*δ := by
  have ap : 0 < a := pos_of_mul_pos_right (show 0 < 4*M*a by linarith) (by positivity)
  let b := ⌊2*δ/(8*a)⌋₊
  have l : (b:ℝ) ≤ 2*δ/(8*a) := Nat.floor_le (by positivity)
  have u : 2*δ/(8*a) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at l
  rw [div_lt_iff₀ (by positivity)] at u
  have f : (b:ℝ) ≤ M*δ := by
    apply le_of_mul_le_mul_right _ (show 0 < 8*a by positivity)
    linarith only [l,mul_le_mul_of_nonneg_right lower dp.le]
  refine ⟨b+1,?_⟩
  push_cast;exact ⟨by linarith,by linarith,by linarith⟩

theorem no_unit_grid {M δ a b c e : ℝ}
    (dp : 0 < δ) (du : δ < 1/1000000) (mp : 0 < M) (big : 100 ≤ M*δ)
    (lower : 1 ≤ 4*M*a) (upper : a ≤ 2*δ)
    (sum : a+b+c+e=0) (hb : b ≤ a) (hc : c ≤ a) (he : e ≤ a)
    (cov : ∀ j : ℕ, 8*(j:ℝ)+1 ≤ 8*M*(11*δ/10) →
      Blocks (unitGrid a b c j) (fun _ => 1) (1/8+δ)) : False := by
  obtain ⟨j,hj,l,u⟩ := amplify dp mp big lower upper
  let r : ℝ := 8*j+1
  let v := 1/8+r*a/2
  have rp : 0 ≤ r := by unfold r;positivity
  have s : r*a+r*b+r*c+r*e=0 := by linarith only [congrArg (fun x => r*x) sum]
  have b' := mul_le_mul_of_nonneg_left hb rp
  have c' := mul_le_mul_of_nonneg_left hc rp
  have e' := mul_le_mul_of_nonneg_left he rp
  change 2*δ < r*a at l
  change r*a ≤ 20*δ at u
  have gt : 1/8+δ < v := by unfold v;linarith
  obtain ⟨i,hi⟩ := (cov j hj).cover v
  have h : v ≤ d (unitGrid a b c j i + v*1) := by
    have add (z : ℝ) : d z=d (z+1) := by simpa using (d_shift z 1).symm
    rw [mul_one]
    fin_cases i
    · change v ≤ d (0+v)
      apply d_lower <;> unfold v <;> linarith
    · change v ≤ d (-(1/4+r*a)+v)
      rw [add];apply d_lower <;> unfold v <;> linarith
    · change v ≤ d (-(1/2+r*(a+b))+v)
      rw [add];apply d_lower <;> unfold v <;> linarith
    · change v ≤ d (-(3/4+r*(a+b+c))+v)
      rw [add];apply d_lower <;> unfold v <;> linarith
  exact gt.not_ge (h.trans hi)

#print axioms no_unit_grid
end FixedCore.Third
