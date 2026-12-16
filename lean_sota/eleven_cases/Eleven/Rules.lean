import Eleven.Corner

/-!
Three ways to spend the same lower bound. The second rule uses an
early point that works for the entire range of widths.
-/
namespace Eleven

def Settled (a b : ℕ) : Prop :=
  (∃ s t, Segment a b s t) ∧ ∀ s t, Longest a b s t → Defended a b s t

def Easy (a b : ℕ) : Prop :=
  7*(4*a+2*b) ≥ 8*(3*a+2*b)+2*offset a b ∨
  (a ≤ b ∧ b ≤ 3*a ∧
    35*(3*a+b)*(4*a+2*b) ≥ 24*(4*a+2*b)*(3*a+2*b)+10*offset a b*(3*a+b)) ∨
  (2*a ≤ b ∧
    7*(2*a+2*b)*(4*a+2*b) > 6*(4*a+2*b)*(3*a+2*b)+2*offset a b*(2*a+2*b))

instance (a b : ℕ) : Decidable (Easy a b) := by unfold Easy; infer_instance

theorem width_rule {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : Longest a b s t) (h : 2 ≤ (4*a+2*b)*(t-s)) : Defended a b s t := by
  refine ⟨s,g.edge ha hb,?_⟩
  intro w hw block
  linarith only [h,block_length block,mul_le_mul_of_nonneg_right hw.le
    (sub_nonneg.mpr g.1.1)]

/-- The scaled time 9 / (3a+b) is an endpoint in the balanced regime. -/
theorem early_rule {a b s t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 3*a)
    (bound : 6 ≤ 5*(3*a+b)*(t-s)) : Defended a b s t := by
  have cp : 0 < 3*a+b := by linarith
  let z := 9/(3*a+b)
  have zp : 0 < z := by unfold z; positivity
  have ez : (3*a+b)*z=9 := mul_div_cancel₀ _ cp.ne'
  have h₁ := mul_le_mul_of_nonneg_right hab zp.le
  have h₂ := mul_le_mul_of_nonneg_right hba zp.le
  refine ⟨z,⟨?_,3*a+b,.inr (.inr (.inl rfl)),1,.inl ?_⟩,?_⟩
  · refine ⟨⟨0,?_,?_⟩,⟨0,?_,?_⟩,⟨1,?_,?_⟩,⟨1,?_,?_⟩,⟨1,?_,?_⟩,⟨1,?_,?_⟩⟩ <;>
      push_cast <;> linarith only [h₁,h₂,ez]
  · push_cast; linarith
  · intro w hw block
    have wp : 0 < (w:ℝ) := by linarith
    have r : 3*(w:ℝ) < 5*(3*a+b) := by
      linarith only [mul_lt_mul_of_pos_left (block_length block) cp,
        mul_le_mul_of_nonneg_left bound wp.le]
    refine ⟨1,?_,?_⟩ <;> push_cast
    · linarith only [ez,mul_lt_mul_of_pos_right (show 3*a+b < (w:ℝ) by linarith) zp]
    · linarith only [ez,mul_lt_mul_of_pos_right r zp]

theorem easy_settled {a b : ℕ} (h₁ : 0 < a) (h₂ : 0 < b) (g : a.Coprime b)
    (easy : Easy a b) : Settled a b := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h₁
  have hb : 0 < (b:ℝ) := by exact_mod_cast h₂
  let C := 3*(a:ℝ)+b
  let D := 2*(a:ℝ)+2*b
  let E := 3*(a:ℝ)+2*b
  let H := 4*(a:ℝ)+2*b
  let e := (offset a b:ℝ)
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < D := by unfold D; positivity
  have ep : 0 < E := by unfold E; positivity
  have hp : 0 < H := by unfold H; positivity
  have rules :
      7*H ≥ 8*E+2*e ∨
      ((a:ℝ) ≤ b ∧ (b:ℝ) ≤ 3*a ∧ 35*C*H ≥ 24*H*E+10*e*C) ∨
      (2*(a:ℝ) ≤ b ∧ 7*D*H > 6*H*E+2*e*D) := by
    unfold C D E H e
    unfold Easy at easy
    exact_mod_cast easy
  have nonneg : 2*e ≤ 7*H := by
    rcases rules with h|⟨_,_,h⟩|⟨_,h⟩
    · linarith
    · apply (mul_le_mul_iff_right₀ cp).mp
      linarith only [h,mul_pos hp ep]
    · apply (mul_le_mul_iff_right₀ dp).mp
      linarith only [h,mul_pos hp ep]
  have n : 2*offset a b ≤ 7*(4*a+2*b) := by
    unfold e H at nonneg
    exact_mod_cast nonneg
  obtain ⟨x,y,seg,eq⟩ := corner h₁ h₂ g n
  refine ⟨⟨x,y,seg⟩,?_⟩
  intro s t longest
  have low : 7*H-2*e ≤ 4*H*E*(t-s) := by
    rw [← show 4*H*E*(y-x)=7*H-2*e from eq]
    exact mul_le_mul_of_nonneg_left (longest.2 x y seg) (by positivity)
  rcases rules with r|⟨ab,ba,r⟩|⟨ab,r⟩
  · apply width_rule ha hb longest
    change 2 ≤ H*(t-s)
    apply (mul_le_mul_iff_right₀ ep).mp
    linarith only [low,r]
  · apply early_rule ha ab ba
    change 6 ≤ 5*C*(t-s)
    apply (mul_le_mul_iff_right₀ (mul_pos hp ep)).mp
    linarith only [r,mul_le_mul_of_nonneg_left low cp.le]
  · apply Strong.defended
    apply long_transfer ha ab longest.1
    change 3 < 2*(D*(t-s))
    apply (mul_lt_mul_iff_right₀ (mul_pos hp ep)).mp
    linarith only [r,mul_le_mul_of_nonneg_left low dp.le]

/-- The complement of the three analytic rules lies in a finite triangle. -/
theorem cutoff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ¬Easy a b) :
    a < 88 ∧ b < 2*a+31 := by
  have e := offset_lt a b
  have no₁ : ¬7*(4*a+2*b) ≥ 8*(3*a+2*b)+2*offset a b := fun m => h (.inl m)
  have bd : b < 2*a+31 := by
    by_contra! big
    apply h
    refine .inr (.inr ⟨by omega,?_⟩)
    nlinarith only [ha,Nat.mul_le_mul_right (4*a+2*b) (show 2*a+offset a b ≤ b by omega),
      (show 0 < 4*a+2*b by omega),big, e,
      Nat.mul_le_mul_right (2*a+2*b) (show offset a b ≤ 31 by omega),
      Nat.mul_le_mul_right (4*a+2*b) big]
  refine ⟨?_,bd⟩
  by_contra! big
  apply h
  have ab : a ≤ b := by omega
  refine .inr (.inl ⟨ab,by omega,?_⟩)
  have diff : 24*(3*a+2*b)+213 ≤ 35*(3*a+b) := by omega
  have dom : 310*(3*a+b) ≤ 213*(4*a+2*b) := by omega
  nlinarith only [dom, Nat.mul_le_mul_right (4*a+2*b) diff,
    Nat.mul_le_mul_right (3*a+b) (show offset a b ≤ 31 by omega)]

end Eleven
