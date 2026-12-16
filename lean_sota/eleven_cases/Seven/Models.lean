import Seven.Small

namespace Eleven.Seven

/-- All comparisons needed for the six exceptional rows other than (1,2). -/
structure Model (a b : ℕ) (S T Z V P : ℝ) : Prop where
  pin : Pinned a b S T
  next : NextGap a b (3*a+2*b) T Z V
  choose : P=S+30/(7*(4*(a:ℝ)+2*b))
  lower : Z≤P
  upper : P≤V
  near : 7/2≤(4*(a:ℝ)+2*b)*(Z-S)
  radius : Z-T≤3/2*(T-S)
  inside : P-T≤13/7*(T-S)
  whole : V-T≤7/3*(T-S)

variable {a b : ℕ} {S T Z V P : ℝ}

theorem Model.jump (ha : 0<a) (hb : 0<b) (m : Model a b S T Z V P) (z : ℤ) :
    Jump a b (S+8*z) (T+8*z) := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  let H := 4*(a:ℝ)+2*b
  have hp : 0<H := by unfold H; positivity
  obtain ⟨tz,step,adj,none⟩ := m.next.shift ha hb z
  push_cast at step none
  have eq : H*(P-S) = 30/7 := by
    rw [m.choose,add_sub_cancel_left]
    unfold H; field_simp
  have sz : 0<Z-S := by linarith [m.pin.1.1]
  have sp : 0<P-S := by linarith [m.lower]
  refine ⟨Z+8*z,V+8*z,P+8*z,tz,step,adj,none,?_,by linarith [m.lower],
    by linarith [m.upper],?_⟩
  · rw [show S+8*z+30/(7*(4*(a:ℝ)+2*b))=P+8*z by linarith only [m.choose]]
    exact (max_eq_right (by linarith [m.lower])).symm
  intro w hw blk
  change H<w at hw
  have wp := hp.trans hw
  have lim := block_length blk
  have lo : 7/2<w*(Z-S) := by
    have near : 7/2≤H*(Z-S) := m.near
    exact near.trans_lt (mul_lt_mul_of_pos_right hw sz)
  have hi : 30/7<w*(P-S) := eq ▸ mul_lt_mul_of_pos_right hw sp
  obtain ⟨k,l,r⟩ := blk
  refine ⟨Jump.beyond (k:=k) (by linarith) (by linarith [mul_le_mul_of_nonneg_left m.radius wp.le]),
    Jump.beyond (k:=k) (by linarith) (by linarith [mul_le_mul_of_nonneg_left m.inside wp.le]),
    ?_⟩
  intro x sx xt
  apply Jump.beyond (k:=k)
  · linarith [mul_le_mul_of_nonneg_left sx wp.le]
  · linarith [mul_le_mul_of_nonneg_left xt wp.le,mul_le_mul_of_nonneg_left m.whole wp.le]

/-- The exact integer blocker lists of the exceptional rows. -/
def Listed (a b : ℕ) (S T : ℝ) (W : List ℕ) : Prop :=
  ∀ w : ℕ, (4*a+2*b<w ∧ Blocks w S T) ↔ w∈W

theorem blocks_translate {w : ℕ} (z : ℤ) :
    Blocks w (S+8*z) (T+8*z) ↔ Blocks w S T := by
  constructor
  · rintro ⟨m,l,r⟩
    refine ⟨m-w*z,?_,?_⟩ <;> push_cast <;> linarith
  · rintro ⟨m,l,r⟩
    refine ⟨m+w*z,?_,?_⟩ <;> push_cast <;> linarith

theorem listed_criterion (w a b p q d : ℕ) (hd : 0<d) (S T : ℝ)
    (x : d*S=p) (y : d*T=q) :
    (4*a+2*b<w ∧ Blocks w S T) ↔
      (4*a+2*b<w ∧ ∃ k : ℤ, (8*k-1)*d<(w:ℤ)*p ∧ (w:ℤ)*q<(8*k+1)*d) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have left := congrArg ((w:ℝ) * ·) x
  have right := congrArg ((w:ℝ) * ·) y
  unfold Blocks
  apply and_congr_right
  intro _
  apply exists_congr
  intro k
  have l : 8*(k:ℝ)-1 < w*S ↔ (8*k-1)*d<(w:ℤ)*p := by
    rw [← mul_lt_mul_iff_left₀ dp,show (w:ℝ)*S*d=w*(p:ℝ) by linarith only [left]]
    norm_cast
  have r : (w:ℝ)*T<8*k+1 ↔ (w:ℤ)*q<(8*k+1)*d := by
    rw [← mul_lt_mul_iff_left₀ dp,show (w:ℝ)*T*d=w*(q:ℝ) by linarith only [right]]
    norm_cast
  rw [l,r]

end Eleven.Seven
