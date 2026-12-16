import Seven.Classify

/-! Direct treatment of the seven cases where the automatic width condition
can fail. All times in this file are in eighths of a lap. -/
namespace Eleven.Seven

variable {a b e l r d : ℕ} {S T Z V P s t : ℝ}

/-- The only starts supporting length (r-l)/d are l/d and 8-r/d. -/
def scan (a b l r d : ℕ) : Bool :=
  (speeds a b).all fun v => (List.range v).all fun j =>
    let p := (8*j+1)*d
    !allStrips a b p (v*(r-l)) (v*d) || decide (p=v*l ∨ p+v*r=8*v*d)

def Pinned (a b : ℕ) (S T : ℝ) : Prop :=
  Segment a b S T ∧ Lower a b S ∧ Lower a b (-T) ∧
    ∃ l r d : ℕ, 0<d ∧ l≤r ∧ d*S=l ∧ d*T=r ∧ scan a b l r d=true

theorem translate_lower (h : Lower a b S) (z : ℤ) : Lower a b (S+8*z) := by
  obtain ⟨v,hv,i,eq⟩ := h
  obtain ⟨w,hw,rfl⟩ := row_nat.mp hv
  refine ⟨w,hv,i+w*z,?_⟩
  push_cast; linarith

theorem translate_segment (h : Segment a b S T) (z : ℤ) :
    Segment a b (S+8*z) (T+8*z) := by
  refine ⟨by linarith [h.1],Six.iff_forall.mpr ?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := row_nat.mp hv
  obtain ⟨i,lo,hi⟩ := Six.iff_forall.mp h.2 w hv
  refine ⟨i+w*z,?_,?_⟩ <;> push_cast <;> linarith

theorem pin_start (ha : 0<a) (hb : 0<b) (pin : Pinned a b S T) (ls : Longest a b s t) :
    ∃ z : ℤ, s=S+8*z ∨ s= -T+8*z := by
  obtain ⟨sg,_,_,l,r,d,hd,lr,x,y,checked⟩ := pin
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨u,ru,i,eq⟩ := ls.lower ap bp
  obtain ⟨v,hv,rfl⟩ := row_nat.mp ru
  have vp := speed_pos ha hb hv
  obtain ⟨j,k,jv,s₀⟩ := contact_rep vp eq
  have read := List.all_eq_true.mp (List.all_eq_true.mp checked v hv) j
    (List.mem_range.mpr jv)
  let p := (8*j+1)*d
  let f := v*d
  have fp := Nat.mul_pos vp hd
  have pos : 0 < (f:ℝ) := by exact_mod_cast fp
  have start : (f:ℝ)*s=p+8*(k:ℝ)*f := by
    unfold f p
    push_cast at s₀ ⊢
    linarith only [congrArg ((d:ℝ) * ·) s₀]
  have len : (f:ℝ)*(s+(T-S)-s)=((v*(r-l):ℕ):ℝ) := by
    unfold f
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub lr]
    linarith only [congrArg ((v:ℝ) * ·) x,congrArg ((v:ℝ) * ·) y]
  have subsg : Segment a b s (s+(T-S)) := by
    refine (segment_iff ap bp).mpr ⟨by linarith [sg.1],?_⟩
    intro z lz rz
    exact ((segment_iff ap bp).mp ls.1).2 z lz (by linarith [ls.2 _ _ sg])
  have ok := (allStrips_iff fp start len a b).mpr subsg
  change (!allStrips a b p (v*(r-l)) f || decide (p=v*l ∨ p+v*r=8*v*d))=true at read
  change allStrips a b p (v*(r-l)) f = true at ok
  simp only [ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at read
  rcases read with q|q
  · refine ⟨k,.inl ?_⟩
    apply mul_left_cancel₀ pos.ne'
    have p' : (p:ℝ)=v*(l:ℝ) := by exact_mod_cast q
    unfold f at start ⊢
    push_cast at start ⊢
    linarith only [start,p',congrArg ((v:ℝ) * ·) x]
  · refine ⟨k+1,.inr ?_⟩
    apply mul_left_cancel₀ pos.ne'
    have p' : (p:ℝ)+v*(r:ℝ)=8*(v:ℝ)*d := by exact_mod_cast q
    unfold f at start ⊢
    push_cast at start ⊢
    linarith only [start,p',congrArg ((v:ℝ) * ·) y]

theorem orient (ha : 0<a) (hb : 0<b) (pin : Pinned a b S T) (ls : Longest a b s t) :
    ∃ z : ℤ, (s=S+8*z ∧ t=T+8*z) ∨ (-t=S+8*z ∧ -s=T+8*z) := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have dist := ls.2 _ _ pin.1
  obtain ⟨z,h|h⟩ := pin_start ha hb pin ls
  · refine ⟨z,.inl ⟨h,?_⟩⟩
    have exit : Lower a b (-(T+8*z)) := by
      simpa only [Int.cast_neg,mul_neg,neg_add] using translate_lower pin.2.2.1 (-z)
    exact upper_end ap bp exit ls.1 (by linarith [pin.1.1]) (by linarith)
  · have exit : Lower a b (-(-S+8*z)) := by
      simpa only [Int.cast_neg,mul_neg,neg_add,neg_neg] using translate_lower pin.2.1 (-z)
    have endpt := upper_end ap bp exit ls.1 (by linarith [pin.1.1]) (by linarith)
    refine ⟨-z,.inr ⟨?_,?_⟩⟩ <;> push_cast <;> linarith

/-- Geometry for the partner immediately following an oriented example. -/
structure NextGap (a b e : ℕ) (T Z V : ℝ) : Prop where
  speed : Row a b e
  wall : ∃ k : ℤ, (e:ℝ)*T=8*k+7
  step : (e:ℝ)*(Z-T)=2
  clear : Segment a b Z V
  last : Lower a b (-V)

theorem NextGap.shift (ha : 0<a) (hb : 0<b) (j : NextGap a b e T Z V) (z : ℤ) :
    T+8*z<Z+8*z ∧ (e:ℝ)*(Z+8*z-(T+8*z))=2 ∧
    MaximalSegment a b (Z+8*z) (V+8*z) ∧
    ∀ x, T+8*z<x → x<Z+8*z → ¬Good e x := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have ep := j.speed.pos ap bp
  obtain ⟨k,wall⟩ := j.wall
  have eq : (e:ℝ)*(T+8*z)=8*((k+e*z:ℤ):ℝ)+7 := by push_cast; linarith
  have step : (e:ℝ)*(Z+8*z-(T+8*z))=2 := by linarith only [j.step]
  have first : Lower a b (Z+8*z) := by
    refine ⟨e,j.speed,k+e*z+1,?_⟩
    push_cast; linarith
  have last : Lower a b (-(V+8*z)) := by
    simpa only [Int.cast_neg,mul_neg,neg_add] using translate_lower j.last (-z)
  have sg := translate_segment j.clear z
  refine ⟨sub_pos.mp (pos_of_mul_pos_right (by linarith : 0<(e:ℝ)*(Z+8*z-(T+8*z))) ep.le),
    step,⟨sg,?_⟩,?_⟩
  · intro x y g lx hy
    exact ⟨lower_start ap bp first g lx (sg.1.trans hy),
      upper_end ap bp last g (lx.trans sg.1) hy⟩
  · intro x l h
    apply bad_between (k:=k+e*z+1) <;> push_cast <;>
      linarith [mul_lt_mul_of_pos_left l ep,mul_lt_mul_of_pos_left h ep]

end Eleven.Seven
