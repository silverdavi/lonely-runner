import Seven.Cover

/-! Soundness of the exact bounded calculation. -/
namespace Eleven.Seven

variable {a b w v j m d : ℕ} {s t : ℝ}

private theorem inspect {k : ℤ} (ha : 0<a) (hb : 0<b) (hw : 0<w) (hd : 0<d)
    (vp : 0<v) (s₀ : (v:ℝ)*s=j+8*(k:ℝ)*v)
    (long : Longest a b s t) (low : (m:ℝ) ≤ d*(t-s))
    (valid : inspectStart a b w (j*d) (v*m) (v*d) = true) : ¬Blocks w s t := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have wp : 0 < (w:ℝ) := by exact_mod_cast hw
  let p := j*d
  let n := v*m
  let f := v*d
  let r := s+(m:ℝ)/d
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have fp : 0 < f := Nat.mul_pos vp hd
  have eqr : (d:ℝ)*(r-s)=m := by
    unfold r
    rw [add_sub_cancel_left,mul_div_cancel₀ _ dp.ne']
  have sr : s ≤ r := le_add_of_nonneg_right (by positivity)
  have rt : r ≤ t := by
    apply (mul_le_mul_iff_right₀ dp).mp
    linarith
  have sg : Segment a b s r := by
    apply (segment_iff ap bp).mpr
    exact ⟨sr,fun z sz zr => ((segment_iff ap bp).mp long.1).2 z sz (zr.trans rt)⟩
  have start : (f:ℝ)*s = p+8*(k:ℝ)*f := by
    unfold f p
    push_cast at s₀ ⊢
    linarith only [congrArg ((d:ℝ) * ·) s₀]
  have len : (f:ℝ)*(r-s)=n := by
    unfold f n
    push_cast
    linarith only [congrArg ((v:ℝ) * ·) eqr]
  have fin : (f:ℝ)*r = (↑(p+n:ℕ):ℝ)+8*(k:ℝ)*f := by
    push_cast; linarith
  have ok := (allStrips_iff fp start len a b).mpr sg
  change inspectStart a b w p n f = true at valid
  simp [inspectStart,ok] at valid
  intro h
  apply (blocks_iff wp long.1.1).mp h
  rcases valid with left|right
  · exact ⟨s,le_rfl,long.1.1,strip_point fp start left⟩
  · exact ⟨r,sr,rt,strip_point fp fin right⟩
theorem visit_sound (ha : 0<a) (hb : 0<b) (hw : 0<w) (hd : 0<d)
    (g : a.Coprime b) (ls : Longest a b s t) (bound : (m:ℝ)≤d*(t-s))
    (shape : 256≤4*a+2*b → Near (4*a+2*b) (2*a+2*b) (3*a+2*b) (t-s))
    (tested : visit a b w m d=true) : ¬Blocks w s t := by
  unfold visit at tested
  split at tested
  · exact inspectContacts_sound ha hb hw hd ls bound tested
  · have f := shape (by omega)
    have ap : 0 < (a:ℝ) := by exact_mod_cast ha
    have bp : 0 < (b:ℝ) := by exact_mod_cast hb
    rcases find_probe g ap bp ls f with ⟨p,mem,ok⟩|⟨p,mem,ok⟩
    · obtain ⟨vp,k,eq⟩ := ok
      exact inspect ha hb hw hd vp eq ls bound (List.all_eq_true.mp tested p mem)
    · obtain ⟨vp,k,eq⟩ := ok
      intro blk
      exact inspect (m:=m) ha hb hw hd vp eq ls.neg (by linarith)
        (List.all_eq_true.mp tested p mem) (blocks_neg blk)

private theorem test_offer (c : Offer) (ha : 0<a) (hb : 0<b) (g : a.Coprime b) (ls : Longest a b s t)
    (shape : 256≤4*a+2*b → Near (4*a+2*b) (2*a+2*b) (3*a+2*b) (t-s))
    (fast : 4*a+2*b<w) (blk : Blocks w s t) (test : (let H := 4*a+2*b
      ((decide (0<c.d ∧ 0<c.m) && allStrips a b c.l c.m c.d) &&
      (decide (2*a≤b ∧ 3*c.d<2*(2*a+2*b)*c.m) ||
        (List.range (2*c.d/c.m-H)).all fun i =>
          decide (2*c.d ≤ (H+1+i)*c.m) || visit a b (H+1+i) c.m c.d)))=true) :
    2*(a:ℝ)≤b ∧ 3<2*((2*(a:ℝ)+2*b)*(t-s)) := by
  let H := 4*a+2*b
  change ((decide (0<c.d ∧ 0<c.m) && allStrips a b c.l c.m c.d) &&
    (decide (2*a≤b ∧ 3*c.d<2*(2*a+2*b)*c.m) ||
      (List.range (2*c.d/c.m-H)).all fun i =>
        decide (2*c.d ≤ (H+1+i)*c.m) || visit a b (H+1+i) c.m c.d))=true at test
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨hd,hm⟩,safe⟩,tst⟩ := test
  let x := (c.l:ℝ)/c.d
  let y := x+(c.m:ℝ)/c.d
  have dp : 0 < (c.d:ℝ) := by exact_mod_cast hd
  have sx : (c.d:ℝ)*x=c.l+8*((0:ℤ):ℝ)*c.d := by
    unfold x; rw [mul_div_cancel₀ _ dp.ne']; simp
  have sy : (c.d:ℝ)*(y-x)=c.m := by
    unfold y; rw [add_sub_cancel_left,mul_div_cancel₀ _ dp.ne']
  have seg := (allStrips_iff hd sx sy a b).mp safe
  have low : (c.m:ℝ) ≤ c.d*(t-s) := sy ▸
    (mul_le_mul_of_nonneg_left (ls.2 x y seg) dp.le)
  rcases tst with ⟨ab,ineq⟩|search
  · refine ⟨by exact_mod_cast ab,?_⟩
    apply (mul_lt_mul_iff_right₀ dp).mp
    have l : 3*(c.d:ℝ)<2*(2*(a:ℝ)+2*b)*c.m := by exact_mod_cast ineq
    linarith only [l,mul_le_mul_of_nonneg_left low (by positivity : 0≤2*(a:ℝ)+2*b)]
  have lim : w*c.m < 2*c.d := by
    have lim' : (w:ℝ)*c.m < 2*c.d := by
      linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg w),
        mul_lt_mul_of_pos_left (block_length blk) dp]
    exact_mod_cast lim'
  have cap : w ≤ 2*c.d/c.m := (Nat.le_div_iff_mul_le hm).mpr lim.le
  let i := w-(H+1)
  have hi : i < 2*c.d/c.m-H := by unfold i H; omega
  have item := List.all_eq_true.mp search i (List.mem_range.mpr hi)
  rw [show H+1+i=w by unfold i H; omega] at item
  simp only [Bool.or_eq_true,decide_eq_true_eq] at item
  rcases item with impossible|checked
  · exact (impossible.not_gt lim).elim
  exact (visit_sound ha hb (by omega) hd g ls low shape checked blk).elim

theorem test_sound (ha : 0<a) (hb : 0<b) (g : a.Coprime b) (ls : Longest a b s t)
    (shape : 256≤4*a+2*b → Near (4*a+2*b) (2*a+2*b) (3*a+2*b) (t-s))
    (fast : 4*a+2*b<w) (blk : Blocks w s t) (test : finiteTest a b=true) :
    2*(a:ℝ)≤b ∧ 3<2*((2*(a:ℝ)+2*b)*(t-s)) :=
  test_offer (bestOffer a b) ha hb g ls shape fast blk test

end Eleven.Seven
