import Seven.Sound
import Seven.Batches

namespace Eleven.Seven

variable {a b w : ℕ} {s t : ℝ}

private theorem bounded_row (ha : 0<a) (hb : 0<b) (g : a.Coprime b)
    (small : 4*a+2*b<8192) (dir : b≤2*a+30 ∧ 2*a≤b+30)
    (ne : ¬Exceptional a b) (slow : ¬Quick a b) : finiteTest a b=true := by
  let i := (a-1)/16
  let j := (a-1)%16
  have main := List.all_eq_true.mp batches i (List.mem_range.mpr (by unfold i; omega))
  unfold batch at main
  have row := List.all_eq_true.mp main j (List.mem_range.mpr (by unfold j; omega))
  rw [show 16*i+j+1=a by unfold i j; omega] at row
  unfold runRow at row
  let k := b+30-2*a
  have item := List.all_eq_true.mp row k (List.mem_range.mpr (by unfold k; omega))
  dsimp only at item
  rw [show 2*a+k-30=b by unfold k; omega] at item
  simp only [Bool.or_eq_true,decide_eq_true_eq] at item
  rcases item with (zero|too|nc|bad|fast)|ok
  · omega
  · omega
  · exact (nc g).elim
  · exact (ne bad).elim
  · exact (slow fast).elim
  · exact ok

theorem needed (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (ne : ¬Exceptional a b)
    (ls : Longest a b s t) (fast : 4*a+2*b<w) (blk : Blocks w s t) :
    2*(a:ℝ)≤b ∧ 3<2*((2*(a:ℝ)+2*b)*(t-s)) := by
  by_cases big : 8192≤4*a+2*b
  · exact criterion ha hb cop big ls fast blk
  let H := 4*(a:ℝ)+2*b
  let D := 2*(a:ℝ)+2*b
  let E := 3*(a:ℝ)+2*b
  let n : ℤ := (b:ℤ)-2*a
  have ap : 0<(a:ℝ) := by exact_mod_cast ha
  have bp : 0<(b:ℝ) := by exact_mod_cast hb
  have dp : 0<D := by unfold D; positivity
  have dh : D<H := by unfold D H; linarith
  have hp := dp.trans dh
  have ep : 0<E := by unfold E; positivity
  have he : 8*E=7*H+2*n := by unfold E H n; push_cast; ring
  have hd : 4*D=3*H+2*n := by unfold D H n; push_cast; ring
  have nreal : (n:ℝ)=b-2*(a:ℝ) := by unfold n; push_cast; ring
  have fp : H+1≤(w:ℝ) := by unfold H; exact_mod_cast fast
  have lp := sub_nonneg.mpr ls.1.1
  have wc := block_length blk
  have cap : H*(t-s)<2 := by linarith only [mul_le_mul_of_nonneg_right fp lp,wc,lp]
  have off : (offset a b:ℝ)≤31 := by
    exact_mod_cast (show offset a b≤31 by have := offset_lt a b; omega)
  have cr : 7*H-2*offset a b ≤ 4*H*E*(t-s) := by
    by_cases h : 2*offset a b≤7*(4*a+2*b)
    · obtain ⟨x,y,seg,eq⟩ := corner ha hb cop h
      unfold H E
      rw [← eq]
      exact mul_le_mul_of_nonneg_left (ls.2 x y seg) (by positivity)
    · have lt : 7*H<2*(offset a b:ℝ) := by unfold H; exact_mod_cast (lt_of_not_ge h)
      exact le_trans (by linarith : 7*H-2*offset a b≤0) (mul_nonneg (by positivity) lp)
  by_contra bad
  have fail : n<0 ∨ D*(t-s)≤3/2 := by
    by_cases q : n<0
    · exact .inl q
    · have nn : 0≤(n:ℝ) := by exact_mod_cast (show 0≤n by omega)
      right
      by_contra! high
      unfold D at high
      exact bad ⟨by linarith,by linarith⟩
  have cr' : 7*H-62≤4*H*E*(t-s) := by linarith only [off,cr]
  have dir := range_of_failure dp dh ep he hd fail cap cr'
  have slow : ¬Quick a b := by
    intro test
    have q : 8*H*E+2*(H+1)*offset a b≤7*(H+1)*H ∨
        (2*(a:ℝ)≤b ∧ 6*H*E+2*D*offset a b<7*D*H) := by
      unfold H D E
      unfold Quick at test
      exact_mod_cast test
    rcases q with left|⟨ab,right⟩
    · have wl : (H+1)*(t-s)<2 := by linarith only [mul_le_mul_of_nonneg_right fp lp,wc]
      linarith only [left,mul_le_mul_of_nonneg_left cr (by positivity : 0≤H+1),
        mul_lt_mul_of_pos_left wl (mul_pos hp ep)]
    · apply bad
      refine ⟨ab,?_⟩
      change 3<2*(D*(t-s))
      apply (mul_lt_mul_iff_right₀ (mul_pos hp ep)).mp
      linarith only [right,mul_le_mul_of_nonneg_left cr dp.le]
  have dom : b≤2*a+30 ∧ 2*a≤b+30 := by unfold n at dir; omega
  have test := bounded_row ha hb cop (lt_of_not_ge big) dom ne slow
  have shape : 256≤4*a+2*b → Near H D E (t-s) := by
    intro height
    apply near (n:=(n:ℝ)) _ _ he hd cap cr'
    · unfold H; exact_mod_cast height
    · exact_mod_cast dir
  exact bad (test_sound ha hb cop ls shape fast blk test)

theorem all_but_seven (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (ne : ¬Exceptional a b)
    (ls : Longest a b s t) (fast : 4*a+2*b<w) (blk : Blocks w s t) :
    Jump a b s t ∨ Jump a b (-t) (-s) := by
  have cond := needed ha hb cop ne ls fast blk
  exact long_neighbor (by exact_mod_cast ha) cond.1 ls cond.2

end Eleven.Seven
#print axioms Eleven.Seven.all_but_seven
