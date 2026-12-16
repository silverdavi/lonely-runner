import Eleven.Geometry

/-!
Transfer an interval of possible blocker phases all at once. For long
segments in the unbalanced case the conclusion even holds for real w.
-/
namespace Eleven

/-- Signed phase lies strictly between 5/16 and 1/2 in distance
from a full lap, in ordinary units. -/
def Far (w t : ℝ) : Prop :=
  ∃ k : ℤ, 5 < 2*|w*t - 8*k| ∧ |w*t - 8*k| < 4

theorem Far.neg {w t : ℝ} (h : Far w t) : Far w (-t) := by
  rcases h with ⟨k,l,r⟩
  use -k
  push_cast
  rw [show w * -t - 8 * -(k:ℝ) = -(w*t-8*k) by ring, abs_neg]
  exact ⟨l,r⟩

theorem Far.good {w t : ℝ} (h : Far w t) : Good w t := by
  rcases h with ⟨k,l,r⟩
  rcases le_total (8*(k:ℝ)) (w*t) with r'|r'
  · rw [abs_of_nonneg (sub_nonneg.mpr r')] at l r
    exact ⟨k,by linarith,by linarith⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr r')] at l r
    use k-1
    push_cast
    constructor <;> linarith

/-- General transfer lemma. Here e is the speed controlling the displacement. -/
theorem transfer {e s t r w : ℝ} (he : 0 < e) (hw : e < w)
    (wide : 3 < 2*(e*(t-s))) (lo : 7 ≤ 2*(e*r)) (hi : 4*(e*r) ≤ 15)
    (block : Blocks w s t) : Far w (s+r) := by
  have hp : 0 < r := pos_of_mul_pos_right (by linarith : 0 < e*r) he.le
  have wp : 0 < w := he.trans hw
  have ratio : 3*w < 4*e := by
    have h := mul_lt_mul_of_pos_left (block_length block) he
    have h' := mul_lt_mul_of_pos_left wide wp
    linarith only [h,h']
  have near : 2*(w*r)>7 := by
    linarith only [mul_lt_mul_of_pos_right hw hp,lo]
  have far : w*(r-(t-s)) < 3 := by
    apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [ratio,mul_le_mul_of_nonneg_left hi wp.le,
      mul_lt_mul_of_pos_left wide wp]
  rcases block with ⟨k,l,u⟩
  use k
  rw [abs_of_pos (by linarith : 0 < w*(s+r)-8*k)]
  constructor <;> linarith

/-- A single endpoint usable by all real blockers. -/
def Strong (a b s t : ℝ) : Prop :=
  ∃ z : ℝ, Edge a b z ∧ ∀ w : ℝ, 4*a+2*b < w → Blocks w s t → Far w z

theorem Strong.defended {a b s t : ℝ} (h : Strong a b s t) : Defended a b s t := by
  rcases h with ⟨z,e,g⟩
  exact ⟨z,e,fun w hw blk => (g w hw blk).good⟩

theorem Strong.of_neg {a b s t : ℝ} (h : Strong a b (-t) (-s)) : Strong a b s t := by
  rcases h with ⟨z,e,g⟩
  exact ⟨-z,edge_neg e,fun w hw blk => (g w hw (blocks_neg blk)).neg⟩

private theorem strong_forward {a b s t x y : ℝ} {m n i j k l : ℤ}
    (ha : 0 < a) (hb : 2*a ≤ b)
    (wide : 3 < 2*((2*a+2*b)*(t-s)))
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (c : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (f : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3)) :
    Strong a b s t := by
  have hbp : 0 < b := by linarith
  have ep : 0 < 3*a+2*b := by linarith
  have zp : 0 < (2*a+2*b)*(t-s) := by linarith
  have pos : 0 < t-s := pos_of_mul_pos_right zp (by linarith)
  have hp := mul_pos ha pos
  obtain ⟨d,lo,hi,cert⟩ := c.forward hp (by linarith) f
  let r := d/(3*a+2*b)
  have dr : (3*a+2*b)*r = d := mul_div_cancel₀ _ ep.ne'
  have rp : 0 < r := div_pos (by linarith : 0 < d) ep
  obtain ⟨c',eq⟩ := cert (a*r) (b*r) (mul_pos ha rp)
    (by linarith only [mul_le_mul_of_nonneg_right hb rp.le]) (by linarith)
  refine ⟨s+r,⟨?_,3*a+2*b,.inr (.inr (.inr (.inr (.inl rfl)))),k+1+3*m+2*n,.inl ?_⟩,?_⟩
  · have g : Segment a b (s+r) (s+r) := by
      refine of_cell (m:=m) (n:=n) (x:=x+a*r) (y:=y+b*r)
        (i:=i) (j:=j) (k:=k+1) (l:=l) le_rfl (by linarith) (by linarith) ?_
      simpa only [sub_self, mul_zero] using c'
    exact ((segment_iff ha hbp).mp g).2 _ le_rfl le_rfl
  · push_cast at eq ⊢
    linarith only [hx,hy,eq]
  · intro w hw block
    exact transfer ep (by linarith) (by linarith) (by linarith) (by linarith) block

/-- The main simultaneous transfer, without any integrality assumption. -/
theorem long_transfer {a b s t : ℝ} (ha : 0 < a) (hb : 2*a ≤ b)
    (seg : Segment a b s t)
    (wide : 3 < 2*((2*a+2*b)*(t-s))) : Strong a b s t := by
  have zp : 0 < (2*a+2*b)*(t-s) := by linarith
  have pos : 0 < t-s := pos_of_mul_pos_right zp (by linarith)
  obtain ⟨m,n,i,j,k,l,x,y,hx,hy,c⟩ := to_cell seg
  rcases c.labels (mul_pos ha pos) (by linarith) with f|f|f|f
  · exact strong_forward ha hb wide hx hy c (.inl f)
  · apply Strong.of_neg
    have h := c.reflect
    rw [show t-s = -s- -t by ring] at h
    refine strong_forward (m:=-m-1) (n:=-n-1) ha hb (by linarith) ?_ ?_ h (.inr ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega
  · exact strong_forward ha hb wide hx hy c (.inr f)
  · apply Strong.of_neg
    have h := c.reflect
    rw [show t-s = -s- -t by ring] at h
    refine strong_forward (m:=-m-1) (n:=-n-1) ha hb (by linarith) ?_ ?_ h (.inl ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega

end Eleven
