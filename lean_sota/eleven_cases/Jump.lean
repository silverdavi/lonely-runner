import Eleven

/-!
The analytic jump to the immediately following gap and the best uniform
point bound. No integrality of the speeds and no height cutoff.
-/
namespace Eleven

/-- In scaled units, each distance is in eighths of a lap. -/
def Beyond (w z r : ℝ) : Prop := ∀ k : ℤ, r < |w*z-8*k|

/-- The oriented conclusion. The open interval between gaps is excluded by E.
The three clearance guarantees refer to the very same neighboring gap. -/
def Jump (a b s t : ℝ) : Prop :=
  ∃ z v p : ℝ, t<z ∧ (3*a+2*b)*(z-t)=2 ∧
    MaximalSegment a b z v ∧ (∀ x, t<x → x<z → ¬Good (3*a+2*b) x) ∧
    p = max z (s+30/(7*(4*a+2*b))) ∧ z≤p ∧ p≤v ∧
    ∀ w : ℝ, 4*a+2*b<w → Blocks w s t →
      Beyond w z (5/2) ∧ Beyond w p (23/7) ∧
      ∀ x, z≤x → x≤v → Beyond w x (7/3)

namespace Jump

theorem beyond {w z r : ℝ} {k : ℤ}
    (l : 8*k+r < w*z) (h : w*z < 8*k+(8-r)) : Beyond w z r := by
  intro j
  rcases le_or_gt j k with e|e
  · have d : (j:ℝ) ≤ k := by exact_mod_cast e
    exact lt_of_lt_of_le (by linarith : r < w*z-8*j) (le_abs_self _)
  · have d : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1≤j by omega)
    exact lt_of_lt_of_le (by linarith : r < -(w*z-8*j)) (neg_le_abs _)

/-- One family of estimates for real blockers of any positive gap. -/
theorem sweep {H e s t z v p w : ℝ}
    (eh : e ≤ H) (ep : 0 < e) (tz : t < z) (step : e*(z-t)=2)
    (wide : 3 < 2*(e*(t-s))) (len : v-z ≤ t-s)
    (chosen : p=max z (s+30/(7*H))) (hw : H < w) (blk : Blocks w s t) :
    Beyond w z (5/2) ∧ Beyond w p (23/7) ∧ ∀ x, z≤x → x≤v → Beyond w x (7/3) := by
  have hp := ep.trans_le eh
  have wp := hp.trans hw
  have wl := block_length blk
  have st : s<t := by
    have f := pos_of_mul_pos_right (show 0 < e*(t-s) by linarith) ep.le
    linarith
  have rz : w*(z-t)<8/3 := by
    have e' := mul_lt_mul_of_pos_right wide (sub_pos.mpr tz)
    have g := mul_lt_mul_of_pos_left e' wp
    have q := congrArg (fun d : ℝ => w*(t-s)*d) step
    linarith only [g,q,wl]
  have lo : 7/2 < w*(z-s) := by
    linarith only [wide,step,mul_lt_mul_of_pos_right (eh.trans_lt hw) (sub_pos.mpr (st.trans tz))]
  have eq : H*(30/(7*H))=30/7 := by field_simp
  have left : 30/7 < w*(p-s) := by
    have f := le_max_right z (s+30/(7*H))
    rw [← chosen] at f
    have t₀ : 0 < 30/(7*H) := by positivity
    linarith only [mul_le_mul_of_nonneg_left f wp.le,mul_lt_mul_of_pos_right hw t₀,eq]
  have right : w*(p-t)<26/7 := by
    have hl : 3 < 2*(H*(t-s)) := by
      linarith only [wide,mul_le_mul_of_nonneg_right eh (sub_pos.mpr st).le]
    rw [chosen]
    rcases le_total z (s+30/(7*H)) with h|h
    · rw [max_eq_right h]
      have b : 7*(30/(7*H)) < 20*(t-s) := by
        apply (mul_lt_mul_iff_right₀ hp).mp
        linarith only [eq,hl]
      linarith only [mul_lt_mul_of_pos_left b wp,wl]
    · rw [max_eq_left h]
      linarith
  obtain ⟨k,l,u⟩ := blk
  refine ⟨beyond (k:=k) (by linarith) (by linarith),
    beyond (k:=k) (by linarith) (by linarith),?_⟩
  intro x lx rx
  have bot := mul_le_mul_of_nonneg_left lx wp.le
  have top := mul_le_mul_of_nonneg_left (show x-z≤t-s by linarith) wp.le
  exact beyond (k:=k) (by linarith) (by linarith)

private theorem cross_to_exit {a b s t x y r : ℝ} {m n i j k l : ℤ}
    (ap : 0<a) (bp : 0<b) (ls : Longest a b s t)
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (c : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (next : Cell (x+a*r) (y+b*r) 0 0 i j (k+1) l)
    (in_e : 3*(x+a*r)+2*(y+b*r) = 8*((k+1:ℤ):ℝ)+1) :
    (3*a+2*b)*(s+r-t)=2 := by
  let e := 3*a+2*b
  have ep : 0<e := by unfold e; linarith
  let q := s+r-2/e
  have step : (3*a+2*b)*(s+r-q)=2 := by
    change e*(s+r-q)=2
    rw [show s+r-q=2/e by unfold q; ring]
    exact mul_div_cancel₀ _ ep.ne'
  have hi := c.e₁
  push_cast at in_e
  have tq : t≤q := by
    apply (mul_le_mul_iff_right₀ ep).mp
    unfold e
    linarith only [step,in_e,hi]
  have qr : q<s+r := by
    exact sub_lt_self _ (by positivity)
  have p := mul_lt_mul_of_pos_left qr ap
  have h := mul_lt_mul_of_pos_left qr bp
  have sg : Segment a b s q := by
    apply of_cell (i:=i) (j:=j) (k:=k) (l:=l) (ls.1.1.trans tq) hx hy
    refine ⟨c.a₀,?_,c.b₀,?_,c.c₀,?_,c.d₀,?_,c.e₀,?_,c.f₀,?_⟩
    all_goals linarith only [p,h,next.a₁,next.b₁,next.c₁,next.d₁,next.f₁,step,in_e]
  have eq : t=q := by linarith [ls.2 s q sg]
  rwa [eq]

set_option maxHeartbeats 1000000 in
private theorem reach_choice {a b s t x y r q : ℝ} {i j k l : ℤ}
    (ap : 0<a) (ba : 2*a≤b)
    (wide : 3<2*((2*a+2*b)*(t-s))) (rt : t<s+r)
    (c : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (f : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3))
    (next : Cell (x+a*r) (y+b*r) 0 0 i j (k+1) l)
    (le : r≤q) (time : (4*a+2*b)*q=30/7) :
    Cell (x+a*r) (y+b*r) (a*(q-r)) (b*(q-r)) i j (k+1) l := by
  have bp : 0 < b := by linarith
  have cp : 0 < 2*a+2*b := by linarith
  have st : 0 < t-s := pos_of_mul_pos_right (by linarith : 0 < (2*a+2*b)*(t-s)) cp.le
  have qp : 0 < q := by linarith
  have aq : 0 < a*q := mul_pos ap qp
  have vp : 0 < a*(t-s) := mul_pos ap st
  have bq := mul_le_mul_of_nonneg_right ba qp.le
  have d := mul_le_mul_of_nonneg_right ba (show 0≤q-(t-s) by linarith)
  have bound : a*q-a*(t-s) < 39/112 := by linarith only [d,wide,time,vp]
  refine ⟨next.a₀,?_,next.b₀,?_,next.c₀,?_,next.d₀,?_,next.e₀,?_,next.f₀,?_⟩
  all_goals
    have low := c.b₀
    have z₁ := c.c₀
    have z₂ := c.d₀
    have z₃ := c.f₀
    have z₄ := c.e₁
    rcases f with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      push_cast at z₁ z₂ z₃ z₄ ⊢ <;>
      linarith only [low,z₁,z₂,z₃,z₄,time,wide,bound,aq,vp,bq]


set_option maxHeartbeats 750000 in
private theorem forward {a b s t x y : ℝ} {m n i j k l : ℤ}
    (ap : 0<a) (ba : 2*a≤b) (ls : Longest a b s t)
    (wide : 3<2*((2*a+2*b)*(t-s)))
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (c : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (f : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3)) :
    Jump a b s t := by
  have bp : 0 < b := by linarith
  have ep : 0 < 3*a+2*b := by linarith
  have hp : 0 < 4*a+2*b := by linarith
  have dp : 0 < 2*a+2*b := by linarith
  have st : 0 < t-s := pos_of_mul_pos_right (by linarith : 0 < (2*a+2*b)*(t-s)) dp.le
  have vp := mul_pos ap st
  obtain ⟨d,lo,_,cert⟩ := c.forward vp (by linarith) f
  let r := d/(3*a+2*b)
  have dr : (3*a+2*b)*r=d := mul_div_cancel₀ _ ep.ne'
  have rp : 0<r := div_pos (by linarith) ep
  obtain ⟨next,eq⟩ := cert (a*r) (b*r) (mul_pos ap rp)
    (by linarith only [mul_le_mul_of_nonneg_right ba rp.le]) (by linarith)
  have step := cross_to_exit ap bp ls hx hy c next eq
  have rt : t<s+r := sub_pos.mp (pos_of_mul_pos_right (by linarith :
    0 < (3*a+2*b)*(s+r-t)) ep.le)
  let j₀ : ℤ := k+1+3*m+2*n
  have wall : (3*a+2*b)*(s+r)=8*j₀+1 := by
    unfold j₀
    push_cast at eq ⊢
    linarith only [eq,hx,hy]
  let q := 30/(7*(4*a+2*b))
  let p := max (s+r) (s+q)
  have zg : s+r≤p := le_max_left _ _
  have to_p : Segment a b (s+r) p := by
    apply of_cell (m:=m) (n:=n) (i:=i) (j:=j) (k:=k+1) (l:=l)
      (x:=x+a*r) (y:=y+b*r) zg (by linarith) (by linarith)
    unfold p
    rcases le_total (s+q) (s+r) with h|h
    · rw [max_eq_left h,sub_self,mul_zero,mul_zero]
      exact next
    · rw [max_eq_right h,show s+q-(s+r)=q-r by ring]
      exact reach_choice ap ba wide rt c f next (by linarith)
        (by unfold q; field_simp)
  obtain ⟨u,v,seg,le,hv⟩ := enclose ap bp to_p
  have low : Lower a b (s+r) :=
    ⟨3*a+2*b,.inr (.inr (.inr (.inr (.inl rfl)))),j₀,wall⟩
  have start := lower_start ap bp low seg.1 le (zg.trans hv)
  subst u
  refine ⟨s+r,v,p,rt,step,seg,?_,rfl,zg,hv,?_⟩
  · intro u l h
    apply bad_between (k:=j₀)
    · linarith only [mul_lt_mul_of_pos_left l ep,step,wall]
    · linarith only [mul_lt_mul_of_pos_left h ep,wall]
  · intro w wh blk
    exact sweep (H:=4*a+2*b) (by linarith) ep rt step (by linarith) (ls.2 _ _ seg.1)
      rfl wh blk

end Jump

theorem Longest.neg {a b s t : ℝ} (g : Longest a b s t) : Longest a b (-t) (-s) := by
  refine ⟨segment_neg g.1,?_⟩
  intro u v sg
  linarith [g.2 _ _ (segment_neg sg)]

/-- The width criterion alone forces the explicit next gap and
a common time of clearance strictly greater than 23/56 of a lap.
Times here are scaled by eight. Reflect the time axis if necessary. -/
theorem long_neighbor {a b s t : ℝ} (ap : 0<a) (ba : 2*a≤b)
    (ls : Longest a b s t) (wide : 3<2*((2*a+2*b)*(t-s))) :
    Jump a b s t ∨ Jump a b (-t) (-s) := by
  have st := pos_of_mul_pos_right (by linarith : 0<(2*a+2*b)*(t-s))
    (show 0 ≤ 2*a+2*b by linarith)
  obtain ⟨m,n,i,j,k,l,x,y,hx,hy,c⟩ := to_cell ls.1
  rcases c.labels (mul_pos ap st) (by linarith) with f|f|f|f
  · exact .inl (Jump.forward ap ba ls wide hx hy c (.inl f))
  · right
    have g := c.reflect
    rw [show t-s= -s- -t by ring] at g
    refine Jump.forward (m:= -m-1) (n:= -n-1) ap ba ls.neg (by linarith) ?_ ?_ g (.inr ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega
  · exact .inl (Jump.forward ap ba ls wide hx hy c (.inr f))
  · right
    have g := c.reflect
    rw [show t-s= -s- -t by ring] at g
    refine Jump.forward (m:= -m-1) (n:= -n-1) ap ba ls.neg (by linarith) ?_ ?_ g (.inl ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega

end Eleven
#print axioms Eleven.long_neighbor
