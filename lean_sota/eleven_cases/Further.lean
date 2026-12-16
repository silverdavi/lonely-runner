import Uniqueness

/-!
The uniform shift 11/(20H) in ordinary laps for every blocked input
except (1,2). Internally time is multiplied by 8.
-/
namespace Eleven

def Further (a b s t : ℝ) : Prop :=
  ∃ z v p : ℝ, t<z ∧ (3*a+2*b)*(z-t)=2 ∧
    MaximalSegment a b z v ∧ (∀ x, t<x → x<z → ¬Good (3*a+2*b) x) ∧
    p=s+22/(5*(4*a+2*b)) ∧ z≤p ∧ p≤v ∧
    ∀ w : ℝ, 4*a+2*b<w → Blocks w s t → Beyond w p (17/5)

namespace Further
set_option maxHeartbeats 1300000

theorem clearance {H w s t q : ℝ} (hp : 0<H) (hw : H<w) (blk : Blocks w s t)
    (width : 11/7 ≤ H*(t-s)) (step : H*q=22/5) : Beyond w (s+q) (17/5) := by
  have wp := hp.trans hw
  have qp := pos_of_mul_pos_right (show 0<H*q by linarith) hp.le
  have l := mul_lt_mul_of_pos_right hw qp
  have h : 5*q ≤ 14*(t-s) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [step,width]
  have u := mul_le_mul_of_nonneg_left h wp.le
  have narrow := block_length blk
  obtain ⟨k,r,v⟩ := blk
  exact Jump.beyond (k:=k) (by linarith) (by linarith)

theorem enough {a b : ℕ} {s t : ℝ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (ls : Longest a b s t) (wide : 3<2*((2*(a:ℝ)+2*b)*(t-s))) :
    11/7 ≤ (4*(a:ℝ)+2*b)*(t-s) := by
  by_cases short : 4*a+2*b ≤ 44*a
  · have le : 4*(a:ℝ)+2*b ≤ 44*a := by exact_mod_cast short
    linarith only [wide,mul_le_mul_of_nonneg_right le (sub_nonneg.mpr ls.1.1)]
  have f := offset_lt a b
  by_cases ok : 14*offset a b ≤ 5*(4*a+2*b)+44*a
  · obtain ⟨x,y,g,h⟩ := corner ha hb cop (by omega)
    have le : 14*(offset a b:ℝ) ≤ 5*(4*(a:ℝ)+2*b)+44*a := by exact_mod_cast ok
    have ep : 0 < 3*(a:ℝ)+2*b := by positivity
    have hp : 0 < 4*(a:ℝ)+2*b := by positivity
    apply (mul_le_mul_iff_right₀ ep).mp
    linarith only [le,h,mul_le_mul_of_nonneg_left (ls.2 x y g) (mul_pos ep hp).le]
  have aa : a=1 := by omega
  subst a
  have options : b=21 ∨ b=30 ∨ b=32 := by
    have bounds : 21≤b ∧ b≤36 := by omega
    obtain ⟨lower,upper⟩ := bounds
    unfold offset at ok
    interval_cases b <;> omega
  rcases options with rfl|rfl|rfl
  · have g : Segment 1 21 (193/44) (199/45) := by
      refine ⟨?_,⟨0,?_,?_⟩,⟨11,?_,?_⟩,⟨13,?_,?_⟩,⟨24,?_,?_⟩,⟨24,?_,?_⟩,⟨25,?_,?_⟩⟩ <;> norm_num
    norm_num at ls ⊢
    linarith [ls.2 _ _ g]
  · have g : Segment 1 30 (265/63) (127/30) := by
      refine ⟨?_,⟨0,?_,?_⟩,⟨15,?_,?_⟩,⟨17,?_,?_⟩,⟨32,?_,?_⟩,⟨33,?_,?_⟩,⟨33,?_,?_⟩⟩ <;> norm_num
    norm_num at ls ⊢
    linarith [ls.2 _ _ g]
  · have g : Segment 1 32 (281/67) (135/32) := by
      refine ⟨?_,⟨0,?_,?_⟩,⟨16,?_,?_⟩,⟨18,?_,?_⟩,⟨34,?_,?_⟩,⟨35,?_,?_⟩,⟨35,?_,?_⟩⟩ <;> norm_num
    norm_num at ls ⊢
    linarith [ls.2 _ _ g]

theorem buffer {a b q L : ℝ} (ap : 0<a) (ba : 2*a≤b)
    (wide : 3<2*((2*a+2*b)*L)) (step : (4*a+2*b)*q=22/5) :
    a*q-a*L<3/10 := by
  let H := 4*a+2*b
  let D := 2*a+2*b
  have hp : 0<H := by unfold H; linarith
  have dp : 0<D := by unfold D; linarith
  have fac : 0 ≤ (H-8*a)*(3*H-11*a) := mul_nonneg (by unfold H; linarith) (by unfold H; linarith)
  have h := mul_lt_mul_of_pos_left wide (mul_pos ap hp)
  have q' := congrArg (fun x : ℝ => a*D*x) step
  apply (mul_lt_mul_iff_right₀ (mul_pos hp dp)).mp
  unfold H D at *
  linarith only [h,q',fac]

private theorem reach_choice {a b s t x y r q : ℝ} {i j k l : ℤ}
    (ap : 0<a) (ba : 2*a≤b)
    (wide : 3<2*((2*a+2*b)*(t-s)))
    (c : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (f : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3))
    (next : Cell (x+a*r) (y+b*r) 0 0 i j (k+1) l)
    (time : (4*a+2*b)*q=22/5) :
    Cell (x+a*r) (y+b*r) (a*(q-r)) (b*(q-r)) i j (k+1) l := by
  have bp : 0 < b := by linarith
  have cp : 0 < 2*a+2*b := by linarith
  have st : 0 < t-s := pos_of_mul_pos_right (by linarith : 0 < (2*a+2*b)*(t-s)) cp.le
  have qp : 0 < q := pos_of_mul_pos_right (show 0<(4*a+2*b)*q by linarith) (by linarith)
  have aq : 0 < a*q := mul_pos ap qp
  have vp : 0 < a*(t-s) := mul_pos ap st
  have bq := mul_le_mul_of_nonneg_right ba qp.le
  have bound := buffer ap ba wide time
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


private theorem forward {a b s t x y : ℝ} {m n i j k l : ℤ}
    (ap : 0<a) (ba : 2*a≤b) (ls : Longest a b s t)
    (wide : 3<2*((2*a+2*b)*(t-s)))
    (width : 11/7 ≤ (4*a+2*b)*(t-s))
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (c : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (f : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3)) :
    Further a b s t := by
  have bp : 0 < b := by linarith
  have ep : 0 < 3*a+2*b := by linarith
  have hp : 0 < 4*a+2*b := by linarith
  have dp : 0 < 2*a+2*b := by linarith
  have st : 0 < t-s := pos_of_mul_pos_right (by linarith : 0 < (2*a+2*b)*(t-s)) dp.le
  have vp := mul_pos ap st
  obtain ⟨d,lo,hi,cert⟩ := c.forward vp (by linarith) f
  let r := d/(3*a+2*b)
  have dr : (3*a+2*b)*r=d := mul_div_cancel₀ _ ep.ne'
  have rp : 0<r := div_pos (by linarith) ep
  obtain ⟨next,eq⟩ := cert (a*r) (b*r) (mul_pos ap rp)
    (by linarith only [mul_le_mul_of_nonneg_right ba rp.le]) (by linarith)
  have step : (3*a+2*b)*(s+r-t)=2 := by
    have last := Seven.finish ls ap bp hx hy c
    have a₁ := next.a₁
    have b₁ := next.b₁
    have c₁ := next.c₁
    have d₁ := next.d₁
    have f₁ := next.f₁
    have e₁ := c.e₁
    push_cast at eq
    have after : t < s+r := by
      apply (mul_lt_mul_iff_right₀ ep).mp
      linarith only [e₁,eq]
    have ua := mul_lt_mul_of_pos_left after ap
    have ub := mul_lt_mul_of_pos_left after bp
    rcases last with h|h|h|h|h|h <;> linarith only [ua,ub,a₁,b₁,c₁,d₁,f₁,eq,h]
  have rt : t<s+r := sub_pos.mp (pos_of_mul_pos_right (by linarith :
    0 < (3*a+2*b)*(s+r-t)) ep.le)
  let j₀ : ℤ := k+1+3*m+2*n
  have wall : (3*a+2*b)*(s+r)=8*j₀+1 := by
    unfold j₀
    push_cast at eq ⊢
    linarith only [eq,hx,hy]
  let q := 22/(5*(4*a+2*b))
  have time : (4*a+2*b)*q = 22/5 := by unfold q; field_simp
  have le : r≤q := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [time,hi,dr,mul_le_mul_of_nonneg_right ba rp.le]
  have zg : s+r≤s+q := by linarith
  have to_p : Segment a b (s+r) (s+q) := by
    apply of_cell (m:=m) (n:=n) (i:=i) (j:=j) (k:=k+1) (l:=l)
      (x:=x+a*r) (y:=y+b*r) zg (by linarith) (by linarith)
    rw [show s+q-(s+r)=q-r by ring]
    exact reach_choice ap ba wide c f next time
  obtain ⟨u,v,seg,le,hv⟩ := enclose ap bp to_p
  have low : Lower a b (s+r) :=
    ⟨3*a+2*b,.inr (.inr (.inr (.inr (.inl rfl)))),j₀,wall⟩
  have start := lower_start ap bp low seg.1 le (zg.trans hv)
  subst u
  refine ⟨s+r,v,s+q,rt,step,seg,?_,rfl,zg,hv,?_⟩
  · intro u l h
    apply bad_between (k:=j₀)
    · linarith only [mul_lt_mul_of_pos_left l ep,step,wall]
    · linarith only [mul_lt_mul_of_pos_left h ep,wall]
  · intro w wh blk
    exact clearance hp wh blk width time

theorem longer {a b s t : ℝ} (ap : 0<a) (ba : 2*a≤b)
    (ls : Longest a b s t) (wide : 3<2*((2*a+2*b)*(t-s)))
    (width : 11/7 ≤ (4*a+2*b)*(t-s)) :
    Further a b s t ∨ Further a b (-t) (-s) := by
  have st := pos_of_mul_pos_right (by linarith : 0<(2*a+2*b)*(t-s))
    (show 0 ≤ 2*a+2*b by linarith)
  obtain ⟨m,n,i,j,k,l,x,y,hx,hy,c⟩ := to_cell ls.1
  rcases c.labels (mul_pos ap st) (by linarith) with f|f|f|f
  · exact .inl (forward ap ba ls wide width hx hy c (.inl f))
  · right
    have g := c.reflect
    rw [show t-s= -s- -t by ring] at g
    refine forward (m:= -m-1) (n:= -n-1) ap ba ls.neg (by linarith) (by linarith) ?_ ?_ g (.inr ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega
  · exact .inl (forward ap ba ls wide width hx hy c (.inr f))
  · right
    have g := c.reflect
    rw [show t-s= -s- -t by ring] at g
    refine forward (m:= -m-1) (n:= -n-1) ap ba ls.neg (by linarith) (by linarith) ?_ ?_ g (.inl ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega


variable {a b w : ℕ} {S T Z V P s t : ℝ}

private theorem small (ha : 0<a) (hb : 0<b) (ls : Longest a b s t)
    (model : Seven.Model a b S T Z V P) (wide : 11/7 ≤ (4*(a:ℝ)+2*b)*(T-S))
    (lo : Z≤S+22/(5*(4*(a:ℝ)+2*b))) (hi : S+22/(5*(4*(a:ℝ)+2*b))≤V) :
    Further a b s t ∨ Further a b (-t) (-s) := by
  have hp : 0 < 4*(a:ℝ)+2*b := by positivity
  have fixed (j : ℤ) : Further a b (S+8*j) (T+8*j) := by
    obtain ⟨tz,step,adj,empty⟩ := model.next.shift ha hb j
    push_cast at step empty
    refine ⟨Z+8*j,V+8*j,S+8*j+22/(5*(4*(a:ℝ)+2*b)),tz,step,adj,empty,rfl,
      by linarith only [lo],by linarith only [hi],?_⟩
    intro v hv blk
    exact clearance hp hv blk (by linarith only [wide]) (by field_simp)
  obtain ⟨j,h|h⟩ := Seven.orient ha hb model.pin ls
  · exact .inl (by rw [h.1,h.2]; exact fixed j)
  · exact .inr (by rw [h.1,h.2]; exact fixed j)

/-- Apart from (1,2), one constant displacement after the start works for
all real blockers as soon as there is one integer blocker. -/
theorem uniform (ha : 0<a) (hb : 0<b) (g : a.Coprime b) (not12 : ¬(a=1 ∧ b=2))
    (ls : Longest a b s t) (fast : 4*a+2*b<w) (blk : Blocks w s t) :
    Further a b s t ∨ Further a b (-t) (-s) := by
  by_cases ex : Seven.Exceptional a b
  · rcases ex with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (not12 h).elim
    · apply small ha hb ls Seven.row_4_7.1 <;> norm_num
    · apply small ha hb ls Seven.row_6_31.1 <;> norm_num
    · apply small ha hb ls Seven.row_7_10.1 <;> norm_num
    · apply small ha hb ls Seven.row_7_25.1 <;> norm_num
    · apply small ha hb ls Seven.row_9_34.1 <;> norm_num
    · apply small ha hb ls Seven.row_47_106.1 <;> norm_num
  obtain ⟨ba,wide⟩ := Seven.needed ha hb g ex ls fast blk
  exact longer (by exact_mod_cast ha) ba ls wide (enough ha hb g ls wide)

end Further

def FixedChoice (a b : ℕ) (s t : ℝ) : Prop :=
  ∃ z v p : ℝ, t<z ∧ Gap a b z v ∧ (∀ x, t<x → x<z → ¬Safe a b x) ∧
    z=t+1/(4*(3*(a:ℝ)+2*b)) ∧ p=s+11/(20*(4*(a:ℝ)+2*b)) ∧ z≤p ∧ p≤v ∧
    ∀ w : ℕ, Blocker a b w s t → ∀ k : ℤ, 17/40 < |w*p-k|

private theorem fixed_ordinary {a b : ℕ} {s t : ℝ} (ha : 0<a) (hb : 0<b) (st : s≤t)
    (h : Further a b (8*s) (8*t)) : FixedChoice a b s t := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨z,v,p,tz,step,sg,empty,choose,l,r,works⟩ := h
  refine ⟨z/8,v/8,p/8,by linarith,?_,?_,?_,?_,by linarith,by linarith,?_⟩
  · apply (gap_iff ap bp _ _).mpr
    rwa [show 8*(z/8)=z by ring,show 8*(v/8)=v by ring]
  · intro x left right ok
    exact empty (8*x) (by linarith) (by linarith) ((safe_iff _ _ _).mp ok).2.2.2.2.1
  · have eq : z/8-t=1/(4*(3*(a:ℝ)+2*b)) := by
      apply (eq_div_iff (by positivity : 4*(3*(a:ℝ)+2*b)≠0)).mpr
      linarith only [step]
    linarith
  · rw [choose]
    field_simp
    ring
  intro w f k
  obtain ⟨fw,blk⟩ := (blocker_iff st).mp f
  have away := works w (by exact_mod_cast fw) blk k
  rw [show (w:ℝ)*p-8*k=8*(w*(p/8)-k) by ring,abs_mul,abs_of_pos (show (0:ℝ)<8 by norm_num)] at away
  linarith only [away]

/-- Ordinary time. A clearance above 17/40 for every integer blocker at
the fixed displacement, after reflection if needed. -/
theorem fixed_shift (a b : ℕ) (ha : 0<a) (hb : 0<b) (g : a.Coprime b)
    (not12 : ¬(a=1 ∧ b=2)) (s t : ℝ) (ls : LongestGap a b s t)
    (has : ∃ w, Blocker a b w s t) :
    FixedChoice a b s t ∨ FixedChoice a b (-t) (-s) := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have st := ls.1.1.1
  obtain ⟨w,f⟩ := has
  obtain ⟨fast,blk⟩ := (blocker_iff st).mp f
  rcases Further.uniform ha hb g not12 ((longest_iff ap bp s t).mp ls) fast blk with h|h
  · exact .inl (fixed_ordinary ha hb st h)
  · rw [← mul_neg,← mul_neg] at h
    exact .inr (fixed_ordinary ha hb (neg_le_neg st) h)

end Eleven
#print axioms Eleven.fixed_shift

