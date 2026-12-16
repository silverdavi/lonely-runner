import Seven.Probes

namespace Eleven.Seven
open CellName

variable {a b w : ℕ} {H E D L s t : ℝ}

structure Near (H D E L : ℝ) : Prop where
  cap : H*L<2
  e : 168/100<E*L
  d : 135/100<D*L
  theta : 2*H*(7/4-E*L)≤31
  eta : H*(3/2-D*L)<32

theorem near {n : ℝ} (high : 256≤H) (dir : -30≤n ∧ n≤30)
    (he : 8*E=7*H+2*n) (hd : 4*D=3*H+2*n)
    (cap : H*L<2) (corner : 7*H-62≤4*H*E*L) : Near H D E L := by
  have hp : 0<H := by linarith
  have dp : 0<D := by linarith
  have ep : 0<E := by linarith
  have th : 2*H*(7/4-E*L)≤31 := by linarith only [corner]
  have el : 168/100<E*L := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith only [th,high]
  have wide : 2*E*(3/2-D*L)≤213/4 := by
    have eq : 2*E*(3/2-D*L)=2*D*(7/4-E*L)-n := by linarith only [hd,he]
    have key : 2*D*(7/4-E*L) ≤ 213/4+n := by
      apply (mul_le_mul_iff_right₀ hp).mp
      by_cases h : n<0
      · have low := mul_le_mul_of_nonneg_left dir.1 hp.le
        have bd : 4*D≤3*H := by linarith
        linarith only [low,bd,mul_le_mul_of_nonneg_left th dp.le]
      · have low := mul_nonneg hp.le (le_of_not_gt h)
        have bd : D<H := by linarith
        linarith only [low,bd,mul_le_mul_of_nonneg_left th dp.le,hp]
    linarith only [eq,key]
  refine ⟨cap,el,?_,th,?_⟩
  · apply (mul_lt_mul_iff_right₀ ep).mp
    linarith only [wide,high,he,dir.1]
  · apply (mul_lt_mul_iff_right₀ ep).mp
    linarith only [mul_le_mul_of_nonneg_left wide hp.le,he,dir.1,high]

theorem match_forward {m n i j k l : ℤ} {x y : ℝ} (g : a.Coprime b)
    (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ)) (ls : Longest a b s t)
    (f : Near (4*a+2*b) (2*a+2*b) (3*a+2*b) (t-s))
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (cell : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (fw : Forward i j k l) : ∃ p ∈ probes a b, Matches p s := by
  have lp : 0<t-s := pos_of_mul_pos_right
    (by linarith only [f.e] : 0 < (3*(a:ℝ)+2*b)*(t-s)) (by positivity)
  obtain ⟨c,dx,dy,d,ix,iy,dp,edge,_,wall⟩ := shape cell (start ls ap bp hx hy cell)
    (finish ls ap bp hx hy cell) (mul_pos ap lp) (mul_pos bp lp) f.cap f.e f.d fw
  have central : c≠R → 2*(4*(a:ℝ)+2*b)*d ≤ 31 := by
    intro hn
    have eq : d=7/4-(3*(a:ℝ)+2*b)*(t-s) := by
      cases c <;> simp only at wall <;> first | contradiction | linarith
    rw [eq]
    exact f.theta
  apply six_probes (i:=m) (h:=n) (x:=dx) (y:=dy) (c:=c) g
    (by exact_mod_cast ap) (by exact_mod_cast bp) dp _ central
    (by linarith only [hx,ix]) (by linarith only [hy,iy]) edge
  by_cases hr : c=R
  · subst c
    simp only at wall
    rw [show d=3/2-(2*(a:ℝ)+2*b)*(t-s) by linarith only [wall]]
    exact f.eta
  · linarith only [central hr]

theorem find_probe (g : a.Coprime b) (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ))
    (ls : Longest a b s t) (f : Near (4*a+2*b) (2*a+2*b) (3*a+2*b) (t-s)) :
    (∃ p ∈ probes a b, Matches p s) ∨ (∃ p ∈ probes a b, Matches p (-t)) := by
  have lp : 0<t-s := pos_of_mul_pos_right
    (by linarith only [f.e] : 0 < (3*(a:ℝ)+2*b)*(t-s)) (by positivity)
  obtain ⟨m,n,i,j,k,l,x,y,hx,hy,cell⟩ := to_cell ls.1
  have e : 3<8*((a:ℝ)*(t-s))+4*((b:ℝ)*(t-s)) := by
    linarith only [f.e,mul_pos ap lp]
  have which : Forward i j k l ∨ Forward (3-i) (3-j) (4-k) (5-l) := by
    have cases := labels cell (mul_pos ap lp) (mul_pos bp lp) e
    rcases cases with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num [Forward]
  rcases which with p|p
  · exact .inl (match_forward g ap bp ls f hx hy cell p)
  · have cr := cell.reflect
    rw [show t-s= -s- -t by ring] at cr f
    exact .inr (match_forward (m:= -m-1) (n:= -n-1) g ap bp ls.neg f
      (by push_cast; linarith) (by push_cast; linarith) cr p)

end Eleven.Seven
