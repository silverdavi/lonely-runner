import Seven.Bounds

/-! Putting the orbit, cell and integer exclusions together. -/
namespace Eleven.Seven

variable {a b n r : ℤ} {s t : ℝ}

private theorem no_forward {m j i k l h : ℤ} {x y : ℝ}
    (step : n=b-2*a) (par : a%2≠0 ∨ n%2≠0)
    (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ))
    (ba : 190*(a:ℝ)≤100*b) (ab : 100*(b:ℝ)≤210*a)
    (g : Longest a b s t) (blk : Blocks (4*(a:ℝ)+2*b+r) s t)
    (f : Estimates n r (4*a+2*b) (2*a+2*b) (3*a+2*b) (t-s))
    (hx : a*s=8*m+x) (hy : b*s=8*j+y)
    (cell : Cell x y (a*(t-s)) (b*(t-s)) i k l h)
    (forward : Forward i k l h) : False := by
  have lp : 0<t-s := pos_of_mul_pos_right
    (by linarith only [f.central] : 0 < (3*(a:ℝ)+2*b)*(t-s)) (by positivity)
  have left := start g ap bp hx hy cell
  have right := finish g ap bp hx hy cell
  obtain ⟨c,dx,dy,d,ix,iy,dp,edge,exit,wall⟩ :=
    shape cell left right (mul_pos ap lp) (mul_pos bp lp) f.cap (by linarith only [f.central]) (by linarith only [f.third]) forward
  obtain ⟨loss,dd⟩ := f.loss (c:=c) (d:=d) (by cases c <;> exact wall)
  obtain ⟨p,lo,hi⟩ := blk
  let u := (4*(a:ℝ)+2*b+r)*s-8*p+1
  have up : 0<u := by unfold u; linarith
  have tail : u+(4*(a:ℝ)+2*b+r)*(t-s)<2 := by unfold u; linarith
  have ud : u < (if n<0 then 31 else 54 : ℝ)/14000 := by linarith only [tail,f.clearance]
  have orbit : Orbit c a b n r s dx dy u := by
    refine ⟨step,m,j,p,?_,?_,?_⟩
    · linarith only [hx,ix]
    · linarith only [hy,iy]
    · unfold u; ring
  have small := tiny_error f.size edge dp up ud dd
  obtain ⟨q,align⟩ := orbit.align f.size.nz small
  obtain ⟨bound,cond⟩ := edge_bounds f.size align edge dp up ap bp step ba ab loss
  have sign := residual (c:=c) step f.size.nz align.eq align.loss ap bp tail (by cases c <;> exact exit)
  exact exclusion f.size align.first bound align.dv sign cond par align.det align.second

private theorem no_crossing (step : n=b-2*a) (par : a%2≠0 ∨ n%2≠0)
    (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ))
    (ba : 190*(a:ℝ)≤100*b) (ab : 100*(b:ℝ)≤210*a)
    (g : Longest a b s t) (blk : Blocks (4*(a:ℝ)+2*b+r) s t)
    (f : Estimates n r (4*a+2*b) (2*a+2*b) (3*a+2*b) (t-s)) : False := by
  have lp : 0<t-s := pos_of_mul_pos_right
    (by linarith only [f.central] : 0 < (3*(a:ℝ)+2*b)*(t-s)) (by positivity)
  obtain ⟨m,j,i,k,l,h,x,y,hx,hy,cell⟩ := to_cell g.1
  have e : 3<8*((a:ℝ)*(t-s))+4*((b:ℝ)*(t-s)) := by
    linarith only [f.central,mul_pos ap lp]
  have which : Forward i k l h ∨ Forward (3-i) (3-k) (4-l) (5-h) := by
    have cases := labels cell (mul_pos ap lp) (mul_pos bp lp) e
    rcases cases with g|g|g|g|g|g <;> rcases g with ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num [Forward]
  rcases which with p|p
  · exact no_forward step par ap bp ba ab g blk f hx hy cell p
  · have cr := cell.reflect
    rw [show t-s= -s- -t by ring] at cr f
    exact no_forward (m:= -m-1) (j:= -j-1) step par ap bp ba ab g.neg (blocks_neg blk) f
      (by push_cast; linarith) (by push_cast; linarith) cr p

theorem range_of_failure {D E H L : ℝ}
    (dp : 0<D) (dh : D<H) (ep : 0<E)
    (he : 8*E=7*H+2*n) (hd : 4*D=3*H+2*n)
    (fail : n<0 ∨ D*L≤3/2) (cap : H*L<2)
    (corner : 7*H-62≤4*H*E*L) : -30≤n ∧ n≤30 := by
  have lo : (-31:ℝ)<n := by linarith only [he,corner,mul_lt_mul_of_pos_left cap ep]
  have hi : (n:ℝ)<31 := by
    rcases fail with h|h
    · exact_mod_cast (show n<31 by omega)
    · have hp := dp.trans dh
      have f : 7*D-6*E=2*(n:ℝ) := by linarith only [he,hd]
      apply (mul_lt_mul_iff_right₀ hp).mp
      linarith only [dh,congrArg (· * H) f,mul_le_mul_of_nonneg_right corner dp.le,
        mul_le_mul_of_nonneg_left h (mul_pos hp ep).le]
  have t : (-31:ℤ)<n := by exact_mod_cast lo
  have v : n<31 := by exact_mod_cast hi
  omega

theorem criterion {a b w : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (tall : 8192≤4*a+2*b) (g : Longest a b s t)
    (fast : 4*a+2*b<w) (blk : Blocks w s t) :
    2*(a:ℝ)≤b ∧ 3<2*((2*(a:ℝ)+2*b)*(t-s)) := by
  by_contra bad
  let n : ℤ := b-2*(a:ℤ)
  let r : ℤ := w-(4*(a:ℤ)+2*b)
  let H := 4*(a:ℝ)+2*b
  let D := 2*(a:ℝ)+2*b
  let E := 3*(a:ℝ)+2*b
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have dp : 0 < D := by unfold D; positivity
  have dh : D<H := by unfold D H; linarith
  have hp := dp.trans dh
  have ep : 0<E := by unfold E; positivity
  have he : 8*E=7*H+2*n := by unfold E H n; push_cast; ring
  have hd : 4*D=3*H+2*n := by unfold D H n; push_cast; ring
  have nreal : (n:ℝ)=b-2*(a:ℝ) := by unfold n; push_cast; ring
  have par : (a:ℤ)%2≠0 ∨ n%2≠0 := by
    by_contra! ev
    have da : 2∣a := by omega
    have db : 2∣b := by unfold n at ev; omega
    have dv := Nat.dvd_gcd da db
    rw [cop.gcd_eq_one] at dv
    omega
  have nz : n≠0 := by
    intro z
    have eq : b=2*a := by unfold n at z; omega
    have dv := Nat.dvd_gcd (dvd_refl a) (show a∣b by rw [eq]; exact dvd_mul_left _ _)
    rw [cop.gcd_eq_one] at dv
    have one := Nat.eq_one_of_dvd_one dv
    omega
  have fail : n<0 ∨ D*(t-s)≤3/2 := by
    by_cases q : n<0
    · exact .inl q
    · have nn : 0≤(n:ℝ) := by exact_mod_cast (show 0≤n by omega)
      right
      by_contra! high
      unfold D at high
      exact bad ⟨by linarith,by linarith⟩
  have bound := offset_lt a b
  obtain ⟨u,v,sg,eq⟩ := corner ha hb cop (by omega)
  have ml := mul_le_mul_of_nonneg_left (g.2 u v sg)
    (show 0 ≤ 4*H*E by positivity)
  have ht : 8192≤H := by unfold H; exact_mod_cast tall
  have off : (offset a b:ℝ)≤31 := by exact_mod_cast (show offset a b≤31 by omega)
  have cr : 7*H-62≤4*H*E*(t-s) := by
    unfold H E at ml ⊢
    linarith only [ml,eq,off]
  have lp : 0<t-s := pos_of_mul_pos_right
    (by linarith only [ht,cr] : 0<4*H*E*(t-s)) (by positivity)
  have rp : 0<r := by unfold r; omega
  have wr : (w:ℝ)=H+r := by unfold H r; push_cast; ring
  have wcap := block_length blk
  rw [wr] at wcap
  have cap : H*(t-s)<2 := by
    have pos : 0<(r:ℝ) := by exact_mod_cast rp
    linarith only [wcap,mul_pos pos lp]
  have dir := range_of_failure dp dh ep he hd fail cap cr
  have est := estimate ht dir he hd rp lp cr wcap fail nz
  have ab : 190*(a:ℤ)≤100*(b:ℤ) ∧ 100*(b:ℤ)≤210*(a:ℤ) := by
    unfold n at dir
    omega
  rw [wr] at blk
  apply no_crossing (a:=(a:ℤ)) (b:=(b:ℤ)) (n:=n) (r:=r) (s:=s) (t:=t) rfl par
  · simpa using ap
  · simpa using bp
  · exact_mod_cast ab.1
  · exact_mod_cast ab.2
  · simpa using g
  · simpa [H] using blk
  · simpa [D,E,H] using est

end Eleven.Seven
#print axioms Eleven.Seven.criterion
