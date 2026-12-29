import Order
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1600000
variable {n : ℕ} {p w : Rows} {hn : 100000 ≤ n}
    {i j k l : Fin 4} {a : ℝ}

theorem separation (one : ∀ q, p q=1) (allB : AllBlocks hn w p) {t : ℝ}
    (gt : y n < f (fixed hn) t) (ne : i ≠ j) :
    2498/10000 < d (((w i:ℝ)-w j)*t) := by
  rw [sub_mul]
  exact (allB t gt).equal_gap (y_bounds hn).2 (y_bounds hn).1 ne (by simp [ratesR,one])

theorem even_all (one : ∀ q, p q=1) (allB : AllBlocks hn w p)
    (slope : w i-w j= -2) (k : Fin 4) : ∃ z : ℤ, w i-w k=2*z := by
  by_cases even : (w i-w k)%2=0
  · exact ⟨(w i-w k)/2,by omega⟩
  exfalso
  obtain ⟨t,g,g',l,u⟩ := strict_pair hn
  have q (m : Fin 4) (odd : (w m-w k)%2 ≠ 0) :
      4996/10000 < d (2*(((w m:ℝ)-w k)*t)) := by
    have ne : m ≠ k := by intro a;subst m;omega
    let z := (w m-w k)/2
    have eq : (w m:ℝ)-w k=2*z+1 := by
      exact_mod_cast (show w m-w k=2*z+1 by unfold z;omega)
    have a := separation one allB g' ne
    rw [show ((w m:ℝ)-w k)*(t+1/2)=1/2+(((w m:ℝ)-w k)*t)+z by linarith,
      d_shift,d_flip] at a
    exact twice_gap (separation one allB g ne) (by linarith)
  have h := half_diff (2*(((w j:ℝ)-w k)*t)) (2*(((w i:ℝ)-w k)*t))
  have sl : (w i:ℝ)-w j= -2 := by exact_mod_cast slope
  rw [show 2*(((w j:ℝ)-w k)*t)-2*(((w i:ℝ)-w k)*t)=(4*t-1)+((1:ℤ):ℝ) by
    push_cast;linarith only [congrArg (fun a => a*t) sl],d_shift] at h
  have f : 2/5 ≤ d (4*t-1) := d_lower (by linarith) (by linarith)
  linarith only [f,h,q i even,q j (by omega)]

theorem grid_integer (hn : 100000 ≤ n)
    (h : ∃ z : ℤ, w i-w j=2*z) (c : Conn n w i j a) : Integral n a := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨r,hr⟩ := c
  have eq : (w i:ℝ)-w j=2*z := by exact_mod_cast hz
  have mp := (scales hn).2.2.2.2.1
  refine ⟨(3*(period n:ℤ)+1)*z-period n-4*period n*r,?_⟩
  have v : 4*period n*(2*(z:ℝ)*seedTime n)=(3*(period n:ℝ)+1)*z := by
    unfold seedTime;field_simp;ring
  rw [eq] at hr
  push_cast;linarith only [v,congrArg (fun z : ℝ => 4*period n*z) hr]

theorem extra_two (i j : Fin 4) (ne : i ≠ j) :
    ∃ k l : Fin 4, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l ∧
      ∀ m : Fin 4, m=i ∨ m=j ∨ m=k ∨ m=l := by
  revert i j
  decide

theorem layout (one : ∀ q, p q=1) (allB : AllBlocks hn w p) (slope : w i-w j= -2)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (kl : k ≠ l)
    (full : ∀ m : Fin 4, m=i ∨ m=j ∨ m=k ∨ m=l)
    (ord : Int.fract (((w i:ℝ)-w k)*seedTime n) ≤ Int.fract (((w i:ℝ)-w l)*seedTime n)) : False := by
  let t := seedTime n
  have gt : y n < f (fixed hn) t := by simpa [t] using strict_grid hn (can hn (j:=0) (by decide))
  have mp := (scales hn).2.2.2.2.1
  have large : (10:ℝ) ≤ period n := by
    have s := scales hn
    linarith only [s.2.2.2.1,mul_lt_mul_of_pos_left s.2.1 mp]
  let a := -(1/(4*(period n:ℝ)))
  have neg : a < 0 := by unfold a;exact neg_lt_zero.mpr (by positivity)
  have low : -(1/1000) ≤ a := by
    unfold a;rw [neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by norm_num)]
    have s := scales hn
    linarith only [s.2.2.2.1,mul_lt_mul_of_pos_left s.2.1 mp]
  let L := ((w i:ℝ)-w k)*t
  let R := ((w i:ℝ)-w l)*t
  let X := Int.fract L
  let Y := Int.fract R
  have lx : L=X+⌊L⌋ := (Int.fract_add_floor L).symm
  have ly : R=Y+⌊R⌋ := (Int.fract_add_floor R).symm
  have sl : (w i:ℝ)-w j= -2 := by exact_mod_cast slope
  have r0 : ((w i:ℝ)-w j)*t=1/4+a+((-1:ℤ):ℝ) := by
    rw [sl];unfold t seedTime a;push_cast;ring
  have r1 : ((w j:ℝ)-w k)*t=X-(1/4+a)+((⌊L⌋+1:ℤ):ℝ) := by
    push_cast at r0 ⊢
    change ((w i:ℝ)-w k)*t=X+⌊L⌋ at lx
    linarith only [lx,r0]
  have r2 : ((w k:ℝ)-w l)*t=Y-X+((⌊R⌋-⌊L⌋:ℤ):ℝ) := by
    push_cast
    change ((w i:ℝ)-w k)*t=X+⌊L⌋ at lx
    change ((w i:ℝ)-w l)*t=Y+⌊R⌋ at ly
    linarith only [lx,ly]
  have r3 : ((w l:ℝ)-w i)*t=1-Y+((-⌊R⌋-1:ℤ):ℝ) := by
    push_cast
    change ((w i:ℝ)-w l)*t=Y+⌊R⌋ at ly
    linarith only [ly]
  have bx : 2498/10000 < X := by
    have z : 2498/10000 < d L := separation one allB gt ik
    rw [d_fract,lt_min_iff] at z
    exact z.1
  have by' : 2498/10000 < 1-Y := by
    have z : 2498/10000 < d R := separation one allB gt il
    rw [d_fract,lt_min_iff] at z
    exact z.2
  have b1 := separation one allB gt jk
  have b2 := separation one allB gt kl
  rw [r1,d_shift] at b1
  rw [r2,d_shift] at b2
  have z1 := lt_abs.mp (b1.trans_le (d_le_abs _))
  have z2 := lt_abs.mp (b2.trans_le (d_le_abs _))
  change X ≤ Y at ord
  have s0 : Conn n w i j a := ⟨-1,r0⟩
  have s1 : Conn n w j k (X-1/2-a) := ⟨⌊L⌋+1,by change ((w j:ℝ)-w k)*t=_;linarith only [r1]⟩
  have s2 : Conn n w k l (Y-X-1/4) := ⟨⌊R⌋-⌊L⌋,by change ((w k:ℝ)-w l)*t=_;linarith only [r2]⟩
  have s3 : Conn n w l i (3/4-Y) := ⟨-⌊R⌋-1,by change ((w l:ℝ)-w i)*t=_;linarith only [r3]⟩
  have even (q u : Fin 4) : ∃ z : ℤ, w q-w u=2*z := by
    obtain ⟨a,ha⟩ := even_all one allB slope q
    obtain ⟨b,hb⟩ := even_all one allB slope u
    exact ⟨b-a,by omega⟩
  have c : Circ n w i j k l a (X-1/2-a) (Y-X-1/4) (3/4-Y) :=
    ⟨full,s0,s1,s2,s3,by ring,⟨low,by rcases z1 with z|z <;> linarith only [z,bx,neg],
      by rcases z2 with z|z <;> linarith only [z,ord],by linarith only [by']⟩,
      grid_integer hn (even i j) s0,grid_integer hn (even j k) s1,
      grid_integer hn (even k l) s2,grid_integer hn (even l i) s3⟩
  exact c.bust one allB neg

theorem no_homogeneous (one : ∀ q, p q=1) (allB : AllBlocks hn w p)
    (slope : w i-w j= -2) (ne : i ≠ j) : False := by
  obtain ⟨k,l,ik,jk,il,jl,kl,F⟩ := extra_two i j ne
  rcases le_total (Int.fract (((w i:ℝ)-w k)*seedTime n)) (Int.fract (((w i:ℝ)-w l)*seedTime n)) with o|o
  · exact layout one allB slope ik jk il kl F o
  · exact layout one allB slope il jl ik kl.symm (fun m => by have := F m;tauto) o
end FixedCore.Third.Family
