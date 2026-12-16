import Seven
import Jump

/-! Turning a small real mismatch into two exact integer congruences. -/
namespace Eleven.Seven

variable {c : CellName} {a b n r : ℤ} {x y s u : ℝ}

/-- x and y are the deviations from (X/4,Y/4), u is the excess of the
blocker's starting phase over the lower forbidden wall. -/
structure Orbit (c : CellName) (a b n r : ℤ) (s x y u : ℝ) : Prop where
  step : n=b-2*a
  phase : ∃ i j k : ℤ, a*s=8*i+(X c:ℝ)/4+x ∧ b*s=8*j+(Y c:ℝ)/4+y ∧
    (4*(a:ℝ)+2*b+r)*s=8*k-1+u

noncomputable def error (n r : ℤ) (x y u : ℝ) : ℝ :=
  4*(r*(y-2*x)+n*(4*x+2*y)-n*u)

structure Aligned (c : CellName) (a b n r q : ℤ) (x y u : ℝ) : Prop where
  eq : n*u=r*(y-2*x)+n*(4*x+2*y)
  loss : (q:ℝ)=4*(a*y-b*x)
  first : Congruent c n r
  det : (q-X c*(2*a+n)+Y c*a)%32=0
  dv : n ∣ r*q
  second : (r*q/n-r*X c-A c*a)%32=0

private theorem integer_zero {z : ℤ} (l : (-1:ℝ)<z) (h : (z:ℝ)<1) : z=0 := by
  have t : (-1:ℤ)<z := by exact_mod_cast l
  have u : z<1 := by exact_mod_cast h
  omega

theorem Orbit.align (o : Orbit c a b n r s x y u) (hn : n≠0)
    (tiny : |error n r x y u|<1) : ∃ q : ℤ, Aligned c a b n r q x y u := by
  obtain ⟨step,i,j,k,hx,hy,hu⟩ := o
  let B := Y c-2*X c
  let J := j-2*i
  let K := k-4*i-2*j
  let M := r*B+n*A c+32*(r*J-n*K)
  have ns : 4*n*s=32*J+B+4*(y-2*x) := by
    unfold J B
    rw [step]
    push_cast
    linarith only [hx,hy]
  have rs : 4*r*s=32*K-A c+4*(u-(4*x+2*y)) := by
    unfold K A
    push_cast
    linarith only [hx,hy,hu]
  have rel : (M:ℝ) = -error n r x y u := by
    unfold M error
    push_cast
    linarith only [congrArg (fun z : ℝ => (r:ℝ)*z) ns,congrArg (fun z : ℝ => (n:ℝ)*z) rs]
  have zero : M=0 := integer_zero (by rw [rel]; linarith [(abs_lt.mp tiny).2])
    (by rw [rel]; linarith [(abs_lt.mp tiny).1])
  let q := X c*b-Y c*a+32*(b*i-a*j)
  let v := r*X c+A c*a+32*(r*i-a*K)
  have ident : r*q-n*v= -a*M := by
    unfold M B v q J K
    rw [step]
    ring
  have mul : r*q=n*v := by rw [zero] at ident; linarith
  refine ⟨q,?_,?_,?_,?_,⟨v,mul⟩,?_⟩
  · rw [zero] at rel
    unfold error at rel
    push_cast at rel
    linarith only [rel]
  · unfold q
    push_cast
    linarith only [congrArg (fun z : ℝ => (b:ℝ)*z) hx,congrArg (fun z : ℝ => (a:ℝ)*z) hy]
  · unfold Congruent
    change (r*B+n*A c)%32=0
    unfold M at zero
    omega
  · rw [step,show q-X c*(2*a+(b-2*a))+Y c*a = 32*(b*i-a*j) by unfold q; ring]
    omega
  · rw [mul,Int.mul_ediv_cancel_left _ hn,
      show v-r*X c-A c*a = 32*(r*i-a*K) by unfold v; ring]
    omega

/-- The residual width factorizes after the phases align.
The hypotheses use the outgoing E wall in P,Q and the D wall in R. -/
theorem residual {L : ℝ} {q : ℤ}
    (step : n=b-2*a) (hn : n≠0)
    (eq : n*u=r*(y-2*x)+n*(4*x+2*y))
    (loss : (q:ℝ)=4*(a*y-b*x))
    (pos : 0 < (a:ℝ)) (pb : 0 < (b:ℝ))
    (tail : u + (4*(a:ℝ)+2*b+r)*L < 2)
    (wall : match c with
      | .R => (2*(a:ℝ)+2*b)*L + 2*x+2*y = 3/2
      | _ => (3*(a:ℝ)+2*b)*L + 3*x+2*y = 7/4) :
    0 < (2*n-σ c*r)*(n+q)*n := by
  have nz : (n:ℝ)≠0 := by exact_mod_cast hn
  have pn := sq_pos_of_ne_zero nz
  have slack : 0<2-u-(4*(a:ℝ)+2*b+r)*L := by linarith
  have key : 0 < ((2*n-σ c*r)*(n+q)*n:ℝ) := by
    rw [loss]
    rw [step] at eq ⊢
    push_cast at eq ⊢
    cases c <;> simp only [σ] at wall ⊢ <;> norm_num at wall ⊢
    all_goals
      first
      | have h := mul_pos (mul_pos pn (by positivity : 0<4*(3*(a:ℝ)+2*b))) slack
        rw [step] at h
        push_cast at h
        linarith only [h,
          congrArg (fun z : ℝ => 4*((b:ℝ)-2*a)*(3*a+2*(b:ℝ))*z) eq,
          congrArg (fun z : ℝ => 4*((b:ℝ)-2*a)^2*(4*(a:ℝ)+2*b+r)*z) wall]
      | have h := mul_pos (mul_pos pn (by positivity : 0<2*(2*(a:ℝ)+2*b))) slack
        rw [step] at h
        push_cast at h
        linarith only [h,
          congrArg (fun z : ℝ => 2*((b:ℝ)-2*a)*(2*a+2*(b:ℝ))*z) eq,
          congrArg (fun z : ℝ => 2*((b:ℝ)-2*a)^2*(4*(a:ℝ)+2*b+r)*z) wall]
  exact_mod_cast key

end Eleven.Seven
