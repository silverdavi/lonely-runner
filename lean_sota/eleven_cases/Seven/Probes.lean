import Seven.Finite

/-! Locating contacts by the determinant. -/
namespace Eleven.Seven
open CellName

def Matches (p : Probe) (s : ℝ) : Prop :=
  0<p.v ∧ ∃ z : ℤ, (p.v:ℝ)*s=p.p+8*(z:ℝ)*p.v

variable {a b u v j o : ℕ} {i h K : ℤ} {s t : ℝ}

theorem matched (g : a.Coprime b) (pos : 0<u*a+v*b)
    (wall : u*(a*s-8*i)+v*(b*s-8*h) = 8*(j:ℝ)+1)
    (id : K=(b:ℤ)*i-a*h) : Matches (probe a b u v j o K) s := by
  let d := u*a+v*b
  let A := a.gcdA b
  let B := a.gcdB b
  let n := (j:ℤ)+((u:ℤ)*B-(v:ℤ)*A)*K
  have hp : 0 < (d:ℤ) := by exact_mod_cast pos
  have gcd : (1:ℤ)=a*A+b*B := by
    have e := Nat.gcd_eq_gcd_ab a b
    rw [g.gcd_eq_one] at e
    exact_mod_cast e
  have e : (j:ℤ)+u*i+v*h=n+d*(A*i+B*h) := by
    unfold n d
    rw [id]
    push_cast
    linarith only [congrArg (· * ((u:ℤ)*i+(v:ℤ)*h)) gcd]
  let z := n/d+(A*i+B*h)
  have eq : (j:ℤ)+u*i+v*h=(n%d).toNat+z*d := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n hp.ne')]
    unfold z
    linarith only [e,Int.emod_add_mul_ediv n (d:ℤ)]
  refine ⟨pos,z,?_⟩
  change (d:ℝ)*s=((8*(n%(d:ℤ)).toNat+1:ℕ):ℝ)+8*z*d
  have cast : (j:ℝ)+u*i+v*h=((n%d).toNat:ℝ)+z*d := by exact_mod_cast eq
  have dr : (d:ℝ)=u*(a:ℝ)+v*(b:ℝ) := by unfold d; push_cast; ring
  push_cast
  linarith only [cast,wall,congrArg (· * s) dr]

private theorem choose_left {x y : ℕ} (d : ℝ)
    (eq : d=(x:ℝ)*b-y*a+32*((b:ℝ)*i-a*h)) (lo : 0≤d) (hi : d<32) :
    leftIndex a b x y=(b:ℤ)*i-a*h := by
  have z : 0≤(x:ℤ)*b-y*a+32*((b:ℤ)*i-a*h) ∧
      (x:ℤ)*b-y*a+32*((b:ℤ)*i-a*h)<32 := by
    exact_mod_cast (show 0≤(x:ℝ)*b-y*a+32*((b:ℝ)*i-a*h) ∧
      (x:ℝ)*b-y*a+32*((b:ℝ)*i-a*h)<32 by rw [← eq]; exact ⟨lo,hi⟩)
  unfold leftIndex
  omega

private theorem choose_right {x y : ℕ} (d : ℝ)
    (eq : d=(x:ℝ)*b-y*a+32*((b:ℝ)*i-a*h)) (lo : -32<d) (hi : d≤0) :
    rightIndex a b x y=(b:ℤ)*i-a*h := by
  have z : -32<(x:ℤ)*b-y*a+32*((b:ℤ)*i-a*h) ∧
      (x:ℤ)*b-y*a+32*((b:ℤ)*i-a*h)≤0 := by
    exact_mod_cast (show -32<(x:ℝ)*b-y*a+32*((b:ℝ)*i-a*h) ∧
      (x:ℝ)*b-y*a+32*((b:ℝ)*i-a*h)≤0 by rw [← eq]; exact ⟨lo,hi⟩)
  unfold rightIndex
  omega

/- Each of the six incoming edges determines the determinant and hence
the left contact. There is just one possible determinant per edge. -/
set_option maxHeartbeats 900000 in
theorem six_probes {c : CellName} {x y d : ℝ}
    (g : a.Coprime b) (ha : 0<a) (hb : 0<b) (pos : 0≤d)
    (small : (4*(a:ℝ)+2*b)*d < 32)
    (central : c ≠ R → 2*(4*(a:ℝ)+2*b)*d ≤ 31)
    (hx : a*s=8*i+(X c:ℝ)/4+x) (hy : b*s=8*h+(Y c:ℝ)/4+y)
    (enter : Incoming c x y d) : ∃ p ∈ probes a b, Matches p s := by
  have ap : 0≤(a:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) pos
  have bp : 0≤(b:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) pos
  have eq : 4*(a*y-b*x)=(X c:ℝ)*b-(Y c:ℝ)*a+32*((b:ℝ)*i-a*h) := by
    linarith only [congrArg (fun z : ℝ => b*z) hx,congrArg (fun z : ℝ => a*z) hy]
  cases c <;> norm_num [X,Y,Incoming] at hx hy eq enter central
  · rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨probe a b 4 2 2 (3*a+2*b) (leftIndex a b 15 4),by simp [probes],?_⟩
      apply matched (i:=i) (h:=h) g (by omega) (by norm_num; linarith only [hx,hy])
      apply choose_left (4*(a*(2*d)-b*(-d))) <;> norm_num <;> linarith only [eq,ap,bp,central]
    · refine ⟨probe a b 0 1 0 (3*a+2*b) (rightIndex a b 15 4),by simp [probes],?_⟩
      apply matched (i:=i) (h:=h) g (by omega) (by norm_num; linarith only [hx,hy])
      apply choose_right (-4*(b:ℝ)*d/3) <;> norm_num <;> linarith only [eq,ap,bp,central]
  · rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨probe a b 3 1 2 (3*a+2*b) (leftIndex a b 17 17),by simp [probes],?_⟩
      apply matched (i:=i) (h:=h) g (by omega) (by norm_num; linarith only [hx,hy])
      apply choose_left (4*(3*(a:ℝ)+b)*y/3) <;> norm_num <;> linarith only [eq,ap,bp,central]
    · refine ⟨probe a b 2 2 2 (3*a+2*b) (rightIndex a b 17 17),by simp [probes],?_⟩
      apply matched (i:=i) (h:=h) g (by omega) (by norm_num; linarith only [hx,hy])
      apply choose_right (-2*(2*(a:ℝ)+2*b)*x) <;> norm_num <;> linarith only [eq,ap,bp,central]
  · rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨probe a b 4 2 3 (2*a+2*b) (leftIndex a b 23 4),by simp [probes],?_⟩
      apply matched (i:=i) (h:=h) g (by omega) (by norm_num; linarith only [hx,hy])
      apply choose_left ((4*(a:ℝ)+2*b)*y) <;> norm_num <;> linarith only [eq,ap,bp,small]
    · refine ⟨probe a b 0 1 0 (2*a+2*b) (rightIndex a b 23 4),by simp [probes],?_⟩
      apply matched (i:=i) (h:=h) g (by omega) (by norm_num; linarith only [hx,hy])
      apply choose_right (-2*(b:ℝ)*d) <;> norm_num <;> linarith only [eq,ap,bp,small]

end Eleven.Seven
