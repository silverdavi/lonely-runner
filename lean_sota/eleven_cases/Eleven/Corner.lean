import Eleven.Transfer
import Eleven.Intervals

/-! A lower bound witnessed by a single segment near (15/4,1). -/
namespace Eleven

/-- Nonnegative representative of 15b-4a modulo 32. -/
def offset (a b : ℕ) := (15*b+28*a)%32

theorem offset_lt (a b : ℕ) : offset a b < 32 :=
  Nat.mod_lt _ (by decide)

/-- A prescribed point lies on the closed orbit if the determinant
condition is met. -/
theorem on_orbit {a b : ℕ} {x y : ℝ} (g : a.Coprime b)
    (congr : ∃ n : ℤ, (b:ℝ)*x-a*y=8*n) :
    ∃ (s : ℝ) (p q : ℤ), (a:ℝ)*s=8*p+x ∧ (b:ℝ)*s=8*q+y := by
  obtain ⟨n,h⟩ := congr
  have bez := Nat.gcd_eq_gcd_ab a b
  rw [g.gcd_eq_one] at bez
  have bez' : (1:ℝ) = (a:ℝ)*a.gcdA b + (b:ℝ)*a.gcdB b := by exact_mod_cast bez
  refine ⟨(a.gcdA b:ℝ)*x+(a.gcdB b:ℝ)*y,-n*a.gcdB b,n*a.gcdA b,?_,?_⟩
  · push_cast
    linarith only [congrArg (· * x) bez', congrArg (· * (a.gcdB b:ℝ)) h]
  · push_cast
    linarith only [congrArg (· * y) bez', congrArg (· * (a.gcdA b:ℝ)) h]

private theorem corner_cell {d u v : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eq : 3*u+2*v=7/4-d) :
    Cell (15/4-d) (1+2*d) u v 1 1 1 2 := by
  constructor <;> norm_num <;> linarith

theorem corner {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (g : a.Coprime b)
    (bound : 2*offset a b ≤ 7*(4*a+2*b)) :
    ∃ s t, Segment a b s t ∧
      4*(4*(a:ℝ)+2*b)*(3*a+2*b)*(t-s) = 7*(4*a+2*b)-2*offset a b := by
  let H := 4*(a:ℝ)+2*b
  let E := 3*(a:ℝ)+2*b
  have hp : 0 < H := by unfold H; positivity
  have ep : 0 < E := by unfold E; positivity
  let d := (offset a b:ℝ)/(2*H)
  have d0 : 0 ≤ d := by unfold d; positivity
  have de : 2*H*d = offset a b := mul_div_cancel₀ _ (by positivity)
  have dle : d ≤ 7/4 := by
    have bl : 2*(offset a b:ℝ) ≤ 7*(4*(a:ℝ)+2*b) := by exact_mod_cast bound
    change 2*(offset a b:ℝ) ≤ 7*H at bl
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [de,bl]
  let L := (7/4-d)/E
  have l0 : 0 ≤ L := div_nonneg (by linarith) ep.le
  have leq : E*L = 7/4-d := mul_div_cancel₀ _ ep.ne'
  have congr : ∃ n : ℤ, (b:ℝ)*(15/4-d)-a*(1+2*d)=8*n := by
    let n := (((15*b+28*a)/32:ℕ):ℤ)-a
    have h : 15*(b:ℤ)-4*a-offset a b=32*n := by unfold offset n; omega
    have h' : 15*(b:ℝ)-4*a-offset a b=32*n := by exact_mod_cast h
    use n
    unfold H at de
    linarith only [h',de]
  obtain ⟨s,p,q,px,qy⟩ := on_orbit g congr
  refine ⟨s,s+L,of_cell (i:=1) (j:=1) (k:=1) (l:=2) (by linarith) px qy ?_,?_⟩
  · rw [add_sub_cancel_left]
    exact corner_cell d0 (by positivity) (by positivity) (by unfold E at leq; linarith)
  · change 4*H*E*(s+L-s) = 7*H-2*offset a b
    linarith only [congrArg (H * ·) leq,de]

end Eleven
