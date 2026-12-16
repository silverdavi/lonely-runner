import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Summing floors of affine functions by Euclidean descent. Transposing the
counted lattice points avoids iterating over the individual speeds.
-/
namespace Eleven.Floors
open Finset

def total (n m a b : ℕ) : ℕ := ∑ i ∈ range n, (a*i+b)/m

private theorem indicator_sum (n m x : ℕ) (hm : 0<m) (bound : x/m ≤ n) :
    (∑ i ∈ range n, if (i+1)*m ≤ x then 1 else 0) = x/m := by
  rw [sum_boole]
  have eq : (range n).filter (fun i => (i+1)*m ≤ x) = range (x/m) := by
    ext i
    simp only [mem_filter,mem_range,← Nat.le_div_iff_mul_le hm]
    omega
  rw [eq,card_range,Nat.cast_id]

private theorem flip (n m r b : ℕ) (hm : 0<m) (hr : 0<r) (hb : b<m) :
    total n m r b = total ((r*n+b)/m) r m ((r*n+b)%m) := by
  let y := (r*n+b)/m
  let z := (r*n+b)%m
  have eq : z + m*y = r*n+b := Nat.mod_add_div _ _
  change total n m r b = total y r m z
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range y, if (j+1)*m ≤ r*i+b then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      have bound : (r*i+b)/m ≤ y := Nat.div_le_div_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left r (mem_range.mp hi).le) b)
      exact (indicator_sum y m (r*i+b) hm bound).symm
    _ = ∑ j ∈ range y, ∑ i ∈ range n, if (y-1-j+1)*m ≤ r*(n-1-i)+b then 1 else 0 := by
      rw [sum_comm]
      symm
      calc
        _ = ∑ j ∈ range y, ∑ i ∈ range n, if (y-1-j+1)*m ≤ r*i+b then 1 else 0 := by
          apply sum_congr rfl
          intro j _
          exact sum_range_reflect (fun i => if (y-1-j+1)*m ≤ r*i+b then 1 else 0) n
        _ = _ := sum_range_reflect
          (fun j => ∑ i ∈ range n, if (j+1)*m ≤ r*i+b then 1 else 0) y
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have jy := mem_range.mp hj
      have mj := Nat.mul_le_mul_left m (show j+1≤y by omega)
      rw [Nat.mul_add,Nat.mul_one] at mj
      have bound : (m*j+z)/r ≤ n := by
        apply Nat.div_le_of_le_mul
        omega
      rw [← indicator_sum n r (m*j+z) hr bound]
      apply sum_congr rfl
      intro i hi
      have ihe := mem_range.mp hi
      have ieq : r*(n-1-i)+(i+1)*r = r*n := by
        rw [Nat.mul_comm (i+1), ← Nat.mul_add, show n-1-i+(i+1)=n by omega]
      have jeq : (y-1-j+1)*m+m*j=m*y := by
        rw [Nat.mul_comm _ m, ← Nat.mul_add, show y-1-j+1+j=y by omega]
      have iff : (y-1-j+1)*m ≤ r*(n-1-i)+b ↔ (i+1)*r ≤ m*j+z := by omega
      simp only [iff]

theorem descend (n m a b : ℕ) (hm : 0<m) :
    total n m a b =
      a/m * (n*(n-1)/2) + n*(b/m) +
        if a%m = 0 then 0 else
          total ((a%m*n+b%m)/m) (a%m) m ((a%m*n+b%m)%m) := by
  have split : total n m a b = a/m * (n*(n-1)/2) + n*(b/m) +
      total n m (a%m) (b%m) := by
    unfold total
    rw [← sum_range_id,Finset.mul_sum,← show ∑ _i ∈ range n, b/m = n*(b/m) by simp,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h : a*i+b=m*(a/m*i+b/m)+(a%m*i+b%m) := by
      calc
        _ = (a%m+m*(a/m))*i+(b%m+m*(b/m)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
        _ = _ := by ring
    rw [h,Nat.mul_add_div hm]
  rw [split]
  have bm := Nat.mod_lt b hm
  by_cases e : a%m = 0
  · simp [e,total,Nat.div_eq_of_lt bm]
  · rw [ite_eq_right e,flip n m (a%m) (b%m) hm (by omega) bm]

/-- Fuel is just an evaluation bound. Fallback is the defining sum. -/
def fast : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,n,m,a,b => total n m a b
  | fuel+1,n,m,a,b =>
      a/m * (n*(n-1)/2) + n*(b/m) +
        if a%m = 0 then 0 else
          fast fuel ((a%m*n+b%m)/m) (a%m) m ((a%m*n+b%m)%m)

theorem fast_eq (fuel n m a b : ℕ) (hm : 0<m) : fast fuel n m a b = total n m a b := by
  induction fuel generalizing n m a b with
  | zero => rfl
  | succ k ih =>
    rw [fast,descend n m a b hm]
    split
    · rfl
    · rw [ih _ _ _ _ (by omega)]

end Eleven.Floors
