import Eleven

/-!
The integer elimination at the end of SEVEN.md. The hypothesis "edge" uses
only the displayed coarse upper bounds, signs and the loss at each edge.
All computations are kernel decisions.
-/
namespace Eleven.Seven

inductive CellName where | P | Q | R
  deriving DecidableEq
open CellName

def X : CellName → ℤ | P => 15 | Q => 17 | R => 23
def Y : CellName → ℤ | Q => 17 | _ => 4
def A (c : CellName) := 4+4*X c+2*Y c
def σ : CellName → ℤ | R => 3 | _ => 7

def Size (n r : ℤ) : Prop :=
  0 < r ∧ ((-27 ≤ n ∧ n ≤ -1 ∧ r ≤ 8) ∨ (1 ≤ n ∧ n ≤ 23 ∧ r ≤ 15))

def Congruent (c : CellName) (n r : ℤ) : Prop :=
  (r*(Y c-2*X c)+n*A c)%32=0

def Edge (c : CellName) (n r q : ℤ) : Prop :=
  match c with
  | P => (0 < n ∧ n < q) ∨ (-6 < q ∧ q < 0 ∧ 0 < n*(4*n-2*r))
  | Q => (0 < q ∧ q < 13 ∧ 0 < n*(2*n+5*r)) ∨
         (-24 < q ∧ q < 0 ∧ 0 < n*(2*n-3*r))
  | R => (0 < q ∧ 0 < n ∧ 7*q < 4*(24-n)) ∨
         (q < 0 ∧ (n < 0 ∨ -3*q < 24-n) ∧ 0 < n*(2*n-r))

def Partial (c : CellName) (n r q : ℤ) : Prop :=
  c=Q ∧ n=10 ∧ r=4 ∧ (q= -20 ∨ q= -15)

instance (n r : ℤ) : Decidable (Size n r) := by unfold Size; infer_instance
instance (c : CellName) (n r : ℤ) : Decidable (Congruent c n r) := by
  unfold Congruent; infer_instance
instance (c : CellName) (n r q : ℤ) : Decidable (Edge c n r q) := by
  cases c <;> unfold Edge <;> infer_instance
instance (c : CellName) (n r q : ℤ) : Decidable (Partial c n r q) := by
  unfold Partial; infer_instance

private def test : Bool :=
  [P,Q,R].all fun c => (List.range 51).all fun i =>
    let n : ℤ := (i:ℤ)-27
    (List.range 16).all fun j =>
      let r : ℤ := j
      if Size n r ∧ Congruent c n r then
        (List.range 63).all fun k =>
          let q : ℤ := (k:ℤ)-31
          decide (n ∣ r*q ∧ 0 < (2*n-σ c*r)*(n+q)*n ∧ Edge c n r q → Partial c n r q)
      else true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem passed : test=true := by decide +kernel

theorem two_left {c : CellName} {n r q : ℤ}
    (size : Size n r) (mod : Congruent c n r) (bound : -31 ≤ q ∧ q ≤ 31)
    (dv : n ∣ r*q) (sign : 0 < (2*n-σ c*r)*(n+q)*n)
    (edge : Edge c n r q) : Partial c n r q := by
  have sc := size
  unfold Size at sc
  have t := passed
  unfold test at t
  have t₁ := List.all_eq_true.mp t c (by cases c <;> simp)
  have t₂ := List.all_eq_true.mp t₁ (n+27).toNat (List.mem_range.mpr (by omega))
  have t₃ := List.all_eq_true.mp t₂ r.toNat (List.mem_range.mpr (by omega))
  dsimp only at t₃
  rw [show ((n+27).toNat:ℤ)-27=n by omega,show (r.toNat:ℤ)=r by omega,
    ite_eq_left (And.intro size mod)] at t₃
  have t₄ := List.all_eq_true.mp t₃ (q+31).toNat (List.mem_range.mpr (by omega))
  rw [show ((q+31).toNat:ℤ)-31=q by omega] at t₄
  exact of_decide_eq_true t₄ ⟨dv,sign,edge⟩

/-- Coprimality is used here only to rule out simultaneous evenness.
The second remaining triple fails the full congruence modulo 32. -/
theorem exclusion {c : CellName} {n r q a : ℤ}
    (size : Size n r) (mod : Congruent c n r) (bound : -31 ≤ q ∧ q ≤ 31)
    (dv : n ∣ r*q) (sign : 0 < (2*n-σ c*r)*(n+q)*n)
    (edge : Edge c n r q) (parity : a%2≠0 ∨ n%2≠0)
    (det : (q-X c*(2*a+n)+Y c*a)%32=0)
    (second : (r*q/n-r*X c-A c*a)%32=0) : False := by
  obtain ⟨rfl,rfl,rfl,h⟩ := two_left size mod bound dv sign edge
  rcases h with rfl|rfl <;> norm_num [X,Y,A] at det second parity <;> omega

end Eleven.Seven

#print axioms Eleven.Seven.exclusion
