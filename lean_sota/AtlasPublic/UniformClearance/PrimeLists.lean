module

public import Mathlib
public import Atlas.UniformClearance.RationalChecks

@[expose] public section

/-!
# All-count uniform clearance: the hardcoded prime lists are the primes of their ranges

Source: `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md`, line 169
(`B_y(Q) = ∑_{13 < p ≤ Q} (1/p + 2.03 D - 2.812 y)^2`) and `verify_all_counts.py`, `tail(lo, hi)`.

`RationalChecks.lean` writes the primes of `(13, 80]`, `(13, 200]`, `(43, 500]`, `(13, 500]` and of
`[2, 13]`, `[2, 199]` as explicit lists. A prime missing from a list would make the Lean lower
bound (8) larger than the note's, so the ten endpoint checks would prove less than claimed. These
lemmas show each list is exactly the set of primes in its range, in increasing order.
-/

namespace Atlas.UniformClearance

open _root_.UniformClearance

/-- The primes `p` with `lo < p ≤ hi`, in increasing order. -/
def primesBetween (lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1)).filter fun p => decide (lo < p ∧ Nat.Prime p)

theorem mem_primesBetween {lo hi p : ℕ} :
    p ∈ primesBetween lo hi ↔ lo < p ∧ p ≤ hi ∧ Nat.Prime p := by
  simp only [primesBetween, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h3⟩

theorem primesIn14_80_eq : primesIn14_80 = primesBetween 13 80 := by decide +kernel

theorem primesIn14_200_eq : primesIn14_200 = primesBetween 13 200 := by decide +kernel

theorem primesIn44_500_eq : primesIn44_500 = primesBetween 43 500 := by decide +kernel

theorem primesIn14_500_eq : primesIn14_500 = primesBetween 13 500 := by decide +kernel

theorem primesThrough13_eq : primesThrough13 = primesBetween 1 13 := by decide +kernel

theorem primesThrough199_eq : primesThrough199 = primesBetween 1 199 := by decide +kernel

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.primesIn14_500_eq
#print axioms Atlas.UniformClearance.primesIn14_200_eq
#print axioms Atlas.UniformClearance.mem_primesBetween
