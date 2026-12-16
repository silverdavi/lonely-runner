import LRCFamily.GridReduction

/-!
# Private columns of the consecutive roster: `own(k)` (`OWN_DIVISOR_FORMULA.md`, Theorem 2)

Setting (`OWN_DIVISOR_FORMULA.md` §0). `q = 2k+1`, `Q = q²`, `N = k+1`. The clocks are the
times `λ/Q` with `0 ≤ λ < Q` and `q ∤ λ` ("unit clocks"). Row `i` *blocks* clock `λ` iff
`‖i λ / Q‖ < 1/N`. The *signed column* of `λ` is `±λ mod q`; we represent it by
`cls q (λ mod q) = min (λ mod q) (q - λ mod q) ∈ [1, k]`.
`own(j)` is the number of signed columns containing a clock that is blocked by row `j`
and by no other row `i ∈ [1, k]`.

`Blocks` is stated with real numbers (as in the paper) and shown equal to the integer test
`¬ GridGood` (`blocks_iff_not_gridGood`); `own` is defined with the integer test so that it is
computable.
-/

open Finset

namespace LRC
namespace Own

/-- Row `i` blocks the clock `λ / q²`, real form: `‖i λ / q²‖ < 1/(k+1)`. -/
def BlocksReal (k q i l : ℕ) : Prop := distZ (i * ((l : ℝ) / (q ^ 2 : ℕ))) < 1 / (k + 1)

theorem blocks_iff_not_gridGood (k q i l : ℕ) (hq : 0 < q) :
    BlocksReal k q i l ↔ ¬ GridGood k (q ^ 2) l i := by
  rw [BlocksReal, ← gridGood_iff (by positivity), not_le]

/-- Clock `l` is private to row `j` among rows `1..k`. -/
def Private (k q j l : ℕ) : Prop :=
  ¬ GridGood k (q ^ 2) l j ∧ ∀ i ∈ Icc 1 k, i ≠ j → GridGood k (q ^ 2) l i

instance (k q j l : ℕ) : Decidable (Private k q j l) := by unfold Private; infer_instance

/-- Signed column of a residue. -/
def cls (q x : ℕ) : ℕ := min (x % q) (q - x % q)

/-- `own(j)` for the consecutive roster `{1..k}`, `q = 2k+1`: the set of signed columns
that contain a unit clock private to row `j`. -/
def ownSet (k j : ℕ) : Finset ℕ :=
  ((Finset.range ((2 * k + 1) ^ 2)).filter
      (fun l => l % (2 * k + 1) ≠ 0 ∧ Private k (2 * k + 1) j l)).image (cls (2 * k + 1))

def own (k j : ℕ) : ℕ := (ownSet k j).card

/-- Right-hand side of Theorem 2. -/
def ownFormulaRHS (k : ℕ) : ℕ :=
  ((Nat.divisors (k + 1)).filter (3 ≤ ·)).card + ((Nat.divisors (3 * k + 1)).filter (3 ≤ ·)).card

/-- **Theorem 2** of `OWN_DIVISOR_FORMULA.md` (statement). -/
def OwnFormulaStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → (2 * k + 1).Prime → own k k = ownFormulaRHS k

/-! ### Kernel-checked instances (`decide`), q = 5, 7, 11, 13 -/

theorem own_q5 : own 2 2 = ownFormulaRHS 2 := by decide +kernel
theorem own_q7 : own 3 3 = ownFormulaRHS 3 := by decide +kernel
theorem own_q11 : own 5 5 = ownFormulaRHS 5 := by decide +kernel
theorem own_q13 : own 6 6 = ownFormulaRHS 6 := by decide +kernel
theorem own_q17 : own 8 8 = ownFormulaRHS 8 := by decide +kernel
theorem own_q19 : own 9 9 = ownFormulaRHS 9 := by decide +kernel
theorem own_q23 : own 11 11 = ownFormulaRHS 11 := by decide +kernel
theorem own_q29 : own 14 14 = ownFormulaRHS 14 := by decide +kernel
theorem own_q31 : own 15 15 = ownFormulaRHS 15 := by decide +kernel

/-! Further instances matching the brute-force table of `OWN_DIVISOR_FORMULA.md`:
`own(1) = k`, `own = 2` at `(q, j) = (5, 1), (11, 2)`, `own = 3` at `(19, 4)` and `own(k) = 3`
at `q = 193`. -/
theorem own_q19_row1 : own 9 1 = 9 := by decide +kernel
theorem own_q5_row1 : own 2 1 = 2 := by decide +kernel
theorem own_q11_row2 : own 5 2 = 2 := by decide +kernel
theorem own_q19_row4 : own 9 4 = 3 := by decide +kernel

end Own
end LRC
