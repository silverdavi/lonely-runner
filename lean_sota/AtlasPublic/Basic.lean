module

public import Mathlib
public import PaperLib.NumberTheory.DiophantineApproximation.SimultaneousDirichlet
public import PaperLib.NumberTheory.DiophantineApproximation.SimultaneousCriteria
public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Atlas.LonelyRunner.Defs

@[expose] public section

/-!
# Smoke test: Mathlib + PaperLib load, and the LRC17 `dist1` agrees with PaperLib's `normTorus`.
-/

namespace Atlas

/-- Simultaneous Dirichlet (PaperLib), re-exported to check the import. -/
theorem smoke_simultaneousDirichlet {d : ℕ} (α : Fin d → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : Fin d → ℤ), 1 ≤ q ∧ q ≤ N ^ Fintype.card (Fin d) ∧
      ∀ i, |(q : ℝ) * α i - l i| < 1 / (N : ℝ) :=
  Real.exists_nat_int_abs_mul_sub_lt α hN

/-- The atlas distance-to-nearest-integer is PaperLib's `normTorus`. -/
theorem dist1_eq_normTorus (x : ℝ) :
    LonelyRunner.dist1 x = DiophantineApproximation.normTorus x := rfl

end Atlas
