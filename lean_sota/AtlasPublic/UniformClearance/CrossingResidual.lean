module

public import Mathlib

@[expose] public section

/-!
# All-count uniform clearance: the crossing residual is below a tent (`ALL_COUNTS.md` §3)

Source: `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md`, lines 94-141.

The note uses the signed potential `P(v,t) = (7/2)((t - 3v/8)_+ - (-t - 3v/8)_+)`, the constants
`Y = 165/16`, `α = 16/85`, `β = 16/53`, `A_0 = 361/352`, and for `0 < v ≤ 1/2`, `w' = 1 - 2v`,

  `q(v,z) = 1 - Y z - P(v, w' - z) + P(1 - v, w' + z)`,  `R(v,z) = (q(v, z_+) + min(z,0)/α)_+`,
  `T(z) = max(0, min(1 + z/α, 1 - z/β))`.

Proved here, for `0 ≤ v ≤ 1/2` (lines 131-141):

* `resR_zero_eq`       : the piecewise formula for `q(v,0)` (three pieces, knots `5/13`, `8/19`);
* `resR_zero_le_one`   : `q(v,0) ≤ 1`;
* `resR_zero_le_quad`  : `q(v,0) ≤ 4 A_0 v (1 - v)` (with equality at `v = 8/19`);
* `resR_le`            : for `z ≥ 0`, `q(v,z) ≤ q(v,0) - (53/16) z` (the decrease `Y - 2K`);
* `crossR_le_tent`     : `R(v,z) ≤ 4 A_0 v (1 - v) T(z)`.

Not proved here: the sum over odd labels `j` (`0 ≤ Q_* ≤ 1`) and the window
`8/9 < s < 1.135`, `sv > 1/5`, `s(1-v) < 4/5` for pairs with `Q_* > 1/3` (lines 141-148).
-/

namespace Atlas.UniformClearance

/-- The signed potential `P(x, t)` of `ALL_COUNTS.md` line 96. -/
noncomputable def potR (x t : ℝ) : ℝ :=
  7 / 2 * (max 0 (t - 3 * x / 8) - max 0 (-t - 3 * x / 8))

/-- The residual `q(v, z)` of line 105. -/
noncomputable def resR (v z : ℝ) : ℝ :=
  1 - 165 / 16 * z - potR v (1 - 2 * v - z) + potR (1 - v) (1 - 2 * v + z)

/-- The crossing residual `R(v, z)` of line 106, with `1/α = 85/16`. -/
noncomputable def crossR (v z : ℝ) : ℝ :=
  max 0 (resR v (max z 0) + 85 / 16 * min z 0)

/-- The tent `T(z)` of line 141, with `1/α = 85/16`, `1/β = 53/16`. -/
noncomputable def tentR (z : ℝ) : ℝ :=
  max 0 (min (1 + 85 / 16 * z) (1 - 53 / 16 * z))

/-- For `x ≥ 0` the potential increases by at most `(7/2) d` when its second argument increases
by `d ≥ 0` (Lipschitz bound `K = 7/2`). -/
theorem potR_add_le {x t d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    potR x (t + d) ≤ potR x t + 7 / 2 * d := by
  unfold potR
  simp only [max_def]
  split_ifs <;> linarith

/-- The potential is nondecreasing in its second argument. -/
theorem potR_mono {x t d : ℝ} (hd : 0 ≤ d) : potR x t ≤ potR x (t + d) := by
  unfold potR
  simp only [max_def]
  split_ifs <;> linarith

/-- Piecewise formula for `q(v, 0)` on `[0, 1/2]` (line 133). -/
theorem resR_zero_eq {v : ℝ} (_hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    resR v 0 = 1 - 7 / 2 * max 0 (1 - 19 / 8 * v) + 7 / 2 * max 0 (5 / 8 - 13 / 8 * v) := by
  unfold resR potR
  have e1 : max (0 : ℝ) (-(1 - 2 * v - 0) - 3 * v / 8) = 0 := max_eq_left (by linarith)
  have e2 : max (0 : ℝ) (-(1 - 2 * v + 0) - 3 * (1 - v) / 8) = 0 := max_eq_left (by linarith)
  have e3 : (1 : ℝ) - 2 * v - 0 - 3 * v / 8 = 1 - 19 / 8 * v := by ring
  have e4 : (1 : ℝ) - 2 * v + 0 - 3 * (1 - v) / 8 = 5 / 8 - 13 / 8 * v := by ring
  rw [e1, e2, e3, e4]
  ring

theorem resR_zero_cases {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    (v ≤ 5 / 13 ∧ resR v 0 = -5 / 16 + 21 / 8 * v) ∨
    (5 / 13 ≤ v ∧ v ≤ 8 / 19 ∧ resR v 0 = -5 / 2 + 133 / 16 * v) ∨
    (8 / 19 ≤ v ∧ resR v 0 = 1) := by
  rw [resR_zero_eq hv0 hv1]
  rcases le_total v (5 / 13) with h1 | h1
  · left
    refine ⟨h1, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_total v (8 / 19) with h2 | h2
    · right; left
      refine ⟨h1, h2, ?_⟩
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · right; right
      refine ⟨h2, ?_⟩
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring

theorem resR_zero_le_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) : resR v 0 ≤ 1 := by
  rcases resR_zero_cases hv0 hv1 with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e] <;> linarith

/-- `q(v, 0) ≤ 4 A_0 v (1 - v)` with `A_0 = 361/352` (line 140). -/
theorem resR_zero_le_quad {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    resR v 0 ≤ 4 * (361 / 352) * v * (1 - v) := by
  rcases resR_zero_cases hv0 hv1 with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
  · nlinarith [mul_nonneg hv0 (by linarith : (0 : ℝ) ≤ 5 / 13 - v)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v - 5 / 13) (by linarith : (0 : ℝ) ≤ 8 / 19 - v)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v - 8 / 19) (by linarith : (0 : ℝ) ≤ 1 / 2 - v)]

/-- On the positive side `q` decreases by at least `Y - 2K = 53/16` per unit (line 140). -/
theorem resR_le {v z : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hz : 0 ≤ z) :
    resR v z ≤ resR v 0 - 53 / 16 * z := by
  have h1 : potR v (1 - 2 * v) ≤ potR v (1 - 2 * v - z) + 7 / 2 * z := by
    have := potR_add_le (x := v) (t := 1 - 2 * v - z) hv0 hz
    have e : 1 - 2 * v - z + z = 1 - 2 * v := by ring
    rw [e] at this
    exact this
  have h2 : potR (1 - v) (1 - 2 * v + z) ≤ potR (1 - v) (1 - 2 * v) + 7 / 2 * z :=
    potR_add_le (by linarith) hz
  unfold resR
  have e0 : (1 : ℝ) - 2 * v - 0 = 1 - 2 * v := by ring
  have e1 : (1 : ℝ) - 2 * v + 0 = 1 - 2 * v := by ring
  rw [e0, e1]
  linarith

/-- `R(v, z) ≤ q(v,0)_+ T(z)` (line 140). -/
theorem crossR_le_resR_mul_tent {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) (z : ℝ) :
    crossR v z ≤ max 0 (resR v 0) * tentR z := by
  have hq1 := resR_zero_le_one hv0 hv1
  have hnn : 0 ≤ max 0 (resR v 0) * tentR z :=
    mul_nonneg (le_max_left _ _) (le_max_left _ _)
  unfold crossR
  refine max_le hnn ?_
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz, min_eq_right hz, mul_zero, add_zero]
    have hle := resR_le hv0 (by linarith) hz
    by_cases hpos : resR v 0 - 53 / 16 * z ≤ 0
    · linarith
    · push Not at hpos
      have hq0 : 0 < resR v 0 := by nlinarith
      have ht : tentR z = 1 - 53 / 16 * z := by
        unfold tentR
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [ht, max_eq_right hq0.le]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - resR v 0) (by linarith : (0 : ℝ) ≤ 53 / 16 * z)]
  · rw [max_eq_right hz, min_eq_left hz]
    by_cases hpos : resR v 0 + 85 / 16 * z ≤ 0
    · linarith
    · push Not at hpos
      have hq0 : 0 < resR v 0 := by linarith
      have ht : tentR z = 1 + 85 / 16 * z := by
        unfold tentR
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [ht, max_eq_right hq0.le]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - resR v 0) (by linarith : (0 : ℝ) ≤ -(85 / 16 * z))]

/-- `R(v, z) ≤ 4 A_0 v (1 - v) T(z)` for `0 ≤ v ≤ 1/2` (line 141). -/
theorem crossR_le_tent {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) (z : ℝ) :
    crossR v z ≤ 4 * (361 / 352) * v * (1 - v) * tentR z := by
  have h1 := crossR_le_resR_mul_tent hv0 hv1 z
  have hquad : max 0 (resR v 0) ≤ 4 * (361 / 352) * v * (1 - v) :=
    max_le (by nlinarith [mul_nonneg hv0 (by linarith : (0 : ℝ) ≤ 1 - v)])
      (resR_zero_le_quad hv0 hv1)
  have ht : 0 ≤ tentR z := le_max_left _ _
  exact h1.trans (mul_le_mul_of_nonneg_right hquad ht)

/-- `(1 + z) T(z) ≤ 1`: each label `j` contributes at most `1/j` (line 141). -/
theorem one_add_mul_tentR_le (z : ℝ) (hz : -1 ≤ z) : (1 + z) * tentR z ≤ 1 := by
  unfold tentR
  rcases le_total 0 z with h | h
  · rw [min_eq_right (by linarith)]
    rcases le_total (1 - 53 / 16 * z) 0 with h0 | h0
    · rw [max_eq_left h0]; linarith
    · rw [max_eq_right h0]; nlinarith
  · rw [min_eq_left (by linarith)]
    rcases le_total (1 + 85 / 16 * z) 0 with h0 | h0
    · rw [max_eq_left h0]; linarith
    · rw [max_eq_right h0]; nlinarith

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.crossR_le_tent
#print axioms Atlas.UniformClearance.resR_zero_cases
#print axioms Atlas.UniformClearance.one_add_mul_tentR_le
