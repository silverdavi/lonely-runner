module

public import Mathlib
public import Atlas.UniformClearance.AllCounts

@[expose] public section

/-!
# All-count uniform clearance: cuts, deleted mass and the clean core (`ALL_COUNTS.md` §§1-2)

Source: `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md`, lines 41-90.

The note turns the three measure-theoretic lemmas (A), (B), (C) of `FINITE_LEMMAS.md` into the
numerical relations (2), `m ≤ m_*(y)`, `h < .05`, (4) and (5). This file formalizes those
deductions. The outputs of the lemmas are hypotheses; the arithmetic after them is proved.

* `cut_dichotomy`      : one quadratic test `b - c b² ≤ e` forces `b ≤ 1.03 e` or `b ≥ 1/c - 1.03 e`;
* `odd_cut_bounds`     : (2) at an odd prime, `l_p ≤ 1.03 D` and `h_p ≤ 1/p + 2.03 D - 2.812 y`;
* `two_cut_bounds`     : at the prime 2, with the inner-half test, `l_2 ≤ 1.03 D` and `h ≤ .45`;
* `h_lt_of_price`      : (3) with only `H` assigned gives `h < .05`;
* `entropy_tangent`    : `y log(1/y) ≤ 1/1000 + 6 y` (the tangent at `.001`, with `log 1000 < 7`);
* `deleted_mass_le`    : the unique-hit accounting gives `m ≤ m_*(y)`;
* `core_proportion`    : (3) through 13 with the coefficient `.0635` gives (4), `u ≥ u_0(y)`;
* `assigned_through_Q` : (3) through `Q` gives (5) in the form `(Q/.86)(.60 y + .0635 (u - u_0))`
  used in the final comparison.

Throughout `D = 1/100`, `L = 1 + δ`, and the standing assumption is `δ + (12/5) y ≤ D`.
-/

namespace Atlas.UniformClearance

open _root_.UniformClearance

/-! ### Cuts: from lemma (A) to (2) -/

/-- If `b - c b² ≤ e` with `1 ≤ c ≤ 2` and `0 ≤ e ≤ 1/100`, then `b` avoids the open interval
`(1.03 e, 1/c - 1.03 e)`. (`c = 1/(1 - 1/p)`; line 45 of the note.) -/
theorem cut_dichotomy {b c e : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 1 / 100)
    (htest : b - c * b ^ 2 ≤ e) :
    b ≤ 103 / 100 * e ∨ 1 / c - 103 / 100 * e ≤ b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hcpos : 0 < c := by linarith
  have h1' : 0 < b - 103 / 100 * e := by linarith
  have h2' : 0 < 1 - c * (b + 103 / 100 * e) := by
    have : b + 103 / 100 * e < 1 / c := by linarith
    have := (lt_div_iff₀ hcpos).1 this
    linarith
  have h3 : 0 < (b - 103 / 100 * e) * (1 - c * (b + 103 / 100 * e)) := mul_pos h1' h2'
  have h4 : e ≤ 103 / 100 * e - c * (103 / 100 * e) ^ 2 := by
    have hee : e * e ≤ e * (1 / 100) := mul_le_mul_of_nonneg_left he he0
    have hce : c * (e * e) ≤ 2 * (e * e) := mul_le_mul_of_nonneg_right hc2 (mul_nonneg he0 he0)
    nlinarith
  have hid : b - c * b ^ 2 = (103 / 100 * e - c * (103 / 100 * e) ^ 2) +
      (b - 103 / 100 * e) * (1 - c * (b + 103 / 100 * e)) := by ring
  linarith

/-- (2) of `ALL_COUNTS.md` at a prime `p ≥ 3`. `l` is the mass strictly below the median
valuation and `c` the mass at or below it, so `l ≤ L/2 ≤ c` and `h_p = L - c`. The two quadratic
tests are the output of lemma (A) with `K_p ≤ 1/(1 - 1/p)`. -/
theorem odd_cut_bounds {p : ℕ} (hp : 3 ≤ p) {δ y l c : ℝ}
    (hδ : 0 ≤ δ) (hy : 0 ≤ y) (hsum : δ + 12 / 5 * y ≤ 1 / 100)
    (hmedl : l ≤ (1 + δ) / 2) (hmedc : (1 + δ) / 2 ≤ c)
    (htl : l - l ^ 2 / (1 - 1 / (p : ℝ)) ≤ δ + 2 * y)
    (htc : c - c ^ 2 / (1 - 1 / (p : ℝ)) ≤ δ + 2 * y) :
    l ≤ 103 / 100 * (1 / 100) ∧
    (1 + δ) - c ≤ 1 / (p : ℝ) + 203 / 100 * (1 / 100) - 2812 / 1000 * y := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv : 1 / (p : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have hinv0 : 0 < 1 / (p : ℝ) := by positivity
  have hq : 0 < 1 - 1 / (p : ℝ) := by linarith
  set cc : ℝ := 1 / (1 - 1 / (p : ℝ)) with hcc
  have hcc1 : 1 ≤ cc := by
    rw [hcc, le_div_iff₀ hq]; linarith
  have hcc2 : cc ≤ 2 := by
    rw [hcc, div_le_iff₀ hq]; linarith
  have hccinv : 1 / cc = 1 - 1 / (p : ℝ) := by
    rw [hcc]; field_simp
  have he0 : 0 ≤ δ + 2 * y := by linarith
  have he : δ + 2 * y ≤ 1 / 100 := by linarith
  have conv : ∀ b : ℝ, b - b ^ 2 / (1 - 1 / (p : ℝ)) = b - cc * b ^ 2 := by
    intro b; rw [hcc]; field_simp
  rw [conv] at htl htc
  have hdl := cut_dichotomy hcc1 hcc2 he0 he htl
  have hdc := cut_dichotomy hcc1 hcc2 he0 he htc
  rw [hccinv] at hdl hdc
  constructor
  · rcases hdl with h | h
    · linarith
    · exfalso; linarith
  · rcases hdc with h | h
    · exfalso; linarith
    · linarith

/-- The prime 2 (lines 50-57): the ordinary test and the inner-half test `b/2 - (17/20) b² ≤ δ+2y`
give `l_2 ≤ 1.03 D` and `h = L - c ≤ .45`. -/
theorem two_cut_bounds {δ y l c : ℝ}
    (hδ : 0 ≤ δ) (hy : 0 ≤ y) (hsum : δ + 12 / 5 * y ≤ 1 / 100)
    (hmedl : l ≤ (1 + δ) / 2) (hmedc : (1 + δ) / 2 ≤ c)
    (htl : l - 2 * l ^ 2 ≤ δ + 2 * y) (htl' : l / 2 - 17 / 20 * l ^ 2 ≤ δ + 2 * y)
    (htc : c - 2 * c ^ 2 ≤ δ + 2 * y) (htc' : c / 2 - 17 / 20 * c ^ 2 ≤ δ + 2 * y) :
    l ≤ 103 / 100 * (1 / 100) ∧ (1 + δ) - c ≤ 45 / 100 := by
  have he0 : 0 ≤ δ + 2 * y := by linarith
  have he : δ + 2 * y ≤ 1 / 100 := by linarith
  -- the inner-half test excludes `[.48, .56]`
  have excl : ∀ b : ℝ, b / 2 - 17 / 20 * b ^ 2 ≤ δ + 2 * y → 48 / 100 ≤ b → 56 / 100 < b := by
    intro b hb h48
    by_contra h56
    push Not at h56
    have hprod : 0 ≤ (b - 48 / 100) * (56 / 100 - b) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hdl := cut_dichotomy (c := 2) (by norm_num) le_rfl he0 he htl
  have hdc := cut_dichotomy (c := 2) (by norm_num) le_rfl he0 he htc
  constructor
  · rcases hdl with h | h
    · linarith
    · have := excl l htl' (by linarith)
      exfalso; linarith
  · rcases hdc with h | h
    · exfalso; linarith
    · have := excl c htc' (by linarith)
      linarith

/-- Line 81: (3) with only `H` assigned at 2 reads `h (1/2 - h)/2 ≤ δ + (3/2) y`; with `h ≤ .45`
this forces `h < .05`. -/
theorem h_lt_of_price {δ y h : ℝ} (hy : 0 ≤ y) (hsum : δ + 12 / 5 * y ≤ 1 / 100)
    (hh : h ≤ 45 / 100) (hC : h * (1 / 2 - h) / 2 ≤ δ + 3 / 2 * y) : h < 1 / 20 := by
  by_contra hcon
  push Not at hcon
  have hprod : 0 ≤ (h - 1 / 20) * (45 / 100 - h) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-! ### Deleted mass: from lemma (B) to `m ≤ m_*(y)` -/

/-- `y log(1/y) ≤ 1/1000 + 6 y` for `y ≥ 0` (line 70: tangent at `.001` and `log 1000 < 7`). -/
theorem entropy_tangent {y : ℝ} (hy : 0 ≤ y) : y * Real.log (1 / y) ≤ 1 / 1000 + 6 * y := by
  rcases hy.eq_or_lt with rfl | hpos
  · norm_num
  · have hlog1000 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (27 / 10 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h7]
      calc (1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 7 := by norm_num
        _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h1.le 7
    have h2 : Real.log (1 / y) = Real.log (1 / (1000 * y)) + Real.log 1000 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      field_simp
    have h3 : Real.log (1 / (1000 * y)) ≤ 1 / (1000 * y) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h4 : y * (1 / (1000 * y) - 1) = 1 / 1000 - y := by
      field_simp
    have h5 := mul_le_mul_of_nonneg_left h3 hpos.le
    have h6 := mul_le_mul_of_nonneg_left hlog1000 hpos.le
    rw [h2, mul_add]
    linarith

/-- Lines 65-73: the unique-hit accounting `.979 m ≤ 2(δ+y) + y log(1/y) + .54 y` gives
`m ≤ m_*(y) = (2D + .001 + 3.74 y)/.979`. -/
theorem deleted_mass_le {δ y m : ℝ} (hy : 0 ≤ y) (hsum : δ + 12 / 5 * y ≤ 1 / 100)
    (hacc : 979 / 1000 * m ≤ 2 * (δ + y) + y * Real.log (1 / y) + 54 / 100 * y) :
    m ≤ massStarR y := by
  have ht := entropy_tangent hy
  have cD : ((D_const : ℚ) : ℝ) = 1 / 100 := by unfold D_const; norm_num
  unfold massStarR
  rw [cD, le_div_iff₀ (by norm_num)]
  linarith

/-! ### The clean core: from lemma (C) to (4) and (5) -/

/-- (4), lines 81-84. Rows of `V` split into `H` (proportion `h/L`), the deleted rows (proportion
`m/L`), the rows assigned to their first high prime among `3,5,7,11,13` (proportions `a_p`) and the
core `U` (proportion `u`). `hC` is (3) for this assignment; `hp_p` are the high masses, bounded by
(2). Then `u ≥ u_0(y) = 1 - m_*(y) - (D - .05 y)/.0635`. -/
theorem core_proportion {δ y h m u a3 a5 a7 a11 a13 h3 h5 h7 h11 h13 : ℝ}
    (hδ : 0 ≤ δ) (hy : 0 ≤ y) (hsum : δ + 12 / 5 * y ≤ 1 / 100)
    (hh0 : 0 ≤ h) (hh : h ≤ 1 / 20) (hm0 : 0 ≤ m) (hm : m ≤ massStarR y)
    (ha3 : 0 ≤ a3) (ha5 : 0 ≤ a5) (ha7 : 0 ≤ a7) (ha11 : 0 ≤ a11) (ha13 : 0 ≤ a13)
    (hh3 : h3 ≤ 1 / 3 + 203 / 100 * (1 / 100) - 2812 / 1000 * y)
    (hh5 : h5 ≤ 1 / 5 + 203 / 100 * (1 / 100) - 2812 / 1000 * y)
    (hh7 : h7 ≤ 1 / 7 + 203 / 100 * (1 / 100) - 2812 / 1000 * y)
    (hh11 : h11 ≤ 1 / 11 + 203 / 100 * (1 / 100) - 2812 / 1000 * y)
    (hh13 : h13 ≤ 1 / 13 + 203 / 100 * (1 / 100) - 2812 / 1000 * y)
    (hpart : u = 1 - h / (1 + δ) - m / (1 + δ) - (a3 + a5 + a7 + a11 + a13))
    (hC : (1 + δ) * (1 - 1 / 2 - h) * (h / (1 + δ)) / 2 +
        (1 + δ) * (1 - 1 / 3 - h3) * a3 / 3 + (1 + δ) * (1 - 1 / 5 - h5) * a5 / 5 +
        (1 + δ) * (1 - 1 / 7 - h7) * a7 / 7 + (1 + δ) * (1 - 1 / 11 - h11) * a11 / 11 +
        (1 + δ) * (1 - 1 / 13 - h13) * a13 / 13 ≤
        δ + (1 + (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13)) * y) :
    uStartR y ≤ u := by
  have hL : 1 ≤ 1 + δ := by linarith
  have hLpos : 0 < 1 + δ := by linarith
  have hhL : h / (1 + δ) ≤ h := div_le_self hh0 hL
  have hhL0 : 0 ≤ h / (1 + δ) := div_nonneg hh0 hLpos.le
  have hmL : m / (1 + δ) ≤ m := div_le_self hm0 hL
  -- each assigned unit costs at least `.0635`
  have c2 : 635 / 10000 * (h / (1 + δ)) ≤ (1 + δ) * (1 - 1 / 2 - h) * (h / (1 + δ)) / 2 := by
    have e : (1 + δ) * (1 - 1 / 2 - h) * (h / (1 + δ)) / 2 = (1 / 2 - h) * h / 2 := by
      field_simp
      ring
    rw [e]
    nlinarith [mul_nonneg hh0 (by linarith : (0 : ℝ) ≤ 1 / 20 - h)]
  have cp : ∀ (p hp a : ℝ), 0 ≤ a → 3 ≤ p →
      635 / 10000 * p ≤ 1 - 2 / p - 203 / 100 * (1 / 100) →
      hp ≤ 1 / p + 203 / 100 * (1 / 100) - 2812 / 1000 * y →
      635 / 10000 * a ≤ (1 + δ) * (1 - 1 / p - hp) * a / p := by
    intro p hp a ha hp3 hprice hbound
    have hp0 : 0 < p := by linarith
    have h1 : 635 / 10000 * p ≤ 1 - 1 / p - hp := by
      have : 2 / p = 1 / p + 1 / p := by ring
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2812 / 1000) hy]
    have h2 : 635 / 10000 * p ≤ (1 + δ) * (1 - 1 / p - hp) := by
      have h0 : 0 ≤ 1 - 1 / p - hp := le_trans (by positivity) h1
      nlinarith [mul_nonneg hδ h0]
    rw [le_div_iff₀ hp0]
    nlinarith [mul_le_mul_of_nonneg_right h2 ha]
  have c3 := cp 3 h3 a3 ha3 (by norm_num) (by norm_num) hh3
  have c5 := cp 5 h5 a5 ha5 (by norm_num) (by norm_num) hh5
  have c7 := cp 7 h7 a7 ha7 (by norm_num) (by norm_num) hh7
  have c11 := cp 11 h11 a11 ha11 (by norm_num) (by norm_num) hh11
  have c13 := cp 13 h13 a13 ha13 (by norm_num) (by norm_num) hh13
  have htot : 635 / 10000 * (h / (1 + δ) + (a3 + a5 + a7 + a11 + a13)) ≤
      1 / 100 - 5 / 100 * y := by
    have hharm : (1 + (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 : ℝ)) ≤ 235 / 100 := by
      norm_num
    have := mul_le_mul_of_nonneg_right hharm hy
    linarith
  have cD : ((D_const : ℚ) : ℝ) = 1 / 100 := by unfold D_const; norm_num
  have cR : ((rate_const : ℚ) : ℝ) = 635 / 10000 := by unfold rate_const; norm_num
  unfold uStartR
  rw [cD, cR]
  have hdiv : h / (1 + δ) + (a3 + a5 + a7 + a11 + a13) ≤
      (1 / 100 - 5 / 100 * y) / (635 / 10000) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  rw [hpart]
  linarith

/-- (5), lines 86-90, in the form used at line 224. `s` is the proportion already assigned through
13 and `aQ` the proportion of rows of `U` assigned to a prime in `(13, Q]`. `hC` is (3) through
`Q` after the coefficient bounds `.0635` and `.86/Q` and `1 + ∑_{p ≤ 199} 1/p < 2.95`. -/
theorem assigned_through_Q {δ y m u s aQ Q : ℝ}
    (hδ : 0 ≤ δ) (hsum : δ + 12 / 5 * y ≤ 1 / 100)
    (hQ : 0 < Q) (hm0 : 0 ≤ m) (hm : m ≤ massStarR y)
    (hpart : s = 1 - m / (1 + δ) - u)
    (hC : 635 / 10000 * s + 86 / 100 / Q * aQ ≤ δ + 295 / 100 * y) :
    aQ ≤ Q * (60 / 100 * y + 635 / 10000 * (u - uStartR y)) / (86 / 100) := by
  have hL : 1 ≤ 1 + δ := by linarith
  have hmL : m / (1 + δ) ≤ m := div_le_self hm0 hL
  have cD : ((D_const : ℚ) : ℝ) = 1 / 100 := by unfold D_const; norm_num
  have cR : ((rate_const : ℚ) : ℝ) = 635 / 10000 := by unfold rate_const; norm_num
  have hu0 : 635 / 10000 * (u - uStartR y) =
      635 / 10000 * (u - 1 + massStarR y) + (1 / 100 - 5 / 100 * y) := by
    unfold uStartR
    rw [cD, cR]
    field_simp
    ring
  have h1 : 86 / 100 / Q * aQ ≤ 60 / 100 * y + 635 / 10000 * (u - uStartR y) := by
    rw [hu0]
    rw [hpart] at hC
    linarith
  rw [le_div_iff₀ (by norm_num)]
  have h2 := mul_le_mul_of_nonneg_left h1 hQ.le
  have h3 : Q * (86 / 100 / Q * aQ) = aQ * (86 / 100) := by
    field_simp
  linarith

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.odd_cut_bounds
#print axioms Atlas.UniformClearance.two_cut_bounds
#print axioms Atlas.UniformClearance.h_lt_of_price
#print axioms Atlas.UniformClearance.deleted_mass_le
#print axioms Atlas.UniformClearance.core_proportion
#print axioms Atlas.UniformClearance.assigned_through_Q
