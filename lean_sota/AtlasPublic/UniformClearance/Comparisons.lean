module

public import Mathlib

@[expose] public section

/-!
# All-count uniform clearance: the comparison arithmetic of the claim table

Source: `campaigns/2026-12-13_uniform_clearance/COROLLARIES.md`, lines 49-64 (benchmark table), and
rows 5, 6, 20 of `campaigns/2026-12-14_top20_verification/CLAIMS.md`.

Pure arithmetic. All gaps are relative gains `c` in `ML(V) > (1 + c)/(2k)`.

* the note's constant is `c = 1/100`, i.e. `101/200 = (1 + 1/100)/2`;
* Uyar (December 2026): `c = 1/(2^117 - 1)`; the ratio of gap constants is between `10^33` and
  `2 · 10^33`, but the ratio of half-radius vacancies `(1/240) / 2^(-117)` is below `10^33`;
* Hu-Jing (arXiv:2610.23790, §8): any `c ≤ 1/(2 · 64 · 16^2)` gives a ratio above `327`;
* row 6: `0.53605 = (1 + 0.0721)/2`; `0.53605` and `0.564` are `+7.21%` and `+12.8%` over `1/2`.

These statements say nothing about whether the theorems being compared are proved.
-/

namespace Atlas.UniformClearance

theorem gap_const_eq : (101 : ℚ) / 200 = (1 + 1 / 100) / 2 := by norm_num

theorem uyar_gap_ratio_gt : (10 : ℚ) ^ 33 < (1 / 100) / (1 / (2 ^ 117 - 1)) := by norm_num

theorem uyar_gap_ratio_lt : (1 / 100 : ℚ) / (1 / (2 ^ 117 - 1)) < 2 * 10 ^ 33 := by norm_num

theorem uyar_vacancy_ratio_lt : (1 / 240 : ℚ) / (1 / 2 ^ 117) < 10 ^ 33 := by norm_num

theorem hujing_gap_ratio_gt {c : ℚ} (hc : 0 < c) (hle : c ≤ 1 / (2 * (64 * 16 ^ 2))) :
    327 < (1 / 100) / c := by
  rw [lt_div_iff₀ hc]
  norm_num at hle
  linarith

theorem effective_const_eq : (53605 : ℚ) / 100000 = (1 + 721 / 10000) / 2 := by norm_num

theorem row6_percentages :
    (53605 / 100000 : ℚ) / (1 / 2) = 1 + 721 / 10000 ∧
    (564 / 1000 : ℚ) / (1 / 2) = 1 + 128 / 1000 := by
  constructor <;> norm_num

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.uyar_gap_ratio_gt
#print axioms Atlas.UniformClearance.uyar_vacancy_ratio_lt
#print axioms Atlas.UniformClearance.hujing_gap_ratio_gt
