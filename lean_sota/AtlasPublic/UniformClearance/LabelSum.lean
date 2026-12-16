module

public import Mathlib
public import Atlas.UniformClearance.CrossingResidual

@[expose] public section

/-!
# All-count uniform clearance: `0 ≤ Q_* ≤ 1` (`ALL_COUNTS.md` §3)

Source: `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md`, lines 108-112 and 131-141.

For an ordered pair of rows with `v = min(a,b)/(a+b) ∈ (0, 1/2]` and `s = r(a+b) > 0` the note puts

  `Q_* = ∑_{j > 0, j odd} R(v, j/s - 1) / (4 A_0 v (1 - v) s)`

and asserts `0 ≤ Q_* ≤ 1`. Here `QstarR v s J` is this sum over a finite set `J` of labels.

* `crossR_label_eq_zero` : the term of label `j` vanishes unless `(69/85) s < j < (69/53) s`, so the
  note's sum is a finite sum;
* `sum_tent_le_one`      : `∑_{j ∈ J} T(j/s - 1)/s ≤ 1` for every finite set `J` of positive labels;
* `QstarR_nonneg`, `QstarR_le_one` : `0 ≤ Q_* ≤ 1`.

The proof of the upper bound differs from the note's (which separates `s ≥ 5` from `s < 5` and
uses the parity of the labels): if `j₀` is the least label with a nonzero term, every such label
lies in `[j₀, 2 j₀)` because `(69/53)/(69/85) = 85/53 < 2`, there are at most `j₀` of them, and each
term is at most `1/j₀` by `(1 + z) T(z) ≤ 1`. Parity is not needed for the bound `1`.

Not proved here: the finer statement that `Q_* > 1/3` forces the single label `j = 1` and the window
`8/9 < s < 1.135`, `sv > 1/5`, `s(1-v) < 4/5` (lines 141-148). That part does use parity.
-/

namespace Atlas.UniformClearance

theorem tentR_nonneg (z : ℝ) : 0 ≤ tentR z := le_max_left _ _

theorem crossR_nonneg (v z : ℝ) : 0 ≤ crossR v z := le_max_left _ _

/-- The tent vanishes for `z ≤ -α = -16/85`. -/
theorem tentR_eq_zero_of_le {z : ℝ} (hz : z ≤ -(16 / 85)) : tentR z = 0 := by
  unfold tentR
  exact max_eq_left (min_le_of_left_le (by linarith))

/-- The tent vanishes for `z ≥ β = 16/53`. -/
theorem tentR_eq_zero_of_ge {z : ℝ} (hz : 16 / 53 ≤ z) : tentR z = 0 := by
  unfold tentR
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- A label outside `((69/85) s, (69/53) s)` has tent value zero. -/
theorem tent_label_eq_zero {s : ℝ} (hs : 0 < s) {j : ℝ}
    (h : ¬ (69 / 85 * s < j ∧ j < 69 / 53 * s)) : tentR (j / s - 1) = 0 := by
  by_cases h1 : 69 / 85 * s < j
  · have h2 : 69 / 53 * s ≤ j := not_lt.1 fun h2 => h ⟨h1, h2⟩
    apply tentR_eq_zero_of_ge
    have : 69 / 53 ≤ j / s := by rw [le_div_iff₀ hs]; exact h2
    linarith
  · have h1' : j ≤ 69 / 85 * s := not_lt.1 h1
    apply tentR_eq_zero_of_le
    have : j / s ≤ 69 / 85 := by rw [div_le_iff₀ hs]; exact h1'
    linarith

/-- Each label contributes at most `1/j`: `T(j/s - 1)/s ≤ 1/j`. -/
theorem tent_label_le {s : ℝ} (hs : 0 < s) {j : ℝ} (hj : 0 < j) :
    tentR (j / s - 1) / s ≤ 1 / j := by
  have hz : -1 ≤ j / s - 1 := by
    have : 0 ≤ j / s := (div_pos hj hs).le
    linarith
  have h := one_add_mul_tentR_le (j / s - 1) hz
  have h' : j / s * tentR (j / s - 1) ≤ 1 := by
    have e : 1 + (j / s - 1) = j / s := by ring
    rwa [e] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hs] at h'
  rw [div_le_div_iff₀ hs hj]
  linarith

/-- `∑_j T(j/s - 1)/s ≤ 1` over any finite set of positive integer labels. -/
theorem sum_tent_le_one {s : ℝ} (hs : 0 < s) (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) :
    ∑ j ∈ J, tentR ((j : ℝ) / s - 1) / s ≤ 1 := by
  classical
  set S := J.filter (fun j : ℕ => 69 / 85 * s < (j : ℝ) ∧ (j : ℝ) < 69 / 53 * s) with hS
  have hsum : ∑ j ∈ J, tentR ((j : ℝ) / s - 1) / s = ∑ j ∈ S, tentR ((j : ℝ) / s - 1) / s := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [tent_label_eq_zero hs h, zero_div]
  rw [hsum]
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.sum_empty]; norm_num
  · have hj₀S : S.min' hne ∈ S := Finset.min'_mem S hne
    set j₀ := S.min' hne with hj₀
    have hj₀J : j₀ ∈ J := (Finset.mem_filter.1 hj₀S).1
    have hj₀1 : 1 ≤ j₀ := hJ j₀ hj₀J
    have hj₀lo : 69 / 85 * s < (j₀ : ℝ) := (Finset.mem_filter.1 hj₀S).2.1
    have hj₀pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj₀1
    have hsub : S ⊆ Finset.Ico j₀ (2 * j₀) := by
      intro j hj
      rw [Finset.mem_Ico]
      refine ⟨Finset.min'_le S j hj, ?_⟩
      have hhi : (j : ℝ) < 69 / 53 * s := (Finset.mem_filter.1 hj).2.2
      have hlt : (j : ℝ) < 2 * (j₀ : ℝ) := by linarith
      exact_mod_cast hlt
    have hcard : (S.card : ℝ) ≤ (j₀ : ℝ) := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h
      have h2 : 2 * j₀ - j₀ = j₀ := by omega
      rw [h2] at h
      exact_mod_cast h
    have hterm : ∀ j ∈ S, tentR ((j : ℝ) / s - 1) / s ≤ 1 / (j₀ : ℝ) := by
      intro j hj
      have hjj₀ : j₀ ≤ j := Finset.min'_le S j hj
      have hjj₀' : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjj₀
      have hjpos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le hj₀pos hjj₀'
      exact (tent_label_le hs hjpos).trans (one_div_le_one_div_of_le hj₀pos hjj₀')
    calc ∑ j ∈ S, tentR ((j : ℝ) / s - 1) / s ≤ ∑ _j ∈ S, 1 / (j₀ : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (1 / (j₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (j₀ : ℝ) * (1 / (j₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := by field_simp

/-- `Q_*` of `ALL_COUNTS.md` line 110, summed over the finite set `J` of labels. -/
noncomputable def QstarR (v s : ℝ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, crossR v ((j : ℝ) / s - 1) / (4 * (361 / 352) * v * (1 - v) * s)

/-- Termwise comparison with the tent. -/
theorem cross_label_le {v s : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 2) (hs : 0 < s) (z : ℝ) :
    crossR v z / (4 * (361 / 352) * v * (1 - v) * s) ≤ tentR z / s := by
  have h1v : 0 < 1 - v := by linarith
  have hc : 0 < 4 * (361 / 352) * v * (1 - v) := by positivity
  have h := crossR_le_tent hv0.le hv1 z
  rw [div_le_div_iff₀ (mul_pos hc hs) hs]
  calc crossR v z * s ≤ 4 * (361 / 352) * v * (1 - v) * tentR z * s :=
        mul_le_mul_of_nonneg_right h hs.le
    _ = tentR z * (4 * (361 / 352) * v * (1 - v) * s) := by ring

/-- The term of label `j` vanishes outside `(69/85) s < j < (69/53) s`: the sum defining `Q_*` is
finite. -/
theorem crossR_label_eq_zero {v s : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) (hs : 0 < s) {j : ℝ}
    (h : ¬ (69 / 85 * s < j ∧ j < 69 / 53 * s)) : crossR v (j / s - 1) = 0 := by
  have h1 := crossR_le_tent hv0 hv1 (j / s - 1)
  rw [tent_label_eq_zero hs h, mul_zero] at h1
  exact le_antisymm h1 (crossR_nonneg _ _)

theorem QstarR_nonneg {v s : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 2) (hs : 0 < s) (J : Finset ℕ) :
    0 ≤ QstarR v s J := by
  have h1v : 0 < 1 - v := by linarith
  unfold QstarR
  exact Finset.sum_nonneg fun j _ => div_nonneg (crossR_nonneg _ _) (by positivity)

/-- `Q_* ≤ 1` (line 131), for every finite set of positive labels. -/
theorem QstarR_le_one {v s : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 2) (hs : 0 < s) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j) : QstarR v s J ≤ 1 := by
  unfold QstarR
  exact (Finset.sum_le_sum fun j _ => cross_label_le hv0 hv1 hs _).trans (sum_tent_le_one hs J hJ)

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.QstarR_le_one
#print axioms Atlas.UniformClearance.QstarR_nonneg
#print axioms Atlas.UniformClearance.crossR_label_eq_zero
