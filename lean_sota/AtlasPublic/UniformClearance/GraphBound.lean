module

public import Mathlib
public import Atlas.UniformClearance.RationalChecks

@[expose] public section

/-!
# Finite graph and operator-norm algebraic bounds (`ALL_COUNTS_GRAPH.md`)

This module formalizes the core algebraic lemmas from `ALL_COUNTS_GRAPH.md`:
1. Weighted Schur's test (`schur_bilinear_bound`), used in §1 for the bipartite
   operator norm bound away from the roots.
2. The star-plus-core block bound (`block_edge_bound`), equation (4) of §1.
3. The density ratio bounds (`density_ratio_bound_small`, `density_ratio_bound_large`)
   from §3, showing `ρ^(17/8) / ρ' ≤ 1.05` on `(0, 1]`.
-/

namespace UniformClearance

/-! ### 1. Weighted Schur's test (`ALL_COUNTS_GRAPH.md` §1) -/

/-- Weighted Schur's test for a nonnegative matrix `M : ι → κ → ℝ` on finite index sets. -/
theorem schur_bilinear_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (w₁ : ι → ℝ) (hw₁ : ∀ i, 0 < w₁ i)
    (w₂ : κ → ℝ) (hw₂ : ∀ j, 0 < w₂ j)
    (R C : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ i, ∑ j : κ, M i j * w₂ j ≤ R * w₁ i)
    (hcol : ∀ j, ∑ i : ι, M i j * w₁ i ≤ C * w₂ j)
    (x : ι → ℝ) (y : κ → ℝ) :
    (∑ i : ι, ∑ j : κ, M i j * x i * y j) ^ 2 ≤
      R * C * (∑ i : ι, x i ^ 2) * (∑ j : κ, y j ^ 2) := by
  let f : ι × κ → ℝ := fun p => Real.sqrt (M p.1 p.2 * w₂ p.2 / w₁ p.1) * x p.1
  let g : ι × κ → ℝ := fun p => Real.sqrt (M p.1 p.2 * w₁ p.1 / w₂ p.2) * y p.2
  have hprod : ∑ p : ι × κ, f p * g p = ∑ i : ι, ∑ j : κ, M i j * x i * y j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : 0 ≤ M i j * w₂ j / w₁ i := div_nonneg (mul_nonneg (hM i j) (hw₂ j).le) (hw₁ i).le
    have h2 : 0 ≤ M i j * w₁ i / w₂ j := div_nonneg (mul_nonneg (hM i j) (hw₁ i).le) (hw₂ j).le
    have hmul : (M i j * w₂ j / w₁ i) * (M i j * w₁ i / w₂ j) = (M i j) ^ 2 := by
      have hw1ne : w₁ i ≠ 0 := (hw₁ i).ne'
      have hw2ne : w₂ j ≠ 0 := (hw₂ j).ne'
      field_simp
    calc f (i, j) * g (i, j)
        = (Real.sqrt (M i j * w₂ j / w₁ i) * Real.sqrt (M i j * w₁ i / w₂ j)) * (x i * y j) := by
          dsimp [f, g]; ring
      _ = Real.sqrt ((M i j * w₂ j / w₁ i) * (M i j * w₁ i / w₂ j)) * (x i * y j) := by
          rw [← Real.sqrt_mul h1]
      _ = Real.sqrt ((M i j) ^ 2) * (x i * y j) := by rw [hmul]
      _ = M i j * x i * y j := by rw [Real.sqrt_sq (hM i j)]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ)) f g
  rw [hprod] at hcs
  have hf_sum : ∑ p : ι × κ, f p ^ 2 ≤ R * ∑ i : ι, x i ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : ∑ j : κ, f (i, j) ^ 2 = (∑ j : κ, M i j * w₂ j) / w₁ i * x i ^ 2 := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : 0 ≤ M i j * w₂ j / w₁ i := div_nonneg (mul_nonneg (hM i j) (hw₂ j).le) (hw₁ i).le
      dsimp [f]
      rw [mul_pow, Real.sq_sqrt h1]
    rw [hterm]
    have hdiv : (∑ j : κ, M i j * w₂ j) / w₁ i ≤ R := (div_le_iff₀ (hw₁ i)).2 (hrow i)
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg (x i))
  have hg_sum : ∑ p : ι × κ, g p ^ 2 ≤ C * ∑ j : κ, y j ^ 2 := by
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hterm : ∑ i : ι, g (i, j) ^ 2 = (∑ i : ι, M i j * w₁ i) / w₂ j * y j ^ 2 := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : 0 ≤ M i j * w₁ i / w₂ j := div_nonneg (mul_nonneg (hM i j) (hw₁ i).le) (hw₂ j).le
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt h2]
    rw [hterm]
    have hdiv : (∑ i : ι, M i j * w₁ i) / w₂ j ≤ C := (div_le_iff₀ (hw₂ j)).2 (hcol j)
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg (y j))
  have h1 : 0 ≤ ∑ p : ι × κ, f p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ p : ι × κ, g p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR_sum : 0 ≤ R * ∑ i : ι, x i ^ 2 :=
    mul_nonneg hR (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc (∑ i : ι, ∑ j : κ, M i j * x i * y j) ^ 2
      ≤ (∑ p : ι × κ, f p ^ 2) * (∑ p : ι × κ, g p ^ 2) := hcs
    _ ≤ (R * ∑ i : ι, x i ^ 2) * (C * ∑ j : κ, y j ^ 2) :=
        mul_le_mul hf_sum hg_sum h2 hR_sum
    _ = R * C * (∑ i : ι, x i ^ 2) * (∑ j : κ, y j ^ 2) := by ring

/-! ### 2. Star-plus-core block bound (`ALL_COUNTS_GRAPH.md` §1, eq (4)) -/

/-- Equation (4) of `ALL_COUNTS_GRAPH.md`: combining two root stars of norm `≤ s`
and a core block of norm `≤ n` with star-center proportion `r ≤ 2/m`. -/
theorem block_edge_bound {n s m r l : ℝ}
    (hn : 0 < n) (hsn : n ≤ s) (hm : 0 < m) (hr0 : 0 ≤ r) (hl0 : 0 ≤ l) (hrm : r ≤ 2 / m) :
    s * Real.sqrt (r * l) + n * (1 - (r + l) / 2) ≤ n + (s ^ 2 - n ^ 2) / (m * n) := by
  have h_amgm : s * Real.sqrt (r * l) ≤ (s ^ 2 * r / n + n * l) / 2 := by
    have hsq : 0 ≤ (s * Real.sqrt r - n * Real.sqrt l) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (r * l) = Real.sqrt r * Real.sqrt l := Real.sqrt_mul hr0 l
    have h_expand : 2 * s * n * (Real.sqrt r * Real.sqrt l) ≤ s ^ 2 * r + n ^ 2 * l := by
      have h1 : (s * Real.sqrt r - n * Real.sqrt l) ^ 2 =
          s ^ 2 * (Real.sqrt r) ^ 2 - 2 * s * n * (Real.sqrt r * Real.sqrt l) +
          n ^ 2 * (Real.sqrt l) ^ 2 := by ring
      rw [Real.sq_sqrt hr0, Real.sq_sqrt hl0] at h1
      linarith
    rw [hmul]
    have hdiv : 2 * s * n * (Real.sqrt r * Real.sqrt l) / (2 * n) ≤
        (s ^ 2 * r + n ^ 2 * l) / (2 * n) :=
      div_le_div_of_nonneg_right h_expand (by positivity)
    have hlhs : 2 * s * n * (Real.sqrt r * Real.sqrt l) / (2 * n) =
        s * (Real.sqrt r * Real.sqrt l) := by
      have hn0 : n ≠ 0 := hn.ne'
      field_simp
    have hrhs : (s ^ 2 * r + n ^ 2 * l) / (2 * n) = (s ^ 2 * r / n + n * l) / 2 := by
      have hn0 : n ≠ 0 := hn.ne'
      field_simp
    linarith
  have hdiff : 0 ≤ s ^ 2 - n ^ 2 := by nlinarith
  have hstep : (s ^ 2 * r / n + n * l) / 2 + n * (1 - (r + l) / 2) =
      n + (s ^ 2 - n ^ 2) / (2 * n) * r := by
    have hn0 : n ≠ 0 := hn.ne'
    field_simp
    ring
  have hbound : (s ^ 2 - n ^ 2) / (2 * n) * r ≤ (s ^ 2 - n ^ 2) / (m * n) := by
    calc (s ^ 2 - n ^ 2) / (2 * n) * r
        ≤ (s ^ 2 - n ^ 2) / (2 * n) * (2 / m) :=
          mul_le_mul_of_nonneg_left hrm (div_nonneg hdiff (by positivity))
      _ = (s ^ 2 - n ^ 2) / (m * n) := by
          have hn0 : n ≠ 0 := hn.ne'
          have hm0 : m ≠ 0 := hm.ne'
          field_simp
  linarith

/-! ### 3. Density ratio bounds (`ALL_COUNTS_GRAPH.md` §3) -/

/-- Small-density case (`ρ ≤ 1/10`): if `ρ' ≥ (1/5) ρ`, then `ρ ^ 17 ≤ (ρ') ^ 8`. -/
theorem density_ratio_bound_small {ρ ρ' : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 10) (hρ' : (1 / 5 : ℝ) * ρ ≤ ρ') :
    ρ ^ 17 ≤ ρ' ^ 8 := by
  have hpow : ρ ^ 9 ≤ (1 / 10 : ℝ) ^ 9 := pow_le_pow_left₀ hρ0.le hρ1 9
  have hconst : (1 / 10 : ℝ) ^ 9 ≤ (1 / 5 : ℝ) ^ 8 := by norm_num
  have h1 : ρ ^ 17 ≤ ((1 / 5 : ℝ) * ρ) ^ 8 := by
    calc ρ ^ 17 = ρ ^ 9 * ρ ^ 8 := by ring
      _ ≤ (1 / 5 : ℝ) ^ 8 * ρ ^ 8 :=
          mul_le_mul_of_nonneg_right (hpow.trans hconst) (pow_nonneg hρ0.le 8)
      _ = ((1 / 5 : ℝ) * ρ) ^ 8 := by ring
  exact h1.trans (pow_le_pow_left₀ (by positivity) hρ' 8)

/-- Large-density case (`1/10 ≤ ρ ≤ 1`): if `ρ' ≥ ρ - 45/1000`, then
`ρ ^ 17 ≤ (105/100) ^ 8 * (ρ') ^ 8`. -/
theorem density_ratio_bound_large {ρ ρ' : ℝ}
    (hρ0 : 1 / 10 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ' : ρ - 45 / 1000 ≤ ρ') :
    ρ ^ 17 ≤ (105 / 100 : ℝ) ^ 8 * ρ' ^ 8 := by
  have ha : 0 < ρ - 45 / 1000 := by linarith
  have hmono : ρ ^ 17 / (ρ - 45 / 1000) ^ 8 ≤ (1 : ℝ) ^ 17 / (1 - 45 / 1000) ^ 8 := by
    -- Show `g(t) = 17 * log t - 8 * log (t - 45/1000)` is monotone on `[1/10, 1]`.
    let g : ℝ → ℝ := fun t => 17 * Real.log t - 8 * Real.log (t - 45 / 1000)
    have hdiff : ∀ t ∈ Set.Icc (1 / 10 : ℝ) 1,
        HasDerivAt g (17 / t - 8 / (t - 45 / 1000)) t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hta : t - 45 / 1000 ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun x => 17 * Real.log x) (17 * t⁻¹) t :=
        (Real.hasDerivAt_log ht0).const_mul 17
      have h2 : HasDerivAt (fun x => 8 * Real.log (x - 45 / 1000)) (8 * (t - 45 / 1000)⁻¹) t := by
        have hsub : HasDerivAt (fun x : ℝ => x - 45 / 1000) 1 t := (hasDerivAt_id t).sub_const _
        simpa using ((Real.hasDerivAt_log hta).comp t hsub).const_mul 8
      convert h1.sub h2 using 1
      ring
    have hmonog : MonotoneOn g (Set.Icc (1 / 10 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hdiff t ht').deriv]
        have htpos : 0 < t := by linarith [ht'.1]
        have htapos : 0 < t - 45 / 1000 := by linarith [ht'.1]
        rw [sub_nonneg, div_le_div_iff₀ htapos htpos]
        linarith [ht'.1]
    have hgle : g ρ ≤ g 1 := hmonog ⟨hρ0, hρ1⟩ ⟨by norm_num, le_rfl⟩ hρ1
    have hexp : Real.exp (g ρ) ≤ Real.exp (g 1) := Real.exp_le_exp.2 hgle
    have hρpos : 0 < ρ := by linarith
    have h1a : 0 < (1 : ℝ) - 45 / 1000 := by norm_num
    have hrewrite : ∀ t : ℝ, 0 < t → 0 < t - 45 / 1000 →
        Real.exp (g t) = t ^ 17 / (t - 45 / 1000) ^ 8 := by
      intro t ht hta
      dsimp [g]
      rw [Real.exp_sub,
        show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num,
        show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log ht, Real.exp_log hta]
    rw [hrewrite ρ hρpos ha, hrewrite 1 zero_lt_one h1a] at hexp
    exact hexp
  have hconst : (1 : ℝ) ^ 17 / (1 - 45 / 1000) ^ 8 ≤ (105 / 100 : ℝ) ^ 8 := by norm_num
  have hdiv : ρ ^ 17 / (ρ - 45 / 1000) ^ 8 ≤ (105 / 100 : ℝ) ^ 8 := hmono.trans hconst
  have hstep : ρ ^ 17 ≤ (105 / 100 : ℝ) ^ 8 * (ρ - 45 / 1000) ^ 8 :=
    (div_le_iff₀ (pow_pos ha 8)).1 hdiv
  exact hstep.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hρ' 8) (by positivity))

end UniformClearance
