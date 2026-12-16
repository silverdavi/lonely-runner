module

public import Mathlib
public import Atlas.UniformClearance.RationalChecks
public import Atlas.UniformClearance.GraphBound

@[expose] public section

/-!
# All-count uniform clearance: analytic reduction and final contradiction (`ALL_COUNTS.md` §4)

This module formalizes the convexity, tangent, and endpoint-comparison arguments
of `ALL_COUNTS.md` §4 ("Comparing the bounds with ten rational inequalities"),
combining the ten exact rational checks from `RationalChecks.lean` to prove that
the upper bound (7) and lower bound (8) on `N` are contradictory in all three
`k`-regimes (`k < 50`, `50 ≤ k < 10^11`, `k ≥ 10^11`) whenever
`0 ≤ δ`, `0 ≤ y`, and `δ + (12/5) y ≤ 1/100`.
-/

namespace UniformClearance

/-! ### 1. Real-valued counterparts of the rational functions -/

noncomputable def primeSumR (ps : List ℕ) (y : ℝ) : ℝ :=
  (ps.map (fun p : ℕ => ((1 : ℝ) / (p : ℝ) + (203 / 100) * (D_const : ℝ) - (2812 / 1000) * y) ^ 2)).sum

noncomputable def massStarR (y : ℝ) : ℝ :=
  (2 * (D_const : ℝ) + 1 / 1000 + (374 / 100) * y) / (979 / 1000)

noncomputable def uStartR (y : ℝ) : ℝ :=
  1 - massStarR y - ((D_const : ℝ) - (5 / 100) * y) / (rate_const : ℝ)

noncomputable def B_upperR (y : ℝ) : ℝ :=
  let L := 1 + (D_const : ℝ) - (slope_const : ℝ) * y
  ((G_const : ℝ) * (D_const : ℝ) + (c_const : ℝ) * y + (A0 : ℝ) * L ^ 2 - 1) /
    ((2 / 3 : ℝ) * (A0 : ℝ) * L ^ 2)

noncomputable def T2_tanR (u : ℝ) : ℝ :=
  2 * (x_tan : ℝ) * u - (x_tan : ℝ) ^ 2

noncomputable def T3_tanR (u : ℝ) : ℝ :=
  (x_tan : ℝ) ^ 2 - (cap_const : ℝ) * (x_tan : ℝ) * (9 / 10) +
    (2 * (x_tan : ℝ) - (3 / 2) * (cap_const : ℝ) * (9 / 10)) * (u - (x_tan : ℝ))

lemma primeSum_cast (ps : List ℕ) (y : ℚ) :
    ((primeSum ps y : ℚ) : ℝ) = primeSumR ps (y : ℝ) := by
  induction ps with
  | nil => simp [primeSum, primeSumR]
  | cons p ps ih =>
    simp only [primeSum, primeSumR, List.map_cons, List.sum_cons, Rat.cast_add]
    unfold primeSum primeSumR at ih
    rw [← ih]
    push_cast
    rfl

lemma massStar_cast (y : ℚ) : ((massStar y : ℚ) : ℝ) = massStarR (y : ℝ) := by
  unfold massStar massStarR; push_cast; rfl

lemma uStart_cast (y : ℚ) : ((uStart y : ℚ) : ℝ) = uStartR (y : ℝ) := by
  unfold uStart uStartR; rw [← massStar_cast]; push_cast; rfl

lemma B_upper_cast (y : ℚ) : ((B_upper y : ℚ) : ℝ) = B_upperR (y : ℝ) := by
  unfold B_upper B_upperR; push_cast; rfl

lemma T2_tan_cast (u : ℚ) : ((T2_tan u : ℚ) : ℝ) = T2_tanR (u : ℝ) := by
  unfold T2_tan T2_tanR; push_cast; rfl

lemma T3_tan_cast (u : ℚ) : ((T3_tan u : ℚ) : ℝ) = T3_tanR (u : ℝ) := by
  unfold T3_tan T3_tanR; push_cast; rfl

/-! ### 2. Monotonicity of (7) in `δ` and convexity of `B_upperR` -/

/-- The upper bound (7) on `N` is bounded above by `B_upperR y` whenever
`0 ≤ δ`, `0 ≤ y`, and `δ + (12/5) y ≤ 1/100`. -/
theorem upper_bound_le_B_upperR {δ y : ℝ}
    (hδ : 0 ≤ δ) (_hy : 0 ≤ y) (hsum : δ + (slope_const : ℝ) * y ≤ (D_const : ℝ)) :
    ((G_const : ℝ) * δ + (65 / 2) * y + (A0 : ℝ) * (1 + δ) ^ 2 - 1) /
      ((2 / 3 : ℝ) * (A0 : ℝ) * (1 + δ) ^ 2) ≤ B_upperR y := by
  set δm : ℝ := (D_const : ℝ) - (slope_const : ℝ) * y
  have hδle : δ ≤ δm := by linarith
  have h1δ : 0 < 1 + δ := by linarith
  have h1δm : 0 < 1 + δm := by linarith
  have hA0 : (0 : ℝ) < (A0 : ℝ) := by unfold A0; norm_num
  have hG : (0 : ℝ) < (G_const : ℝ) := by unfold G_const; norm_num
  have hnum_neg : (G_const : ℝ) * δm + (65 / 2) * y - 1 < 0 := by
    have hy_le : y ≤ (D_const : ℝ) / (slope_const : ℝ) := by
      unfold slope_const at hsum ⊢; norm_num at hsum ⊢; linarith
    unfold D_const slope_const at hy_le
    norm_num at hy_le
    unfold δm G_const D_const slope_const
    norm_num
    linarith
  have hnum_le : (G_const : ℝ) * δ + (65 / 2) * y - 1 ≤ (G_const : ℝ) * δm + (65 / 2) * y - 1 := by
    nlinarith
  have hden_le : (A0 : ℝ) * (1 + δ) ^ 2 ≤ (A0 : ℝ) * (1 + δm) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1δ.le (by linarith) 2) hA0.le
  have hden_pos : 0 < (A0 : ℝ) * (1 + δ) ^ 2 := by positivity
  have hdenm_pos : 0 < (A0 : ℝ) * (1 + δm) ^ 2 := by positivity
  have hfrac :
      ((G_const : ℝ) * δ + (65 / 2) * y - 1) / ((A0 : ℝ) * (1 + δ) ^ 2) ≤
      ((G_const : ℝ) * δm + (65 / 2) * y - 1) / ((A0 : ℝ) * (1 + δm) ^ 2) := by
    calc ((G_const : ℝ) * δ + (65 / 2) * y - 1) / ((A0 : ℝ) * (1 + δ) ^ 2)
        ≤ ((G_const : ℝ) * δm + (65 / 2) * y - 1) / ((A0 : ℝ) * (1 + δ) ^ 2) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ ((G_const : ℝ) * δm + (65 / 2) * y - 1) / ((A0 : ℝ) * (1 + δm) ^ 2) := by
          rw [div_le_div_iff₀ hden_pos hdenm_pos]
          nlinarith
  have hlhs :
      ((G_const : ℝ) * δ + (65 / 2) * y + (A0 : ℝ) * (1 + δ) ^ 2 - 1) /
        ((2 / 3 : ℝ) * (A0 : ℝ) * (1 + δ) ^ 2) =
      (3 / 2 : ℝ) * (1 + ((G_const : ℝ) * δ + (65 / 2) * y - 1) / ((A0 : ℝ) * (1 + δ) ^ 2)) := by
    have hne : (A0 : ℝ) * (1 + δ) ^ 2 ≠ 0 := hden_pos.ne'
    field_simp; ring
  have hrhs :
      B_upperR y =
      (3 / 2 : ℝ) * (1 + ((G_const : ℝ) * δm + (65 / 2) * y - 1) / ((A0 : ℝ) * (1 + δm) ^ 2)) := by
    unfold B_upperR
    have hL : 1 + (D_const : ℝ) - (slope_const : ℝ) * y = 1 + δm := by dsimp [δm]; ring
    have hc : (G_const : ℝ) * (D_const : ℝ) + (c_const : ℝ) * y - 1 =
        (G_const : ℝ) * δm + (65 / 2) * y - 1 := by
      dsimp [δm]; unfold c_const; push_cast; ring
    rw [hL]
    have hne : (A0 : ℝ) * (1 + δm) ^ 2 ≠ 0 := hdenm_pos.ne'
    field_simp
    linarith
  rw [hlhs, hrhs]
  linarith

/-- `B_upperR` is convex on `[0, 1/240]`. -/
theorem B_upperR_convexOn : ConvexOn ℝ (Set.Icc 0 ((D_const / slope_const : ℚ) : ℝ)) B_upperR := by
  let g : ℝ → ℝ := fun y =>
    (3 / (2 * (A0 : ℝ))) *
      ((c_const : ℝ) * (1 + (D_const : ℝ)) + 2 * (slope_const : ℝ) * ((G_const : ℝ) * (D_const : ℝ) - 1) +
        (c_const : ℝ) * (slope_const : ℝ) * y) /
      (1 + (D_const : ℝ) - (slope_const : ℝ) * y) ^ 3
  have hLpos : ∀ y ∈ Set.Icc (0 : ℝ) ((D_const / slope_const : ℚ) : ℝ),
      0 < 1 + (D_const : ℝ) - (slope_const : ℝ) * y := by
    intro y hy
    have hy2 := hy.2
    unfold D_const slope_const at hy2 ⊢; push_cast at hy2 ⊢; linarith
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) ((D_const / slope_const : ℚ) : ℝ),
      HasDerivAt B_upperR (g y) y := by
    intro y hy
    have hL : 1 + (D_const : ℝ) - (slope_const : ℝ) * y ≠ 0 := (hLpos y hy).ne'
    have hA0 : (A0 : ℝ) ≠ 0 := by unfold A0; norm_num
    have hLderiv : HasDerivAt
        (fun t => 1 + (D_const : ℝ) - (slope_const : ℝ) * t) (-(slope_const : ℝ)) y := by
      convert (hasDerivAt_const y (1 + (D_const : ℝ))).sub
        ((hasDerivAt_id y).const_mul (slope_const : ℝ)) using 1
      · funext t; rfl
      · ring
    have hL2 : HasDerivAt
        (fun t => (1 + (D_const : ℝ) - (slope_const : ℝ) * t) ^ 2)
        (2 * (1 + (D_const : ℝ) - (slope_const : ℝ) * y) * (-(slope_const : ℝ))) y := by
      convert hLderiv.pow 2 using 1
      ring
    have hnum : HasDerivAt
        (fun t => (G_const : ℝ) * (D_const : ℝ) + (c_const : ℝ) * t +
          (A0 : ℝ) * (1 + (D_const : ℝ) - (slope_const : ℝ) * t) ^ 2 - 1)
        ((c_const : ℝ) + (A0 : ℝ) * (2 * (1 + (D_const : ℝ) - (slope_const : ℝ) * y) * (-(slope_const : ℝ)))) y := by
      convert (((hasDerivAt_const y ((G_const : ℝ) * (D_const : ℝ))).add
        ((hasDerivAt_id y).const_mul (c_const : ℝ))).add
        (hL2.const_mul (A0 : ℝ))).sub_const 1 using 1
      · funext t; rfl
      · ring
    have hden : HasDerivAt
        (fun t => (2 / 3 : ℝ) * (A0 : ℝ) * (1 + (D_const : ℝ) - (slope_const : ℝ) * t) ^ 2)
        ((2 / 3 : ℝ) * (A0 : ℝ) * (2 * (1 + (D_const : ℝ) - (slope_const : ℝ) * y) * (-(slope_const : ℝ)))) y :=
      hL2.const_mul ((2 / 3 : ℝ) * (A0 : ℝ))
    have hden_ne : (2 / 3 : ℝ) * (A0 : ℝ) * (1 + (D_const : ℝ) - (slope_const : ℝ) * y) ^ 2 ≠ 0 := by
      have h23 : (2 / 3 : ℝ) ≠ 0 := by norm_num
      exact mul_ne_zero (mul_ne_zero h23 hA0) (pow_ne_zero 2 hL)
    have hq := hnum.div hden hden_ne
    convert hq using 1
    · funext t; rfl
    · dsimp [g]; field_simp [hL, hA0]; ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  · exact fun y hy => (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(hderiv x hx').deriv, (hderiv y hy').deriv]
    dsimp [g]
    have hLx : 0 < 1 + (D_const : ℝ) - (slope_const : ℝ) * x := hLpos x hx'
    have hLy : 0 < 1 + (D_const : ℝ) - (slope_const : ℝ) * y := hLpos y hy'
    have hA0pos : (0 : ℝ) < (A0 : ℝ) := by unfold A0; norm_num
    have hcpos : (0 : ℝ) < (c_const : ℝ) := by
      unfold c_const slope_const G_const; norm_num
    have hdpos : (0 : ℝ) < (slope_const : ℝ) := by unfold slope_const; norm_num
    have hconst_pos :
        0 < (c_const : ℝ) * (1 + (D_const : ℝ)) +
          2 * (slope_const : ℝ) * ((G_const : ℝ) * (D_const : ℝ) - 1) := by
      unfold c_const slope_const G_const D_const; norm_num
    have hcdpos : 0 < (c_const : ℝ) * (slope_const : ℝ) := mul_pos hcpos hdpos
    have hnum_le :
        (c_const : ℝ) * (1 + (D_const : ℝ)) +
          2 * (slope_const : ℝ) * ((G_const : ℝ) * (D_const : ℝ) - 1) +
          (c_const : ℝ) * (slope_const : ℝ) * x ≤
        (c_const : ℝ) * (1 + (D_const : ℝ)) +
          2 * (slope_const : ℝ) * ((G_const : ℝ) * (D_const : ℝ) - 1) +
          (c_const : ℝ) * (slope_const : ℝ) * y := by nlinarith
    have hnum_pos :
        0 < (c_const : ℝ) * (1 + (D_const : ℝ)) +
          2 * (slope_const : ℝ) * ((G_const : ℝ) * (D_const : ℝ) - 1) +
          (c_const : ℝ) * (slope_const : ℝ) * x := by
      have hx0 := hx'.1; nlinarith
    have hden_le :
        (1 + (D_const : ℝ) - (slope_const : ℝ) * y) ^ 3 ≤
        (1 + (D_const : ℝ) - (slope_const : ℝ) * x) ^ 3 := by
      exact pow_le_pow_left₀ hLy.le (by nlinarith) 3
    rw [div_le_div_iff₀ (pow_pos hLx 3) (pow_pos hLy 3)]
    have h3 : (0 : ℝ) < 3 / (2 * (A0 : ℝ)) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnum_le h3.le) hden_le
      (pow_nonneg hLy.le 3) (mul_nonneg h3.le (hnum_pos.le.trans hnum_le))

/-! ### 3. Convexity of affine squares and prime sums -/

lemma sq_affine_convex_interp (a b y0 y1 t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (a - b * ((1 - t) * y0 + t * y1)) ^ 2 ≤
      (1 - t) * (a - b * y0) ^ 2 + t * (a - b * y1) ^ 2 := by
  have h : (1 - t) * (a - b * y0) ^ 2 + t * (a - b * y1) ^ 2 -
      (a - b * ((1 - t) * y0 + t * y1)) ^ 2 =
      t * (1 - t) * (b * (y1 - y0)) ^ 2 := by ring
  have hnn : 0 ≤ t * (1 - t) * (b * (y1 - y0)) ^ 2 := by
    exact mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
  linarith

lemma primeSumR_convex_interp (ps : List ℕ) (y0 y1 t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    primeSumR ps ((1 - t) * y0 + t * y1) ≤
      (1 - t) * primeSumR ps y0 + t * primeSumR ps y1 := by
  induction ps with
  | nil => simp [primeSumR]
  | cons p ps ih =>
    simp only [primeSumR, List.map_cons, List.sum_cons]
    have hhead := sq_affine_convex_interp
      ((1 : ℝ) / p + (203 / 100) * (D_const : ℝ)) (2812 / 1000) y0 y1 t ht0 ht1
    unfold primeSumR at ih
    linarith

lemma loss_sq_convex_interp (Q y0 y1 z0 z1 t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Q * ((60 / 100) * ((1 - t) * y0 + t * y1) +
        (rate_const : ℝ) * ((1 - t) * z0 + t * z1)) / (86 / 100)) ^ 2 ≤
      (1 - t) * (Q * ((60 / 100) * y0 + (rate_const : ℝ) * z0) / (86 / 100)) ^ 2 +
      t * (Q * ((60 / 100) * y1 + (rate_const : ℝ) * z1) / (86 / 100)) ^ 2 := by
  set A := Q * ((60 / 100) * y0 + (rate_const : ℝ) * z0) / (86 / 100)
  set B := Q * ((60 / 100) * y1 + (rate_const : ℝ) * z1) / (86 / 100)
  have hlin : Q * ((60 / 100) * ((1 - t) * y0 + t * y1) +
      (rate_const : ℝ) * ((1 - t) * z0 + t * z1)) / (86 / 100) = (1 - t) * A + t * B := by
    dsimp [A, B]; ring
  rw [hlin]
  have h : (1 - t) * A ^ 2 + t * B ^ 2 - ((1 - t) * A + t * B) ^ 2 =
      t * (1 - t) * (B - A) ^ 2 := by ring
  have hnn : 0 ≤ t * (1 - t) * (B - A) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
  linarith

/-! ### 4. Tangent lower bounds for `u^2` and `u^2 - 0.52 * u^(3/2)` -/

/-- `u^2 ≥ T2_tanR u` for all real `u`. -/
theorem u_sq_ge_T2_tanR (u : ℝ) : T2_tanR u ≤ u ^ 2 := by
  unfold T2_tanR
  nlinarith [sq_nonneg (u - (x_tan : ℝ))]

/-- `u^2 - 0.52 * u * √u ≥ T3_tanR u` for all `u ≥ 0`. -/
theorem u_sq_sub_pow_ge_T3_tanR {u : ℝ} (hu : 0 ≤ u) :
    T3_tanR u ≤ u ^ 2 - (cap_const : ℝ) * (u * Real.sqrt u) := by
  set s := Real.sqrt u
  have hs0 : 0 ≤ s := Real.sqrt_nonneg u
  have hs2 : s ^ 2 = u := Real.sq_sqrt hu
  have hfact :
      u ^ 2 - (cap_const : ℝ) * (u * s) - T3_tanR u =
        (s - 9 / 10) ^ 2 * (s ^ 2 + (32 / 25) * s + 72 / 125) := by
    rw [← hs2]
    unfold T3_tanR x_tan cap_const
    push_cast
    ring
  have hpos : 0 ≤ (s - 9 / 10) ^ 2 * (s ^ 2 + (32 / 25) * s + 72 / 125) := by
    positivity
  linarith

/-! ### 5. Positivity of the margin in all three `k`-regimes -/

/-- Helper: `uStartR` is affine in `y`. -/
lemma uStartR_affine (y0 y1 t : ℝ) :
    uStartR ((1 - t) * y0 + t * y1) = (1 - t) * uStartR y0 + t * uStartR y1 := by
  unfold uStartR massStarR; ring

lemma T2_tanR_affine (u0 u1 t : ℝ) :
    T2_tanR ((1 - t) * u0 + t * u1) = (1 - t) * T2_tanR u0 + t * T2_tanR u1 := by
  unfold T2_tanR; ring

lemma T3_tanR_affine (u0 u1 t : ℝ) :
    T3_tanR ((1 - t) * u0 + t * u1) = (1 - t) * T3_tanR u0 + t * T3_tanR u1 := by
  unfold T3_tanR; ring

lemma convex_comb_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * a + t * b := by
  by_cases h : t = 0
  · subst h; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    nlinarith

/-- Small-count regime (`k < 50`): for every `y ∈ [0, 1/240]` and `u ≥ uStartR y`,
`u^2 - 0.48 * u - primeSumR primesIn14_80 y > B_upperR y`. -/
theorem margin_pos_small_k {y u : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ ((D_const / slope_const : ℚ) : ℝ)) (hu : uStartR y ≤ u) :
    B_upperR y < u ^ 2 - (star_norm : ℝ) * u - primeSumR primesIn14_80 y := by
  set yStar : ℝ := ((D_const / slope_const : ℚ) : ℝ)
  have hyStar_pos : 0 < yStar := by
    dsimp [yStar]; unfold D_const slope_const; norm_num
  set t : ℝ := y / yStar
  have ht0 : 0 ≤ t := div_nonneg hy0 hyStar_pos.le
  have ht1 : t ≤ 1 := (div_le_one hyStar_pos).2 hy1
  have hy_eq : y = (1 - t) * 0 + t * yStar := by
    dsimp [t]; field_simp [hyStar_pos.ne']; ring
  have hB : B_upperR y ≤ (1 - t) * B_upperR 0 + t * B_upperR yStar := by
    rw [hy_eq]
    exact B_upperR_convexOn.2 ⟨le_rfl, hyStar_pos.le⟩ ⟨hyStar_pos.le, le_rfl⟩
      (by linarith) ht0 (by ring)
  have hP : primeSumR primesIn14_80 y ≤
      (1 - t) * primeSumR primesIn14_80 0 + t * primeSumR primesIn14_80 yStar := by
    rw [hy_eq]; exact primeSumR_convex_interp primesIn14_80 0 yStar t ht0 ht1
  have hT2_mono : T2_tanR (uStartR y) - (star_norm : ℝ) * uStartR y ≤
      T2_tanR u - (star_norm : ℝ) * u := by
    unfold T2_tanR x_tan star_norm; push_cast; linarith
  have hT2_u : T2_tanR u ≤ u ^ 2 := u_sq_ge_T2_tanR u
  have hT2_lin : T2_tanR (uStartR y) - (star_norm : ℝ) * uStartR y =
      (1 - t) * (T2_tanR (uStartR 0) - (star_norm : ℝ) * uStartR 0) +
      t * (T2_tanR (uStartR yStar) - (star_norm : ℝ) * uStartR yStar) := by
    rw [hy_eq, uStartR_affine, T2_tanR_affine]; ring
  have hm0 : (0 : ℝ) < T2_tanR (uStartR 0) - (star_norm : ℝ) * uStartR 0 -
      primeSumR primesIn14_80 0 - B_upperR 0 := by
    have hq : ((132 / 10000 : ℚ) : ℝ) < ((T2_tan (uStart 0) - star_norm * uStart 0 -
        primeSum primesIn14_80 0 - B_upper 0 : ℚ) : ℝ) := Rat.cast_lt.2 margin_y0_small_k
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      T2_tan_cast, uStart_cast, primeSum_cast, B_upper_cast, Rat.cast_zero] at hq
    linarith
  have hm1 : (0 : ℝ) < T2_tanR (uStartR yStar) - (star_norm : ℝ) * uStartR yStar -
      primeSumR primesIn14_80 yStar - B_upperR yStar := by
    have hq : ((72 / 10000 : ℚ) : ℝ) < ((T2_tan (uStart (D_const / slope_const)) -
        star_norm * uStart (D_const / slope_const) -
        primeSum primesIn14_80 (D_const / slope_const) -
        B_upper (D_const / slope_const) : ℚ) : ℝ) := Rat.cast_lt.2 margin_yStar_small_k
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      T2_tan_cast, uStart_cast, primeSum_cast, B_upper_cast] at hq
    have hyStar : yStar = (D_const : ℝ) / (slope_const : ℝ) := by dsimp [yStar]; push_cast; rfl
    rw [← hyStar] at hq
    linarith
  have hcomb := convex_comb_pos hm0 hm1 ht0 ht1
  linarith

/-- Middle-count regime (`50 ≤ k < 10^11`): for every `y ∈ [0, 1/240]` and `u ≥ uStartR y`,
`u^2 - 0.40 * u - primeSumR primesIn14_200 y > B_upperR y`. -/
theorem margin_pos_mid_k {y u : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ ((D_const / slope_const : ℚ) : ℝ)) (hu : uStartR y ≤ u) :
    B_upperR y < u ^ 2 - (2 / 5 : ℝ) * u - primeSumR primesIn14_200 y := by
  set yStar : ℝ := ((D_const / slope_const : ℚ) : ℝ)
  have hyStar_pos : 0 < yStar := by
    dsimp [yStar]; unfold D_const slope_const; norm_num
  set t : ℝ := y / yStar
  have ht0 : 0 ≤ t := div_nonneg hy0 hyStar_pos.le
  have ht1 : t ≤ 1 := (div_le_one hyStar_pos).2 hy1
  have hy_eq : y = (1 - t) * 0 + t * yStar := by
    dsimp [t]; field_simp [hyStar_pos.ne']; ring
  have hB : B_upperR y ≤ (1 - t) * B_upperR 0 + t * B_upperR yStar := by
    rw [hy_eq]
    exact B_upperR_convexOn.2 ⟨le_rfl, hyStar_pos.le⟩ ⟨hyStar_pos.le, le_rfl⟩
      (by linarith) ht0 (by ring)
  have hP : primeSumR primesIn14_200 y ≤
      (1 - t) * primeSumR primesIn14_200 0 + t * primeSumR primesIn14_200 yStar := by
    rw [hy_eq]; exact primeSumR_convex_interp primesIn14_200 0 yStar t ht0 ht1
  have hT2_mono : T2_tanR (uStartR y) - (2 / 5 : ℝ) * uStartR y ≤
      T2_tanR u - (2 / 5 : ℝ) * u := by
    unfold T2_tanR x_tan; push_cast; linarith
  have hT2_u : T2_tanR u ≤ u ^ 2 := u_sq_ge_T2_tanR u
  have hT2_lin : T2_tanR (uStartR y) - (2 / 5 : ℝ) * uStartR y =
      (1 - t) * (T2_tanR (uStartR 0) - (2 / 5 : ℝ) * uStartR 0) +
      t * (T2_tanR (uStartR yStar) - (2 / 5 : ℝ) * uStartR yStar) := by
    rw [hy_eq, uStartR_affine, T2_tanR_affine]; ring
  have hm0 : (0 : ℝ) < T2_tanR (uStartR 0) - (2 / 5 : ℝ) * uStartR 0 -
      primeSumR primesIn14_200 0 - B_upperR 0 := by
    have hq : ((603 / 10000 : ℚ) : ℝ) < ((T2_tan (uStart 0) - (2 / 5) * uStart 0 -
        primeSum primesIn14_200 0 - B_upper 0 : ℚ) : ℝ) := Rat.cast_lt.2 margin_y0_mid_k
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      T2_tan_cast, uStart_cast, primeSum_cast, B_upper_cast, Rat.cast_zero] at hq
    linarith
  have hm1 : (0 : ℝ) < T2_tanR (uStartR yStar) - (2 / 5 : ℝ) * uStartR yStar -
      primeSumR primesIn14_200 yStar - B_upperR yStar := by
    have hq : ((655 / 10000 : ℚ) : ℝ) < ((T2_tan (uStart (D_const / slope_const)) -
        (2 / 5) * uStart (D_const / slope_const) -
        primeSum primesIn14_200 (D_const / slope_const) -
        B_upper (D_const / slope_const) : ℚ) : ℝ) := Rat.cast_lt.2 margin_yStar_mid_k
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      T2_tan_cast, uStart_cast, primeSum_cast, B_upper_cast] at hq
    have hyStar : yStar = (D_const : ℝ) / (slope_const : ℝ) := by dsimp [yStar]; push_cast; rfl
    rw [← hyStar] at hq
    linarith
  have hcomb := convex_comb_pos hm0 hm1 ht0 ht1
  linarith

/-- Large-count regime (`k ≥ 10^11`): for every `y ∈ [0, 1/240]` and `u ≥ uStartR y`,
using `Q = 43` for `u - uStartR y ≤ 0.03` and `Q = 0` for `u - uStartR y ≥ 0.03`,
the lower bound (8) strictly exceeds `B_upperR y`. -/
theorem margin_pos_large_k {y u : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ ((D_const / slope_const : ℚ) : ℝ)) (hu : uStartR y ≤ u) :
    B_upperR y <
      u ^ 2 - (cap_const : ℝ) * (u * Real.sqrt u) -
        min (primeSumR primesIn14_500 y)
          (primeSumR primesIn44_500 y +
            ((43 : ℝ) * ((60 / 100) * y + (rate_const : ℝ) * (u - uStartR y)) / (86 / 100)) ^ 2) := by
  set yStar : ℝ := ((D_const / slope_const : ℚ) : ℝ)
  have hyStar_pos : 0 < yStar := by
    dsimp [yStar]; unfold D_const slope_const; norm_num
  set t : ℝ := y / yStar
  have ht0 : 0 ≤ t := div_nonneg hy0 hyStar_pos.le
  have ht1 : t ≤ 1 := (div_le_one hyStar_pos).2 hy1
  have hy_eq : y = (1 - t) * 0 + t * yStar := by
    dsimp [t]; field_simp [hyStar_pos.ne']; ring
  have hu0 : 0 ≤ u := by
    have hstart : (80 / 100 : ℝ) < uStartR y := by
      have h0 : (80 / 100 : ℝ) < uStartR 0 := by
        have hq : ((80 / 100 : ℚ) : ℝ) < ((uStart 0 : ℚ) : ℝ) :=
          Rat.cast_lt.2 final_aux_checks.2.2.2.2.2.1
        rw [uStart_cast, Rat.cast_zero] at hq; norm_num at hq; linarith
      have h1 : (80 / 100 : ℝ) < uStartR yStar := by
        have hq : ((80 / 100 : ℚ) : ℝ) < ((uStart (D_const / slope_const) : ℚ) : ℝ) :=
          Rat.cast_lt.2 final_aux_checks.2.2.2.2.2.2
        rw [uStart_cast] at hq; norm_num at hq
        have hyStar : yStar = (D_const : ℝ) / (slope_const : ℝ) := by dsimp [yStar]; push_cast; rfl
        rw [← hyStar] at hq; linarith
      rw [hy_eq, uStartR_affine]
      have hcomb := convex_comb_pos (sub_pos.2 h0) (sub_pos.2 h1) ht0 ht1
      linarith
    linarith
  have hT3_u : T3_tanR u ≤ u ^ 2 - (cap_const : ℝ) * (u * Real.sqrt u) :=
    u_sq_sub_pow_ge_T3_tanR hu0
  have hB : B_upperR y ≤ (1 - t) * B_upperR 0 + t * B_upperR yStar := by
    rw [hy_eq]
    exact B_upperR_convexOn.2 ⟨le_rfl, hyStar_pos.le⟩ ⟨hyStar_pos.le, le_rfl⟩
      (by linarith) ht0 (by ring)
  set z : ℝ := u - uStartR y
  have hz0 : 0 ≤ z := by linarith
  by_cases hz : z ≤ 3 / 100
  · -- Case `0 ≤ z ≤ 0.03`: use `Q = 43` and bilinear interpolation on the rectangle.
    set s : ℝ := z / (3 / 100 : ℝ)
    have hs0 : 0 ≤ s := div_nonneg hz0 (by norm_num)
    have hs1 : s ≤ 1 := (div_le_one (by norm_num)).2 hz
    have hz_eq : z = (1 - s) * 0 + s * (3 / 100 : ℝ) := by dsimp [s]; ring
    have hP : primeSumR primesIn44_500 y ≤
        (1 - t) * primeSumR primesIn44_500 0 + t * primeSumR primesIn44_500 yStar := by
      rw [hy_eq]; exact primeSumR_convex_interp primesIn44_500 0 yStar t ht0 ht1
    -- Interpolate `loss` first in `s` (for `z`), then in `t` (for `y`).
    have hL1 := loss_sq_convex_interp 43 y y 0 (3 / 100) s hs0 hs1
    have hLy0 := loss_sq_convex_interp 43 0 yStar 0 0 t ht0 ht1
    have hLy1 := loss_sq_convex_interp 43 0 yStar (3 / 100) (3 / 100) t ht0 ht1
    have hL : ((43 : ℝ) * ((60 / 100) * y + (rate_const : ℝ) * z) / (86 / 100)) ^ 2 ≤
        (1 - s) * ((1 - t) * ((43 : ℝ) * ((60 / 100) * 0 + (rate_const : ℝ) * 0) / (86 / 100)) ^ 2 +
          t * ((43 : ℝ) * ((60 / 100) * yStar + (rate_const : ℝ) * 0) / (86 / 100)) ^ 2) +
        s * ((1 - t) * ((43 : ℝ) * ((60 / 100) * 0 + (rate_const : ℝ) * (3 / 100)) / (86 / 100)) ^ 2 +
          t * ((43 : ℝ) * ((60 / 100) * yStar + (rate_const : ℝ) * (3 / 100)) / (86 / 100)) ^ 2) := by
      have hy_simp : (1 - s) * y + s * y = y := by ring
      have hz0_simp : (1 - t) * (0 : ℝ) + t * 0 = 0 := by ring
      have hz1_simp : (1 - t) * (3 / 100 : ℝ) + t * (3 / 100) = 3 / 100 := by ring
      rw [hy_simp, ← hz_eq] at hL1
      rw [← hy_eq, hz0_simp] at hLy0
      rw [← hy_eq, hz1_simp] at hLy1
      nlinarith
    have hT3_eq : T3_tanR u =
        (1 - s) * ((1 - t) * T3_tanR (uStartR 0) + t * T3_tanR (uStartR yStar)) +
        s * ((1 - t) * T3_tanR (uStartR 0 + 3 / 100) + t * T3_tanR (uStartR yStar + 3 / 100)) := by
      have hu_eq : u = uStartR y + z := by dsimp [z]; ring
      rw [hu_eq, hy_eq, hz_eq, uStartR_affine]
      unfold T3_tanR; ring
    have hc00 : (0 : ℝ) < T3_tanR (uStartR 0) - primeSumR primesIn44_500 0 -
        ((43 : ℝ) * ((60 / 100) * 0 + (rate_const : ℝ) * 0) / (86 / 100)) ^ 2 - B_upperR 0 := by
      have hq : ((28 / 10000 : ℚ) : ℝ) < ((T3_tan (uStart 0) - primeSum primesIn44_500 0 -
          B_upper 0 : ℚ) : ℝ) := Rat.cast_lt.2 margin_y0_large_k_Q43_z0
      simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, T3_tan_cast, uStart_cast,
        primeSum_cast, B_upper_cast, Rat.cast_zero] at hq
      norm_num; linarith
    have hc01 : (0 : ℝ) < T3_tanR (uStartR 0 + 3 / 100) - primeSumR primesIn44_500 0 -
        ((43 : ℝ) * ((60 / 100) * 0 + (rate_const : ℝ) * (3 / 100)) / (86 / 100)) ^ 2 -
        B_upperR 0 := by
      have hq : ((212 / 10000 : ℚ) : ℝ) < ((T3_tan (uStart 0 + 3 / 100) - primeSum primesIn44_500 0 -
          ((43 : ℚ) * (rate_const * (3 / 100)) / (86 / 100)) ^ 2 - B_upper 0 : ℚ) : ℝ) :=
        Rat.cast_lt.2 margin_y0_large_k_Q43_z03
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_mul,
        Rat.cast_ofNat, T3_tan_cast, uStart_cast, primeSum_cast, B_upper_cast,
        Rat.cast_zero] at hq
      have h0 : (60 / 100 : ℝ) * 0 + (rate_const : ℝ) * (3 / 100) = (rate_const : ℝ) * (3 / 100) := by ring
      rw [h0]; linarith
    have hc10 : (0 : ℝ) < T3_tanR (uStartR yStar) - primeSumR primesIn44_500 yStar -
        ((43 : ℝ) * ((60 / 100) * yStar + (rate_const : ℝ) * 0) / (86 / 100)) ^ 2 -
        B_upperR yStar := by
      have hq : ((66 / 10000 : ℚ) : ℝ) < ((T3_tan (uStart (D_const / slope_const)) -
          primeSum primesIn44_500 (D_const / slope_const) -
          ((43 : ℚ) * ((60 / 100) * (D_const / slope_const)) / (86 / 100)) ^ 2 -
          B_upper (D_const / slope_const) : ℚ) : ℝ) :=
        Rat.cast_lt.2 margin_yStar_large_k_Q43_z0
      simp only [Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
        T3_tan_cast, uStart_cast, primeSum_cast, B_upper_cast] at hq
      have hyStar : yStar = (D_const : ℝ) / (slope_const : ℝ) := by dsimp [yStar]; push_cast; rfl
      rw [← hyStar] at hq
      have h0 : (60 / 100 : ℝ) * yStar + (rate_const : ℝ) * 0 = (60 / 100 : ℝ) * yStar := by ring
      rw [h0]; linarith
    have hc11 : (0 : ℝ) < T3_tanR (uStartR yStar + 3 / 100) - primeSumR primesIn44_500 yStar -
        ((43 : ℝ) * ((60 / 100) * yStar + (rate_const : ℝ) * (3 / 100)) / (86 / 100)) ^ 2 -
        B_upperR yStar := by
      have hq : ((12 / 10000 : ℚ) : ℝ) < ((T3_tan (uStart (D_const / slope_const) + 3 / 100) -
          primeSum primesIn44_500 (D_const / slope_const) -
          ((43 : ℚ) * ((60 / 100) * (D_const / slope_const) + rate_const * (3 / 100)) / (86 / 100)) ^ 2 -
          B_upper (D_const / slope_const) : ℚ) : ℝ) :=
        Rat.cast_lt.2 margin_yStar_large_k_Q43_z03
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_mul,
        Rat.cast_ofNat, T3_tan_cast, uStart_cast, primeSum_cast, B_upper_cast] at hq
      have hyStar : yStar = (D_const : ℝ) / (slope_const : ℝ) := by dsimp [yStar]; push_cast; rfl
      rw [← hyStar] at hq
      linarith
    have hmin : min (primeSumR primesIn14_500 y)
        (primeSumR primesIn44_500 y +
          ((43 : ℝ) * ((60 / 100) * y + (rate_const : ℝ) * z) / (86 / 100)) ^ 2) ≤
        primeSumR primesIn44_500 y +
          ((43 : ℝ) * ((60 / 100) * y + (rate_const : ℝ) * z) / (86 / 100)) ^ 2 :=
      min_le_right _ _
    have hcomb := convex_comb_pos
      (convex_comb_pos hc00 hc10 ht0 ht1)
      (convex_comb_pos hc01 hc11 ht0 ht1) hs0 hs1
    linarith
  · -- Case `z > 0.03`: use `Q = 0` (`primeSumR primesIn14_500 y`) and monotonicity of `T3_tanR`.
    push Not at hz
    have hP : primeSumR primesIn14_500 y ≤
        (1 - t) * primeSumR primesIn14_500 0 + t * primeSumR primesIn14_500 yStar := by
      rw [hy_eq]; exact primeSumR_convex_interp primesIn14_500 0 yStar t ht0 ht1
    have hT3_mono : T3_tanR (uStartR y + 3 / 100) ≤ T3_tanR u := by
      unfold T3_tanR x_tan cap_const; push_cast; linarith
    have hT3_lin : T3_tanR (uStartR y + 3 / 100) =
        (1 - t) * T3_tanR (uStartR 0 + 3 / 100) + t * T3_tanR (uStartR yStar + 3 / 100) := by
      rw [hy_eq, uStartR_affine]; unfold T3_tanR; ring
    have hm0 : (0 : ℝ) < T3_tanR (uStartR 0 + 3 / 100) - primeSumR primesIn14_500 0 -
        B_upperR 0 := by
      have hq : ((28 / 10000 : ℚ) : ℝ) < ((T3_tan (uStart 0 + 3 / 100) - primeSum primesIn14_500 0 -
          B_upper 0 : ℚ) : ℝ) := Rat.cast_lt.2 margin_y0_large_k_Q0_z03
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat,
        T3_tan_cast, uStart_cast, primeSum_cast, B_upper_cast, Rat.cast_zero] at hq
      linarith
    have hm1 : (0 : ℝ) < T3_tanR (uStartR yStar + 3 / 100) - primeSumR primesIn14_500 yStar -
        B_upperR yStar := by
      have hq : ((319 / 10000 : ℚ) : ℝ) < ((T3_tan (uStart (D_const / slope_const) + 3 / 100) -
          primeSum primesIn14_500 (D_const / slope_const) -
          B_upper (D_const / slope_const) : ℚ) : ℝ) :=
        Rat.cast_lt.2 margin_yStar_large_k_Q0_z03
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat,
        T3_tan_cast, uStart_cast, primeSum_cast, B_upper_cast] at hq
      have hyStar : yStar = (D_const : ℝ) / (slope_const : ℝ) := by dsimp [yStar]; push_cast; rfl
      rw [← hyStar] at hq
      linarith
    have hmin : min (primeSumR primesIn14_500 y)
        (primeSumR primesIn44_500 y +
          ((43 : ℝ) * ((60 / 100) * y + (rate_const : ℝ) * z) / (86 / 100)) ^ 2) ≤
        primeSumR primesIn14_500 y := min_le_left _ _
    have hcomb := convex_comb_pos hm0 hm1 ht0 ht1
    linarith

/-! ### 6. Unified contradiction and corollaries (`ALL_COUNTS.md`, eq (1)) -/

/-- Unified contradiction: if `0 ≤ δ`, `0 ≤ y`, `δ + (12/5) y ≤ 1/100`, `u ≥ uStartR y`,
and `N` satisfies the upper bound (7) together with any of the three lower bounds (8),
then `False`. -/
theorem all_counts_contradiction {δ y u N : ℝ}
    (hδ : 0 ≤ δ) (hy : 0 ≤ y) (hsum : δ + (slope_const : ℝ) * y ≤ (D_const : ℝ))
    (hu : uStartR y ≤ u)
    (hN_upper : N ≤ ((G_const : ℝ) * δ + (65 / 2) * y + (A0 : ℝ) * (1 + δ) ^ 2 - 1) /
      ((2 / 3 : ℝ) * (A0 : ℝ) * (1 + δ) ^ 2))
    (hN_lower :
      u ^ 2 - (star_norm : ℝ) * u - primeSumR primesIn14_80 y ≤ N ∨
      u ^ 2 - (2 / 5 : ℝ) * u - primeSumR primesIn14_200 y ≤ N ∨
      u ^ 2 - (cap_const : ℝ) * (u * Real.sqrt u) -
        min (primeSumR primesIn14_500 y)
          (primeSumR primesIn44_500 y +
            ((43 : ℝ) * ((60 / 100) * y + (rate_const : ℝ) * (u - uStartR y)) / (86 / 100)) ^ 2) ≤ N) :
    False := by
  have hy1 : y ≤ ((D_const / slope_const : ℚ) : ℝ) := by
    unfold D_const slope_const at hsum ⊢; push_cast; linarith
  have hB : N ≤ B_upperR y := hN_upper.trans (upper_bound_le_B_upperR hδ hy hsum)
  rcases hN_lower with h1 | h2 | h3
  · linarith [margin_pos_small_k hy hy1 hu]
  · linarith [margin_pos_mid_k hy hy1 hu]
  · linarith [margin_pos_large_k hy hy1 hu]

/-- Corollary 1 of eq (1): at `δ = 0`, the vacancy measure satisfies `y > 1/240`. -/
theorem vacancy_gt_one_over_240 {y : ℝ}
    (h : (0 : ℝ) + (12 / 5 : ℝ) * y > 1 / 100) : y > 1 / 240 := by
  linarith

/-- Corollary 2 of eq (1): if `ML ≤ 101 / (200 * k)` implies `y = 0` at `δ = 1/100`,
then `ML > 101 / (200 * k)`. -/
theorem ml_gt_101_over_200k {ML y : ℝ} {k : ℕ}
    (hmain : (1 / 100 : ℝ) + (12 / 5 : ℝ) * y > 1 / 100)
    (hml : ML ≤ 101 / (200 * (k : ℝ)) → y = 0) :
    ML > 101 / (200 * (k : ℝ)) := by
  by_contra hle
  push Not at hle
  have hy0 : y = 0 := hml hle
  rw [hy0] at hmain
  linarith

end UniformClearance
