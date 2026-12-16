module

public import Mathlib

/-!
# The universal fractional barrier

Source: `campaigns/2026-12-12_general_lrc_independent/final/REPORT.md`, Theorem 1 (= O2 of
`orchestrator/NOTES.md` in the same campaign), and part (c) of
`campaigns/2026-12-12_c2_open_field/record/CANDIDATE_fractional_barrier.md`.

For `0 < ε ≤ 1/2` let `B_m(ε) = {t ∈ ℝ/ℤ : ‖m t‖ < ε}` (`badSet m ε`; `‖·‖` is the distance to the
nearest integer, see `mem_badSet_coe`). A finite Borel measure `w` on `ℝ/ℤ` is *feasible* if
`w (B_m(ε)) ≤ 1` for every integer `m ≥ 1`. The source theorem says that the supremum of the total
mass of a feasible measure is `1/(2ε)`; at `ε = 1/(k+1)` this is `(k+1)/2`.

Main results (packing form, measure on times: the statement of the source):
* `volume_badSet`: every bad set has Haar measure `2ε`.
* `lebesgue_feasible`: `Lebesgue/(2ε)` is feasible and has total mass `1/(2ε)` (lower bound).
* `barrier_upper`: every feasible measure has total mass at most `1/(2ε)` (upper bound). The proof
  is the one of the source: average the constraints over `m = q, 2q, …, Mq`, use Weyl
  equidistribution at the irrational times (`tendsto_orbitAvg`, proved here from the density of
  trigonometric polynomials) and `q = n!` at the rational times; Fatou's lemma replaces the
  dominated convergence of the source, and a continuous tent minorant of the indicator of the
  open arc replaces equidistribution for the indicator itself.
* `fractional_barrier`: the maximum of the total mass over feasible measures is `1/(2ε)`.
* `fractional_barrier_lrc`: the same at `ε = 1/(k+1)`, value `(k+1)/2`.

Covering (hitting-set) form, lower bound only:
* `fractional_cover_weight_ge`: finitely supported weights on positive integers that cover every
  time have total weight at least `1/(2ε)`.
The reverse inequality for the covering form (existence of fractional covers of weight close to
`1/(2ε)`, which the source obtains from Sion's minimax theorem) is not formalized here.
-/

@[expose] public section

namespace Atlas.FractionalBarrier

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- The bad set of runner `m` at radius `ε`: the times `t ∈ ℝ/ℤ` with `‖m t‖ < ε`. -/
def badSet (m : ℕ) (ε : ℝ) : Set UnitAddCircle := {t | ‖m • t‖ < ε}

/-- A measure on times is feasible at radius `ε` if it is finite and gives mass at most `1` to the
bad set of every runner `m ≥ 1`. -/
def Feasible (ε : ℝ) (w : Measure UnitAddCircle) : Prop :=
  IsFiniteMeasure w ∧ ∀ m : ℕ, 1 ≤ m → w (badSet m ε) ≤ 1

theorem badSet_eq_preimage (m : ℕ) (ε : ℝ) :
    badSet m ε = (fun t : UnitAddCircle => m • t) ⁻¹' Metric.ball 0 ε := by
  ext t; simp [badSet]

theorem isOpen_badSet (m : ℕ) (ε : ℝ) : IsOpen (badSet m ε) := by
  rw [badSet_eq_preimage]
  exact Metric.isOpen_ball.preimage (continuous_nsmul m)

theorem measurableSet_badSet (m : ℕ) (ε : ℝ) : MeasurableSet (badSet m ε) :=
  (isOpen_badSet m ε).measurableSet

/-- Unfolding of `badSet` for a real time `x`: `‖m x‖` is the distance from `m x` to the nearest
integer. -/
theorem mem_badSet_coe (m : ℕ) (ε : ℝ) (x : ℝ) :
    (x : UnitAddCircle) ∈ badSet m ε ↔ |(m : ℝ) * x - round ((m : ℝ) * x)| < ε := by
  have h : m • (x : UnitAddCircle) = (((m : ℝ) * x : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [badSet, Set.mem_ofPred_eq, h, UnitAddCircle.norm_eq]

/-- An open arc of radius `ε ≤ 1/2` around `0` has length `2ε`. -/
theorem volume_ball_zero {ε : ℝ} (hε' : ε ≤ 1 / 2) :
    volume (Metric.ball (0 : UnitAddCircle) ε) = ENNReal.ofReal (2 * ε) := by
  apply le_antisymm
  · calc volume (Metric.ball (0 : UnitAddCircle) ε)
        ≤ volume (Metric.closedBall (0 : UnitAddCircle) ε) :=
          measure_mono Metric.ball_subset_closedBall
      _ = ENNReal.ofReal (min 1 (2 * ε)) := AddCircle.volume_closedBall 1 ε
      _ = ENNReal.ofReal (2 * ε) := by rw [min_eq_right (by linarith)]
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (ε - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal (2 * ε))) := by
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      have : Tendsto (fun n : ℕ => 2 * (ε - 1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * (ε - 0))) :=
        (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 2
      simpa using this
    refine le_of_tendsto' hlim fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsub : Metric.closedBall (0 : UnitAddCircle) (ε - 1 / ((n : ℝ) + 1)) ⊆
        Metric.ball 0 ε := Metric.closedBall_subset_ball (by linarith)
    calc ENNReal.ofReal (2 * (ε - 1 / ((n : ℝ) + 1)))
        = ENNReal.ofReal (min 1 (2 * (ε - 1 / ((n : ℝ) + 1)))) := by
          rw [min_eq_right (by linarith)]
      _ = volume (Metric.closedBall (0 : UnitAddCircle) (ε - 1 / ((n : ℝ) + 1))) :=
          (AddCircle.volume_closedBall 1 _).symm
      _ ≤ _ := measure_mono hsub

/-- Every runner's bad set has Haar measure `2ε` (for `ε ≤ 1/2`; both sides vanish if `ε ≤ 0`). -/
theorem volume_badSet {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε' : ε ≤ 1 / 2) :
    volume (badSet m ε) = ENNReal.ofReal (2 * ε) := by
  have hmp : MeasurePreserving (fun t : UnitAddCircle => (m : ℤ) • t) volume volume :=
    Measure.measurePreserving_zsmul volume (by exact_mod_cast (by omega : m ≠ 0))
  have hpre : badSet m ε = (fun t : UnitAddCircle => (m : ℤ) • t) ⁻¹' Metric.ball 0 ε := by
    ext t; simp [badSet]
  rw [hpre, hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    volume_ball_zero hε']

/-- **Lower bound.** `Lebesgue/(2ε)` is feasible and has total mass `1/(2ε)`. -/
theorem lebesgue_feasible {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    Feasible ε (ENNReal.ofReal (1 / (2 * ε)) • (volume : Measure UnitAddCircle)) ∧
      (ENNReal.ofReal (1 / (2 * ε)) • (volume : Measure UnitAddCircle)) Set.univ =
        ENNReal.ofReal (1 / (2 * ε)) := by
  refine ⟨⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, fun m hm => ?_⟩, ?_⟩
  · rw [smul_apply, volume_badSet hm hε', smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity)]
    have : 1 / (2 * ε) * (2 * ε) = 1 := by field_simp
    rw [this, ENNReal.ofReal_one]
  · rw [smul_apply, AddCircle.measure_univ]; simp

/-- **Covering form, lower bound.** If real weights `y n` on a finite set `S` of positive integers
cover every time (`∑_{n ∈ S, ‖n t‖ < ε} y n ≥ 1` for every `t`), then the total weight is at least
`1/(2ε)`. (Integrate the constraint against Lebesgue measure; nonnegativity of `y` is not needed
for this direction.) -/
theorem fractional_cover_weight_ge {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) (y : ℕ → ℝ)
    (hcover : ∀ t : UnitAddCircle, 1 ≤ ∑ n ∈ S with ‖n • t‖ < ε, y n) :
    1 / (2 * ε) ≤ ∑ n ∈ S, y n := by
  have h1 : ∀ t : UnitAddCircle,
      (1 : ℝ) ≤ ∑ n ∈ S, (badSet n ε).indicator (fun _ => y n) t := by
    intro t
    have := hcover t
    rw [Finset.sum_filter] at this
    refine this.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : ‖n • t‖ < ε <;> simp [badSet, h]
  have hint : ∀ n ∈ S,
      Integrable ((badSet n ε).indicator (fun _ : UnitAddCircle => y n)) volume :=
    fun n _ => (integrable_const _).indicator (measurableSet_badSet n ε)
  have h2 : ∫ _ : UnitAddCircle, (1 : ℝ) ∂volume ≤
      ∫ t, ∑ n ∈ S, (badSet n ε).indicator (fun _ => y n) t ∂volume :=
    integral_mono (integrable_const _) (integrable_finsetSum _ hint) h1
  rw [integral_finsetSum _ hint] at h2
  have h3 : ∀ n ∈ S,
      ∫ t, (badSet n ε).indicator (fun _ : UnitAddCircle => y n) t ∂volume = y n * (2 * ε) := by
    intro n hn
    rw [integral_indicator_const _ (measurableSet_badSet n ε), Measure.real,
      volume_badSet (hS n hn) hε', ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl h3, ← Finset.sum_mul] at h2
  simp only [integral_const, smul_eq_mul, mul_one] at h2
  have hone : (volume : Measure UnitAddCircle).real Set.univ = 1 := by
    simp [Measure.real, AddCircle.measure_univ]
  rw [hone] at h2
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The covering bound at the lonely runner radius `ε = 1/(k+1)`: a fractional hitting set has
weight at least `(k+1)/2`. -/
theorem fractional_cover_weight_ge_lrc (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) (y : ℕ → ℝ)
    (hcover : ∀ t : UnitAddCircle, 1 ≤ ∑ n ∈ S with ‖n • t‖ < 1 / ((k : ℝ) + 1), y n) :
    ((k : ℝ) + 1) / 2 ≤ ∑ n ∈ S, y n := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := fractional_cover_weight_ge (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) S hS y hcover
  have e : 1 / (2 * (1 / ((k : ℝ) + 1))) = ((k : ℝ) + 1) / 2 := by field_simp
  rwa [e] at h

/-! ### Weyl equidistribution at a point of infinite order -/

/-- The orbit average `(1/M) ∑_{j=1}^{M} f (j x)`. -/
noncomputable def orbitAvg (x : UnitAddCircle) (f : UnitAddCircle → ℂ) (M : ℕ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, f ((j + 1) • x)

theorem norm_orbitAvg_le (x : UnitAddCircle) (f : UnitAddCircle → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) (M : ℕ) : ‖orbitAvg x f M‖ ≤ C := by
  unfold orbitAvg
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hC
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, f ((j + 1) • x)‖
        ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, ‖f ((j + 1) • x)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (M : ℝ)⁻¹ * ∑ _j ∈ Finset.range M, C := by
          gcongr; exact hf _
      _ = C := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hM'.ne']

theorem integral_fourier_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ t : UnitAddCircle, fourier n t ∂volume = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := volume) (fourier_add_half_inv_index hn zero_lt_one)

theorem fourier_nsmul_orbit (n : ℤ) (x : UnitAddCircle) (j : ℕ) :
    fourier n (j • x) = (fourier n x) ^ j := by
  rw [fourier_apply, fourier_apply, smul_comm, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem fourier_ne_one_of_addOrderOf_eq_zero {x : UnitAddCircle} (hx : addOrderOf x = 0) {n : ℤ}
    (hn : n ≠ 0) : (fourier n x : ℂ) ≠ 1 := by
  intro h
  rw [fourier_apply, Circle.coe_eq_one, ← AddCircle.toCircle_zero] at h
  have h0 : n • x = 0 := AddCircle.injective_toCircle one_ne_zero h
  exact (addOrderOf_eq_zero_iff.mp hx) (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n, hn, h0⟩)

/-- Weyl's criterion for a single character at a point of infinite order. -/
theorem tendsto_orbitAvg_fourier {x : UnitAddCircle} (hx : addOrderOf x = 0) (n : ℤ) :
    Tendsto (orbitAvg x (fourier n)) atTop (𝓝 (∫ t : UnitAddCircle, fourier n t ∂volume)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : ∫ t : UnitAddCircle, fourier 0 t ∂volume = 1 := by
      simp [Measure.real, AddCircle.measure_univ]
    rw [h1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp [orbitAvg, hM']
  · rw [integral_fourier_eq_zero hn]
    set z : ℂ := fourier n x with hz
    have hz1 : z ≠ 1 := fourier_ne_one_of_addOrderOf_eq_zero hx hn
    have hznorm : ‖z‖ = 1 := by rw [hz, fourier_apply]; exact Circle.norm_coe _
    have hsub : ‖z - 1‖ ≠ 0 := by rw [norm_ne_zero_iff]; exact sub_ne_zero.mpr hz1
    have hbound : ∀ M : ℕ, ‖orbitAvg x (fourier n) M‖ ≤ (M : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
      intro M
      have hsum : ∑ j ∈ Finset.range M, fourier n ((j + 1) • x) =
          z * ((z ^ M - 1) / (z - 1)) := by
        simp_rw [fourier_nsmul_orbit, pow_succ']
        rw [← Finset.mul_sum, geom_sum_eq hz1]
      unfold orbitAvg
      rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, hznorm, one_mul, norm_div]
      have h2 : ‖z ^ M - 1‖ ≤ 2 := by
        calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, hznorm]; norm_num
      gcongr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * (2 / ‖z - 1‖)) atTop (𝓝 (0 * (2 / ‖z - 1‖))) :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const _
    simpa using this

theorem integrable_continuousMap (f : C(UnitAddCircle, ℂ)) :
    Integrable (fun t => f t) (volume : Measure UnitAddCircle) :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun t => f.norm_coe_le_norm t)

theorem tendsto_orbitAvg_of_mem_span {x : UnitAddCircle} (hx : addOrderOf x = 0)
    {p : C(UnitAddCircle, ℂ)} (hp : p ∈ Submodule.span ℂ (Set.range (@fourier 1))) :
    Tendsto (orbitAvg x p) atTop (𝓝 (∫ t, p t ∂volume)) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n, rfl⟩ := hp
    exact tendsto_orbitAvg_fourier hx n
  | zero =>
    have : orbitAvg x (⇑(0 : C(UnitAddCircle, ℂ))) = fun _ => 0 := by
      funext M; simp [orbitAvg]
    rw [this]; simp
  | add p q _ _ hp hq =>
    have h := hp.add hq
    have e1 : orbitAvg x (⇑(p + q)) = fun M => orbitAvg x p M + orbitAvg x q M := by
      funext M; simp [orbitAvg, Finset.sum_add_distrib, mul_add]
    have e2 : ∫ t, (p + q) t ∂volume = ∫ t, p t ∂volume + ∫ t, q t ∂volume := by
      simp only [ContinuousMap.add_apply]
      exact integral_add (integrable_continuousMap p) (integrable_continuousMap q)
    rw [e1, e2]; exact h
  | smul c p _ hp =>
    have h := hp.const_mul c
    have e1 : orbitAvg x (⇑(c • p)) = fun M => c * orbitAvg x p M := by
      funext M
      simp only [orbitAvg, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    have e2 : ∫ t, (c • p) t ∂volume = c * ∫ t, p t ∂volume := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact integral_const_mul c _
    rw [e1, e2]; exact h

/-- **Weyl equidistribution** for continuous functions: if `x ∈ ℝ/ℤ` has infinite order, then
`(1/M) ∑_{j=1}^{M} f (j x) → ∫ f`. -/
theorem tendsto_orbitAvg {x : UnitAddCircle} (hx : addOrderOf x = 0) (f : C(UnitAddCircle, ℂ)) :
    Tendsto (orbitAvg x f) atTop (𝓝 (∫ t, f t ∂volume)) := by
  have hdense : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨p, hp, hfp⟩ := hdense (η / 3) (by positivity)
  have hp' := tendsto_orbitAvg_of_mem_span hx hp
  rw [Metric.tendsto_atTop] at hp'
  obtain ⟨N, hN⟩ := hp' (η / 3) (by positivity)
  refine ⟨N, fun M hM => ?_⟩
  have hfp' : ‖f - p‖ ≤ η / 3 := by rw [← dist_eq_norm]; exact hfp.le
  have h1 : ‖orbitAvg x f M - orbitAvg x p M‖ ≤ η / 3 := by
    have e : orbitAvg x f M - orbitAvg x p M = orbitAvg x (⇑(f - p)) M := by
      simp [orbitAvg, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    exact norm_orbitAvg_le x _ (by positivity)
      (fun t => ((f - p).norm_coe_le_norm t).trans hfp') M
  have h2 : ‖∫ t, p t ∂volume - ∫ t, f t ∂volume‖ ≤ η / 3 := by
    rw [← integral_sub (integrable_continuousMap p) (integrable_continuousMap f)]
    have hb := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle))
      (C := η / 3) (f := fun t => p t - f t) (Eventually.of_forall fun t => by
        have := (f - p).norm_coe_le_norm t
        rw [ContinuousMap.sub_apply, norm_sub_rev] at this
        exact this.trans hfp')
    have hone : (volume : Measure UnitAddCircle).real Set.univ = 1 := by
      simp [Measure.real, AddCircle.measure_univ]
    rwa [hone, mul_one] at hb
  have h3 : ‖orbitAvg x p M - ∫ t, p t ∂volume‖ < η / 3 := by
    rw [← dist_eq_norm]; exact hN M hM
  rw [dist_eq_norm]
  calc ‖orbitAvg x f M - ∫ t, f t ∂volume‖
      = ‖(orbitAvg x f M - orbitAvg x p M) + (orbitAvg x p M - ∫ t, p t ∂volume)
          + (∫ t, p t ∂volume - ∫ t, f t ∂volume)‖ := by congr 1; ring
    _ ≤ ‖orbitAvg x f M - orbitAvg x p M‖ + ‖orbitAvg x p M - ∫ t, p t ∂volume‖
          + ‖∫ t, p t ∂volume - ∫ t, f t ∂volume‖ := norm_add₃_le
    _ < η := by linarith

/-- Weyl equidistribution for a real continuous function. -/
theorem tendsto_real_orbitAvg {x : UnitAddCircle} (hx : addOrderOf x = 0) {g : UnitAddCircle → ℝ}
    (hg : Continuous g) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, g ((j + 1) • x)) atTop
      (𝓝 (∫ t, g t ∂volume)) := by
  let f : C(UnitAddCircle, ℂ) := ⟨fun t => (g t : ℂ), Complex.continuous_ofReal.comp hg⟩
  have h := tendsto_orbitAvg hx f
  have h' := (Complex.continuous_re.tendsto _).comp h
  have e1 : (∫ t, f t ∂volume).re = ∫ t, g t ∂volume := by
    change (∫ t, (g t : ℂ) ∂volume).re = _
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [e1] at h'
  refine h'.congr fun M => ?_
  change ((M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, ((g ((j + 1) • x) : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-! ### A continuous minorant of the indicator of the arc `‖t‖ < ε` -/

/-- The tent function: `1` on `‖t‖ ≤ ε - η`, `0` on `‖t‖ ≥ ε`, linear in `‖t‖` in between. -/
noncomputable def tent (ε η : ℝ) (t : UnitAddCircle) : ℝ := max 0 (min 1 ((ε - ‖t‖) / η))

theorem continuous_tent (ε η : ℝ) : Continuous (tent ε η) := by
  unfold tent; fun_prop

theorem tent_nonneg (ε η : ℝ) (t : UnitAddCircle) : 0 ≤ tent ε η t := le_max_left _ _

theorem tent_le_one (ε η : ℝ) (t : UnitAddCircle) : tent ε η t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem tent_eq_zero {ε η : ℝ} (hη : 0 < η) {t : UnitAddCircle} (ht : ε ≤ ‖t‖) :
    tent ε η t = 0 := by
  unfold tent
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

theorem tent_eq_one {ε η : ℝ} (hη : 0 < η) {t : UnitAddCircle} (ht : ‖t‖ ≤ ε - η) :
    tent ε η t = 1 := by
  unfold tent
  have h : 1 ≤ (ε - ‖t‖) / η := by rw [le_div_iff₀ hη]; linarith
  rw [min_eq_left h]; exact max_eq_right zero_le_one

theorem integral_tent_ge {ε η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (hε' : ε ≤ 1 / 2) :
    2 * (ε - η) ≤ ∫ t, tent ε η t ∂volume := by
  have hmeas : MeasurableSet (Metric.closedBall (0 : UnitAddCircle) (ε - η)) :=
    measurableSet_closedBall
  have h1 : ∫ t, (Metric.closedBall (0 : UnitAddCircle) (ε - η)).indicator
      (fun _ => (1 : ℝ)) t ∂volume = 2 * (ε - η) := by
    rw [integral_indicator_const _ hmeas, Measure.real, AddCircle.volume_closedBall 1,
      min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  rw [← h1]
  refine integral_mono ((integrable_const _).indicator hmeas) ?_ fun t => ?_
  · exact Integrable.of_bound (continuous_tent ε η).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg ε η t)]; exact tent_le_one ε η t)
  · by_cases ht : t ∈ Metric.closedBall (0 : UnitAddCircle) (ε - η)
    · rw [Set.indicator_of_mem ht, tent_eq_one hη (mem_closedBall_zero_iff.mp ht)]
    · rw [Set.indicator_of_notMem ht]; exact tent_nonneg ε η t

/-! ### Torsion points and points of infinite order -/

/-- The `q`-torsion points of the circle (the rationals with denominator dividing `q`). -/
def torsion (q : ℕ) : Set UnitAddCircle := {t | q • t = 0}

/-- The points of infinite order (the irrationals). -/
def infOrder : Set UnitAddCircle := {t | addOrderOf t = 0}

theorem measurableSet_torsion (q : ℕ) : MeasurableSet (torsion q) :=
  (isClosed_eq (continuous_nsmul q) continuous_const).measurableSet

theorem infOrder_compl_eq : infOrderᶜ = ⋃ n : ℕ, torsion n.factorial := by
  ext t
  simp only [infOrder, torsion, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    exact ⟨addOrderOf t, addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (Nat.dvd_factorial (Nat.pos_of_ne_zero h) le_rfl)⟩
  · rintro ⟨n, hn⟩ h0
    have := addOrderOf_dvd_of_nsmul_eq_zero hn
    rw [h0, zero_dvd_iff] at this
    exact n.factorial_ne_zero this

theorem measurableSet_infOrder : MeasurableSet infOrder := by
  rw [← compl_compl infOrder, infOrder_compl_eq]
  exact (MeasurableSet.iUnion fun n => measurableSet_torsion _).compl

theorem monotone_torsion_factorial : Monotone fun n : ℕ => torsion n.factorial := by
  intro a b hab t ht
  simp only [torsion, mem_ofPred_eq] at ht ⊢
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  rw [hc, mul_nsmul, ht, nsmul_zero]

theorem addOrderOf_nsmul_of_infinite {t : UnitAddCircle} (ht : addOrderOf t = 0) {q : ℕ}
    (hq : 1 ≤ q) : addOrderOf (q • t) = 0 := by
  by_contra h
  have h1 : addOrderOf (q • t) • (q • t) = 0 := addOrderOf_nsmul_eq_zero _
  rw [← mul_nsmul] at h1
  have h2 := addOrderOf_dvd_of_nsmul_eq_zero h1
  rw [ht, zero_dvd_iff] at h2
  exact (Nat.mul_ne_zero (by omega) h) h2

/-! ### The averaged constraint and Fatou's lemma -/

/-- The average over `m = q, 2q, …, Mq` of the tent minorants of the indicators of `B_m(ε)`. -/
noncomputable def avgFun (ε η : ℝ) (q M : ℕ) (t : UnitAddCircle) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range M, ENNReal.ofReal (tent ε η (((j + 1) * q) • t))

theorem measurable_tent_nsmul (ε η : ℝ) (m : ℕ) :
    Measurable fun t : UnitAddCircle => ENNReal.ofReal (tent ε η (m • t)) :=
  ENNReal.measurable_ofReal.comp ((continuous_tent ε η).comp (continuous_nsmul m)).measurable

theorem measurable_avgFun (ε η : ℝ) (q M : ℕ) : Measurable (avgFun ε η q M) := by
  unfold avgFun
  exact (Finset.measurable_sum _ fun j _ => measurable_tent_nsmul ε η _).const_mul _

theorem lintegral_avgFun_le {ε η : ℝ} (hη : 0 < η) {w : Measure UnitAddCircle}
    (hw : Feasible ε w) {q : ℕ} (hq : 1 ≤ q) {M : ℕ} (hM : 1 ≤ M) :
    ∫⁻ t, avgFun ε η q M t ∂w ≤ 1 := by
  have hMtop : ((M : ℝ≥0∞))⁻¹ ≠ ∞ := by
    rw [Ne, ENNReal.inv_eq_top]; exact_mod_cast (by omega : M ≠ 0)
  have hterm : ∀ j ∈ Finset.range M,
      ∫⁻ t, ENNReal.ofReal (tent ε η (((j + 1) * q) • t)) ∂w ≤ 1 := by
    intro j _
    calc ∫⁻ t, ENNReal.ofReal (tent ε η (((j + 1) * q) • t)) ∂w
        ≤ ∫⁻ t, (badSet ((j + 1) * q) ε).indicator 1 t ∂w := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ badSet ((j + 1) * q) ε
          · rw [Set.indicator_of_mem ht]
            exact ENNReal.ofReal_le_one.mpr (tent_le_one ε η _)
          · rw [Set.indicator_of_notMem ht, tent_eq_zero hη (not_lt.mp ht)]; simp
      _ = w (badSet ((j + 1) * q) ε) := lintegral_indicator_one (measurableSet_badSet _ _)
      _ ≤ 1 := hw.2 _ (Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.succ_ne_zero j) (by omega)))
  unfold avgFun
  rw [lintegral_const_mul' _ _ hMtop,
    lintegral_finsetSum _ (fun j _ => measurable_tent_nsmul ε η _)]
  calc (M : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range M, ∫⁻ t, ENNReal.ofReal (tent ε η (((j + 1) * q) • t)) ∂w
      ≤ (M : ℝ≥0∞)⁻¹ * ∑ _j ∈ Finset.range M, 1 := by
        gcongr with j hj; exact hterm j hj
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : M ≠ 0))
          (ENNReal.natCast_ne_top M)

theorem avgFun_of_torsion {ε η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) {q : ℕ} {t : UnitAddCircle}
    (ht : q • t = 0) {M : ℕ} (hM : 1 ≤ M) : avgFun ε η q M t = 1 := by
  unfold avgFun
  have h0 : ∀ j : ℕ, ((j + 1) * q) • t = 0 := fun j => by
    rw [mul_comm, mul_nsmul, ht, nsmul_zero]
  have h1 : tent ε η (0 : UnitAddCircle) = 1 := tent_eq_one hη (by rw [norm_zero]; linarith)
  simp_rw [h0, h1, ENNReal.ofReal_one]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : M ≠ 0)) (ENNReal.natCast_ne_top M)

theorem tendsto_avgFun_of_infOrder (ε η : ℝ) {q : ℕ} (hq : 1 ≤ q) {t : UnitAddCircle}
    (ht : addOrderOf t = 0) :
    Tendsto (fun M => avgFun ε η q M t) atTop
      (𝓝 (ENNReal.ofReal (∫ s, tent ε η s ∂volume))) := by
  have hx := addOrderOf_nsmul_of_infinite ht hq
  have h := tendsto_real_orbitAvg hx (continuous_tent ε η)
  have h' := (ENNReal.continuous_ofReal.tendsto _).comp h
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ∀ j : ℕ, (j + 1) • (q • t) = ((j + 1) * q) • t := fun j => by
    rw [mul_comm, mul_nsmul]
  simp only [Function.comp, avgFun]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hM', ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => tent_nonneg ε η _)]
  simp_rw [e]

/-- For every `q ≥ 1`: the mass of the `q`-torsion points plus `2(ε - η)` times the mass of the
points of infinite order is at most `1`. -/
theorem torsion_add_infOrder_le_of_tent {ε η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (hε' : ε ≤ 1 / 2)
    {w : Measure UnitAddCircle} (hw : Feasible ε w) {q : ℕ} (hq : 1 ≤ q) :
    w (torsion q) + ENNReal.ofReal (2 * (ε - η)) * w infOrder ≤ 1 := by
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * (ε - η)) with hc
  have hpt : ∀ t, (torsion q).indicator 1 t + infOrder.indicator (fun _ => c) t
      ≤ liminf (fun M => avgFun ε η q M t) atTop := by
    intro t
    by_cases ht : t ∈ torsion q
    · have hnot : t ∉ infOrder := by
        intro h
        have h2 := addOrderOf_dvd_of_nsmul_eq_zero ht
        rw [show addOrderOf t = 0 from h, zero_dvd_iff] at h2
        omega
      rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hnot, add_zero]
      have hlim : Tendsto (fun M => avgFun ε η q M t) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with M hM
        exact (avgFun_of_torsion hη hηε ht hM).symm
      rw [hlim.liminf_eq]; rfl
    · rw [Set.indicator_of_notMem ht, zero_add]
      by_cases hi : t ∈ infOrder
      · rw [Set.indicator_of_mem hi, (tendsto_avgFun_of_infOrder ε η hq hi).liminf_eq]
        exact ENNReal.ofReal_le_ofReal (integral_tent_ge hη hηε hε')
      · rw [Set.indicator_of_notMem hi]; exact zero_le
  calc w (torsion q) + c * w infOrder
      = ∫⁻ t, ((torsion q).indicator 1 t + infOrder.indicator (fun _ => c) t) ∂w := by
        rw [lintegral_add_left (measurable_one.indicator (measurableSet_torsion q)),
          lintegral_indicator_one (measurableSet_torsion q),
          lintegral_indicator_const measurableSet_infOrder]
    _ ≤ ∫⁻ t, liminf (fun M => avgFun ε η q M t) atTop ∂w := lintegral_mono hpt
    _ ≤ liminf (fun M => ∫⁻ t, avgFun ε η q M t ∂w) atTop :=
        lintegral_liminf_le fun M => measurable_avgFun ε η q M
    _ ≤ 1 := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [eventually_ge_atTop 1] with M hM using lintegral_avgFun_le hη hw hq hM

/-- The same with `η → 0`. -/
theorem torsion_add_infOrder_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {w : Measure UnitAddCircle} (hw : Feasible ε w) {q : ℕ} (hq : 1 ≤ q) :
    w (torsion q) + ENNReal.ofReal (2 * ε) * w infOrder ≤ 1 := by
  have := hw.1
  have hlim : Tendsto
      (fun n : ℕ => w (torsion q) + ENNReal.ofReal (2 * (ε - ε / ((n : ℝ) + 2))) * w infOrder)
      atTop (𝓝 (w (torsion q) + ENNReal.ofReal (2 * ε) * w infOrder)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr (measure_ne_top _ _)))
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    have h : Tendsto (fun n : ℕ => 2 * (ε - ε / ((n : ℝ) + 2))) atTop (𝓝 (2 * (ε - 0))) := by
      refine (tendsto_const_nhds.sub ?_).const_mul 2
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h
  refine le_of_tendsto' hlim fun n => ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact torsion_add_infOrder_le_of_tent (η := ε / ((n : ℝ) + 2)) (by positivity)
    (div_le_self hε.le (by linarith)) hε' hw hq

/-- The mass of the rationals plus `2ε` times the mass of the irrationals is at most `1`. -/
theorem compl_infOrder_add_infOrder_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {w : Measure UnitAddCircle} (hw : Feasible ε w) :
    w infOrderᶜ + ENNReal.ofReal (2 * ε) * w infOrder ≤ 1 := by
  rw [infOrder_compl_eq]
  have hlim := (tendsto_measure_iUnion_atTop (μ := w) monotone_torsion_factorial).add
    (tendsto_const_nhds (x := ENNReal.ofReal (2 * ε) * w infOrder))
  exact le_of_tendsto' hlim fun n => torsion_add_infOrder_le hε hε' hw (Nat.factorial_pos n)

/-- **Upper bound.** A feasible measure has total mass at most `1/(2ε)`. -/
theorem barrier_upper {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {w : Measure UnitAddCircle}
    (hw : Feasible ε w) : w Set.univ ≤ ENNReal.ofReal (1 / (2 * ε)) := by
  have h := compl_infOrder_add_infOrder_le hε hε' hw
  set c := ENNReal.ofReal (2 * ε) with hc
  have hc1 : c ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have huniv : w Set.univ = w infOrderᶜ + w infOrder := by
    rw [add_comm, measure_add_measure_compl measurableSet_infOrder]
  have hmul : w Set.univ * c ≤ 1 := by
    calc w Set.univ * c = w infOrderᶜ * c + c * w infOrder := by
          rw [huniv, add_mul, mul_comm (w infOrder)]
      _ ≤ w infOrderᶜ + c * w infOrder := by
          gcongr; exact mul_le_of_le_one_right' hc1
      _ ≤ 1 := h
  have hinv : ENNReal.ofReal (1 / (2 * ε)) = c⁻¹ := by
    rw [hc, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [hinv]
  exact ENNReal.le_inv_iff_mul_le.mpr hmul

/-- **The universal fractional barrier** (Theorem 1 of the source). For `0 < ε ≤ 1/2`, the largest
total mass of a finite Borel measure `w` on `ℝ/ℤ` with `w {t : ‖m t‖ < ε} ≤ 1` for every integer
`m ≥ 1` is exactly `1/(2ε)`; it is attained by `Lebesgue/(2ε)`. -/
theorem fractional_barrier {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    IsGreatest {c | ∃ w : Measure UnitAddCircle, Feasible ε w ∧ w Set.univ = c}
      (ENNReal.ofReal (1 / (2 * ε))) :=
  ⟨⟨_, (lebesgue_feasible hε hε').1, (lebesgue_feasible hε hε').2⟩,
    fun _ ⟨_, hw, hc⟩ => hc ▸ barrier_upper hε hε' hw⟩

/-- The barrier at the lonely runner radius `ε = 1/(k+1)`: the value is `(k+1)/2`. -/
theorem fractional_barrier_lrc (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest
      {c | ∃ w : Measure UnitAddCircle, Feasible (1 / ((k : ℝ) + 1)) w ∧ w Set.univ = c}
      (ENNReal.ofReal (((k : ℝ) + 1) / 2)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := fractional_barrier (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have e : 1 / (2 * (1 / ((k : ℝ) + 1))) = ((k : ℝ) + 1) / 2 := by field_simp
  rwa [e] at h

end Atlas.FractionalBarrier

#print axioms Atlas.FractionalBarrier.fractional_barrier
#print axioms Atlas.FractionalBarrier.fractional_barrier_lrc
#print axioms Atlas.FractionalBarrier.barrier_upper
#print axioms Atlas.FractionalBarrier.volume_badSet
#print axioms Atlas.FractionalBarrier.fractional_cover_weight_ge
#print axioms Atlas.FractionalBarrier.fractional_cover_weight_ge_lrc
#print axioms Atlas.FractionalBarrier.lebesgue_feasible
#print axioms Atlas.FractionalBarrier.tendsto_orbitAvg
#print axioms Atlas.FractionalBarrier.mem_badSet_coe
