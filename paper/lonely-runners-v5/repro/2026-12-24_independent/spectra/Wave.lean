import Mathlib.Analysis.Fourier.AddCircleMulti
import G1
open Filter Set Topology UnitAddTorus
noncomputable section
namespace FixedCore
variable {ι : Type} [Fintype ι]

def mod1 (v : ι → ℝ) : UnitAddTorus ι := fun i => ↑(v i)

def row (m : ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, (m i:ℝ) * v i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum, mul_left_comm]

def E (x : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x)

theorem E_add (x y : ℝ) : E (x+y) = E x * E y := by
  simp [E, mul_add, Complex.exp_add]

theorem E_zero : E 0 = 1 := by simp [E]

theorem E_half : E (1/2) = -1 := by
  unfold E
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem wave (v : ι → ℝ) (m : ι → ℤ) : mFourier m (mod1 v) = E (row m v) := by
  simp only [mFourier,mod1,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,
    div_one,E,row,LinearMap.coe_mk,AddHom.coe_mk,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_intCast,Finset.mul_sum,Complex.exp_sum,mul_assoc]

theorem wave_drop (s : Finset (ι → ℤ)) (v : ι → ℝ) (c : (ι → ℤ) → ℂ)
    (h : ∀ m ∈ s, row m v = 0 → c m = 0) :
    ∃ t : ℝ, (∑ m ∈ s, c m * E (t * row m v)).re ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => exact ⟨0,by simp⟩
  | @insert m s hm ih =>
    by_cases h0 : row m v = 0
    · obtain ⟨t,ht⟩ := ih c (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact ⟨t, by rw [Finset.sum_insert hm,h m (Finset.mem_insert_self _ _) h0,zero_mul,zero_add]; exact ht⟩
    let a := (1/2) / row m v
    let b := fun n => c n * (1 + E (a * row n v))
    obtain ⟨t,ht⟩ := ih b (by
      intro i hi hv
      simp [b,h i (Finset.mem_insert_of_mem hi) hv])
    let P := fun u : ℝ => ∑ n ∈ insert m s, c n * E (u * row n v)
    have he : P t + P (t+a) = ∑ n ∈ s, b n * E (t * row n v) := by
      unfold P
      rw [← Finset.sum_add_distrib,Finset.sum_insert hm]
      have ha : a * row m v = 1/2 := div_mul_cancel₀ _ h0
      rw [add_mul t a, E_add, ha, E_half, mul_neg_one, mul_neg, add_neg_cancel, zero_add]
      apply Finset.sum_congr rfl
      intro n _
      rw [add_mul t a, E_add]
      unfold b
      ring
    rw [← he, Complex.add_re] at ht
    by_cases hp : (P t).re ≤ 0
    · exact ⟨t,hp⟩
    · exact ⟨t+a, by change (P (t+a)).re ≤ 0; linarith⟩

theorem finite_wave (g : C(UnitAddTorus ι, ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (ι → ℤ), ∀ x v : ι → ℝ,
      (∀ t : ℝ, (g (mod1 (t • v))).re + 2*ε ≤ (g (mod1 (x + t • v))).re) →
      ∃ m ∈ s, row m v = 0 ∧ row m x ≠ 0 := by
  classical
  have hg : g ∈ closure (↑(Submodule.span ℂ (range (mFourier (d := ι)))) : Set _) := by
    change g ∈ (Submodule.span ℂ _).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨P,hP,hgP⟩ := Metric.mem_closure_iff.mp hg ε he
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
  have app (u : ι → ℝ) : P (mod1 u) = ∑ m ∈ c.support, c m * E (row m u) := by
    rw [← hc]
    simp only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply, smul_eq_mul,wave]
  refine ⟨c.support,fun x v gap => ?_⟩
  by_contra! bad
  obtain ⟨t,ht⟩ := wave_drop c.support v (fun m => c m * (E (row m x)-1)) (by
    intro m hm hmv
    simp [bad m hm hmv,E_zero])
  have diff : P (mod1 (x+t • v)) - P (mod1 (t • v)) =
      ∑ m ∈ c.support, c m * (E (row m x)-1) * E (t * row m v) := by
    rw [app, app, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_add,map_smul,smul_eq_mul,E_add]
    ring
  have close (u : ι → ℝ) : |(g (mod1 u)).re - (P (mod1 u)).re| < ε := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact
      (ContinuousMap.dist_apply_le_dist _).trans_lt hgP)
  rw [← diff,Complex.sub_re] at ht
  linarith [(abs_lt.mp (close (x+t • v))).2,(abs_lt.mp (close (t • v))).1,gap t]

open Metric in
/-- Uniform finite separation of real lines in a torus, by integer characters. -/
theorem separation {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (ι → ℤ), ∀ x v : ι → ℝ,
      (∀ t : ℝ, 4*ε ≤ dist (mod1 x) (mod1 (t • v))) →
      ∃ m ∈ s, row m v = 0 ∧ row m x ≠ 0 := by
  classical
  obtain ⟨B,hB,hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := UnitAddTorus ι)).totallyBounded ε he
  have net (z : UnitAddTorus ι) : ∃ b ∈ hB.toFinset, dist z b < ε := by
    obtain ⟨b,hb,hz⟩ := mem_iUnion₂.mp (hcover (mem_univ z))
    exact ⟨b,hB.mem_toFinset.mpr hb,hz⟩
  let g (U : Finset (UnitAddTorus ι)) : C(UnitAddTorus ι,ℂ) :=
    ⟨fun z => (infDist z (↑U : Set _) : ℂ),
      Complex.continuous_ofReal.comp (continuous_infDist_pt _)⟩
  choose s hs using fun U => finite_wave (g U) he
  refine ⟨hB.toFinset.powerset.biUnion s,fun x v hx => ?_⟩
  let U := hB.toFinset.filter (fun b => ∃ t : ℝ, dist (mod1 (t • v)) b < ε)
  have near (t : ℝ) : ∃ b ∈ U, dist (mod1 (t • v)) b < ε := by
    obtain ⟨b,hb,hz⟩ := net (mod1 (t • v))
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,t,hz⟩,hz⟩
  suffices H : ∀ t : ℝ, (g U (mod1 (t • v))).re + 2*ε ≤ (g U (mod1 (x + t • v))).re by
    obtain ⟨m,hm,hm'⟩ := hs U x v H
    exact ⟨m,Finset.mem_biUnion.mpr ⟨U,Finset.mem_powerset.mpr (Finset.filter_subset _ _),hm⟩, hm'⟩
  intro t
  obtain ⟨b,hb,hz⟩ := near t
  have h1 : infDist (mod1 (t • v)) (↑U : Set _) < ε := (infDist_le_dist_of_mem hb).trans_lt hz
  have h2 : 3*ε ≤ infDist (mod1 (x + t • v)) (↑U : Set _) := by
    apply (le_infDist ⟨b,hb⟩).mpr
    intro a ha
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp ha).2
    have heq : dist (mod1 x) (mod1 ((u-t) • v)) =
        dist (mod1 (x + t • v)) (mod1 (u • v)) := by
      rw [← dist_add_right _ _ (mod1 (t • v))]
      have hadd (p q : ι → ℝ) : mod1 p + mod1 q = mod1 (p+q) := by
        ext i; simp [mod1]
      rw [hadd,hadd,sub_smul,sub_add_cancel]
    have h3 := hx (u-t)
    rw [heq] at h3
    linarith [dist_triangle_right (mod1 (x + t • v)) (mod1 (u • v)) a]
  simp only [g,ContinuousMap.coe_mk,Complex.ofReal_re]
  linarith

#print axioms separation
end FixedCore
