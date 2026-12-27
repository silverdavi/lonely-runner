import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology Set MeasureTheory
open scoped BigOperators

namespace DoublingChainsN13

/-! ## 1. Distance to the nearest integer -/

noncomputable def d (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

theorem d_cont : Continuous d :=
  (show Continuous (fun x : ℝ => (x : UnitAddCircle)) from
    AddCircle.continuous_mk' (1 : ℝ)).norm

theorem d_measurable : Measurable d := d_cont.measurable

theorem d_eq (x : ℝ) : d x = |x - round x| := UnitAddCircle.norm_eq

theorem d_fract (x : ℝ) : d x = min (Int.fract x) (1 - Int.fract x) :=
  (d_eq x).trans (abs_sub_round_eq_min x)

theorem d_shift (x : ℝ) (j : ℤ) : d (x + j) = d x := by
  simp only [d_fract, Int.fract_add_intCast]

theorem d_periodic : Function.Periodic d 1 := fun x => by
  simpa using d_shift x 1

theorem d_neg (x : ℝ) : d (-x) = d x := by
  simp [d]

theorem d_le (x : ℝ) : d x ≤ 1 / 2 := (d_eq x).trans_le (abs_sub_round x)

theorem d_nonneg (x : ℝ) : 0 ≤ d x := norm_nonneg _

theorem d_le_abs (x : ℝ) : d x ≤ |x| := by
  simpa [d_eq] using round_le x 0

theorem d_small {x : ℝ} (hx : |x| ≤ 1 / 2) : d x = |x| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hx)

theorem d_sub_le (x y : ℝ) : |d x - d y| ≤ d (x - y) := by
  simpa [d] using abs_norm_sub_norm_le (x : UnitAddCircle) (y : UnitAddCircle)

theorem d_le_iff {x r : ℝ} : d x ≤ r ↔ ∃ n : ℤ, |x - n| ≤ r := by
  constructor
  · intro h
    refine ⟨round x, ?_⟩
    rwa [← d_eq]
  · rintro ⟨n, hn⟩
    calc d x = d (x - n) := by
          have h1 : x = (x - n) + (n : ℝ) := by ring
          conv_lhs => rw [h1, d_shift]
      _ ≤ |x - n| := d_le_abs _
      _ ≤ r := hn

theorem d_mul_le_iff {v : ℕ} (hv : 0 < v) {t r : ℝ} :
    d ((v : ℝ) * t) ≤ r ↔ ∃ j : Fin v, ∃ n : ℤ, |t - (j : ℝ) / v - n| ≤ r / v := by
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  rw [d_le_iff]
  constructor
  · rintro ⟨m, hm⟩
    let jNat : ℕ := (m % (v : ℤ)).toNat
    have hj_lt : jNat < v := by
      have hmod_nonneg : 0 ≤ m % (v : ℤ) := Int.emod_nonneg m (by omega)
      have hmod_lt : m % (v : ℤ) < (v : ℤ) := Int.emod_lt_of_pos m (by omega)
      omega
    refine ⟨⟨jNat, hj_lt⟩, m / (v : ℤ), ?_⟩
    have hm_eq : (m : ℝ) = (jNat : ℝ) + (v : ℝ) * ((m / (v : ℤ) : ℤ) : ℝ) := by
      have hmod_nonneg : 0 ≤ m % (v : ℤ) := Int.emod_nonneg m (by omega)
      have hj_eq : (jNat : ℤ) = m % (v : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      have hdiv : m % (v : ℤ) + (v : ℤ) * (m / (v : ℤ)) = m := Int.emod_add_mul_ediv m (v : ℤ)
      have : (m : ℤ) = (jNat : ℤ) + (v : ℤ) * (m / (v : ℤ)) := by linarith
      exact_mod_cast this
    have hdiff : t - (jNat : ℝ) / v - ((m / (v : ℤ) : ℤ) : ℝ) = ((v : ℝ) * t - m) / v := by
      rw [hm_eq]; field_simp; ring
    rw [hdiff, abs_div, abs_of_pos hvR]
    exact div_le_div_of_nonneg_right hm hvR.le
  · rintro ⟨j, n, hn⟩
    refine ⟨(j : ℤ) + (v : ℤ) * n, ?_⟩
    have hdiff : (v : ℝ) * t - ((j : ℤ) + (v : ℤ) * n : ℤ) =
        (v : ℝ) * (t - (j : ℝ) / v - n) := by
      push_cast; field_simp; ring
    rw [hdiff, abs_mul, abs_of_pos hvR]
    calc (v : ℝ) * |t - (j : ℝ) / v - n| ≤ (v : ℝ) * (r / v) := by gcongr
      _ = r := by field_simp

/-! ## 2. Clear-time set and measure -/

noncomputable def clearSet (V : Finset ℕ) (L : ℝ) : Set ℝ :=
  {t ∈ Ico (0 : ℝ) 1 | ∀ v ∈ V, 1 / L < d ((v : ℝ) * t)}

noncomputable def clearMeasure (V : Finset ℕ) (L : ℝ) : ℝ :=
  (volume (clearSet V L)).toReal

theorem measurableSet_clearSet (V : Finset ℕ) (L : ℝ) : MeasurableSet (clearSet V L) := by
  have h : clearSet V L = Ico (0 : ℝ) 1 ∩ ⋂ v ∈ V, {t : ℝ | 1 / L < d ((v : ℝ) * t)} := by
    ext t; simp [clearSet]
  rw [h]
  refine measurableSet_Ico.inter (MeasurableSet.biInter V.countable_toSet fun v _ => ?_)
  exact measurableSet_lt measurable_const (d_measurable.comp (measurable_const.mul measurable_id))

theorem volume_clearSet_ne_top (V : Finset ℕ) (L : ℝ) : volume (clearSet V L) ≠ ⊤ := by
  have hsub : clearSet V L ⊆ Ico (0 : ℝ) 1 := fun t ht => ht.1
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono hsub)

/-! ## 3. Periodicity and scaling invariance on `[0, 1)` -/

theorem integral_Ico_periodic_add {f : ℝ → ℝ} (hf : Function.Periodic f 1) (c : ℝ) :
    ∫ t in Ico (0 : ℝ) 1, f (t + c) = ∫ t in Ico (0 : ℝ) 1, f t := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_add_right f c, zero_add]
  simpa [add_comm] using hf.intervalIntegral_add_eq c 0

theorem integral_Ico_periodic_nat_mul {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume) {q : ℕ} (hq : 0 < q) :
    ∫ t in Ico (0 : ℝ) 1, f ((q : ℝ) * t) = ∫ t in Ico (0 : ℝ) 1, f t := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hf_ii : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hf_int
  have hstep : ∀ k : ℕ, IntervalIntegrable f volume (k : ℝ) ((k : ℝ) + 1) := by
    intro k
    have hcomp := hf_ii.comp_sub_right (k : ℝ)
    have heq : (fun x => f (x - (k : ℝ))) = f := by
      funext x
      have h1 := hf.nat_mul k (x - (k : ℝ))
      simpa [sub_add_cancel] using h1.symm
    rw [heq, zero_add, add_comm] at hcomp
    exact hcomp
  have hper_int : ∀ m : ℕ, ∫ x in (0 : ℝ)..(m : ℝ), f x = (m : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h0m : IntervalIntegrable f volume 0 (m : ℝ) := by
        clear ih
        induction m with
        | zero => simp
        | succ m ih' =>
          have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [h1]
          exact ih'.trans (hstep m)
      have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals h0m (hstep m), ih]
      have hshift : ∫ x in (m : ℝ)..((m : ℝ) + 1), f x = ∫ x in (0 : ℝ)..1, f x := by
        simpa [add_comm] using hf.intervalIntegral_add_eq (m : ℝ) 0
      rw [hshift]; ring
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_mul_left f hqR.ne', mul_zero, mul_one, hper_int q, smul_eq_mul]
  field_simp

theorem volume_preimage_nat_mul_Ico {A : Set ℝ} (hA : MeasurableSet A)
    (hper : ∀ x, x + 1 ∈ A ↔ x ∈ A) {q : ℕ} (hq : 0 < q) :
    volume ({t ∈ Ico (0 : ℝ) 1 | (q : ℝ) * t ∈ A}) = volume (A ∩ Ico (0 : ℝ) 1) := by
  have hpre : MeasurableSet ((fun x : ℝ => (q : ℝ) * x) ⁻¹' A) :=
    hA.preimage (measurable_const.mul measurable_id)
  have hne1 : volume ({t ∈ Ico (0 : ℝ) 1 | (q : ℝ) * t ∈ A}) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono fun t ht => ht.1)
  have hne2 : volume (A ∩ Ico (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right)
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2]
  congr 1
  have hind : ∀ t : ℝ, (A.indicator (fun _ => (1 : ℝ)) ((q : ℝ) * t)) =
      (((fun x : ℝ => (q : ℝ) * x) ⁻¹' A).indicator (fun _ => (1 : ℝ)) t) := by
    intro t; by_cases ht : (q : ℝ) * t ∈ A <;> simp [Set.indicator, ht]
  have hper_ind : Function.Periodic (A.indicator (fun _ => (1 : ℝ))) 1 := by
    intro x
    by_cases hx : x ∈ A
    · have hx' : x + 1 ∈ A := (hper x).mpr hx
      simp [Set.indicator, hx, hx']
    · have hx' : x + 1 ∉ A := fun h => hx ((hper x).mp h)
      simp [Set.indicator, hx, hx']
  have hint : IntegrableOn (A.indicator (fun _ => (1 : ℝ))) (Ico (0 : ℝ) 1) volume := by
    exact (integrableOn_const (by simp [Real.volume_Ico])).indicator hA
  have hlhs : (volume ({t ∈ Ico (0 : ℝ) 1 | (q : ℝ) * t ∈ A})).toReal =
      ∫ t in Ico (0 : ℝ) 1, A.indicator (fun _ => (1 : ℝ)) ((q : ℝ) * t) := by
    simp_rw [hind]
    rw [MeasureTheory.integral_indicator hpre, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply hpre]
    congr 2
    ext t; simp [and_comm]
  have hrhs : (volume (A ∩ Ico (0 : ℝ) 1)).toReal =
      ∫ t in Ico (0 : ℝ) 1, A.indicator (fun _ => (1 : ℝ)) t := by
    rw [MeasureTheory.integral_indicator hA]
    simp [Measure.real]
  rw [hlhs, hrhs, integral_Ico_periodic_nat_mul hper_ind hint hq]

theorem clearMeasure_scale (V : Finset ℕ) (L : ℝ) {q : ℕ} (hq : 0 < q) :
    clearMeasure (V.image (q * ·)) L = clearMeasure V L := by
  unfold clearMeasure clearSet
  congr 1
  let A : Set ℝ := {t : ℝ | ∀ v ∈ V, 1 / L < d ((v : ℝ) * t)}
  have hA : MeasurableSet A := by
    have : A = ⋂ v ∈ V, {t : ℝ | 1 / L < d ((v : ℝ) * t)} := by ext t; simp [A]
    rw [this]
    exact MeasurableSet.biInter V.countable_toSet fun v _ =>
      measurableSet_lt measurable_const (d_measurable.comp (measurable_const.mul measurable_id))
  have hper : ∀ x, x + 1 ∈ A ↔ x ∈ A := by
    intro x
    simp only [A, Set.mem_ofPred_eq]
    constructor <;> intro h v hv <;> have := h v hv
    · rwa [mul_add, mul_one, show (v : ℝ) * x + (v : ℝ) = (v : ℝ) * x + ((v : ℤ) : ℝ) by norm_cast,
        d_shift] at this
    · rwa [mul_add, mul_one, show (v : ℝ) * x + (v : ℝ) = (v : ℝ) * x + ((v : ℤ) : ℝ) by norm_cast,
        d_shift]
  have hset1 : {t ∈ Ico (0 : ℝ) 1 | ∀ w ∈ V.image (q * ·), 1 / L < d ((w : ℝ) * t)} =
      {t ∈ Ico (0 : ℝ) 1 | (q : ℝ) * t ∈ A} := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_image, A]
    constructor
    · rintro ⟨ht, h⟩
      refine ⟨ht, fun v hv => ?_⟩
      have := h (q * v) ⟨v, hv, rfl⟩
      push_cast at this
      rwa [show (q : ℝ) * (v : ℝ) * t = (v : ℝ) * ((q : ℝ) * t) by ring] at this
    · rintro ⟨ht, h⟩
      refine ⟨ht, ?_⟩
      rintro w ⟨v, hv, rfl⟩
      have := h v hv
      push_cast
      rwa [show (q : ℝ) * (v : ℝ) * t = (v : ℝ) * ((q : ℝ) * t) by ring]
  have hset2 : {t ∈ Ico (0 : ℝ) 1 | ∀ v ∈ V, 1 / L < d ((v : ℝ) * t)} = A ∩ Ico (0 : ℝ) 1 := by
    ext t; simp [A, and_comm]
  rw [hset1, hset2, volume_preimage_nat_mul_Ico hA hper hq]

/-! ## 4. Doubling chains and combinatorial level bounds -/

/-- A doubling chain of positive integers: `{head * 2^j | j < len}` with `head > 0, len > 0`. -/
structure NatDoublingChain where
  head : ℕ
  len : ℕ
  head_pos : 0 < head
  len_pos : 0 < len
  deriving DecidableEq

def NatDoublingChain.toFinset (ch : NatDoublingChain) : Finset ℕ :=
  (Finset.range ch.len).image (fun j => ch.head * 2 ^ j)

/-- A finite set `V` of positive integers partitioned into `chains`. -/
def IsNatDoublingPartition (V : Finset ℕ) (chains : Finset NatDoublingChain) : Prop :=
  (∀ ch ∈ chains, ch.toFinset ⊆ V) ∧
  (V ⊆ chains.biUnion NatDoublingChain.toFinset) ∧
  (chains : Set NatDoublingChain).PairwiseDisjoint NatDoublingChain.toFinset

/-- A doubling chain of positive real numbers: `{head * 2^j | j < len}` with `head > 0, len > 0`. -/
structure RealDoublingChain where
  head : ℝ
  len : ℕ
  head_pos : 0 < head
  len_pos : 0 < len

noncomputable def RealDoublingChain.toFinset (ch : RealDoublingChain) : Finset ℝ :=
  (Finset.range ch.len).image (fun j => ch.head * (2 : ℝ) ^ j)

/-- A finite set `V` of positive reals partitioned into `chains`. -/
def IsRealDoublingPartition (V : Finset ℝ) (chains : Finset RealDoublingChain) : Prop :=
  (∀ ch ∈ chains, ch.toFinset ⊆ V) ∧
  (V ⊆ chains.biUnion RealDoublingChain.toFinset) ∧
  (chains : Set RealDoublingChain).PairwiseDisjoint RealDoublingChain.toFinset

/-- A speed `v ∈ V` is marked if `v / 2 ∈ V` (i.e. `∃ w ∈ V, v = 2 * w`). -/
def isMarked (V : Finset ℕ) (v : ℕ) : Prop := ∃ w ∈ V, v = 2 * w

instance (V : Finset ℕ) (v : ℕ) : Decidable (isMarked V v) :=
  inferInstanceAs (Decidable (∃ w ∈ V, v = 2 * w))

def markedSet (V : Finset ℕ) : Finset ℕ := V.filter (isMarked V)
def unmarkedSet (V : Finset ℕ) : Finset ℕ := V.filter (fun v => ¬ isMarked V v)

theorem unmarked_subset_heads {V : Finset ℕ} {chains : Finset NatDoublingChain}
    (hpart : IsNatDoublingPartition V chains) :
    unmarkedSet V ⊆ chains.image NatDoublingChain.head := by
  intro v hv
  simp only [unmarkedSet, Finset.mem_filter] at hv
  obtain ⟨hvV, hnotm⟩ := hv
  have hvU := hpart.2.1 hvV
  rw [Finset.mem_biUnion] at hvU
  obtain ⟨ch, hch, hvch⟩ := hvU
  simp only [NatDoublingChain.toFinset, Finset.mem_image, Finset.mem_range] at hvch
  obtain ⟨j, hj, rfl⟩ := hvch
  cases j with
  | zero =>
    simp only [pow_zero, mul_one]
    exact Finset.mem_image_of_mem _ hch
  | succ j' =>
    exfalso
    apply hnotm
    refine ⟨ch.head * 2 ^ j', hpart.1 ch hch ?_, ?_⟩
    · simp only [NatDoublingChain.toFinset, Finset.mem_image, Finset.mem_range]
      exact ⟨j', by omega, rfl⟩
    · ring

theorem card_unmarked_le {V : Finset ℕ} {chains : Finset NatDoublingChain}
    (hpart : IsNatDoublingPartition V chains) :
    (unmarkedSet V).card ≤ chains.card :=
  (Finset.card_le_card (unmarked_subset_heads hpart)).trans Finset.card_image_le

theorem card_marked_ge {V : Finset ℕ} {chains : Finset NatDoublingChain}
    (hpart : IsNatDoublingPartition V chains) :
    V.card ≤ (markedSet V).card + chains.card := by
  have hsum : (markedSet V).card + (unmarkedSet V).card = V.card :=
    Finset.card_filter_add_card_filter_not (isMarked V)
  have hu := card_unmarked_le hpart
  omega

/-- 2-adic valuation of `v`, equal to `v.factorization 2`. -/
def v2 (v : ℕ) : ℕ := v.factorization 2

theorem v2_mul_two_pow {a : ℕ} (ha : 0 < a) (k : ℕ) : v2 (a * 2 ^ k) = v2 a + k := by
  unfold v2
  rw [Nat.factorization_mul ha.ne' (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]

/-- Raw level weight (without the `1 / L` factor) at level `i`:
    `n_i + ∑_{v unmarked, v2(v) > i} 2^{-(v2(v) - i)}`. -/
noncomputable def levelCount (V : Finset ℕ) (i : ℕ) : ℝ :=
  ((V.filter (fun v => v2 v = i)).card : ℝ) +
    ∑ v ∈ (unmarkedSet V).filter (fun v => i < v2 v), ((2 : ℝ) ^ (v2 v - i))⁻¹

theorem levelCount_le_chains {V : Finset ℕ} {chains : Finset NatDoublingChain}
    (hpart : IsNatDoublingPartition V chains) (i : ℕ) :
    levelCount V i ≤ (chains.card : ℝ) := by
  unfold levelCount
  -- Define per-chain contribution and bound each chain by 1
  have hA : ((V.filter (fun v => v2 v = i)).card : ℝ) ≤
      ∑ ch ∈ chains, if ch.head.factorization 2 ≤ i then (1 : ℝ) else 0 := by
    have hsub : V.filter (fun v => v2 v = i) ⊆
        (chains.filter (fun ch => ch.head.factorization 2 ≤ i)).image
          (fun ch => ch.head * 2 ^ (i - ch.head.factorization 2)) := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      have hvU := hpart.2.1 hv.1
      rw [Finset.mem_biUnion] at hvU
      obtain ⟨ch, hch, hvch⟩ := hvU
      simp only [NatDoublingChain.toFinset, Finset.mem_image, Finset.mem_range] at hvch
      obtain ⟨j, _, rfl⟩ := hvch
      have hv2 : v2 (ch.head * 2 ^ j) = ch.head.factorization 2 + j := v2_mul_two_pow ch.head_pos j
      have hle : ch.head.factorization 2 ≤ i := by omega
      have hj : j = i - ch.head.factorization 2 := by omega
      subst hj
      exact Finset.mem_image.mpr ⟨ch, Finset.mem_filter.mpr ⟨hch, hle⟩, rfl⟩
    have hcard : (V.filter (fun v => v2 v = i)).card ≤
        (chains.filter (fun ch => ch.head.factorization 2 ≤ i)).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    calc ((V.filter (fun v => v2 v = i)).card : ℝ)
        ≤ ((chains.filter (fun ch => ch.head.factorization 2 ≤ i)).card : ℝ) := by exact_mod_cast hcard
      _ = ∑ ch ∈ chains, if ch.head.factorization 2 ≤ i then (1 : ℝ) else 0 := by
          simp [Finset.sum_boole]
  have hB : ∑ v ∈ (unmarkedSet V).filter (fun v => i < v2 v), ((2 : ℝ) ^ (v2 v - i))⁻¹ ≤
      ∑ ch ∈ chains, if i < ch.head.factorization 2 then (1 : ℝ) else 0 := by
    have hle1 : ∀ v ∈ (unmarkedSet V).filter (fun v => i < v2 v),
        ((2 : ℝ) ^ (v2 v - i))⁻¹ ≤ 1 := by
      intro v _
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hsum1 : ∑ v ∈ (unmarkedSet V).filter (fun v => i < v2 v), ((2 : ℝ) ^ (v2 v - i))⁻¹ ≤
        (((unmarkedSet V).filter (fun v => i < v2 v)).card : ℝ) := by
      calc _ ≤ ∑ _v ∈ (unmarkedSet V).filter (fun v => i < v2 v), (1 : ℝ) :=
            Finset.sum_le_sum hle1
        _ = _ := by simp
    have hsub : (unmarkedSet V).filter (fun v => i < v2 v) ⊆
        (chains.filter (fun ch => i < ch.head.factorization 2)).image NatDoublingChain.head := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      have hv_head := unmarked_subset_heads hpart hv.1
      rw [Finset.mem_image] at hv_head
      obtain ⟨ch, hch, rfl⟩ := hv_head
      exact Finset.mem_image.mpr ⟨ch, Finset.mem_filter.mpr ⟨hch, hv.2⟩, rfl⟩
    have hcard : ((unmarkedSet V).filter (fun v => i < v2 v)).card ≤
        (chains.filter (fun ch => i < ch.head.factorization 2)).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    calc _ ≤ (((unmarkedSet V).filter (fun v => i < v2 v)).card : ℝ) := hsum1
      _ ≤ ((chains.filter (fun ch => i < ch.head.factorization 2)).card : ℝ) := by
          exact_mod_cast hcard
      _ = ∑ ch ∈ chains, if i < ch.head.factorization 2 then (1 : ℝ) else 0 := by
          simp [Finset.sum_boole]
  calc _ ≤ (∑ ch ∈ chains, if ch.head.factorization 2 ≤ i then (1 : ℝ) else 0) +
           (∑ ch ∈ chains, if i < ch.head.factorization 2 then (1 : ℝ) else 0) := add_le_add hA hB
    _ = ∑ ch ∈ chains, ((if ch.head.factorization 2 ≤ i then (1 : ℝ) else 0) +
                        (if i < ch.head.factorization 2 then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ _ch ∈ chains, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun ch _ => ?_
        by_cases h : ch.head.factorization 2 ≤ i
        · have h' : ¬ i < ch.head.factorization 2 := by omega
          simp [h, h']
        · have h' : i < ch.head.factorization 2 := by omega
          simp [h, h']
    _ = (chains.card : ℝ) := by simp

end DoublingChainsN13
