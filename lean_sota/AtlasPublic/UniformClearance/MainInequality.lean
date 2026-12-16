module

public import Mathlib
public import Atlas.LonelyRunner.Defs

@[expose] public section

/-!
# All-count uniform clearance: the real objects and the corollaries of the main inequality

Source: `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md`, lines 3-12 (statement (1) and its two
corollaries) and `atlas/uniform_clearance/THEOREM.md`.

This file defines the objects the theorem is about, on the Atlas definition `LonelyRunner.dist1`:

* `clearSet V r`  : the times `t ∈ [0,1)` with `‖v t‖ > r` for every `v ∈ V`;
* `vacancy V r`   : its Lebesgue measure (the `y` of the note);
* `ML V`          : the maximum loneliness, as the supremum of the clearances reached by some time;
* `MainInequality V` : statement (1), `δ + (12/5) y(δ) > 1/100` for all `0 ≤ δ ≤ 1/100`,
  where `y(δ) = vacancy V ((1+δ)/(2k))` and `k = |V|`.

`MainInequality V` is NOT proved here. It is the analytic content of the note. What is proved is that
the corollaries stated in the note follow from it, with nothing else assumed:

* `clearance_of_mainInequality`    : some time has every `‖v t‖ > 101/(200k)`;
* `ML_gt_of_mainInequality`        : `ML V > 101/(200k)`;
* `vacancy_gt_of_mainInequality`   : `vacancy V (1/(2k)) > 1/240`;
* `uniform_clearance_of_allCount`  : the three together for every `V` with `k ≥ 2`, from the
  hypothesis `AllCountTheorem` (the main inequality for every such `V`).

Sanity lemmas on the definitions: `measurableSet_clearSet`, `vacancy_le_one`, `lt_ML_iff`,
`ML_le_half`, and `clearance_of_LRC` (the clearance `101/(200k)` is weaker than `LRC k` for `k ≥ 2`).
-/

namespace Atlas.UniformClearance

open MeasureTheory LonelyRunner

/-- Times in `[0,1)` at which every speed of `V` is at distance more than `r` from the integers. -/
def clearSet (V : Finset ℕ) (r : ℝ) : Set ℝ :=
  {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ v ∈ V, r < dist1 (t * (v : ℝ))}

/-- The vacancy `y`: Lebesgue measure of the clear times in one period. -/
noncomputable def vacancy (V : Finset ℕ) (r : ℝ) : ℝ :=
  (volume (clearSet V r)).toReal

/-- Maximum loneliness `ML(V) = sup_t min_{v ∈ V} ‖v t‖`, written as the supremum of all `c` for
which some time has `‖v t‖ ≥ c` for every `v ∈ V`. -/
noncomputable def ML (V : Finset ℕ) : ℝ :=
  sSup {c : ℝ | ∃ t : ℝ, ∀ v ∈ V, c ≤ dist1 (t * (v : ℝ))}

/-- Statement (1) of `ALL_COUNTS.md` for the speed set `V`, with `k = V.card`:
for every `0 ≤ δ ≤ 1/100`, `δ + (12/5) · vacancy V ((1+δ)/(2k)) > 1/100`. -/
def MainInequality (V : Finset ℕ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
    1 / 100 < δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ)))

/-- The all-count theorem of `ALL_COUNTS.md`: the main inequality for every set of `k ≥ 2` distinct
positive integers. This is a statement, not a proof. -/
def AllCountTheorem : Prop :=
  ∀ V : Finset ℕ, 2 ≤ V.card → (∀ v ∈ V, 0 < v) → MainInequality V

/-! ### The definitions are sound -/

theorem dist1_le_half (x : ℝ) : dist1 x ≤ 1 / 2 := abs_sub_round x

theorem measurable_dist1 : Measurable dist1 := by
  have hround : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    have h1 : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
      funext x
      rw [round_eq]
    rw [h1]
    exact (measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.add_const _)))
  exact (measurable_id.sub hround).abs

theorem measurableSet_clearSet (V : Finset ℕ) (r : ℝ) : MeasurableSet (clearSet V r) := by
  have h : clearSet V r =
      Set.Ico (0 : ℝ) 1 ∩ ⋂ v ∈ V, {t : ℝ | r < dist1 (t * (v : ℝ))} := by
    ext t
    simp [clearSet]
  rw [h]
  refine measurableSet_Ico.inter (Finset.measurableSet_biInter V fun v _ => ?_)
  exact measurableSet_lt measurable_const (measurable_dist1.comp (measurable_id.mul_const _))

theorem clearSet_subset_Ico (V : Finset ℕ) (r : ℝ) : clearSet V r ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ ht => ht.1

theorem volume_clearSet_le_one (V : Finset ℕ) (r : ℝ) : volume (clearSet V r) ≤ 1 := by
  calc volume (clearSet V r) ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono (clearSet_subset_Ico V r)
    _ = 1 := by simp

theorem vacancy_nonneg (V : Finset ℕ) (r : ℝ) : 0 ≤ vacancy V r := ENNReal.toReal_nonneg

theorem vacancy_le_one (V : Finset ℕ) (r : ℝ) : vacancy V r ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (volume_clearSet_le_one V r)
  simpa [vacancy] using h

/-- Positive vacancy gives a clear time. -/
theorem exists_clear_of_vacancy_pos {V : Finset ℕ} {r : ℝ} (h : 0 < vacancy V r) :
    ∃ t : ℝ, ∀ v ∈ V, r < dist1 (t * (v : ℝ)) := by
  have hne : volume (clearSet V r) ≠ 0 := by
    intro h0
    simp [vacancy, h0] at h
  obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hne
  exact ⟨t, ht.2⟩

/-- `ML V > c` exactly when some time clears every speed by more than `c`. -/
theorem lt_ML_iff {V : Finset ℕ} (hV : V.Nonempty) (c : ℝ) :
    c < ML V ↔ ∃ t : ℝ, ∀ v ∈ V, c < dist1 (t * (v : ℝ)) := by
  have hbdd : BddAbove {c : ℝ | ∃ t : ℝ, ∀ v ∈ V, c ≤ dist1 (t * (v : ℝ))} := by
    obtain ⟨v0, hv0⟩ := hV
    refine ⟨1 / 2, ?_⟩
    rintro c ⟨t, ht⟩
    exact (ht v0 hv0).trans (dist1_le_half _)
  have hne : ({c : ℝ | ∃ t : ℝ, ∀ v ∈ V, c ≤ dist1 (t * (v : ℝ))}).Nonempty :=
    ⟨0, 0, fun v _ => dist1_nonneg _⟩
  constructor
  · intro h
    obtain ⟨c', ⟨t, ht⟩, hc'⟩ := exists_lt_of_lt_csSup hne h
    exact ⟨t, fun v hv => hc'.trans_le (ht v hv)⟩
  · rintro ⟨t, ht⟩
    have hmem : V.inf' hV (fun v => dist1 (t * (v : ℝ))) ∈
        {c : ℝ | ∃ t : ℝ, ∀ v ∈ V, c ≤ dist1 (t * (v : ℝ))} :=
      ⟨t, fun v hv => Finset.inf'_le _ hv⟩
    have hlt : c < V.inf' hV (fun v => dist1 (t * (v : ℝ))) :=
      (Finset.lt_inf'_iff hV).2 ht
    exact hlt.trans_le (le_csSup hbdd hmem)

theorem ML_le_half {V : Finset ℕ} (hV : V.Nonempty) : ML V ≤ 1 / 2 := by
  by_contra h
  push Not at h
  obtain ⟨t, ht⟩ := (lt_ML_iff hV (1 / 2)).1 h
  obtain ⟨v0, hv0⟩ := hV
  exact absurd (ht v0 hv0) (not_lt.2 (dist1_le_half _))

/-! ### Corollaries of the main inequality (`ALL_COUNTS.md`, lines 7-11) -/

/-- At `δ = 1/100` the main inequality gives a time clearing every speed by more than
`101/(200k)`. -/
theorem clearance_of_mainInequality {V : Finset ℕ} (h : MainInequality V) :
    ∃ t : ℝ, ∀ v ∈ V, 101 / (200 * (V.card : ℝ)) < dist1 (t * (v : ℝ)) := by
  have h1 := h (1 / 100) (by norm_num) le_rfl
  have hr : (1 + 1 / 100 : ℝ) / (2 * (V.card : ℝ)) = 101 / (200 * (V.card : ℝ)) := by ring
  rw [hr] at h1
  exact exists_clear_of_vacancy_pos (by linarith)

/-- `ML(V) > 101/(200k) = 0.505/k`. -/
theorem ML_gt_of_mainInequality {V : Finset ℕ} (hV : V.Nonempty) (h : MainInequality V) :
    101 / (200 * (V.card : ℝ)) < ML V :=
  (lt_ML_iff hV _).2 (clearance_of_mainInequality h)

/-- At `δ = 0` the main inequality gives vacancy `> 1/240` at the classical radius `1/(2k)`. -/
theorem vacancy_gt_of_mainInequality {V : Finset ℕ} (h : MainInequality V) :
    1 / 240 < vacancy V (1 / (2 * (V.card : ℝ))) := by
  have h0 := h 0 le_rfl (by norm_num)
  rw [add_zero] at h0
  linarith

/-- The corollaries of `ALL_COUNTS.md` for every set of `k ≥ 2` distinct positive integers, from the
all-count main inequality as the only hypothesis. -/
theorem uniform_clearance_of_allCount (hmain : AllCountTheorem)
    (V : Finset ℕ) (hk : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) :
    (∃ t : ℝ, ∀ v ∈ V, 101 / (200 * (V.card : ℝ)) < dist1 (t * (v : ℝ))) ∧
    101 / (200 * (V.card : ℝ)) < ML V ∧
    1 / 240 < vacancy V (1 / (2 * (V.card : ℝ))) := by
  have h := hmain V hk hpos
  have hV : V.Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨clearance_of_mainInequality h, ML_gt_of_mainInequality hV h,
    vacancy_gt_of_mainInequality h⟩

/-! ### Relation to the conjecture -/

/-- The clearance `101/(200k)` is weaker than the lonely runner conjecture for every `k ≥ 2`:
`LRC k` gives a time with all `‖v t‖ ≥ 1/(k+1) > 101/(200k)`. -/
theorem clearance_of_LRC {k : ℕ} (hk : 2 ≤ k) (hLRC : LRC k)
    (V : Finset ℕ) (hcard : V.card = k) (hpos : ∀ v ∈ V, 0 < v) :
    ∃ t : ℝ, ∀ v ∈ V, 101 / (200 * (V.card : ℝ)) < dist1 (t * (v : ℝ)) := by
  obtain ⟨t, ht⟩ := hLRC V hcard hpos
  refine ⟨t, fun v hv => lt_of_lt_of_le ?_ (ht v hv)⟩
  rw [hcard]
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.uniform_clearance_of_allCount
#print axioms Atlas.UniformClearance.lt_ML_iff
#print axioms Atlas.UniformClearance.measurableSet_clearSet
#print axioms Atlas.UniformClearance.clearance_of_LRC
