import Mathlib
import WeightedShift

/-!
# The cost table of Lemma 1 (REPORT Part II §1, Remark 3)

`cost 17 d u = g ⌈2d / (17 g)⌉`, `g = gcd(u, d)`, is defined in `WeightedShift.lean`
(`cost_eq_ceil` identifies it with the paper's formula). By `card_bad_le` it bounds the
number of shifts `j ∈ {0, …, d-1}` with `‖x₀ + j u / d‖ < 1/17`, for every real `x₀`.

Proved here (no `sorry`):

* `cost_emod`: the cost depends only on `u mod d`;
* `cost_2`, `cost_4`, `cost_8`, `cost_16`, `cost_17`: the eleven rows of the table, for
  every integer `u` in the residue class named in the row (finite check by `decide` after
  reduction modulo `d`);
* `badShifts_card_le` and its instances: the counting statement, for all real `x₀`;
* `attained_*`: for one representative residue per row there is an `x₀` for which the
  number of bad shifts is exactly the cost, so the entry cannot be lowered for that
  residue. (For the other residues of a row attainment is not formalised.)
-/

namespace LRC16

/-- The cost depends only on the residue of `u` modulo `d`. -/
theorem cost_emod (N d : ℕ) (u : ℤ) : cost N d (u % d) = cost N d u := by
  unfold cost; rw [Int.gcd_emod]

/-- The cost is unchanged under `u ↦ -u`. -/
theorem cost_neg (N d : ℕ) (u : ℤ) : cost N d (-u) = cost N d u := by
  unfold cost; rw [Int.neg_gcd]

/-- `d = 2`: an odd speed costs 1. -/
theorem cost_2 (u : ℤ) (h : u % 2 = 1) : cost 17 2 u = 1 := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (2 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 2 := by omega
  interval_cases r <;> first | omega | decide

/-- `d = 4`: an odd speed costs 1, a speed `≡ 2 (mod 4)` costs 2. -/
theorem cost_4 (u : ℤ) :
    (u % 2 = 1 → cost 17 4 u = 1) ∧ (u % 4 = 2 → cost 17 4 u = 2) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (4 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 4 := by omega
  interval_cases r <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | omega | decide

/-- `d = 8`: odd costs 1; `≡ 2, 6 (mod 8)` costs 2; `≡ 4 (mod 8)` costs 4. -/
theorem cost_8 (u : ℤ) :
    (u % 2 = 1 → cost 17 8 u = 1) ∧ (u % 4 = 2 → cost 17 8 u = 2) ∧
      (u % 8 = 4 → cost 17 8 u = 4) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (8 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 8 := by omega
  interval_cases r <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first | omega | decide

/-- `d = 16`: odd costs 2; `≡ 2 (mod 4)` costs 2; `≡ 4, 12 (mod 16)` costs 4;
`≡ 8 (mod 16)` costs 8. -/
theorem cost_16 (u : ℤ) :
    (u % 2 = 1 → cost 17 16 u = 2) ∧ (u % 4 = 2 → cost 17 16 u = 2) ∧
      (u % 8 = 4 → cost 17 16 u = 4) ∧ (u % 16 = 8 → cost 17 16 u = 8) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (16 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 16 := by omega
  interval_cases r <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first | omega | decide

/-- `d = 17`: a speed not divisible by 17 costs 2. -/
theorem cost_17 (u : ℤ) (h : u % 17 ≠ 0) : cost 17 17 u = 2 := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (17 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 17 := by omega
  interval_cases r <;> first | omega | decide

/-- For `d ∈ {2, 4, 8}` the cost of any speed is `gcd(u, d)` (Remark 3: `2M/17 < 1`).
For a multiple of `d` this gives `d`, which is not used. -/
theorem cost_eq_gcd (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 8) (u : ℤ) :
    cost 17 d u = Int.gcd u d := by
  rw [← cost_emod, ← Int.gcd_emod u d]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (d : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  rcases hd with rfl | rfl | rfl
  · obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 2 := by omega
    interval_cases r <;> decide
  · obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 4 := by omega
    interval_cases r <;> decide
  · obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 8 := by omega
    interval_cases r <;> decide

/-! ### The counting statement -/

/-- The shifts `j ∈ {0, …, d-1}` that are bad for the speed `u` at phase `x₀`:
`‖x₀ + j u / d‖ < 1 / N`. -/
noncomputable def badShifts (N d : ℕ) (u : ℤ) (x₀ : ℝ) : Finset ℕ :=
  (Finset.range d).filter fun j : ℕ => nd (x₀ + (j : ℝ) * u / d) < 1 / (N : ℝ)

theorem badShifts_card_le (N : ℕ) (hN : 0 < N) (d : ℕ) (hd : 0 < d) (u : ℤ) (x₀ : ℝ) :
    (badShifts N d u x₀).card ≤ cost N d u :=
  card_bad_le N hN d hd u x₀

/-- Instance: modulo 16 an odd speed has at most two bad shifts, whatever the phase. -/
theorem badShifts_16_odd (u : ℤ) (h : u % 2 = 1) (x₀ : ℝ) :
    (badShifts 17 16 u x₀).card ≤ 2 :=
  (badShifts_card_le 17 (by norm_num) 16 (by norm_num) u x₀).trans_eq ((cost_16 u).1 h)

/-- Instance: modulo 17 a speed not divisible by 17 has at most two bad shifts. -/
theorem badShifts_17 (u : ℤ) (h : u % 17 ≠ 0) (x₀ : ℝ) :
    (badShifts 17 17 u x₀).card ≤ 2 :=
  (badShifts_card_le 17 (by norm_num) 17 (by norm_num) u x₀).trans_eq (cost_17 u h)

/-! ### The entries are attained (one representative residue per row) -/

private theorem attain (d : ℕ) (hd : 0 < d) (u : ℤ) (x₀ : ℝ) (T : Finset ℕ)
    (hT : T ⊆ badShifts 17 d u x₀) (hc : cost 17 d u ≤ T.card) :
    (badShifts 17 d u x₀).card = cost 17 d u :=
  le_antisymm (badShifts_card_le 17 (by norm_num) d hd u x₀)
    (hc.trans (Finset.card_le_card hT))

/-- Membership of explicit shifts in `badShifts`, by evaluating `round` on rationals. -/
local macro "bad_mem" : tactic =>
  `(tactic| (intro j hj; unfold badShifts
             fin_cases hj <;> simp only [Finset.mem_filter, Finset.mem_range] <;>
               refine ⟨by norm_num, ?_⟩ <;> unfold nd <;> norm_num [abs_lt]))

theorem attained_2_1 : ∃ x₀ : ℝ, (badShifts 17 2 1 x₀).card = cost 17 2 1 :=
  ⟨0, attain 2 (by norm_num) 1 0 {0} (by bad_mem) (by decide)⟩

theorem attained_4_1 : ∃ x₀ : ℝ, (badShifts 17 4 1 x₀).card = cost 17 4 1 :=
  ⟨0, attain 4 (by norm_num) 1 0 {0} (by bad_mem) (by decide)⟩

theorem attained_4_2 : ∃ x₀ : ℝ, (badShifts 17 4 2 x₀).card = cost 17 4 2 :=
  ⟨0, attain 4 (by norm_num) 2 0 {0, 2} (by bad_mem) (by decide)⟩

theorem attained_8_1 : ∃ x₀ : ℝ, (badShifts 17 8 1 x₀).card = cost 17 8 1 :=
  ⟨0, attain 8 (by norm_num) 1 0 {0} (by bad_mem) (by decide)⟩

theorem attained_8_2 : ∃ x₀ : ℝ, (badShifts 17 8 2 x₀).card = cost 17 8 2 :=
  ⟨0, attain 8 (by norm_num) 2 0 {0, 4} (by bad_mem) (by decide)⟩

theorem attained_8_4 : ∃ x₀ : ℝ, (badShifts 17 8 4 x₀).card = cost 17 8 4 :=
  ⟨0, attain 8 (by norm_num) 4 0 {0, 2, 4, 6} (by bad_mem) (by decide)⟩

theorem attained_16_1 : ∃ x₀ : ℝ, (badShifts 17 16 1 x₀).card = cost 17 16 1 :=
  ⟨-1 / 32, attain 16 (by norm_num) 1 (-1 / 32) {0, 1} (by bad_mem) (by decide)⟩

theorem attained_16_2 : ∃ x₀ : ℝ, (badShifts 17 16 2 x₀).card = cost 17 16 2 :=
  ⟨0, attain 16 (by norm_num) 2 0 {0, 8} (by bad_mem) (by decide)⟩

theorem attained_16_4 : ∃ x₀ : ℝ, (badShifts 17 16 4 x₀).card = cost 17 16 4 :=
  ⟨0, attain 16 (by norm_num) 4 0 {0, 4, 8, 12} (by bad_mem) (by decide)⟩

theorem attained_16_8 : ∃ x₀ : ℝ, (badShifts 17 16 8 x₀).card = cost 17 16 8 :=
  ⟨0, attain 16 (by norm_num) 8 0 {0, 2, 4, 6, 8, 10, 12, 14} (by bad_mem) (by decide)⟩

theorem attained_17_1 : ∃ x₀ : ℝ, (badShifts 17 17 1 x₀).card = cost 17 17 1 :=
  ⟨-1 / 34, attain 17 (by norm_num) 1 (-1 / 34) {0, 1} (by bad_mem) (by decide)⟩

end LRC16

#print axioms LRC16.cost_16
#print axioms LRC16.cost_17
#print axioms LRC16.attained_16_1
