import Mathlib
import WeightedShift
import CostTable

/-!
# K = 17 (eighteen runners): Lemma 1, the cost table and Lemma 2(a), (c)

Instantiates the general weighted-shift framework of `WeightedShift.lean` at `K = 17` (`N = 18`).

This file reuses the general statements of `LRC/lean/LRC16/WeightedShift.lean`
(`LRC16.nd`, `LRC16.cost`, `LRC16.weighted_shift`, `LRC16.LRCUpTo`), which are already
stated for an arbitrary number of speeds and an arbitrary `N`, and instantiates them at
seventeen speeds and `N = 18`.

* `lemma1_of_t0`, `lemma1`: Lemma 1 for seventeen positive integers, bound `1/18`, under
  `LRCUpTo 16` (the hypothesis (H17); it is a hypothesis, not proved; LRC(16) is open).
* `cost_2`, `cost_3`, `cost_4`, `cost_8`, `cost_9`, `cost_16`, `cost_18`: rows of the cost
  table for `N = 18`.
* `lemma2a`: not all even and at least fifteen coordinates divisible by 4.
* `lemma2c`: not all divisible by 3 and at least fifteen coordinates divisible by 3.
-/

namespace LRC17
open LRC16

theorem lemma1_of_t0 (u : Fin 17 → ℕ) (_hpos : ∀ i, 0 < u i) (d : ℕ) (hd : 2 ≤ d)
    (_hE : ∃ i, ¬ d ∣ u i)
    (hcost : ∑ i with ¬ d ∣ u i, cost 18 d (u i) < d)
    (t₀ : ℝ) (H : ∀ i, d ∣ u i → (1 : ℝ) / 18 ≤ nd (t₀ * u i)) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 18 ≤ nd (t * u i) := by
  have hsum : ∑ i with ¬ (d : ℤ) ∣ ((u i : ℕ) : ℤ), cost 18 d ((u i : ℕ) : ℤ) < d := by
    simpa only [Int.natCast_dvd_natCast] using hcost
  obtain ⟨j, -, hj⟩ := weighted_shift 18 (by norm_num) d (by omega) (fun i => (u i : ℤ)) t₀
    (fun i hi => by
      have := H i (Int.natCast_dvd_natCast.mp hi)
      simpa using this) hsum
  exact ⟨t₀ + (j : ℝ) / d, fun i => by simpa using hj i⟩

/-- **Lemma 1 (weighted shift, seventeen speeds).** Assume `LRCUpTo 16`. Seventeen positive
integers, `d ≥ 2`, `E = {i : d ∤ u i}` non-empty, `∑_{i ∈ E} g_i ⌈2d / (18 g_i)⌉ < d`.
Then some real `t` has `‖t u i‖ ≥ 1/18` for all `i`. -/
theorem lemma1 (hH : LRCUpTo 16) (u : Fin 17 → ℕ) (hpos : ∀ i, 0 < u i) (d : ℕ)
    (hd : 2 ≤ d) (hE : ∃ i, ¬ d ∣ u i)
    (hcost : ∑ i with ¬ d ∣ u i, cost 18 d (u i) < d) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 18 ≤ nd (t * u i) := by
  classical
  let F : Finset (Fin 17) := Finset.univ.filter fun i => d ∣ u i
  let S : Finset ℕ := F.image u
  have hF : F.card ≤ 16 := by
    obtain ⟨i₀, hi₀⟩ := hE
    have hss : F ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
        have : i₀ ∈ F := h ▸ Finset.mem_univ i₀
        exact hi₀ (Finset.mem_filter.mp this).2⟩
    have := Finset.card_lt_card hss
    simp at this
    omega
  have hS : S.card ≤ 16 := Finset.card_image_le.trans hF
  have ht₀ : ∃ t₀ : ℝ, ∀ i, d ∣ u i → (1 : ℝ) / 18 ≤ nd (t₀ * u i) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos'
    · refine ⟨0, fun i hi => ?_⟩
      have : u i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    · obtain ⟨t₀, ht₀⟩ := hH S.card hpos' hS S (fun s hs => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
        exact hpos i) rfl
      refine ⟨t₀, fun i hi => ?_⟩
      have hmem : u i ∈ S :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      refine le_trans ?_ (ht₀ (u i) hmem)
      have h1 : ((S.card : ℝ) + 1) ≤ 18 := by
        have : (S.card : ℝ) ≤ 16 := by exact_mod_cast hS
        linarith
      have h2 : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
      exact one_div_le_one_div_of_le h2 h1
  obtain ⟨t₀, H⟩ := ht₀
  exact lemma1_of_t0 u hpos d hd hE hcost t₀ H

/-! ## Cost table for `N = 18` -/

theorem cost_2 (u : ℤ) (h : u % 2 = 1) : cost 18 2 u = 1 := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (2 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 2 := by omega
  interval_cases r <;> first | omega | decide

theorem cost_3 (u : ℤ) (h : u % 3 ≠ 0) : cost 18 3 u = 1 := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (3 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 3 := by omega
  interval_cases r <;> first | omega | decide

theorem cost_4 (u : ℤ) :
    (u % 2 = 1 → cost 18 4 u = 1) ∧ (u % 4 = 2 → cost 18 4 u = 2) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (4 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 4 := by omega
  interval_cases r <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | omega | decide

theorem cost_8 (u : ℤ) :
    (u % 2 = 1 → cost 18 8 u = 1) ∧ (u % 4 = 2 → cost 18 8 u = 2) ∧
      (u % 8 = 4 → cost 18 8 u = 4) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (8 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 8 := by omega
  interval_cases r <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first | omega | decide

/-- `d = 9`: a speed prime to 3 costs 1 (the bad arc has length exactly 1/9); a speed
`≡ 3, 6 (mod 9)` costs 3. -/
theorem cost_9 (u : ℤ) :
    (u % 3 ≠ 0 → cost 18 9 u = 1) ∧ (u % 3 = 0 → u % 9 ≠ 0 → cost 18 9 u = 3) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (9 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 9 := by omega
  interval_cases r <;> refine ⟨fun h => ?_, fun h h' => ?_⟩ <;> first | omega | decide

theorem cost_16 (u : ℤ) :
    (u % 2 = 1 → cost 18 16 u = 2) ∧ (u % 4 = 2 → cost 18 16 u = 2) ∧
      (u % 8 = 4 → cost 18 16 u = 4) ∧ (u % 16 = 8 → cost 18 16 u = 8) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (16 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 16 := by omega
  interval_cases r <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first | omega | decide

/-- `d = 18`: a unit costs 2; gcd 2 costs 2; gcd 3 costs 3; gcd 6 costs 6; `≡ 9` costs 9. -/
theorem cost_18 (u : ℤ) :
    (u % 2 = 1 → u % 3 ≠ 0 → cost 18 18 u = 2) ∧ (u % 2 = 0 → u % 3 ≠ 0 → cost 18 18 u = 2) ∧
      (u % 2 = 1 → u % 3 = 0 → u % 9 ≠ 0 → cost 18 18 u = 3) ∧
      (u % 6 = 0 → u % 18 ≠ 0 → cost 18 18 u = 6) ∧ (u % 18 = 9 → cost 18 18 u = 9) := by
  rw [← cost_emod]
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = u % (18 : ℕ) := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨h0, h1⟩ : 0 ≤ r ∧ r < 18 := by omega
  interval_cases r <;>
    refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' h'' => ?_, fun h h' => ?_, fun h => ?_⟩ <;>
    first | omega | decide

/-! ## Lemma 2 -/

/-- **Lemma 2(a), K = 17.** Not all even, at least fifteen coordinates divisible by 4. -/
theorem lemma2a (hH : LRCUpTo 16) (u : Fin 17 → ℕ) (hpos : ∀ i, 0 < u i)
    (hodd : ∃ i, ¬ 2 ∣ u i)
    (h15 : 15 ≤ (Finset.univ.filter fun i => 4 ∣ u i).card) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 18 ≤ nd (t * u i) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hodd
  have hi₀4 : ¬ 4 ∣ u i₀ := by omega
  apply lemma1 hH u hpos 4 (by norm_num) ⟨i₀, hi₀4⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin 17), E = Finset.univ.filter fun i => ¬ 4 ∣ u i := ⟨_, rfl⟩
  rw [← hE]
  have hEcard : E.card ≤ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 17)))
      (fun i : Fin 17 => 4 ∣ u i)
    rw [← hE, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hmem : i₀ ∈ E := by rw [hE]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀4⟩
  rw [← Finset.add_sum_erase E _ hmem]
  have hc0 : cost 18 4 (u i₀) = 1 := (cost_4 _).1 (by omega)
  have hle : ∀ i ∈ E.erase i₀, cost 18 4 (u i) ≤ 2 := by
    intro i hi
    have h4 : ¬ 4 ∣ u i := by
      have := Finset.mem_of_mem_erase hi
      rw [hE] at this
      exact (Finset.mem_filter.mp this).2
    rcases (by omega : ((u i : ℕ) : ℤ) % 2 = 1 ∨ ((u i : ℕ) : ℤ) % 4 = 2) with h | h
    · rw [(cost_4 _).1 h]; norm_num
    · rw [(cost_4 _).2 h]
  have hsum := Finset.sum_le_card_nsmul (E.erase i₀) _ 2 hle
  rw [Finset.card_erase_of_mem hmem, smul_eq_mul] at hsum
  omega

/-- **Lemma 2(c), K = 17.** Not all divisible by 3, at least fifteen coordinates divisible by 3. -/
theorem lemma2c (hH : LRCUpTo 16) (u : Fin 17 → ℕ) (hpos : ∀ i, 0 < u i)
    (hnot : ∃ i, ¬ 3 ∣ u i)
    (h15 : 15 ≤ (Finset.univ.filter fun i => 3 ∣ u i).card) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 18 ≤ nd (t * u i) := by
  classical
  apply lemma1 hH u hpos 3 (by norm_num) hnot
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin 17), E = Finset.univ.filter fun i => ¬ 3 ∣ u i := ⟨_, rfl⟩
  rw [← hE]
  have hEcard : E.card ≤ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 17)))
      (fun i : Fin 17 => 3 ∣ u i)
    rw [← hE, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hle : ∀ i ∈ E, cost 18 3 (u i) ≤ 1 := by
    intro i hi
    have h3 : ¬ 3 ∣ u i := by rw [hE] at hi; exact (Finset.mem_filter.mp hi).2
    rw [cost_3 _ (by omega)]
  have hsum := Finset.sum_le_card_nsmul E _ 1 hle
  rw [smul_eq_mul] at hsum
  omega

end LRC17

#print axioms LRC17.lemma1
#print axioms LRC17.lemma2a
#print axioms LRC17.lemma2c
#print axioms LRC17.cost_9
#print axioms LRC17.cost_18
