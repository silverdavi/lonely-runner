import Mathlib
import WeightedShift
import CostTable

/-!
# Lemma 2(a) (REPORT Part II §1)

Assume (H) (`LRCUpTo 15`). Sixteen positive integers, not all even, at least fourteen of
them divisible by 4: then some real `t` has `‖t u i‖ ≥ 1/17` for all `i`.

This is Lemma 1 with `d = 4` and the cost table (`cost_4`). Lemma 2(b) (`d = 8`, thirteen
coordinates divisible by 8) is not formalised.
-/

namespace LRC16

theorem lemma2a (hH : LRCUpTo 15) (u : Fin 16 → ℕ) (hpos : ∀ i, 0 < u i)
    (hodd : ∃ i, ¬ 2 ∣ u i)
    (h14 : 14 ≤ (Finset.univ.filter fun i => 4 ∣ u i).card) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 17 ≤ nd (t * u i) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hodd
  have hi₀4 : ¬ 4 ∣ u i₀ := by omega
  apply lemma1 hH u hpos 4 (by norm_num) ⟨i₀, hi₀4⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin 16), E = Finset.univ.filter fun i => ¬ 4 ∣ u i := ⟨_, rfl⟩
  rw [← hE]
  have hEcard : E.card ≤ 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16)))
      (fun i : Fin 16 => 4 ∣ u i)
    rw [← hE, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hmem : i₀ ∈ E := by rw [hE]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀4⟩
  rw [← Finset.add_sum_erase E _ hmem]
  have hc0 : cost 17 4 (u i₀) = 1 := (cost_4 _).1 (by omega)
  have hle : ∀ i ∈ E.erase i₀, cost 17 4 (u i) ≤ 2 := by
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

end LRC16

#print axioms LRC16.lemma2a
