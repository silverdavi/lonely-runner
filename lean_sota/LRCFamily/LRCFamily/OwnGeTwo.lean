import LRCFamily.OwnRows

/-!
# Theorem 4 of `OWN_DIVISOR_FORMULA.md`: `own(j) ≥ 2` for every row

For `q = 2k+1` prime, `k ≥ 2`, and every row `1 ≤ j ≤ k`, the signed columns `±1` and `±2`
each contain a unit clock private to row `j` (`one_two_mem_ownSet`); so `own(j) ≥ 2`
(`own_ge_two`).

Witnesses (in the notation of Theorem 1, clock `l ≡ y / j mod q²`):
* `2j > k`: `y = q - j` and `y = q - 2j`, with `i₀ = q - 2j` (covers `j = k`, where these are
  `y = k+1` and `y = 1`);
* `2j ≤ k`: `y = q + j` and `y = q + 2j`; `i₀ = q - 3j` if `3j > k`, and if `3j ≤ k` condition
  (c) holds for every `i ≤ k`.
The column of `y = q ± m j` is `± m`. This replaces Lemma 6 of the paper (inclusion–exclusion
for `k ≥ 1000` plus a computation for `k ≤ 1500`) by a uniform argument.
-/

open Finset

namespace LRC
namespace Own

section
variable {k j : ℕ}

theorem cls_small {m : ℕ} (hmk : m ≤ k) : cls (2 * k + 1) m = m := by
  unfold cls; rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A witness `y ∈ YJ k j` with `y ≡ ± m j (mod q)` puts column `m` in `ownSet k j`. -/
theorem col_of_witness (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {y m : ℕ} (hy : y ∈ YJ k j) (hmk : m ≤ k)
    (h : (2 * (k : ℤ) + 1) ∣ (y : ℤ) - m * j ∨ (2 * (k : ℤ) + 1) ∣ (y : ℤ) + m * j) :
    m ∈ ownSet k j := by
  obtain ⟨l, hlQ, hd⟩ := exists_clock hq hj1 hjk y
  have hp := (private_iff hk hq hj1 hjk l).2 ⟨y, hy, Or.inl hd⟩
  simp only [ownSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  refine ⟨l, ⟨hlQ, hp⟩, ?_⟩
  have hd' : (2 * (k : ℤ) + 1) ∣ (j : ℤ) * l - y := (dvd_pow_self _ two_ne_zero).trans hd
  rw [← cls_small hmk]
  rcases h with h | h
  · apply cls_congr
    have h1 : (2 * (k : ℤ) + 1) ∣ (j : ℤ) * ((l : ℤ) - m) := by
      rw [show (j : ℤ) * ((l : ℤ) - m) = ((j : ℤ) * l - y) + ((y : ℤ) - m * j) by ring]
      exact dvd_add hd' h
    rcases (int_q_prime hq).dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 (int_q_not_dvd hj1 hjk)
    · exact_mod_cast h2
  · apply cls_neg (by omega)
    have h1 : (2 * (k : ℤ) + 1) ∣ (j : ℤ) * ((l : ℤ) + m) := by
      rw [show (j : ℤ) * ((l : ℤ) + m) = ((j : ℤ) * l - y) + ((y : ℤ) + m * j) by ring]
      exact dvd_add hd' h
    rcases (int_q_prime hq).dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 (int_q_not_dvd hj1 hjk)
    · exact_mod_cast h2

/-- Rows `2j > k`: `y = q - m j` (`m = 1, 2`) is private, with `i₀ = q - 2j`. -/
theorem wit_high (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) (h2j : k < 2 * j)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) : 2 * k + 1 - m * j ∈ YJ k j := by
  have hmj : m * j ≤ 2 * j := Nat.mul_le_mul_right j hm2
  have hmj1 : j ≤ m * j := Nat.le_mul_of_pos_left j hm1
  have hcop : Nat.Coprime (2 * k + 1 - m * j) j := by
    apply (Nat.coprime_add_mul_right_left (2 * k + 1 - m * j) j m).1
    rw [Nat.sub_add_cancel (by omega)]
    exact coprime_q hq hj1 hjk
  simp only [YJ, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_, hcop, fun h => by omega, 2 * k + 1 - 2 * j,
    mem_Ioc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
  · intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · refine ⟨m * (2 * k + 1) + 2 * (2 * k + 1) - 2 * m * j, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · have hmjZ : ((m * j : ℕ) : ℤ) ≤ 2 * j := by exact_mod_cast hmj
    have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    have hjkZ : (j : ℤ) ≤ k := by exact_mod_cast hjk
    have hm1Z : (1 : ℤ) ≤ m := by exact_mod_cast hm1
    have : (((2 * k + 1 - 2 * j : ℕ) : ℤ)) * ((2 * k + 1 - m * j : ℕ) : ℤ) + j * (4 * k + 1)
        ≤ (2 * k + 1) ^ 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast at hmjZ ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ j))
        (by linarith : (0 : ℤ) ≤ 2 * k + 1 - 2 * j)]
    exact_mod_cast this

/-- Rows `2j ≤ k`: `y = q + m j` (`m = 1, 2`) is private. -/
theorem wit_low (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (h2j : 2 * j ≤ k)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) : 2 * k + 1 + m * j ∈ YJ k j := by
  have hjk : j ≤ k := by omega
  have hmj : m * j ≤ 2 * j := Nat.mul_le_mul_right j hm2
  have hmj1 : j ≤ m * j := Nat.le_mul_of_pos_left j hm1
  have hcop : Nat.Coprime (2 * k + 1 + m * j) j :=
    (Nat.coprime_add_mul_right_left (2 * k + 1) j m).2 (coprime_q hq hj1 hjk)
  simp only [YJ, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_, hcop, fun _ => by omega, ?_⟩
  · intro h
    have h1 := (Nat.dvd_add_right (dvd_refl (2 * k + 1))).1 h
    have := Nat.le_of_dvd (by omega) h1
    omega
  · by_cases h3 : 3 * j ≤ k
    · -- any `i ≤ k` satisfies the inequality
      obtain ⟨i0, hi0, hdiv⟩ := exists_i0 hj1 hjk hcop
      refine ⟨i0, hi0, hdiv, ?_⟩
      have hi0k := (mem_Ioc.1 hi0).2
      have h1 : i0 * (2 * k + 1 + m * j) ≤ k * (2 * k + 1 + 2 * j) :=
        Nat.mul_le_mul hi0k (by omega)
      have h2 : k * (3 * j) ≤ k * k := Nat.mul_le_mul_left k h3
      nlinarith
    · push Not at h3
      refine ⟨2 * k + 1 - 3 * j, mem_Ioc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
      · refine ⟨3 * (2 * k + 1) + 3 * m * j - m * (2 * k + 1), ?_⟩
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
      · have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj1
        have h3Z : (k : ℤ) + 1 ≤ 3 * j := by exact_mod_cast h3
        have hm1Z : (1 : ℤ) ≤ m := by exact_mod_cast hm1
        have hm2Z : (m : ℤ) ≤ 2 := by exact_mod_cast hm2
        have : (((2 * k + 1 - 3 * j : ℕ) : ℤ)) * ((2 * k + 1 + m * j : ℕ) : ℤ) + j * (4 * k + 1)
            ≤ (2 * k + 1) ^ 2 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          -- j * ((m-1) q - 3 m j - 1) ≤ 0
          have key : ((m : ℤ) - 1) * (2 * k + 1) ≤ 3 * m * j + 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℤ) ≤ j)]
        exact_mod_cast this

/-- **Theorem 4 of `OWN_DIVISOR_FORMULA.md`, with the columns named.** For `q = 2k+1` prime,
`k ≥ 2`, and every row `1 ≤ j ≤ k`: the signed columns `±1` and `±2` both contain a unit clock
that is blocked by row `j` and by no other row of `{1..k}`. -/
theorem one_two_mem_ownSet (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    1 ∈ ownSet k j ∧ 2 ∈ ownSet k j := by
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → m ∈ ownSet k j := by
    intro m hm1 hm2
    have hmj : m * j ≤ 2 * j := Nat.mul_le_mul_right j hm2
    by_cases h2j : 2 * j ≤ k
    · refine col_of_witness hk hq hj1 hjk (wit_low hq hj1 h2j hm1 hm2) (by omega) (Or.inl ?_)
      push_cast; ring_nf; exact dvd_refl _
    · refine col_of_witness hk hq hj1 hjk (wit_high hq hj1 hjk (by omega) hm1 hm2) (by omega)
        (Or.inr ?_)
      rw [Nat.cast_sub (by omega)]
      push_cast; ring_nf; exact dvd_refl _
  exact ⟨key 1 le_rfl (by omega), key 2 (by omega) le_rfl⟩

/-- **Theorem 4 of `OWN_DIVISOR_FORMULA.md`.** `own(j) ≥ 2` for every row `1 ≤ j ≤ k`, for
every prime `q = 2k+1 ≥ 5`. -/
theorem own_ge_two (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    2 ≤ own k j := by
  obtain ⟨h1, h2⟩ := one_two_mem_ownSet hk hq hj1 hjk
  have : ({1, 2} : Finset ℕ) ⊆ ownSet k j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({1, 2} : Finset ℕ).card := by decide
    _ ≤ own k j := Finset.card_le_card this

end

end Own
end LRC
