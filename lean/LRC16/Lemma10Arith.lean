import Mathlib
import WeightedShift

/-!
# Lemma 10: the arithmetic core, and Lemma 10 given Lemma 11

Arithmetic window reduction for `K = 16` tight orbits (`Q ≥ 257`, Lemma 10).

The proof of Lemma 10 chooses `r = ⌈16 n Q / 272⌉ = ⌈n Q / 17⌉` and uses
`ρ = 272 r - 16 n Q ∈ [0, 256]`, hence `ρ < Q` for `Q ≥ 257`, hence
`n/17 ≤ r/Q < n/17 + 1/272`.

Proved here (no `sorry`):

* `lemma10_core`, `lemma10_window`, `lemma10_window_rat`: that step, for every integer
  `n` and every integer `Q ≥ 257`;
* `ceil_eq`: the `r` used is the paper's ceiling;
* `window_256_iff`, `lemma10_core_fails_256`: the step fails at `Q = 256`, exactly for `n = 1`
  among `1 ≤ n ≤ 16`;
* `lemma10_easy`: the first case of Lemma 10 (`t = 1/17`);
* `lemma10_of_residues`: the second case of Lemma 10, given the `s, n` that Lemma 11
  provides;
* `lemma10`: Lemma 10, with Lemma 11 as a hypothesis (`Lemma11`).

Not proved here: Lemma 11 itself (the polynomial-method statement, ST Prop. 4.1).
-/

namespace LRC16

/-- `(m + 16) / 17` (integer division) is `⌈16 m / 272⌉ = ⌈m / 17⌉`. -/
theorem ceil_eq (m : ℤ) : ⌈(16 * (m : ℚ)) / 272⌉ = (m + 16) / 17 := by
  rw [Int.ceil_eq_iff]
  have h1 : (m + 16) / 17 * 17 ≤ m + 16 := Int.ediv_mul_le _ (by norm_num)
  have h2 : m + 16 < ((m + 16) / 17 + 1) * 17 := Int.lt_ediv_add_one_mul_self _ (by norm_num)
  have h1' : (((m + 16) / 17 : ℤ) : ℚ) * 17 ≤ m + 16 := by exact_mod_cast h1
  have h2' : m ≤ (m + 16) / 17 * 17 := by omega
  have h2'' : (m : ℚ) ≤ (((m + 16) / 17 : ℤ) : ℚ) * 17 := by exact_mod_cast h2'
  constructor <;> linarith

/-- **Arithmetic core of Lemma 10.** For integers `n` and `Q ≥ 257`, with
`r = ⌈n Q / 17⌉`: `0 ≤ 272 r - 16 n Q ≤ 256 < Q`. -/
theorem lemma10_core (Q n : ℤ) (hQ : 257 ≤ Q) :
    0 ≤ 272 * ((n * Q + 16) / 17) - 16 * n * Q ∧
      272 * ((n * Q + 16) / 17) - 16 * n * Q ≤ 256 ∧ 256 < Q := by
  have e : 16 * n * Q = 16 * (n * Q) := by ring
  rw [e]
  generalize n * Q = m
  omega

/-- The consequence used in the proof: `16 n Q ≤ 272 r < (16 n + 1) Q`. -/
theorem lemma10_window (Q n : ℤ) (hQ : 257 ≤ Q) :
    16 * n * Q ≤ 272 * ((n * Q + 16) / 17) ∧
      272 * ((n * Q + 16) / 17) < (16 * n + 1) * Q := by
  obtain ⟨h1, h2, h3⟩ := lemma10_core Q n hQ
  constructor
  · linarith
  · nlinarith

/-- The same, as `n/17 ≤ r/Q < n/17 + 1/272`. -/
theorem lemma10_window_rat (Q n : ℤ) (hQ : 257 ≤ Q) :
    (n : ℚ) / 17 ≤ (((n * Q + 16) / 17 : ℤ) : ℚ) / Q ∧
      (((n * Q + 16) / 17 : ℤ) : ℚ) / Q < (n : ℚ) / 17 + 1 / 272 := by
  obtain ⟨h1, h2⟩ := lemma10_window Q n hQ
  have hQ' : (0 : ℚ) < Q := by exact_mod_cast (by omega : (0 : ℤ) < Q)
  have h1' : 16 * (n : ℚ) * Q ≤ 272 * (((n * Q + 16) / 17 : ℤ) : ℚ) := by exact_mod_cast h1
  have h2' : 272 * (((n * Q + 16) / 17 : ℤ) : ℚ) < (16 * (n : ℚ) + 1) * Q := by
    exact_mod_cast h2
  constructor
  · rw [le_div_iff₀ hQ']; linarith
  · rw [div_lt_iff₀ hQ']; linarith

/-- At `Q = 256` the choice `r = ⌈n Q / 17⌉` gives `ρ = 256 = Q` for `n = 1`:
the inequality `ρ < Q` fails. -/
theorem lemma10_core_fails_256 :
    272 * (((1 : ℤ) * 256 + 16) / 17) - 16 * 1 * 256 = 256 := by decide

/-- **Failure at `Q = 256`.** For `1 ≤ n ≤ 16` there is an integer `r` with
`16 n Q ≤ 272 r < (16 n + 1) Q` (that is `n/17 ≤ r/Q < n/17 + 1/272`) at `Q = 256`
if and only if `n ≠ 1`. So no choice of `r` works for `n = 1`. -/
theorem window_256_iff (n : ℤ) (hn1 : 1 ≤ n) (hn : n ≤ 16) :
    (∃ r : ℤ, 16 * n * 256 ≤ 272 * r ∧ 272 * r < (16 * n + 1) * 256) ↔ n ≠ 1 := by
  constructor
  · rintro ⟨r, h1, h2⟩ rfl
    omega
  · intro h
    exact ⟨(256 * n + 16) / 17, by omega, by omega⟩

/-- If `x = m + y` with `m` an integer and `δ ≤ y ≤ 1 - δ`, then `‖x‖ ≥ δ`. -/
theorem le_nd_of_mem (δ : ℝ) (m : ℤ) (y : ℝ) (h1 : δ ≤ y) (h2 : y ≤ 1 - δ) :
    δ ≤ nd (m + y) := by
  rw [le_nd_iff]
  intro z
  rcases le_or_gt (z - m) 0 with h | h
  · have : ((z - m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast at this
    exact le_abs.mpr (Or.inl (by linarith))
  · have : (1 : ℝ) ≤ ((z - m : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    exact le_abs.mpr (Or.inr (by linarith))

/-- **Lemma 10, first case.** If no `x i` is divisible by 17 then `t = 1/17` works. -/
theorem lemma10_easy (x : ℤ) (hx : ¬ (17 : ℤ) ∣ x) : (1 : ℝ) / 17 ≤ nd ((1 : ℝ) / 17 * x) := by
  have h0 : 0 ≤ x % 17 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 17 < 17 := Int.emod_lt_of_pos _ (by norm_num)
  have h2 : x % 17 ≠ 0 := fun h => hx (Int.dvd_of_emod_eq_zero h)
  have hx' : x = 17 * (x / 17) + x % 17 := (Int.mul_ediv_add_emod x 17).symm
  have e : (1 : ℝ) / 17 * x = ((x / 17 : ℤ) : ℝ) + ((x % 17 : ℤ) : ℝ) / 17 := by
    have : (x : ℝ) = 17 * ((x / 17 : ℤ) : ℝ) + ((x % 17 : ℤ) : ℝ) := by exact_mod_cast hx'
    rw [this]; ring
  rw [e]
  have h3 : (1 : ℝ) ≤ ((x % 17 : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ x % 17)
  have h4 : ((x % 17 : ℤ) : ℝ) ≤ 16 := by exact_mod_cast (by omega : x % 17 ≤ 16)
  apply le_nd_of_mem <;> linarith

/-- **Lemma 10, second case, given the output of Lemma 11.** Let `Q ≥ 257`, let `x i`
(`1 ≤ i ≤ 16`) be integers with `x i ≡ i (mod Q)`, and let `s, n` be integers such that
`(s x_i + n i) mod 17 ∈ {1, …, 15}` for all `i`. Then the time
`t = s/17 + r/Q = k / (17 Q)`, `k = s Q + 17 r`, `r = ⌈n Q / 17⌉`, has
`‖t x i‖ ≥ 1/17` for all `i`. (Neither primality of `Q` nor `gcd(Q, 17) = 1` is used.) -/
theorem lemma10_of_residues (Q : ℤ) (hQ : 257 ≤ Q) (x : ℤ → ℤ)
    (hx : ∀ i, 1 ≤ i → i ≤ 16 → x i ≡ i [ZMOD Q]) (s n : ℤ)
    (hC : ∀ i, 1 ≤ i → i ≤ 16 →
      1 ≤ (s * x i + n * i) % 17 ∧ (s * x i + n * i) % 17 ≤ 15) :
    ∃ k : ℤ, ∀ i, 1 ≤ i → i ≤ 16 → (1 : ℝ) / 17 ≤ nd ((k : ℝ) / (17 * Q) * x i) := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (n * Q + 16) / 17 := ⟨_, rfl⟩
  obtain ⟨hρ0, hρ1, -⟩ := lemma10_core Q n hQ
  rw [← hr] at hρ0 hρ1
  refine ⟨s * Q + 17 * r, fun i hi1 hi16 => ?_⟩
  obtain ⟨a, ha⟩ := (hx i hi1 hi16).symm.dvd
  obtain ⟨hc1, hc15⟩ := hC i hi1 hi16
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (s * x i + n * i) % 17 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = (s * x i + n * i) / 17 := ⟨_, rfl⟩
  rw [← hc] at hc1 hc15
  have hdiv : s * x i + n * i = 17 * q + c := by
    rw [hq, hc]; exact (Int.mul_ediv_add_emod _ 17).symm
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ρ = 272 * r - 16 * n * Q := ⟨_, rfl⟩
  rw [← hρ] at hρ0 hρ1
  have hxi : x i = i + Q * a := by linarith
  have hQpos : (0 : ℤ) < Q := by omega
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  -- the fractional part
  have hiρ0 : 0 ≤ i * ρ := mul_nonneg (by omega) hρ0
  have hiρ1 : i * ρ ≤ 16 * Q := by nlinarith
  have hiρ0R : (0 : ℝ) ≤ (i : ℝ) * ρ := by exact_mod_cast hiρ0
  have hiρ1R : (i : ℝ) * ρ ≤ 16 * Q := by exact_mod_cast hiρ1
  have hf0 : (0 : ℝ) ≤ (i : ℝ) * ρ / (272 * Q) := by positivity
  have hf1 : (i : ℝ) * ρ / (272 * Q) ≤ 1 / 17 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hcR : (c : ℝ) = s * (i + Q * a) + n * i - 17 * q := by
    have : ((s * x i + n * i : ℤ) : ℝ) = ((17 * q + c : ℤ) : ℝ) := by rw [hdiv]
    rw [hxi] at this; push_cast at this; linarith
  have hρR : (ρ : ℝ) = 272 * r - 16 * n * Q := by rw [hρ]; push_cast; ring
  have e : ((s * Q + 17 * r : ℤ) : ℝ) / (17 * Q) * x i
      = ((q + r * a : ℤ) : ℝ) + ((c : ℝ) / 17 + (i : ℝ) * ρ / (272 * Q)) := by
    rw [hcR, hρR, hxi]; push_cast; field_simp; ring
  rw [e]
  have hc1R : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hc15R : (c : ℝ) ≤ 15 := by exact_mod_cast hc15
  apply le_nd_of_mem <;> linarith

/-- Lemma 11 (ST Proposition 4.1 for `k + 1 = 17`), restated with integers: if the vector
`(x_1, …, x_16)` is non-zero modulo 17 and has a coordinate divisible by 17, there are
`s, n` with `(s x_i + n i) mod 17 ∈ {1, …, 15}` for every `i`. **This statement is not
proved in this development**; it is only used as a hypothesis of `lemma10`. -/
def Lemma11 : Prop :=
  ∀ x : ℤ → ℤ, (∃ i, 1 ≤ i ∧ i ≤ 16 ∧ ¬ (17 : ℤ) ∣ x i) →
    (∃ i, 1 ≤ i ∧ i ≤ 16 ∧ (17 : ℤ) ∣ x i) →
    ∃ s n : ℤ, ∀ i, 1 ≤ i → i ≤ 16 →
      1 ≤ (s * x i + n * i) % 17 ∧ (s * x i + n * i) % 17 ≤ 15

/-- **Lemma 10, assuming Lemma 11.** Let `Q ≥ 257` be an integer and `x i ≡ i (mod Q)` for
`1 ≤ i ≤ 16`. If not all `x i` are divisible by 17, there is `t = k / (17 Q)` with
`‖t x i‖ ≥ 1/17` for all `i`. -/
theorem lemma10 (h11 : Lemma11) (Q : ℤ) (hQ : 257 ≤ Q) (x : ℤ → ℤ)
    (hx : ∀ i, 1 ≤ i → i ≤ 16 → x i ≡ i [ZMOD Q])
    (hnz : ∃ i, 1 ≤ i ∧ i ≤ 16 ∧ ¬ (17 : ℤ) ∣ x i) :
    ∃ k : ℤ, ∀ i, 1 ≤ i → i ≤ 16 → (1 : ℝ) / 17 ≤ nd ((k : ℝ) / (17 * Q) * x i) := by
  by_cases hz : ∃ i, 1 ≤ i ∧ i ≤ 16 ∧ (17 : ℤ) ∣ x i
  · obtain ⟨s, n, hC⟩ := h11 x hnz hz
    exact lemma10_of_residues Q hQ x hx s n hC
  · refine ⟨Q, fun i hi1 hi16 => ?_⟩
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
    have e : (Q : ℝ) / (17 * Q) * x i = (1 : ℝ) / 17 * x i := by field_simp
    rw [e]
    exact lemma10_easy (x i) fun h => hz ⟨i, hi1, hi16, h⟩

end LRC16

#print axioms LRC16.lemma10_core
#print axioms LRC16.window_256_iff
#print axioms LRC16.lemma10_of_residues
#print axioms LRC16.lemma10
