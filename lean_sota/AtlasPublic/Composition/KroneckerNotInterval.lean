module

public import Mathlib

/-!
# H6a-156 (non-interval clause): a Kronecker product is never a dilated interval

Source: `campaigns/compositional_lrc/unit6_obstructions_tensor/REPORT.md`, Theorem U6.1B(1)
(Bertrand non-interval obstruction): for `n ≥ 1`, `d ≥ 1` there are no finite sets
`A, B ⊂ ℤ_{≥1}` with `|A|, |B| ≥ 2` and `A · B = d · [n]`.

Only this clause of the record is formalized; the closed form `L(A_m · B_r)`, the `n_eff`
multiplicativity, the chain-count criterion and the dual families are not.
-/

@[expose] public section

namespace Atlas.Composition

/-- Theorem U6.1B(1): `A · B ≠ d · [n]` for sets of positive integers with at least two
elements each (for every `d` and `n`, including the degenerate values `0`). -/
theorem kronecker_ne_dilated_interval (A B : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) (d n : ℕ) :
    Finset.image₂ (fun a b => a * b) A B ≠ (Finset.Icc 1 n).image (fun m => d * m) := by
  intro heq
  have hP : ∀ a ∈ A, ∀ b ∈ B, ∃ m, 1 ≤ m ∧ m ≤ n ∧ d * m = a * b := by
    intro a ha b hb
    have : a * b ∈ Finset.image₂ (fun a b => a * b) A B := Finset.mem_image₂_of_mem ha hb
    rw [heq] at this
    obtain ⟨m, hm, e⟩ := Finset.mem_image.mp this
    exact ⟨m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, e⟩
  have hQ : ∀ m, 1 ≤ m → m ≤ n → ∃ a ∈ A, ∃ b ∈ B, a * b = d * m := by
    intro m h1 h2
    have : d * m ∈ (Finset.Icc 1 n).image (fun m => d * m) :=
      Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    rw [← heq] at this
    exact Finset.mem_image₂.mp this
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  set a₁ := A.min' hAne with ha₁
  set b₁ := B.min' hBne with hb₁
  have ha₁A : a₁ ∈ A := Finset.min'_mem _ _
  have hb₁B : b₁ ∈ B := Finset.min'_mem _ _
  have ha₁pos := hA a₁ ha₁A
  have hb₁pos := hB b₁ hb₁B
  -- `d = a₁ b₁`
  obtain ⟨m₀, hm₀1, hm₀n, em₀⟩ := hP a₁ ha₁A b₁ hb₁B
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      have : 0 < a₁ * b₁ := Nat.mul_pos ha₁pos hb₁pos
      omega
    · exact h
  have hn1 : 1 ≤ n := le_trans hm₀1 hm₀n
  have hd : d = a₁ * b₁ := by
    obtain ⟨a, ha, b, hb, e⟩ := hQ 1 le_rfl hn1
    have h1 : a₁ ≤ a := Finset.min'_le _ _ ha
    have h2 : b₁ ≤ b := Finset.min'_le _ _ hb
    have h3 : a₁ * b₁ ≤ a * b := Nat.mul_le_mul h1 h2
    have h4 : d * 1 ≤ d * m₀ := Nat.mul_le_mul_left _ hm₀1
    omega
  -- every element of `A` is a multiple of `a₁`, every element of `B` a multiple of `b₁`
  have hAdiv : ∀ a ∈ A, ∃ m, 1 ≤ m ∧ a = a₁ * m := by
    intro a ha
    obtain ⟨m, hm1, -, e⟩ := hP a ha b₁ hb₁B
    refine ⟨m, hm1, ?_⟩
    have : a * b₁ = a₁ * m * b₁ := by rw [← e, hd]; ring
    exact Nat.eq_of_mul_eq_mul_right hb₁pos this
  have hBdiv : ∀ b ∈ B, ∃ m, 1 ≤ m ∧ b = b₁ * m := by
    intro b hb
    obtain ⟨m, hm1, -, e⟩ := hP a₁ ha₁A b hb
    refine ⟨m, hm1, ?_⟩
    have : a₁ * b = a₁ * (b₁ * m) := by rw [← e, hd]; ring
    exact Nat.eq_of_mul_eq_mul_left ha₁pos this
  -- products of cofactors stay below `n`
  have hprod : ∀ m₁ m₂, a₁ * m₁ ∈ A → b₁ * m₂ ∈ B → m₁ * m₂ ≤ n := by
    intro m₁ m₂ h1 h2
    obtain ⟨m, -, hmn, e⟩ := hP _ h1 _ h2
    have : a₁ * b₁ * m = a₁ * b₁ * (m₁ * m₂) := by
      calc a₁ * b₁ * m = d * m := by rw [hd]
        _ = a₁ * m₁ * (b₁ * m₂) := e
        _ = a₁ * b₁ * (m₁ * m₂) := by ring
    have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha₁pos hb₁pos) this
    omega
  -- cofactors at least two
  obtain ⟨a, ha, hane⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a₁
  obtain ⟨b, hb, hbne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) b₁
  obtain ⟨ma, hma1, rfl⟩ := hAdiv a ha
  obtain ⟨mb, hmb1, rfl⟩ := hBdiv b hb
  have hma2 : 2 ≤ ma := by
    rcases Nat.lt_or_ge ma 2 with h | h
    · exfalso; apply hane
      have : ma = 1 := by omega
      rw [this, mul_one]
    · exact h
  have hmb2 : 2 ≤ mb := by
    rcases Nat.lt_or_ge mb 2 with h | h
    · exfalso; apply hbne
      have : mb = 1 := by omega
      rw [this, mul_one]
    · exact h
  have hn4 : 4 ≤ n := by
    have := hprod ma mb ha hb
    nlinarith
  -- Bertrand prime in `(n/2, n]`
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  have h2p : n < 2 * p := by omega
  obtain ⟨a', ha', b', hb', e⟩ := hQ p hp.one_lt.le hpn
  obtain ⟨m₁, hm₁, rfl⟩ := hAdiv a' ha'
  obtain ⟨m₂, hm₂, rfl⟩ := hBdiv b' hb'
  have hpm : p = m₁ * m₂ := by
    have : a₁ * b₁ * p = a₁ * b₁ * (m₁ * m₂) := by
      calc a₁ * b₁ * p = d * p := by rw [hd]
        _ = a₁ * m₁ * (b₁ * m₂) := e.symm
        _ = a₁ * b₁ * (m₁ * m₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha₁pos hb₁pos) this
  rcases hp.eq_one_or_self_of_dvd m₁ ⟨m₂, hpm⟩ with h | h
  · -- `m₂ = p`
    have hm2p : m₂ = p := by rw [hpm, h, one_mul]
    have := hprod ma m₂ ha hb'
    rw [hm2p] at this
    nlinarith
  · have := hprod m₁ mb ha' hb
    rw [h] at this
    nlinarith

end Atlas.Composition

#print axioms Atlas.Composition.kronecker_ne_dilated_interval
