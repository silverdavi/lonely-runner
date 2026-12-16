module

public import Mathlib
public import Atlas.LonelyRunner.Defs

/-!
# H6a-154: Minkowski-sumset absorption and the tight wreath identity

Source: `campaigns/compositional_lrc/unit5_wreath_monoidal/REPORT.md`
(Theorem 2.2(1) = U5.2(a), pointwise bound; Lemma 1.1 / tight wreath identity).

* `sumset_absorption_pointwise`: for every real `t₀` there is a time `t` with
  `‖t (a + M b)‖ ≥ ‖t₀ b‖ - a / (2 M)` for all `a`, `b`.
* `sumset_absorption`: if `B` clears radius `ρ` and `A ⊆ [0, m]`, then
  `A + M B` clears radius `ρ - m / (2 M)`, i.e. `L(A + M B) ≥ L(B) - max A / (2 M)`.
* `tight_wreath`: `[a] ∪ (a+1)[b] ∪ ((a+1)[b] + [a]) = [(a+1)(b+1) - 1]`.

Items (iii) and (iv) of the record are not formalized here.
-/

@[expose] public section

namespace Atlas.Composition

open LonelyRunner

/-- `‖x + y‖ ≥ ‖x‖ - |y|`. -/
theorem dist1_add_ge (x y : ℝ) : dist1 x - |y| ≤ dist1 (x + y) := by
  have h1 : dist1 x ≤ |x - (round (x + y) : ℤ)| := dist1_le_abs_sub_int x _
  have h2 : |x - (round (x + y) : ℤ)| ≤ |x + y - round (x + y)| + |y| := by
    have := abs_sub (x + y - round (x + y)) y
    calc |x - (round (x + y) : ℤ)| = |(x + y - round (x + y)) - y| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  unfold dist1 at *
  linarith

/-- Pointwise sumset absorption (Theorem U5.2(a)(1)). -/
theorem sumset_absorption_pointwise (M : ℕ) (hM : 1 ≤ M) (t₀ : ℝ) :
    ∃ t : ℝ, ∀ a b : ℕ,
      dist1 (t₀ * (b : ℝ)) - (a : ℝ) / (2 * M) ≤ dist1 (t * ((a : ℝ) + M * b)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set s : ℝ := t₀ - round t₀ with hs
  have hs2 : |s| ≤ 1 / 2 := abs_sub_round t₀
  refine ⟨s / M, fun a b => ?_⟩
  have e : s / M * ((a : ℝ) + M * b) = (t₀ * b + s * a / M) + ((-(round t₀ * (b : ℤ)) : ℤ) : ℝ) := by
    push_cast
    rw [hs]
    field_simp
    ring
  rw [e, dist1_add_int]
  have h := dist1_add_ge (t₀ * b) (s * a / M)
  have h3 : |s * a / M| ≤ (a : ℝ) / (2 * M) := by
    rw [abs_div, abs_mul, abs_of_pos hMpos, Nat.abs_cast]
    rw [div_le_div_iff₀ hMpos (by positivity)]
    have : |s| * a ≤ 1 / 2 * a := mul_le_mul_of_nonneg_right hs2 (Nat.cast_nonneg a)
    nlinarith
  linarith

/-- Sumset absorption (record item (i)): `L(A + M B) ≥ L(B) - max A / (2 M)`, with no
hypothesis on `A` beyond the bound `m ≥ max A`. -/
theorem sumset_absorption (A B : Finset ℕ) (M m : ℕ) (hM : 1 ≤ M) (hA : ∀ a ∈ A, a ≤ m)
    (ρ : ℝ) (hB : ∃ t₀ : ℝ, ∀ b ∈ B, ρ ≤ dist1 (t₀ * (b : ℝ))) :
    ∃ t : ℝ, ∀ w ∈ Finset.image₂ (fun a b => a + M * b) A B,
      ρ - (m : ℝ) / (2 * M) ≤ dist1 (t * (w : ℝ)) := by
  obtain ⟨t₀, ht₀⟩ := hB
  obtain ⟨t, ht⟩ := sumset_absorption_pointwise M hM t₀
  refine ⟨t, fun w hw => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hw
  have h1 := ht a b
  have h2 := ht₀ b hb
  have hMpos : (0 : ℝ) < 2 * M := by have : (0 : ℝ) < M := by exact_mod_cast hM
                                     linarith
  have h3 : (a : ℝ) / (2 * M) ≤ (m : ℝ) / (2 * M) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hA a ha) hMpos.le
  push_cast
  linarith

/-- LRC consequence: if `B` satisfies LRC and `M` is so large that
`max A / (2 M) ≤ 1/(|B|+1) - 1/(n+1)` where `n = |A + M B|`, then `A + M B` satisfies LRC. -/
theorem lrc_sumset_of_lrc (A B : Finset ℕ) (M m : ℕ) (hM : 1 ≤ M) (hA : ∀ a ∈ A, a ≤ m)
    (hB : ∃ t₀ : ℝ, ∀ b ∈ B, 1 / ((B.card : ℝ) + 1) ≤ dist1 (t₀ * (b : ℝ)))
    (hthr : (m : ℝ) / (2 * M) ≤ 1 / ((B.card : ℝ) + 1)
      - 1 / (((Finset.image₂ (fun a b => a + M * b) A B).card : ℝ) + 1)) :
    ∃ t : ℝ, ∀ w ∈ Finset.image₂ (fun a b => a + M * b) A B,
      1 / (((Finset.image₂ (fun a b => a + M * b) A B).card : ℝ) + 1) ≤ dist1 (t * (w : ℝ)) := by
  obtain ⟨t, ht⟩ := sumset_absorption A B M m hM hA _ hB
  exact ⟨t, fun w hw => by linarith [ht w hw]⟩

/-- Tight wreath identity (record item (ii)):
`[a] ∪ (a+1)[b] ∪ ((a+1)[b] + [a]) = [(a+1)(b+1) - 1]`. -/
theorem tight_wreath (a b : ℕ) :
    Finset.Icc 1 a ∪ (Finset.Icc 1 b).image (fun v => (a + 1) * v)
        ∪ Finset.image₂ (fun v u => (a + 1) * v + u) (Finset.Icc 1 b) (Finset.Icc 1 a)
      = Finset.Icc 1 ((a + 1) * (b + 1) - 1) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_image₂]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨v, ⟨hv1, hv2⟩, rfl⟩) | ⟨v, ⟨hv1, hv2⟩, u, ⟨hu1, hu2⟩, rfl⟩)
    · refine ⟨h1, ?_⟩
      have : a + 1 ≤ (a + 1) * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have h1 : (a + 1) * 1 ≤ (a + 1) * v := Nat.mul_le_mul_left _ hv1
      have h2 : (a + 1) * v ≤ (a + 1) * b := Nat.mul_le_mul_left _ hv2
      have : (a + 1) * (b + 1) = (a + 1) * b + (a + 1) := by ring
      omega
    · have h1 : (a + 1) * 1 ≤ (a + 1) * v := Nat.mul_le_mul_left _ hv1
      have h2 : (a + 1) * v ≤ (a + 1) * b := Nat.mul_le_mul_left _ hv2
      have : (a + 1) * (b + 1) = (a + 1) * b + (a + 1) := by ring
      omega
  · rintro ⟨h1, h2⟩
    have hdm := Nat.div_add_mod x (a + 1)
    have hmod : x % (a + 1) < a + 1 := Nat.mod_lt _ (by omega)
    have hq : x / (a + 1) ≤ b := by
      have : x < (a + 1) * (b + 1) := by
        have : 0 < (a + 1) * (b + 1) := by positivity
        omega
      have := Nat.div_lt_of_lt_mul this
      omega
    generalize x / (a + 1) = qq at *
    generalize x % (a + 1) = rr at *
    by_cases hq0 : qq = 0
    · left; left
      subst hq0
      omega
    · by_cases hr0 : rr = 0
      · left; right
        exact ⟨qq, ⟨by omega, hq⟩, by omega⟩
      · right
        exact ⟨qq, ⟨by omega, hq⟩, rr, ⟨by omega, by omega⟩, hdm⟩

end Atlas.Composition

#print axioms Atlas.Composition.sumset_absorption
#print axioms Atlas.Composition.lrc_sumset_of_lrc
#print axioms Atlas.Composition.tight_wreath
