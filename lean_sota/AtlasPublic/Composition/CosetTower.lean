module

public import Mathlib
public import Atlas.LonelyRunner.Defs

/-!
# H6a-151 and H6a-159: coset loneliness, the monoidal tower law, and coset towers

Sources: `campaigns/compositional_lrc/unit2_coset_tower/REPORT.md` (definition of
`L_coset(B; d) = inf_α max_{0 ≤ j < d} min_{v ∈ B} ‖v (α + j)/d‖`, items (i), (ii)) and
`campaigns/compositional_lrc/unit8_k18_frontier/REPORT.md` (towers).

`CosetClear B d σ` says `L_coset(B; d) ≥ σ` (for every `α` some `j < d` has
`‖v (α + j)/d‖ ≥ σ` for all `v ∈ B`; the maximum over the finitely many `j` is attained, so this
is exactly `f_{B,d}(α) ≥ σ` for all `α`). `Clear V ρ` says `L(V) ≥ ρ`.

* `clear_dilate_union` (H6a-151 (i)): `L(dA ∪ B) ≥ min(L(A), L_coset(B; d))`.
* `cosetClear_tower` (H6a-151 (ii)):
  `L_coset(d₂ B₁ ∪ B₂; d₁ d₂) ≥ min(L_coset(B₁; d₁), L_coset(B₂; d₂))`.
* `not_dvd_of_cosetClear`: `L_coset(B; d) > 0` implies `d` divides no element of `B`.
* `tower_clear`, `tower_card`, `tower_lrc` (H6a-159): the depth-`r` tower has exactly
  `|A₀| + ∑ |B_i|` elements and clears `min(L(A₀), min_i L_coset(B_i; d_i))`, hence `1/(k+1)`
  when `A₀` satisfies LRC.

Not formalized: the equality clause of (i), the converse of the positivity criterion, the
closed forms (iii), the census comparison (iv), and the single-step explicit family of H6a-159.
-/

@[expose] public section

namespace Atlas.Composition

open LonelyRunner

/-- `L(V) ≥ ρ`: some time has every speed of `V` at distance at least `ρ` from the integers. -/
def Clear (V : Finset ℕ) (ρ : ℝ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ V, ρ ≤ dist1 (t * (v : ℝ))

/-- `L_coset(B; d) ≥ σ`. -/
def CosetClear (B : Finset ℕ) (d : ℕ) (σ : ℝ) : Prop :=
  ∀ α : ℝ, ∃ j : ℕ, j < d ∧ ∀ v ∈ B, σ ≤ dist1 ((v : ℝ) * ((α + j) / d))

/-- The dilate `d · A`. -/
def dilate (d : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun a => d * a)

theorem dist1_int_cast (n : ℤ) : dist1 (n : ℝ) = 0 := by
  unfold dist1
  simp

/-- At the time `(α + j)/d` the speed `d a` sits where `a` sits at time `α`. -/
theorem dist1_dilate_time (d a j : ℕ) (hd : 0 < d) (α : ℝ) :
    dist1 ((α + j) / d * ((d * a : ℕ) : ℝ)) = dist1 (α * a) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have : (α + j) / d * ((d * a : ℕ) : ℝ) = α * a + ((j * a : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [this, dist1_add_int]

/-- H6a-151 (i): `L(dA ∪ B) ≥ min(L(A), L_coset(B; d))`. -/
theorem clear_dilate_union (A B : Finset ℕ) (d : ℕ) (hd : 0 < d) (ρ σ : ℝ)
    (hA : Clear A ρ) (hB : CosetClear B d σ) :
    Clear (dilate d A ∪ B) (min ρ σ) := by
  obtain ⟨α, hα⟩ := hA
  obtain ⟨j, -, hj⟩ := hB α
  refine ⟨(α + j) / d, fun w hw => ?_⟩
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    rw [dist1_dilate_time d a j hd α]
    exact le_trans (min_le_left _ _) (hα a ha)
  · rw [mul_comm]
    exact le_trans (min_le_right _ _) (hj w hw)

/-- H6a-151 (ii), the monoidal tower law:
`L_coset(d₂ B₁ ∪ B₂; d₁ d₂) ≥ min(L_coset(B₁; d₁), L_coset(B₂; d₂))`. -/
theorem cosetClear_tower (B₁ B₂ : Finset ℕ) (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (σ₁ σ₂ : ℝ) (h₁ : CosetClear B₁ d₁ σ₁) (h₂ : CosetClear B₂ d₂ σ₂) :
    CosetClear (dilate d₂ B₁ ∪ B₂) (d₁ * d₂) (min σ₁ σ₂) := by
  intro α
  obtain ⟨j₁, hj₁, H₁⟩ := h₁ α
  obtain ⟨j₂, hj₂, H₂⟩ := h₂ ((α + j₁) / d₁)
  have hd₁' : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd₁.ne'
  have hd₂' : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd₂.ne'
  have key : (α + ((j₁ + d₁ * j₂ : ℕ) : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ)
      = ((α + j₁) / d₁ + j₂) / d₂ := by
    push_cast
    field_simp
    ring
  refine ⟨j₁ + d₁ * j₂, ?_, fun w hw => ?_⟩
  · calc j₁ + d₁ * j₂ < d₁ + d₁ * j₂ := by omega
      _ = d₁ * (j₂ + 1) := by ring
      _ ≤ d₁ * d₂ := Nat.mul_le_mul_left _ hj₂
  · rw [key]
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      rw [mul_comm, dist1_dilate_time d₂ b j₂ hd₂, mul_comm]
      exact le_trans (min_le_left _ _) (H₁ b hb)
    · exact le_trans (min_le_right _ _) (H₂ w hw)

/-- If `L_coset(B; d) > 0` then `d` divides no element of `B` (take `α = 0`). -/
theorem not_dvd_of_cosetClear (B : Finset ℕ) (d : ℕ) (hd : 0 < d) (σ : ℝ) (hσ : 0 < σ)
    (h : CosetClear B d σ) : ∀ v ∈ B, ¬ d ∣ v := by
  rintro v hv ⟨c, rfl⟩
  obtain ⟨j, -, hj⟩ := h 0
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have := hj _ hv
  have e : ((d * c : ℕ) : ℝ) * ((0 + (j : ℝ)) / d) = ((c * j : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [e, dist1_int_cast] at this
  linarith

/-- The tower `V_r = d_r(⋯(d_1 A₀ ∪ B_1)⋯) ∪ B_r`; the list holds `(d_r, B_r), …, (d_1, B_1)`
(outermost layer first). -/
def tower (A₀ : Finset ℕ) : List (ℕ × Finset ℕ) → Finset ℕ
  | [] => A₀
  | (d, B) :: l => dilate d (tower A₀ l) ∪ B

/-- H6a-159, clearance of the tower: `L(V_r) ≥ ρ` as soon as `L(A₀) ≥ ρ` and every layer has
`L_coset(B_i; d_i) ≥ ρ`. (Taking `ρ = min(L(A₀), min_i L_coset(B_i; d_i))` gives the record's
inequality.) -/
theorem tower_clear (A₀ : Finset ℕ) (ρ : ℝ) (hA : Clear A₀ ρ) :
    ∀ l : List (ℕ × Finset ℕ), (∀ p ∈ l, 0 < p.1 ∧ CosetClear p.2 p.1 ρ) →
      Clear (tower A₀ l) ρ
  | [], _ => hA
  | (d, B) :: l, h => by
    have h1 := h (d, B) (by simp)
    have ih := tower_clear A₀ ρ hA l (fun p hp => h p (by simp [hp]))
    have := clear_dilate_union (tower A₀ l) B d h1.1 ρ ρ ih h1.2
    simpa [tower] using this

/-- H6a-159, cardinality of the tower: exactly `|A₀| + ∑ |B_i|` elements, provided each `d_i`
is positive and divides no element of `B_i` (which holds when `L_coset(B_i; d_i) > 0`). -/
theorem tower_card (A₀ : Finset ℕ) :
    ∀ l : List (ℕ × Finset ℕ), (∀ p ∈ l, 0 < p.1 ∧ ∀ v ∈ p.2, ¬ p.1 ∣ v) →
      (tower A₀ l).card = A₀.card + (l.map (fun p => p.2.card)).sum
  | [], _ => by simp [tower]
  | (d, B) :: l, h => by
    have h1 := h (d, B) (by simp)
    have ih := tower_card A₀ l (fun p hp => h p (by simp [hp]))
    have hdisj : Disjoint (dilate d (tower A₀ l)) B := by
      rw [Finset.disjoint_left]
      intro x hx hxB
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact h1.2 _ hxB (dvd_mul_right d a)
    have hinj : (dilate d (tower A₀ l)).card = (tower A₀ l).card :=
      Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left h1.1 hab)
    simp only [tower, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj, hinj, ih]
    ring

/-- H6a-159: if `A₀` satisfies LRC (`L(A₀) ≥ 1/(|A₀|+1)`; known for `|A₀| ≤ 16` in the record)
and every layer has `L_coset(B_i; d_i) ≥ 1/(k+1)` with `k = |A₀| + ∑ |B_i|`, then the tower has
exactly `k` elements and satisfies LRC: `L(V_r) ≥ 1/(k+1)`. -/
theorem tower_lrc (A₀ : Finset ℕ) (l : List (ℕ × Finset ℕ)) (k : ℕ)
    (hk : k = A₀.card + (l.map (fun p => p.2.card)).sum)
    (hA : Clear A₀ (1 / ((A₀.card : ℝ) + 1)))
    (hl : ∀ p ∈ l, 0 < p.1 ∧ CosetClear p.2 p.1 (1 / ((k : ℝ) + 1))) :
    (tower A₀ l).card = k ∧ Clear (tower A₀ l) (1 / ((k : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact tower_card A₀ l (fun p hp =>
      ⟨(hl p hp).1, not_dvd_of_cosetClear p.2 p.1 (hl p hp).1 _ hpos (hl p hp).2⟩)
  · refine tower_clear A₀ _ ?_ l hl
    obtain ⟨t, ht⟩ := hA
    refine ⟨t, fun v hv => le_trans ?_ (ht v hv)⟩
    have : (A₀.card : ℝ) ≤ k := by
      exact_mod_cast (by omega : A₀.card ≤ k)
    apply one_div_le_one_div_of_le (by positivity)
    linarith

end Atlas.Composition

#print axioms Atlas.Composition.clear_dilate_union
#print axioms Atlas.Composition.cosetClear_tower
#print axioms Atlas.Composition.not_dvd_of_cosetClear
#print axioms Atlas.Composition.tower_lrc
