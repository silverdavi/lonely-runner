module

public import Mathlib
public import Atlas.LonelyRunner.Defs

@[expose] public section

/-!
# All-count uniform clearance: the band-covering corollary from real-speed clearance

Source: `campaigns/2026-12-13_uniform_clearance/COROLLARIES.md`, lines 5-33, and
`atlas/uniform_clearance/THEOREM.md`, line 20.

The note first extends the integer theorem to real velocities (`COROLLARIES.md:18`: "the strict
clearance conclusions hold also for arbitrary real speeds of distinct nonzero absolute values"), by a
rational basis and a Kronecker-type equidistribution argument, and then deduces that `k ≥ 2`
distinct bands `{x ∈ ℝ² : ‖⟨b_i, x⟩‖ ≤ ε}` covering the plane have `k ε > 0.505`.

* `RealClearance` is the real-speed statement in dimension one. It is NOT proved here; the
  transfer from integer speeds is not formalized.
* `band_cover_of_realClearance` proves the covering corollary from it: restrict to a line through
  the origin in a direction on which the `k` linear forms are nonzero with distinct absolute values.

The plane is `ℝ × ℝ` with `⟨b, x⟩ = b.1 x.1 + b.2 x.2`. "Distinct bands" means the normals are
nonzero and no two are equal or opposite.
-/

namespace Atlas.UniformClearance

open LonelyRunner

/-- Real-speed clearance at `101/(200k)`: for `k ≥ 2` nonzero real speeds with pairwise distinct
absolute values, some time is at distance more than `101/(200k)` from every runner. -/
def RealClearance : Prop :=
  ∀ (k : ℕ) (s : Fin k → ℝ), 2 ≤ k → (∀ i, s i ≠ 0) → (∀ i j, i ≠ j → |s i| ≠ |s j|) →
    ∃ t : ℝ, ∀ i, 101 / (200 * (k : ℝ)) < dist1 (t * s i)

/-- A nonzero vector of the plane is orthogonal to `(1, s)` for at most one `s`. -/
theorem form_ne_zero {c : ℝ × ℝ} (hc : c ≠ 0) {s : ℝ} (hs : s ≠ -c.1 / c.2) :
    c.1 + s * c.2 ≠ 0 := by
  intro h
  by_cases h2 : c.2 = 0
  · apply hc
    have h1 : c.1 = 0 := by rw [h2] at h; simpa using h
    exact Prod.ext h1 h2
  · apply hs
    field_simp
    linarith

/-- Band covering: if `k ≥ 2` distinct bands of half-width `ε` (in the distance-to-integers sense)
around the level sets of `k` linear forms cover the plane, then `k ε > 101/200`. -/
theorem band_cover_of_realClearance (hreal : RealClearance) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin k → ℝ × ℝ) (hb0 : ∀ i, b i ≠ 0)
    (hbd : ∀ i j, i ≠ j → b i ≠ b j ∧ b i ≠ -b j) {ε : ℝ}
    (hcover : ∀ x : ℝ × ℝ, ∃ i, dist1 ((b i).1 * x.1 + (b i).2 * x.2) ≤ ε) :
    101 / 200 < (k : ℝ) * ε := by
  classical
  -- a slope `s` avoiding the finitely many bad values
  let bad : Finset ℝ :=
    (Finset.univ.image fun i : Fin k => -(b i).1 / (b i).2) ∪
    ((Finset.univ.image fun p : Fin k × Fin k =>
        -((b p.1).1 - (b p.2).1) / ((b p.1).2 - (b p.2).2)) ∪
     (Finset.univ.image fun p : Fin k × Fin k =>
        -((b p.1).1 + (b p.2).1) / ((b p.1).2 + (b p.2).2)))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
  have hs1 : ∀ i, s ≠ -(b i).1 / (b i).2 := by
    intro i h
    apply hs
    simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl ⟨i, h.symm⟩
  have hs2 : ∀ i j, s ≠ -((b i).1 - (b j).1) / ((b i).2 - (b j).2) := by
    intro i j h
    apply hs
    simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl ⟨(i, j), h.symm⟩)
  have hs3 : ∀ i j, s ≠ -((b i).1 + (b j).1) / ((b i).2 + (b j).2) := by
    intro i j h
    apply hs
    simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨(i, j), h.symm⟩)
  -- the speeds along the line `x = t (1, s)`
  let σ : Fin k → ℝ := fun i => (b i).1 + s * (b i).2
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => form_ne_zero (hb0 i) (hs1 i)
  have hσd : ∀ i j, i ≠ j → |σ i| ≠ |σ j| := by
    intro i j hij habs
    rcases abs_eq_abs.1 habs with h | h
    · have hne : b i - b j ≠ 0 := sub_ne_zero.2 (hbd i j hij).1
      have := form_ne_zero hne (s := s) (by simpa using hs2 i j)
      apply this
      simp only [σ] at h
      simp only [Prod.fst_sub, Prod.snd_sub]
      linarith
    · have hne : b i + b j ≠ 0 := by
        intro h0
        exact (hbd i j hij).2 (eq_neg_of_add_eq_zero_left h0)
      have := form_ne_zero hne (s := s) (by simpa using hs3 i j)
      apply this
      simp only [σ] at h
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
  obtain ⟨t, ht⟩ := hreal k σ hk hσ0 hσd
  obtain ⟨i, hi⟩ := hcover (t, t * s)
  have hti := ht i
  have harg : (b i).1 * (t, t * s).1 + (b i).2 * (t, t * s).2 = t * σ i := by
    simp only [σ]; ring
  rw [harg] at hi
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlt : 101 / (200 * (k : ℝ)) < ε := lt_of_lt_of_le hti hi
  rw [div_lt_iff₀ (by positivity)] at hlt
  linarith

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.band_cover_of_realClearance
