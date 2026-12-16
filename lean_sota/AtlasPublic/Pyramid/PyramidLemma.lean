module

public import Mathlib
public import Atlas.LonelyRunner.Defs

/-!
# H4-028: the pyramid lemma

Source: `campaigns/2026-12-12_general_lrc_independent/final/REPORT.md` (Theorem 2 and the
referee's general form).

* `pyramid_general`: for a finite set `V` of positive integers bounded by `M`, with least multiple
  `v0` of `q ≥ 1`, the time `t = 1/q + 1/(q (M + v0))` clears every speed by `v0 / (q (M + v0))`.
* `pyramid`: a counterexample `v : Fin k → ℕ` (no time clears `1/(k+1)`) with all speeds `≤ M`
  contains, for every `1 ≤ q ≤ k`, a multiple of `q` smaller than `q M / (k + 1 - q)`.
-/

@[expose] public section

namespace Atlas.Pyramid

open LonelyRunner

/-- `c ≤ ‖x‖` when `x` lies in `[z + c, z + 1 - c]` for an integer `z`. -/
theorem le_dist1_of_between (x c : ℝ) (z : ℤ) (h1 : (z : ℝ) + c ≤ x) (h2 : x ≤ (z : ℝ) + 1 - c) :
    c ≤ dist1 x := by
  unfold dist1
  rcases le_or_gt (round x) z with h | h
  · have : ((round x : ℤ) : ℝ) ≤ z := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (z : ℝ) + 1 ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- One speed at the pyramid time. -/
theorem pyramid_point (q v0 M v : ℕ) (hq : 0 < q) (hv0 : 0 < v0) (hvM : v ≤ M)
    (hleast : q ∣ v → v0 ≤ v) :
    (v0 : ℝ) / (q * (M + v0)) ≤ dist1 ((1 / (q : ℝ) + 1 / (q * (M + v0))) * v) := by
  have hdecomp : v = q * (v / q) + v % q := (Nat.div_add_mod v q).symm
  have hrq : v % q < q := Nat.mod_lt v hq
  generalize hD : (M : ℝ) + v0 = D
  generalize v / q = a at hdecomp
  generalize v % q = r at hdecomp hrq hleast
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hv0' : (0 : ℝ) < v0 := by exact_mod_cast hv0
  have hvM' : (v : ℝ) ≤ M := by exact_mod_cast hvM
  have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hrq
  have hvr : (v : ℝ) = q * a + r := by exact_mod_cast hdecomp
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hv0v : (0 : ℝ) ≤ v := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hDpos : 0 < D := by rw [← hD]; linarith
  have hqD : 0 < (q : ℝ) * D := by positivity
  have hxe : (1 / (q : ℝ) + 1 / (q * D)) * v = a + (r * D + v) / (q * D) := by
    have : (1 / (q : ℝ) + 1 / (q * D)) * v - (a + (r * D + v) / (q * D)) = 0 := by
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hD0 : D ≠ 0 := hDpos.ne'
      field_simp
      rw [hvr]; ring
    linarith
  have key1 : (v0 : ℝ) ≤ r * D + v := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · have hdvd : q ∣ v := by rw [hdecomp, h0]; simp
      have : (v0 : ℝ) ≤ v := by exact_mod_cast hleast hdvd
      nlinarith
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hpos
      nlinarith
  have key2 : (r : ℝ) * D + v + v0 ≤ q * D := by
    have : (v : ℝ) + v0 ≤ D := by rw [← hD]; linarith
    nlinarith
  apply le_dist1_of_between _ _ (a : ℤ)
  · rw [hxe]; push_cast
    have : (v0 : ℝ) / (q * D) ≤ (r * D + v) / (q * D) := by gcongr
    linarith
  · rw [hxe]; push_cast
    have : (r * D + v) / (q * D) + (v0 : ℝ) / (q * D) ≤ 1 := by
      rw [← add_div, div_le_one hqD]; exact key2
    linarith

/-- **H4-028, general form.** For a finite set `V` of positive integers with maximum at most `M`
and least multiple `v0` of `q ≥ 1`, the time `1/q + 1/(q (M + v0))` clears every speed by
`v0 / (q (M + v0))`. -/
theorem pyramid_general (V : Finset ℕ) (q v0 M : ℕ) (hq : 1 ≤ q) (hpos : ∀ v ∈ V, 0 < v)
    (hv0 : v0 ∈ V) (hleast : ∀ v ∈ V, q ∣ v → v0 ≤ v) (hM : ∀ v ∈ V, v ≤ M) :
    ∀ v ∈ V, (v0 : ℝ) / (q * (M + v0)) ≤ dist1 ((1 / (q : ℝ) + 1 / (q * (M + v0))) * v) :=
  fun v hv => pyramid_point q v0 M v hq (hpos v0 hv0) (hM v hv) (hleast v hv)

/-- A speed that is not a multiple of `q` is at distance at least `1/q` at time `1/q`. -/
theorem clear_at_inv (q v : ℕ) (hq : 0 < q) (h : ¬ q ∣ v) :
    1 / (q : ℝ) ≤ dist1 (1 / (q : ℝ) * v) := by
  have hdecomp : v = q * (v / q) + v % q := (Nat.div_add_mod v q).symm
  have hrq : v % q < q := Nat.mod_lt v hq
  have hr0 : 0 < v % q := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
  generalize v / q = a at hdecomp
  generalize v % q = r at hdecomp hrq hr0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hrq
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hvr : (v : ℝ) = q * a + r := by exact_mod_cast hdecomp
  have hxe : 1 / (q : ℝ) * v = a + r / q := by
    rw [hvr]; field_simp
  apply le_dist1_of_between _ _ (a : ℤ)
  · rw [hxe]; push_cast
    have : 1 / (q : ℝ) ≤ r / q := by gcongr
    linarith
  · rw [hxe]; push_cast
    have : (r : ℝ) / q + 1 / q ≤ 1 := by
      rw [← add_div, div_le_one hq']; exact hr'
    linarith

/-- **H4-028 (pyramid lemma).** Let `v : Fin k → ℕ` be a counterexample (positive speeds, no time
clearing `1/(k+1)`) with all speeds at most `M` (in particular `M = max v`), and `1 ≤ q ≤ k`.
Then some speed is a multiple of `q` and smaller than `q M / (k + 1 - q)`. -/
theorem pyramid {k : ℕ} (v : Fin k → ℕ) (hce : IsCounterexample v) (q M : ℕ) (hq1 : 1 ≤ q)
    (hqk : q ≤ k) (hM : ∀ i, v i ≤ M) :
    ∃ i, q ∣ v i ∧ v i * (k + 1 - q) < q * M := by
  obtain ⟨hpos, hnoLR⟩ := hce
  by_contra hno
  push Not at hno
  apply hnoLR
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hqk
  by_cases hex : ∃ i, q ∣ v i
  · -- least multiple of `q`
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => q ∣ v i) v
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
    have hi0' : q ∣ v i0 := by simpa using hi0
    have hbig := hno i0 hi0'
    refine ⟨1 / (q : ℝ) + 1 / (q * (M + (v i0 : ℕ))), fun i => ?_⟩
    have hp := pyramid_point q (v i0) M (v i) hq1 (hpos i0) (hM i)
      (fun hd => hmin i (by simp [hd]))
    refine le_trans ?_ hp
    have hv0 : (0 : ℝ) < v i0 := by exact_mod_cast hpos i0
    have hM0 : (0 : ℝ) ≤ M := by positivity
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = q + d := ⟨k + 1 - q, by omega⟩
    have hbig' : q * M ≤ v i0 * d := by
      have : k + 1 - q = d := by omega
      rwa [this] at hbig
    have hbigR : (q : ℝ) * M ≤ v i0 * d := by exact_mod_cast hbig'
    have hkR : (k : ℝ) + 1 = q + d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by positivity) (by positivity), hkR]
    nlinarith
  · refine ⟨1 / (q : ℝ), fun i => ?_⟩
    refine le_trans ?_ (clear_at_inv q (v i) hq1 (fun h => hex ⟨i, h⟩))
    apply one_div_le_one_div_of_le hq'
    linarith

end Atlas.Pyramid

#print axioms Atlas.Pyramid.pyramid
#print axioms Atlas.Pyramid.pyramid_general
