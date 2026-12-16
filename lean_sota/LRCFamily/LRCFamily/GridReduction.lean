import LRCFamily.Statement

/-!
# Finite (grid) reductions

* `gridGood_iff` : at the rational time `t = c/m` the runner of speed `v` is far
  (`‖v t‖ ≥ 1/(k+1)`) iff the residue `r = v c mod m` satisfies
  `m ≤ (k+1) r` and `m ≤ (k+1) (m - r)`, i.e. `r ∈ [m/(k+1), m - m/(k+1)]`.
* `lonelyRunnerFor_of_grid` : such a `c` for every speed gives `LonelyRunnerFor`.
* `lonelyRunnerFor_iff_grid` : the converse reduction. If a roster has any lonely
  time, it has one of the form `a / ((k+1) v)` with `v ∈ S` and `0 ≤ a < (k+1) v`
  (move `t` down until some runner sits exactly at distance `1/(k+1)`; intermediate
  value theorem). So `LonelyRunnerFor k S` is decidable for explicit `S`.
-/

open Finset

namespace LRC

/-- The grid condition: at time `c/m`, speed `v` is at distance `≥ 1/(k+1)`. -/
def GridGood (k m c v : ℕ) : Prop :=
  m ≤ (k + 1) * ((v * c) % m) ∧ m ≤ (k + 1) * (m - (v * c) % m)

instance (k m c v : ℕ) : Decidable (GridGood k m c v) := by
  unfold GridGood; infer_instance

theorem gridGood_iff {k m : ℕ} (hm : 0 < m) (c v : ℕ) :
    (1 : ℝ) / (k + 1) ≤ distZ (v * ((c : ℝ) / m)) ↔ GridGood k m c v := by
  have h1 : (v : ℝ) * ((c : ℝ) / m) = ((v * c : ℕ) : ℝ) / (m : ℕ) := by push_cast; ring
  rw [h1, distZ_natCast_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast hm), one_mul]
  have key : ∀ x : ℕ, ((m : ℝ) ≤ (x : ℝ) * ((k : ℝ) + 1)) ↔ m ≤ (k + 1) * x := by
    intro x; rw [mul_comm]; exact_mod_cast Iff.rfl
  rw [key, GridGood]
  rcases le_total ((v * c) % m) (m - (v * c) % m) with h | h
  · rw [min_eq_left h]
    exact ⟨fun h2 => ⟨h2, h2.trans (Nat.mul_le_mul_left _ h)⟩, fun h2 => h2.1⟩
  · rw [min_eq_right h]
    exact ⟨fun h2 => ⟨h2.trans (Nat.mul_le_mul_left _ h), h2⟩, fun h2 => h2.2⟩

/-- **Grid reduction.** If one numerator `c` puts every speed in the good window mod `m`,
the roster has a lonely time (namely `t = c/m`). -/
theorem lonelyRunnerFor_of_grid {k m : ℕ} (hm : 0 < m) (c : ℕ) {S : Finset ℕ}
    (h : ∀ v ∈ S, GridGood k m c v) : LonelyRunnerFor k S :=
  ⟨(c : ℝ) / m, fun v hv => (gridGood_iff hm c v).2 (h v hv)⟩

/-- Same, with the window written with real numbers `m/(k+1) ≤ r ≤ m - m/(k+1)`. -/
theorem lonelyRunnerFor_of_grid' {k m : ℕ} (hm : 0 < m) (c : ℕ) {S : Finset ℕ}
    (h : ∀ v ∈ S, (m : ℝ) / (k + 1) ≤ ((v * c) % m : ℕ) ∧
      (((v * c) % m : ℕ) : ℝ) ≤ m - (m : ℝ) / (k + 1)) : LonelyRunnerFor k S := by
  refine lonelyRunnerFor_of_grid hm c fun v hv => ?_
  obtain ⟨h1, h2⟩ := h v hv
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hr : (v * c) % m ≤ m := (Nat.mod_lt _ hm).le
  rw [div_le_iff₀ hk] at h1
  rw [le_sub_comm, div_le_iff₀ hk] at h2
  constructor
  · have : (m : ℝ) ≤ ((k + 1) * ((v * c) % m) : ℕ) := by push_cast; linarith
    exact_mod_cast this
  · have : (m : ℝ) ≤ ((k + 1) * (m - (v * c) % m) : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_sub hr]; push_cast; linarith
    exact_mod_cast this

/-- Integer numerators reduce to natural ones mod `m`. -/
theorem distZ_mul_intCast_div (w m : ℕ) (hm : 0 < m) (b : ℤ) :
    distZ (w * ((b : ℝ) / m)) = distZ (w * (((b % m).toNat : ℕ) / (m : ℝ))) := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnn : 0 ≤ b % m := Int.emod_nonneg _ hm'
  have hb : (b : ℝ) = ((b % m).toNat : ℕ) + m * ((b / m : ℤ) : ℝ) := by
    have e : b = (((b % m).toNat : ℕ) : ℤ) + m * (b / m) := by
      rw [Int.toNat_of_nonneg hnn]; exact (Int.emod_add_mul_ediv b m).symm
    conv_lhs => rw [e]
    push_cast; ring
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (w : ℝ) * ((b : ℝ) / m) =
      w * (((b % m).toNat : ℕ) / (m : ℝ)) + ((w * (b / m) : ℤ) : ℝ) := by
    rw [hb]; push_cast; field_simp
  rw [this, distZ_add_int]

/-- **Exact rational reduction.** A nonempty roster of positive speeds has a lonely time iff it
has one of the form `a / ((k+1) v)` with `v ∈ S`, `a < (k+1) v`. -/
theorem lonelyRunnerFor_iff_grid (k : ℕ) (S : Finset ℕ) (hne : S.Nonempty)
    (hpos : ∀ v ∈ S, 0 < v) :
    LonelyRunnerFor k S ↔
      ∃ v ∈ S, ∃ a < (k + 1) * v, ∀ w ∈ S, GridGood k ((k + 1) * v) a w := by
  constructor
  · rintro ⟨t, ht⟩
    set f : ℝ → ℝ := fun s => S.inf' hne (fun w : ℕ => distZ (w * s)) with hf
    have fcont : Continuous f :=
      Continuous.finset_inf'_apply hne fun w _ => continuous_distZ.comp (continuous_const.mul continuous_id)
    have ft : (1 : ℝ) / (k + 1) ≤ f t := (le_inf'_iff hne _).2 ht
    have ffl : f ⌊t⌋ ≤ 0 := by
      obtain ⟨w, hw⟩ := hne
      refine (inf'_le _ hw).trans (le_of_eq ?_)
      have : (w : ℝ) * (⌊t⌋ : ℝ) = ((w * ⌊t⌋ : ℤ) : ℝ) := by push_cast; ring
      simp only [this, distZ_intCast]
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨α, -, hα⟩ := intermediate_value_Icc (Int.floor_le t) fcont.continuousOn
      ⟨ffl.trans hk.le, ft⟩
    obtain ⟨v, hv, hvα⟩ := exists_mem_eq_inf' hne (fun w : ℕ => distZ (w * α))
    have hall : ∀ w ∈ S, (1 : ℝ) / (k + 1) ≤ distZ (w * α) := fun w hw =>
      hα ▸ inf'_le _ hw
    have hv' : distZ (v * α) = 1 / (k + 1) := by rw [← hα]; exact hvα.symm
    -- v α = n ± 1/(k+1)
    set n := round ((v : ℝ) * α)
    have hm : 0 < (k + 1) * v := Nat.mul_pos (Nat.succ_pos k) (hpos v hv)
    have hmR : ((k + 1) * v : ℕ) ≠ (0 : ℝ) := by exact_mod_cast hm.ne'
    obtain ⟨b, hb⟩ : ∃ b : ℤ, α = (b : ℝ) / ((k + 1) * v : ℕ) := by
      have habs : |(v : ℝ) * α - n| = 1 / (k + 1) := hv'
      have hvpos : (0 : ℝ) < v := by exact_mod_cast hpos v hv
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rcases abs_eq (hk.le) |>.1 habs with h | h
      · refine ⟨(k + 1) * n + 1, ?_⟩
        push_cast
        field_simp
        have : (v : ℝ) * α = n + 1 / (k + 1) := by linarith
        field_simp at this; linarith
      · refine ⟨(k + 1) * n - 1, ?_⟩
        push_cast
        field_simp
        have : (v : ℝ) * α = n - 1 / (k + 1) := by linarith
        field_simp at this; linarith
    refine ⟨v, hv, (b % ((k + 1) * v : ℕ)).toNat, ?_, fun w hw => ?_⟩
    · have h0 : 0 ≤ b % ((k + 1) * v : ℕ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
      have h1 : b % ((k + 1) * v : ℕ) < ((k + 1) * v : ℕ) := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
      omega
    · rw [← gridGood_iff hm, ← distZ_mul_intCast_div w _ hm, ← hb]
      exact hall w hw
  · rintro ⟨v, hv, a, -, h⟩
    exact lonelyRunnerFor_of_grid (Nat.mul_pos (Nat.succ_pos k) (hpos v hv)) a h

/-- Example: the consecutive roster `{1,2,3}` satisfies the bound (at `t = 1/4`). -/
example : LonelyRunnerFor 3 {1, 2, 3} :=
  lonelyRunnerFor_of_grid (m := 4) (by norm_num) 1 (by decide)

/-- Example via the exact reduction: `{1,3,4,7}` (k = 4). -/
example : LonelyRunnerFor 4 {1, 3, 4, 7} := by
  rw [lonelyRunnerFor_iff_grid _ _ (by decide) (by decide)]
  decide

end LRC
