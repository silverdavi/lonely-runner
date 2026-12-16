import LRCFamily.GridReduction

/-!
# Theorem A of `FABLE_HEIGHT_FLOOR.md`

**Theorem A.** If `q = 2k+1` is prime, every set `V` of `k` distinct integers in `[1, 2k]`
has a time with all `‖v t‖ ≥ 1/(k+1)`.

Paper proof (§2), followed step by step:
1. (`grid_step`) If a signed class `±c` (`1 ≤ c ≤ k`) is unoccupied, `t = a/q` with
   `a c ≡ 1 (mod q)` works: every `v a mod q` lies in `[2, q-2]`.
2. (`classes_injOn`) Otherwise `V` contains exactly one of `i, q-i` for each `i ≤ k`.
3. (`step_one_absent`) If `1 ∉ V`, all speeds are in `[2, 2k]` and `t = 1/(2(k+1))` works.
4. (`step_one_present`) If `1 ∈ V`: `2k ∉ V`, one of `k, k+1` (call it `D`) is absent, the
   multiples of `D` in `[1, 2k]` are `D, 2D` and both are absent, so `t = 1/D` works.

Every step went through as written. See `STATUS.md` for the (minor) remarks.
-/

open Finset

namespace LRC
namespace TheoremA

/-- The signed class of `v` modulo `q`, as a representative in `[0, q/2]`. -/
def cls (q v : ℕ) : ℕ := min v (q - v)

/-- Step 1: an unoccupied signed class gives a lonely time on the `q`-grid. -/
theorem grid_step {k : ℕ} (hq : (2 * k + 1).Prime) {S : Finset ℕ} (hS : S ⊆ Icc 1 (2 * k))
    {c : ℕ} (hc : c ∈ Icc 1 k) (hc1 : c ∉ S) (hc2 : 2 * k + 1 - c ∉ S) :
    LonelyRunnerFor k S := by
  set q := 2 * k + 1 with hqdef
  have : Fact q.Prime := ⟨hq⟩
  rw [mem_Icc] at hc
  have hc0 : (c : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  set a := ((c : ZMod q)⁻¹).val
  have ha : (a : ZMod q) = (c : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
  refine lonelyRunnerFor_of_grid (m := q) (by omega) a fun v hv => ?_
  have hv' := mem_Icc.1 (hS hv)
  set r := (v * a) % q with hr
  have hrq : r < q := Nat.mod_lt _ (by omega)
  have hrZ : (r : ZMod q) = (v : ZMod q) * (c : ZMod q)⁻¹ := by
    rw [hr, ZMod.natCast_mod, Nat.cast_mul, ha]
  -- r ≠ 0
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero, inv_eq_zero] at hrZ
    rcases hrZ with h | h
    · rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h; omega
    · exact hc0 h
  -- r ≠ 1
  have hr1 : r ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one, eq_comm, mul_inv_eq_one₀ hc0, ZMod.natCast_eq_natCast_iff'] at hrZ
    rw [Nat.mod_eq_of_lt (show v < q by omega), Nat.mod_eq_of_lt (show c < q by omega)] at hrZ
    exact hc1 (hrZ ▸ hv)
  -- r ≠ q - 1
  have hrm : r ≠ q - 1 := by
    intro hm1
    have : ((q - 1 : ℕ) : ZMod q) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hm1, this, eq_comm, mul_inv_eq_iff_eq_mul₀ hc0, neg_one_mul, eq_neg_iff_add_eq_zero,
      ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hrZ
    obtain ⟨j, hj⟩ := hrZ
    have hj1 : j = 1 := by
      rcases j with _ | _ | j
      · omega
      · rfl
      · nlinarith
    subst hj1
    exact hc2 (by rw [show 2 * k + 1 - c = v by omega]; exact hv)
  have h2 : 2 ≤ r := by omega
  have h3 : 2 ≤ q - r := by omega
  constructor
  · calc q ≤ (k + 1) * 2 := by omega
      _ ≤ (k + 1) * r := Nat.mul_le_mul_left _ h2
  · calc q ≤ (k + 1) * 2 := by omega
      _ ≤ (k + 1) * (q - r) := Nat.mul_le_mul_left _ h3

/-- Step 2: if every signed class is occupied, the class map is injective on `S`. -/
theorem classes_injOn {k : ℕ} {S : Finset ℕ} (_hS : S ⊆ Icc 1 (2 * k)) (hcard : S.card = k)
    (hocc : ∀ c ∈ Icc 1 k, c ∈ S ∨ 2 * k + 1 - c ∈ S) :
    Set.InjOn (cls (2 * k + 1)) S := by
  have hsub : Icc 1 k ⊆ S.image (cls (2 * k + 1)) := by
    intro c hc
    have hc' := mem_Icc.1 hc
    rcases hocc c hc with h | h
    · exact mem_image.2 ⟨c, h, by rw [cls]; omega⟩
    · exact mem_image.2 ⟨_, h, by rw [cls]; omega⟩
  have this : (S.image (cls (2 * k + 1))).card = S.card := by
    refine le_antisymm card_image_le ?_
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    omega
  exact card_image_iff.1 this

/-- Step 3: `1 ∉ S`, so all speeds lie in `[2, 2k]`; `t = 1/(2(k+1))` works (ratio rule). -/
theorem step_one_absent {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (2 * k)) (h1 : 1 ∉ S) :
    LonelyRunnerFor k S := by
  refine lonelyRunnerFor_of_grid (m := 2 * (k + 1)) (by omega) 1 fun v hv => ?_
  have hv' := mem_Icc.1 (hS hv)
  have hv2 : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with h | h
    · exact absurd (show v = 1 by omega ▸ hv) h1
    · exact h
  unfold GridGood
  rw [mul_one, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hv2
  · rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)

/-- Step 4: `1 ∈ S`, `D ∈ {k, k+1}` absent, and `2k` absent; then `t = 1/D` works. -/
theorem step_one_present {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ} (hS : S ⊆ Icc 1 (2 * k))
    (h2k : 2 * k ∉ S) {D : ℕ} (hD : D = k ∨ D = k + 1) (hDS : D ∉ S) :
    LonelyRunnerFor k S := by
  have hD1 : 1 ≤ D := by omega
  refine lonelyRunnerFor_of_grid (m := D) (by omega) 1 fun v hv => ?_
  have hv' := mem_Icc.1 (hS hv)
  unfold GridGood
  rw [mul_one]
  have hr0 : v % D ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h0
    rcases j with _ | _ | _ | j
    · omega
    · simp only [zero_add, mul_one] at hj; exact hDS (hj ▸ hv)
    · rcases hD with rfl | rfl
      · exact h2k (by rw [show 2 * D = D * (1 + 1) by ring]; exact hj ▸ hv)
      · omega
    · have : D * 3 ≤ v := by rw [hj]; exact Nat.mul_le_mul_left _ (by omega)
      omega
  have hrD : v % D < D := Nat.mod_lt _ (by omega)
  constructor
  · calc D ≤ (k + 1) * 1 := by omega
      _ ≤ (k + 1) * (v % D) := Nat.mul_le_mul_left _ (by omega)
  · calc D ≤ (k + 1) * 1 := by omega
      _ ≤ (k + 1) * (D - v % D) := Nat.mul_le_mul_left _ (by omega)

/-- **Theorem A** (`FABLE_HEIGHT_FLOOR.md` §2). -/
theorem theoremA : TheoremAStatement := by
  intro k hq S hS hcard
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd hq Nat.not_prime_one
    · exact h
  -- Step 1
  by_cases hocc : ∀ c ∈ Icc 1 k, c ∈ S ∨ 2 * k + 1 - c ∈ S
  swap
  · push Not at hocc
    obtain ⟨c, hc, hc1, hc2⟩ := hocc
    exact grid_step hq hS hc hc1 hc2
  -- Step 2
  have hinj := classes_injOn hS hcard hocc
  -- Step 3
  by_cases h1 : 1 ∉ S
  · exact step_one_absent hS h1
  push Not at h1
  -- Step 4
  have h2k : 2 * k ∉ S := by
    intro h
    have := hinj h1 h (by simp only [cls]; omega)
    omega
  by_cases hkS : k ∈ S
  · have hk1 : k + 1 ∉ S := by
      intro h
      have := hinj hkS h (by simp only [cls]; omega)
      omega
    exact step_one_present hk hS h2k (Or.inr rfl) hk1
  · exact step_one_present hk hS h2k (Or.inl rfl) hkS

/-- Theorem A specialised: `LonelyRunnerHeight k (2k)` when `2k+1` is prime. -/
theorem lonelyRunnerHeight_two_k {k : ℕ} (hq : (2 * k + 1).Prime) :
    LonelyRunnerHeight k (2 * k) :=
  fun S hS hcard => theoremA k hq S hS hcard

end TheoremA
end LRC
