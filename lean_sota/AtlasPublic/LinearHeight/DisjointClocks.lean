module

public import Mathlib
public import Atlas.LonelyRunner.Defs

/-!
# Linear height: disjoint clocks, one prime, coprime windows, and the box `[1, 2k]` at prime `2k+1`

Sources:
* `campaigns/2026-12-10_overnight_families/FABLE_DENSE.md`, section 2.1 (clocks (C1), (C2)),
  section 2.2 (Theorem M, the pigeonhole over pairwise disjoint bad sets), section 2.3
  (Corollary P: one prime `Q` with `N + H/2 < Q ≤ 2N`), section 2.4 (Corollary J: `H ≤ 3N/2` and
  a coprime `Q` in every window `(H + j, 2N]`).
* `campaigns/2026-12-10_overnight_families/FABLE_HEIGHT_FLOOR.md`, section 2 (Theorem A: if
  `2k+1` is prime, every `k`-subset of `[1, 2k]` has a lonely time).
* The Lean proof of Theorem A in `campaigns/2026-12-11_lean_family/LRCFamily/LRCFamily/TheoremA.lean`
  uses that project's own definitions (`distZ`, `LonelyRunnerFor`). Here the same theorem is
  proved again, self-contained, with the Atlas definitions `dist1` and `HasLR`.

Throughout `N = k + 1`, and `Clears k S` says that one real time puts every speed of the finite
set `S` at distance at least `1/(k+1)` from the integers.

What is proved here:

* `clears_of_reciprocal_clock` (C1): the time `1/j`, `1 ≤ j ≤ N`, clears every set with no
  multiple of `j`.
* `clears_of_inverse_clock` (C2): for `b` coprime to `Q`, `Q ≤ 2N`, the time `a/Q` with
  `a b ≡ 1 (mod Q)` clears every set of speeds in `[1, Q-1]` that avoids `b` and `Q - b`.
* `clears_of_disjoint_clocks`: the pigeonhole of Theorem M. If each index `i ∈ [1, N]` has a
  clock that clears `S` as soon as no speed of `S` is labelled `i`, a set with at most `k`
  elements is cleared.
* `clears_of_prime_window` (Corollary P): `Q` prime, `2N + H < 2Q`, `Q ≤ 2N`; every `k`-subset
  of `[1, H]` is cleared.
* `exists_coprime_in_window`: a window `(H + j, 2N]` with at least `j` integers contains some
  `Q` coprime to `j`.
* `clears_of_coprime_windows` (Corollary J): `2H ≤ 3N`, and every `j` with `N - H/2 < j ≤ N/2`
  has some `Q ∈ (H + j, 2N]` coprime to `j`; every `k`-subset of `[1, H]` is cleared.
* `clears_seven_fifths_of_coprime_windows`: Corollary J at `H = ⌊7N/5⌋`.
* `clears_of_prime_two_mul_add_one`, `hasLR_of_prime_two_mul_add_one` (Theorem A): if `2k+1` is
  prime, every `k`-subset of `[1, 2k]`, and every injective `v : Fin k → ℕ` with values in
  `[1, 2k]`, has the lonely runner property.

* `hasLR_of_height_nine_fifths`: for every `74 ≤ k ≤ 1100000`, any `k` positive integer speeds
  with `5 v ≤ 9 k` have the lonely runner property. This is Corollary P along a chain of 192
  primes (generated block at the end of the file; primality by `norm_num`).

NOT formalized: that the window hypothesis of Corollary J holds at `H = ⌊7N/5⌋` for every `k`
outside `{3, 4, 5, 7, 9, 13}` (an inclusion–exclusion count for `N ≥ 10240` and a finite
computation below), the census for those six `k`, the general matching form of Theorem M, and
the height `9k/5` for `k ≤ 73` (Corollary P fails at 18 of those `k`; they need Theorem M).
-/

@[expose] public section

namespace Atlas.LinearHeight

open Finset LonelyRunner

/-- One real time puts every speed of `S` at distance at least `1/(k+1)` from the integers. -/
def Clears (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ S, 1 / ((k : ℝ) + 1) ≤ dist1 (t * (v : ℝ))

/-- Exact integer test for the time `c/m` and the speed `v`: the residue `r = v c mod m` has
`(k+1) r ≥ m` and `(k+1)(m - r) ≥ m`. -/
def GridGood (k m c v : ℕ) : Prop :=
  m ≤ (k + 1) * ((v * c) % m) ∧ m ≤ (k + 1) * (m - (v * c) % m)

/-- Distance to the nearest integer of a ratio of naturals. -/
theorem dist1_natCast_div (a m : ℕ) :
    dist1 ((a : ℝ) / (m : ℝ)) = ((min (a % m) (m - a % m) : ℕ) : ℝ) / (m : ℝ) := by
  unfold dist1
  exact abs_sub_round_div_natCast_eq

/-- The integer test implies the real inequality at the time `c/m`. -/
theorem dist1_of_gridGood {k m : ℕ} (hm : 0 < m) (c v : ℕ) (h : GridGood k m c v) :
    1 / ((k : ℝ) + 1) ≤ dist1 ((c : ℝ) / (m : ℝ) * (v : ℝ)) := by
  have hrw : (c : ℝ) / (m : ℝ) * (v : ℝ) = ((v * c : ℕ) : ℝ) / (m : ℝ) := by
    push_cast; ring
  rw [hrw, dist1_natCast_div]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hkR hmR, one_mul]
  obtain ⟨h1, h2⟩ := h
  have hnat : m ≤ min ((v * c) % m) (m - (v * c) % m) * (k + 1) := by
    rcases le_total ((v * c) % m) (m - (v * c) % m) with hle | hle
    · rw [min_eq_left hle, mul_comm]; exact h1
    · rw [min_eq_right hle, mul_comm]; exact h2
  exact_mod_cast hnat

/-- A grid time that passes the integer test on `S` clears `S`. -/
theorem clears_of_grid {k m : ℕ} (hm : 0 < m) (c : ℕ) {S : Finset ℕ}
    (h : ∀ v ∈ S, GridGood k m c v) : Clears k S :=
  ⟨(c : ℝ) / (m : ℝ), fun v hv => dist1_of_gridGood hm c v (h v hv)⟩

/-- (C1), pointwise: at the time `1/j`, `j ≤ k+1`, a speed that is not a multiple of `j`
passes. -/
theorem gridGood_one_of_not_dvd {k j v : ℕ} (hj0 : 0 < j) (hj : j ≤ k + 1) (hv : ¬ j ∣ v) :
    GridGood k j 1 v := by
  unfold GridGood
  rw [mul_one]
  have hr0 : v % j ≠ 0 := fun h => hv (Nat.dvd_of_mod_eq_zero h)
  have hrj : v % j < j := Nat.mod_lt _ hj0
  constructor
  · calc j ≤ (k + 1) * 1 := by omega
      _ ≤ (k + 1) * (v % j) := Nat.mul_le_mul_left _ (by omega)
  · calc j ≤ (k + 1) * 1 := by omega
      _ ≤ (k + 1) * (j - v % j) := Nat.mul_le_mul_left _ (by omega)

/-- (C1): the time `1/j` clears every set that contains no multiple of `j`. -/
theorem clears_of_reciprocal_clock {k j : ℕ} {S : Finset ℕ} (hj0 : 0 < j) (hj : j ≤ k + 1)
    (hS : ∀ v ∈ S, ¬ j ∣ v) : Clears k S :=
  clears_of_grid hj0 1 fun v hv => gridGood_one_of_not_dvd hj0 hj (hS v hv)

/-- (C2), pointwise: if `i a ≡ 1 (mod Q)` and `Q ≤ 2(k+1)`, then at the time `a/Q` every speed
`0 < v < Q` other than `i` and `Q - i` passes (its residue is not `0`, `1` or `Q - 1`). -/
theorem gridGood_of_inverse {k Q i a v : ℕ} (hQ : Q ≤ 2 * (k + 1)) (hia : (i * a) % Q = 1)
    (hiQ : i < Q) (hv0 : 0 < v) (hvQ : v < Q) (hne : v ≠ i) (hsum : v + i ≠ Q) :
    GridGood k Q a v := by
  unfold GridGood
  have hQ2 : 2 ≤ Q := by
    rcases Q with _ | _ | Q
    · omega
    · rw [Nat.mod_one] at hia; omega
    · omega
  have h1 : i * a ≡ 1 [MOD Q] := by
    unfold Nat.ModEq
    rw [hia, Nat.mod_eq_of_lt (by omega)]
  have hrQ : (v * a) % Q < Q := Nat.mod_lt _ (by omega)
  have hmod : (v * a) % Q ≡ v * a [MOD Q] := Nat.mod_modEq _ _
  have hkey : (v * a) % Q * i ≡ v [MOD Q] := by
    have e1 : (v * a) % Q * i ≡ v * a * i [MOD Q] := hmod.mul_right i
    have e2 : v * (i * a) ≡ v * 1 [MOD Q] := h1.mul_left v
    rw [mul_one] at e2
    have e3 : v * a * i = v * (i * a) := by ring
    rw [e3] at e1
    exact e1.trans e2
  generalize (v * a) % Q = r at hrQ hkey ⊢
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hkey
    have hd : Q ∣ v := Nat.modEq_zero_iff_dvd.mp hkey.symm
    have := Nat.le_of_dvd hv0 hd
    omega
  have hr1 : r ≠ 1 := by
    intro h
    rw [h, one_mul] at hkey
    exact hne (Nat.ModEq.eq_of_lt_of_lt hkey hiQ hvQ).symm
  have hrm : r + 1 ≠ Q := by
    intro h
    have e1 : r * i + i ≡ v + i [MOD Q] := hkey.add_right i
    have e2 : r * i + i = Q * i := by rw [← h]; ring
    rw [e2] at e1
    have e3 : Q * i ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Q i)
    have hd : Q ∣ v + i := Nat.modEq_zero_iff_dvd.mp (e1.symm.trans e3)
    obtain ⟨j, hj⟩ := hd
    rcases j with _ | _ | j
    · omega
    · omega
    · have : Q * 2 ≤ Q * (j + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  constructor
  · calc Q ≤ (k + 1) * 2 := by omega
      _ ≤ (k + 1) * r := Nat.mul_le_mul_left _ (by omega)
  · calc Q ≤ (k + 1) * 2 := by omega
      _ ≤ (k + 1) * (Q - r) := Nat.mul_le_mul_left _ (by omega)

/-- (C2): for `b` coprime to `Q` and `1 < Q ≤ 2(k+1)`, the inverse clock `b⁻¹/Q` clears every
set of speeds in `[1, Q-1]` that contains neither `b` nor `Q - b`. -/
theorem clears_of_inverse_clock {k Q b : ℕ} {S : Finset ℕ} (hQ : Q ≤ 2 * (k + 1)) (hQ1 : 1 < Q)
    (hb : b < Q) (hcop : Nat.Coprime b Q)
    (hS : ∀ v ∈ S, 0 < v ∧ v < Q ∧ v ≠ b ∧ v + b ≠ Q) : Clears k S := by
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hQ1
  exact clears_of_grid (by omega) a fun v hv =>
    gridGood_of_inverse hQ ha hb (hS v hv).1 (hS v hv).2.1 (hS v hv).2.2.1 (hS v hv).2.2.2

/-- The pigeonhole of Theorem M. Label every speed by `idx v`. If for each `i ∈ [1, k+1]` the
set `S` is cleared as soon as no speed of `S` has label `i`, then every `S` with at most `k`
elements is cleared (one of the `k+1` labels is unused). -/
theorem clears_of_disjoint_clocks {k : ℕ} {S : Finset ℕ} (hcard : S.card ≤ k) (idx : ℕ → ℕ)
    (hclock : ∀ i ∈ Icc 1 (k + 1), (∀ v ∈ S, idx v ≠ i) → Clears k S) : Clears k S := by
  have hex : ∃ i ∈ Icc 1 (k + 1), i ∉ S.image idx := by
    by_contra hcon
    have hsub : Icc 1 (k + 1) ⊆ S.image idx := by
      intro i hi
      by_contra hni
      exact hcon ⟨i, hi, hni⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : (S.image idx).card ≤ S.card := card_image_le
    omega
  obtain ⟨i, hi, hiS⟩ := hex
  exact hclock i hi fun v hv h => hiS (mem_image.2 ⟨v, hv, h⟩)

/-- **Corollary P** (`FABLE_DENSE.md` section 2.3). If `Q` is prime with `N + H/2 < Q ≤ 2N`
(`N = k+1`), every set of at most `k` integers in `[1, H]` is cleared. -/
theorem clears_of_prime_window (k H Q : ℕ) (hQ : Q.Prime) (hlo : 2 * (k + 1) + H < 2 * Q)
    (hhi : Q ≤ 2 * (k + 1)) {S : Finset ℕ} (hS : S ⊆ Icc 1 H) (hcard : S.card ≤ k) :
    Clears k S := by
  refine clears_of_disjoint_clocks hcard (fun v => if v ≤ k + 1 then v else Q - v) ?_
  intro i hi hidx
  rw [mem_Icc] at hi
  have hiS : i ∉ S := by
    intro h
    have := hidx i h
    simp only [hi.2, ↓reduceIte] at this
    exact this rfl
  by_cases h2 : 2 * i ≤ H
  · -- the inverse clock of `i` modulo `Q`; its bad set is `{i, Q - i}`
    have hcop : Nat.Coprime i Q := (Nat.coprime_of_lt_prime (by omega) (by omega) hQ).symm
    refine clears_of_inverse_clock hhi hQ.one_lt (by omega) hcop fun v hv => ?_
    have hv' := mem_Icc.1 (hS hv)
    refine ⟨by omega, by omega, fun h => hiS (h ▸ hv), fun h => ?_⟩
    have hvN : ¬ v ≤ k + 1 := by omega
    have := hidx v hv
    simp only [hvN, ↓reduceIte] at this
    omega
  · -- the reciprocal clock `1/i`; the only multiple of `i` in `[1, H]` is `i`
    refine clears_of_reciprocal_clock (by omega) hi.2 fun v hv hdvd => ?_
    have hv' := mem_Icc.1 (hS hv)
    obtain ⟨j, hj⟩ := hdvd
    rcases j with _ | _ | j
    · omega
    · rw [zero_add, mul_one] at hj; exact hiS (hj ▸ hv)
    · have : i * 2 ≤ i * (j + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega

/-- A window `(H + j, 2N]` that contains at least `j` integers (`H + 2j ≤ 2N`) contains some
`Q ≡ 1 (mod j)`, which is coprime to `j`. -/
theorem exists_coprime_in_window {H j M : ℕ} (hj : 0 < j) (hw : H + 2 * j ≤ M) :
    ∃ Q, H + j < Q ∧ Q ≤ M ∧ Nat.Coprime j Q := by
  refine ⟨j * ((H + j - 1) / j + 1) + 1, ?_, ?_, ?_⟩
  · have h1 := Nat.div_add_mod (H + j - 1) j
    have h2 := Nat.mod_lt (H + j - 1) hj
    have h3 : j * ((H + j - 1) / j + 1) = j * ((H + j - 1) / j) + j := by ring
    generalize j * ((H + j - 1) / j) = P at h1 h3
    generalize (H + j - 1) % j = R at h1 h2
    omega
  · have h1 := Nat.div_add_mod (H + j - 1) j
    have h3 : j * ((H + j - 1) / j + 1) = j * ((H + j - 1) / j) + j := by ring
    generalize j * ((H + j - 1) / j) = P at h1 h3
    generalize (H + j - 1) % j = R at h1
    omega
  · rw [Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right j

/-- **Corollary J** (`FABLE_DENSE.md` section 2.4). Let `N = k+1` and `H ≤ 3N/2`. Suppose every
`j` with `N - H/2 < j ≤ N/2` has some `Q ∈ (H + j, 2N]` coprime to `j`. Then every set of at
most `k` integers in `[1, H]` is cleared. -/
theorem clears_of_coprime_windows (k H : ℕ) (hH : 2 * H ≤ 3 * (k + 1))
    (hfree : ∀ j, 2 * (k + 1) < H + 2 * j → 2 * j ≤ k + 1 →
      ∃ Q, H + j < Q ∧ Q ≤ 2 * (k + 1) ∧ Nat.Coprime j Q)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 H) (hcard : S.card ≤ k) : Clears k S := by
  refine clears_of_disjoint_clocks hcard
    (fun v => if v ≤ k + 1 then v else if 2 ∣ v then v / 2 else 0) ?_
  intro i hi hidx
  rw [mem_Icc] at hi
  have hiS : i ∉ S := by
    intro h
    have := hidx i h
    simp only [hi.2, ↓reduceIte] at this
    exact this rfl
  by_cases h2 : 2 * i ≤ k + 1
  · -- `i` is free: an inverse clock modulo some `Q > H + i` has bad set `{i}` inside `[1, H]`
    obtain ⟨Q, hQlo, hQhi, hcop⟩ : ∃ Q, H + i < Q ∧ Q ≤ 2 * (k + 1) ∧ Nat.Coprime i Q := by
      by_cases hwin : 2 * (k + 1) < H + 2 * i
      · exact hfree i hwin h2
      · exact exists_coprime_in_window (by omega) (by omega)
    refine clears_of_inverse_clock hQhi (by omega) (by omega) hcop fun v hv => ?_
    have hv' := mem_Icc.1 (hS hv)
    exact ⟨by omega, by omega, fun h => hiS (h ▸ hv), by omega⟩
  · -- `N/2 < i ≤ N`: the reciprocal clock `1/i`; multiples of `i` in `[1, H]` are `i` and `2i`
    refine clears_of_reciprocal_clock (by omega) hi.2 fun v hv hdvd => ?_
    have hv' := mem_Icc.1 (hS hv)
    obtain ⟨j, hj⟩ := hdvd
    rcases j with _ | _ | _ | j
    · omega
    · rw [zero_add, mul_one] at hj; exact hiS (hj ▸ hv)
    · have hv2 : v = 2 * i := by omega
      have hvN : ¬ v ≤ k + 1 := by omega
      have h2v : 2 ∣ v := ⟨i, hv2⟩
      have := hidx v hv
      simp only [hvN, h2v, ↓reduceIte] at this
      omega
    · have : i * 3 ≤ i * (j + 1 + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega

/-- Corollary J at the height `H = ⌊7(k+1)/5⌋` of the "7/5 for every k" statement. The
hypothesis `hfree` is the number-theoretic input (a coprime in each window); it is not proved
here. -/
theorem clears_seven_fifths_of_coprime_windows (k : ℕ)
    (hfree : ∀ j, 2 * (k + 1) < 7 * (k + 1) / 5 + 2 * j → 2 * j ≤ k + 1 →
      ∃ Q, 7 * (k + 1) / 5 + j < Q ∧ Q ≤ 2 * (k + 1) ∧ Nat.Coprime j Q)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 (7 * (k + 1) / 5)) (hcard : S.card ≤ k) : Clears k S :=
  clears_of_coprime_windows k (7 * (k + 1) / 5) (by omega) hfree hS hcard

/-- **Theorem A** (`FABLE_HEIGHT_FLOOR.md` section 2), set form. If `2k+1` is prime, every set
of `k` integers in `[1, 2k]` is cleared. -/
theorem clears_of_prime_two_mul_add_one (k : ℕ) (hq : (2 * k + 1).Prime) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (2 * k)) (hcard : S.card = k) : Clears k S := by
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd hq Nat.not_prime_one
    · exact h
  -- Step 1: an unoccupied signed class `{c, q - c}`
  by_cases hocc : ∀ c ∈ Icc 1 k, c ∈ S ∨ 2 * k + 1 - c ∈ S
  swap
  · push Not at hocc
    obtain ⟨c, hc, hc1, hc2⟩ := hocc
    rw [mem_Icc] at hc
    have hcop : Nat.Coprime c (2 * k + 1) :=
      (Nat.coprime_of_lt_prime (by omega) (by omega) hq).symm
    refine clears_of_inverse_clock (by omega) (by omega) (by omega) hcop fun v hv => ?_
    have hv' := mem_Icc.1 (hS hv)
    refine ⟨by omega, by omega, fun h => hc1 (h ▸ hv), fun h => hc2 ?_⟩
    rw [show 2 * k + 1 - c = v by omega]; exact hv
  -- Step 2: every class is occupied, so the class map is injective on `S`
  have hinj : Set.InjOn (fun v => min v (2 * k + 1 - v)) (S : Set ℕ) := by
    have hsub : Icc 1 k ⊆ S.image (fun v => min v (2 * k + 1 - v)) := by
      intro c hc
      have hc' := mem_Icc.1 hc
      rcases hocc c hc with h | h
      · exact mem_image.2 ⟨c, h, by omega⟩
      · exact mem_image.2 ⟨_, h, by omega⟩
    have hcard' : (S.image (fun v => min v (2 * k + 1 - v))).card = S.card := by
      refine le_antisymm card_image_le ?_
      have := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      omega
    exact card_image_iff.1 hcard'
  -- Step 3: `1 ∉ S`, the time `1/(2(k+1))`
  by_cases h1 : 1 ∉ S
  · refine clears_of_grid (m := 2 * (k + 1)) (by omega) 1 fun v hv => ?_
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
  push Not at h1
  -- Step 4: `1 ∈ S`, so `2k ∉ S`; one of `k`, `k+1` is absent and its reciprocal clock works
  have h2k : 2 * k ∉ S := by
    intro h
    have := hinj (mem_coe.2 h1) (mem_coe.2 h) (by simp only; omega)
    omega
  have hD : ∃ D, (D = k ∨ D = k + 1) ∧ D ∉ S := by
    by_cases hkS : k ∈ S
    · refine ⟨k + 1, Or.inr rfl, fun h => ?_⟩
      have := hinj (mem_coe.2 hkS) (mem_coe.2 h) (by simp only; omega)
      omega
    · exact ⟨k, Or.inl rfl, hkS⟩
  obtain ⟨D, hD, hDS⟩ := hD
  have hD0 : 0 < D := by omega
  have hDle : D ≤ k + 1 := by omega
  refine clears_of_reciprocal_clock (j := D) hD0 hDle fun v hv hdvd => ?_
  have hv' := mem_Icc.1 (hS hv)
  obtain ⟨j, hj⟩ := hdvd
  rcases j with _ | _ | _ | j
  · omega
  · rw [zero_add, mul_one] at hj; exact hDS (hj ▸ hv)
  · rcases hD with rfl | rfl
    · exact h2k (by rw [show 2 * D = v by omega]; exact hv)
    · omega
  · have : D * 3 ≤ D * (j + 1 + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- From the set form to the Atlas vector form `HasLR`. -/
theorem hasLR_of_clears {k : ℕ} (v : Fin k → ℕ) (h : Clears k (univ.image v)) : HasLR v := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun i => ht (v i) (mem_image_of_mem v (mem_univ i))⟩

/-- **Theorem A**, vector form with the Atlas definition `HasLR`: if `2k+1` is prime, every
`k` distinct speeds in `[1, 2k]` have the lonely runner property. -/
theorem hasLR_of_prime_two_mul_add_one (k : ℕ) (hq : (2 * k + 1).Prime) (v : Fin k → ℕ)
    (hinj : Function.Injective v) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 2 * k) : HasLR v := by
  refine hasLR_of_clears v (clears_of_prime_two_mul_add_one k hq ?_ ?_)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_Icc.2 (hv i)
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Corollary P, vector form. -/
theorem hasLR_of_prime_window (k H Q : ℕ) (hQ : Q.Prime) (hlo : 2 * (k + 1) + H < 2 * Q)
    (hhi : Q ≤ 2 * (k + 1)) (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ H) : HasLR v := by
  refine hasLR_of_clears v (clears_of_prime_window k H Q hQ hlo hhi ?_ ?_)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_Icc.2 (hv i)
  · calc (univ.image v).card ≤ (univ : Finset (Fin k)).card := card_image_le
      _ = k := by rw [card_univ, Fintype.card_fin]

/-- Corollary J, vector form. -/
theorem hasLR_of_coprime_windows (k H : ℕ) (hH : 2 * H ≤ 3 * (k + 1))
    (hfree : ∀ j, 2 * (k + 1) < H + 2 * j → 2 * j ≤ k + 1 →
      ∃ Q, H + j < Q ∧ Q ≤ 2 * (k + 1) ∧ Nat.Coprime j Q)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ H) : HasLR v := by
  refine hasLR_of_clears v (clears_of_coprime_windows k H hH hfree ?_ ?_)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_Icc.2 (hv i)
  · calc (univ.image v).card ≤ (univ : Finset (Fin k)).card := card_image_le
      _ = k := by rw [card_univ, Fintype.card_fin]

/-- Sanity instance of Theorem A (`k = 5`, `q = 11`): the hypotheses are satisfiable. -/
example {S : Finset ℕ} (hS : S ⊆ Icc 1 10) (hcard : S.card = 5) : Clears 5 S :=
  clears_of_prime_two_mul_add_one 5 (by norm_num) hS hcard

/-- Sanity instance of Corollary P (`k = 100`, `Q = 197`, `H = 191`): every `100` distinct
speeds in `[1, 191]` have the lonely runner property. -/
example (v : Fin 100 → ℕ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 191) : HasLR v :=
  hasLR_of_prime_window 100 191 197 (by norm_num) (by norm_num) (by norm_num) v hv

/-! ### The height `9k/5` on an explicit range (generated block)

Generated by `campaigns/2026-12-14_top20_verification/scripts/F_row9_gen_prime_chain.py 74 1100000 25`:
a chain of 192 primes; each prime `p` serves the interval `lo ≤ k ≤ hi` of the line that names it,
through Corollary P with `H = 9 * k / 5`. Primality is proved by `norm_num`. -/

/-- One link of the prime chain: the prime `p` serves every `k` with `lo ≤ k ≤ hi`. -/
theorem nineFifths_step (p lo hi : ℕ) (hp : p.Prime) (h1 : p ≤ 2 * (lo + 1))
    (h2 : 2 * (hi + 1) + 9 * hi / 5 < 2 * p) (k : ℕ) (hk1 : lo ≤ k) (hk2 : k ≤ hi)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v :=
  hasLR_of_prime_window k (9 * k / 5) p hp (by omega) (by omega) v
    fun i => ⟨(hv i).1, by have := (hv i).2; omega⟩

theorem nineFifths_chunk0 (k : ℕ) (hk1 : 74 ≤ k) (hk2 : k ≤ 245)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 77
  · exact nineFifths_step 149 74 77 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 82
  · exact nineFifths_step 157 78 82 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 87
  · exact nineFifths_step 167 83 87 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 90
  · exact nineFifths_step 173 88 90 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 94
  · exact nineFifths_step 181 91 94 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 99
  · exact nineFifths_step 191 95 99 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 104
  · exact nineFifths_step 199 100 104 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 110
  · exact nineFifths_step 211 105 110 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 116
  · exact nineFifths_step 223 111 116 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 122
  · exact nineFifths_step 233 117 122 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 126
  · exact nineFifths_step 241 123 126 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 131
  · exact nineFifths_step 251 127 131 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 137
  · exact nineFifths_step 263 132 137 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 145
  · exact nineFifths_step 277 138 145 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 153
  · exact nineFifths_step 293 146 153 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 161
  · exact nineFifths_step 307 154 161 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c16 : k ≤ 166
  · exact nineFifths_step 317 162 166 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c17 : k ≤ 173
  · exact nineFifths_step 331 167 173 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c18 : k ≤ 183
  · exact nineFifths_step 349 174 183 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c19 : k ≤ 192
  · exact nineFifths_step 367 184 192 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c20 : k ≤ 201
  · exact nineFifths_step 383 193 201 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c21 : k ≤ 210
  · exact nineFifths_step 401 202 210 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c22 : k ≤ 221
  · exact nineFifths_step 421 211 221 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c23 : k ≤ 232
  · exact nineFifths_step 443 222 232 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 467 233 245 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

theorem nineFifths_chunk1 (k : ℕ) (hk1 : 246 ≤ k) (hk2 : k ≤ 801)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 257
  · exact nineFifths_step 491 246 257 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 267
  · exact nineFifths_step 509 258 267 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 274
  · exact nineFifths_step 523 268 274 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 287
  · exact nineFifths_step 547 275 287 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 303
  · exact nineFifths_step 577 288 303 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 318
  · exact nineFifths_step 607 304 318 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 331
  · exact nineFifths_step 631 319 331 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 347
  · exact nineFifths_step 661 332 347 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 363
  · exact nineFifths_step 691 348 363 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 382
  · exact nineFifths_step 727 364 382 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 399
  · exact nineFifths_step 761 383 399 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 418
  · exact nineFifths_step 797 400 418 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 441
  · exact nineFifths_step 839 419 441 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 464
  · exact nineFifths_step 883 442 464 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 488
  · exact nineFifths_step 929 465 488 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 513
  · exact nineFifths_step 977 489 513 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c16 : k ≤ 536
  · exact nineFifths_step 1021 514 536 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c17 : k ≤ 562
  · exact nineFifths_step 1069 537 562 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c18 : k ≤ 590
  · exact nineFifths_step 1123 563 590 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c19 : k ≤ 621
  · exact nineFifths_step 1181 591 621 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c20 : k ≤ 650
  · exact nineFifths_step 1237 622 650 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c21 : k ≤ 685
  · exact nineFifths_step 1303 651 685 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c22 : k ≤ 722
  · exact nineFifths_step 1373 686 722 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c23 : k ≤ 761
  · exact nineFifths_step 1447 723 761 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 1523 762 801 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

theorem nineFifths_chunk2 (k : ℕ) (hk1 : 802 ≤ k) (hk2 : k ≤ 2790)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 842
  · exact nineFifths_step 1601 802 842 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 877
  · exact nineFifths_step 1669 843 877 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 922
  · exact nineFifths_step 1753 878 922 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 971
  · exact nineFifths_step 1847 923 971 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 1016
  · exact nineFifths_step 1933 972 1016 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 1067
  · exact nineFifths_step 2029 1017 1067 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 1124
  · exact nineFifths_step 2137 1068 1124 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 1184
  · exact nineFifths_step 2251 1125 1184 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 1247
  · exact nineFifths_step 2371 1185 1247 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 1303
  · exact nineFifths_step 2477 1248 1303 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 1372
  · exact nineFifths_step 2609 1304 1372 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 1442
  · exact nineFifths_step 2741 1373 1442 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 1518
  · exact nineFifths_step 2887 1443 1518 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 1597
  · exact nineFifths_step 3037 1519 1597 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 1678
  · exact nineFifths_step 3191 1598 1678 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 1767
  · exact nineFifths_step 3359 1679 1767 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c16 : k ≤ 1858
  · exact nineFifths_step 3533 1768 1858 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c17 : k ≤ 1956
  · exact nineFifths_step 3719 1859 1956 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c18 : k ≤ 2057
  · exact nineFifths_step 3911 1957 2057 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c19 : k ≤ 2163
  · exact nineFifths_step 4111 2058 2163 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c20 : k ≤ 2276
  · exact nineFifths_step 4327 2164 2276 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c21 : k ≤ 2393
  · exact nineFifths_step 4549 2277 2393 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c22 : k ≤ 2519
  · exact nineFifths_step 4789 2394 2519 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c23 : k ≤ 2651
  · exact nineFifths_step 5039 2520 2651 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 5303 2652 2790 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

theorem nineFifths_chunk3 (k : ℕ) (hk1 : 2791 ≤ k) (hk2 : k ≤ 9956)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 2936
  · exact nineFifths_step 5581 2791 2936 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 3088
  · exact nineFifths_step 5869 2937 3088 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 3248
  · exact nineFifths_step 6173 3089 3248 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 3415
  · exact nineFifths_step 6491 3249 3415 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 3595
  · exact nineFifths_step 6833 3416 3595 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 3785
  · exact nineFifths_step 7193 3596 3785 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 3985
  · exact nineFifths_step 7573 3786 3985 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 4190
  · exact nineFifths_step 7963 3986 4190 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 4408
  · exact nineFifths_step 8377 4191 4408 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 4641
  · exact nineFifths_step 8819 4409 4641 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 4885
  · exact nineFifths_step 9283 4642 4885 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 5141
  · exact nineFifths_step 9769 4886 5141 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 5406
  · exact nineFifths_step 10273 5142 5406 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 5683
  · exact nineFifths_step 10799 5407 5683 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 5983
  · exact nineFifths_step 11369 5684 5983 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 6298
  · exact nineFifths_step 11969 5984 6298 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c16 : k ≤ 6625
  · exact nineFifths_step 12589 6299 6625 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c17 : k ≤ 6972
  · exact nineFifths_step 13249 6626 6972 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c18 : k ≤ 7332
  · exact nineFifths_step 13933 6973 7332 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c19 : k ≤ 7713
  · exact nineFifths_step 14657 7333 7713 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c20 : k ≤ 8118
  · exact nineFifths_step 15427 7714 8118 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c21 : k ≤ 8542
  · exact nineFifths_step 16231 8119 8542 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c22 : k ≤ 8987
  · exact nineFifths_step 17077 8543 8987 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c23 : k ≤ 9461
  · exact nineFifths_step 17977 8988 9461 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 18919 9462 9956 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

theorem nineFifths_chunk4 (k : ℕ) (hk1 : 9957 ≤ k) (hk2 : k ≤ 35771)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 10479
  · exact nineFifths_step 19913 9957 10479 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 11030
  · exact nineFifths_step 20959 10480 11030 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 11611
  · exact nineFifths_step 22063 11031 11611 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 12214
  · exact nineFifths_step 23209 11612 12214 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 12852
  · exact nineFifths_step 24421 12215 12852 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 13527
  · exact nineFifths_step 25703 12853 13527 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 14232
  · exact nineFifths_step 27043 13528 14232 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 14979
  · exact nineFifths_step 28463 14233 14979 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 15767
  · exact nineFifths_step 29959 14980 15767 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 16594
  · exact nineFifths_step 31531 15768 16594 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 17468
  · exact nineFifths_step 33191 16595 17468 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 18388
  · exact nineFifths_step 34939 17469 18388 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 19356
  · exact nineFifths_step 36779 18389 19356 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 20374
  · exact nineFifths_step 38713 19357 20374 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 21447
  · exact nineFifths_step 40751 20375 21447 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 22558
  · exact nineFifths_step 42863 21448 22558 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c16 : k ≤ 23746
  · exact nineFifths_step 45119 22559 23746 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c17 : k ≤ 24994
  · exact nineFifths_step 47491 23747 24994 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c18 : k ≤ 26310
  · exact nineFifths_step 49991 24995 26310 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c19 : k ≤ 27688
  · exact nineFifths_step 52609 26311 27688 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c20 : k ≤ 29143
  · exact nineFifths_step 55373 27689 29143 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c21 : k ≤ 30668
  · exact nineFifths_step 58271 29144 30668 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c22 : k ≤ 32283
  · exact nineFifths_step 61339 30669 32283 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c23 : k ≤ 33982
  · exact nineFifths_step 64567 32284 33982 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 67967 33983 35771 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

theorem nineFifths_chunk5 (k : ℕ) (hk1 : 35772 ≤ k) (hk2 : k ≤ 128819)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 37650
  · exact nineFifths_step 71537 35772 37650 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 39625
  · exact nineFifths_step 75289 37651 39625 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 41705
  · exact nineFifths_step 79241 39626 41705 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 43897
  · exact nineFifths_step 83407 41706 43897 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 46208
  · exact nineFifths_step 87797 43898 46208 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 48641
  · exact nineFifths_step 92419 46209 48641 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 51201
  · exact nineFifths_step 97283 48642 51201 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 53892
  · exact nineFifths_step 102397 51202 53892 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 56724
  · exact nineFifths_step 107777 53893 56724 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 59703
  · exact nineFifths_step 113437 56725 59703 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 62835
  · exact nineFifths_step 119389 59704 62835 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 66141
  · exact nineFifths_step 125669 62836 66141 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 69622
  · exact nineFifths_step 132283 66142 69622 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 73284
  · exact nineFifths_step 139241 69623 73284 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 77137
  · exact nineFifths_step 146563 73285 77137 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 81197
  · exact nineFifths_step 154277 77138 81197 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c16 : k ≤ 85468
  · exact nineFifths_step 162391 81198 85468 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c17 : k ≤ 89961
  · exact nineFifths_step 170927 85469 89961 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c18 : k ≤ 94695
  · exact nineFifths_step 179923 89962 94695 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c19 : k ≤ 99678
  · exact nineFifths_step 189391 94696 99678 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c20 : k ≤ 104924
  · exact nineFifths_step 199357 99679 104924 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c21 : k ≤ 110447
  · exact nineFifths_step 209851 104925 110447 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c22 : k ≤ 116261
  · exact nineFifths_step 220897 110448 116261 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c23 : k ≤ 122379
  · exact nineFifths_step 232523 116262 122379 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 244759 122380 128819 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

theorem nineFifths_chunk6 (k : ℕ) (hk1 : 128820 ≤ k) (hk2 : k ≤ 464177)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 135598
  · exact nineFifths_step 257639 128820 135598 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 142726
  · exact nineFifths_step 271181 135599 142726 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 150236
  · exact nineFifths_step 285451 142727 150236 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 158137
  · exact nineFifths_step 300463 150237 158137 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 166457
  · exact nineFifths_step 316271 158138 166457 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 175211
  · exact nineFifths_step 332903 166458 175211 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 184432
  · exact nineFifths_step 350423 175212 184432 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 194134
  · exact nineFifths_step 368857 184433 194134 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 204346
  · exact nineFifths_step 388259 194135 204346 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 215099
  · exact nineFifths_step 408691 204347 215099 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 226416
  · exact nineFifths_step 430193 215100 226416 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 238331
  · exact nineFifths_step 452831 226417 238331 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 250872
  · exact nineFifths_step 476659 238332 250872 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 264068
  · exact nineFifths_step 501731 250873 264068 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 277966
  · exact nineFifths_step 528137 264069 277966 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 292594
  · exact nineFifths_step 555931 277967 292594 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c16 : k ≤ 307979
  · exact nineFifths_step 585163 292595 307979 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c17 : k ≤ 324183
  · exact nineFifths_step 615949 307980 324183 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c18 : k ≤ 341232
  · exact nineFifths_step 648343 324184 341232 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c19 : k ≤ 359190
  · exact nineFifths_step 682463 341233 359190 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c20 : k ≤ 378094
  · exact nineFifths_step 718381 359191 378094 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c21 : k ≤ 397994
  · exact nineFifths_step 756191 378095 397994 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c22 : k ≤ 418937
  · exact nineFifths_step 795983 397995 418937 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c23 : k ≤ 440974
  · exact nineFifths_step 837853 418938 440974 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 881939 440975 464177 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

theorem nineFifths_chunk7 (k : ℕ) (hk1 : 464178 ≤ k) (hk2 : k ≤ 1100000)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases c0 : k ≤ 488605
  · exact nineFifths_step 928351 464178 488605 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c1 : k ≤ 514319
  · exact nineFifths_step 977209 488606 514319 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c2 : k ≤ 541376
  · exact nineFifths_step 1028617 514320 541376 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c3 : k ≤ 569864
  · exact nineFifths_step 1082743 541377 569864 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c4 : k ≤ 599850
  · exact nineFifths_step 1139717 569865 599850 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c5 : k ≤ 631419
  · exact nineFifths_step 1199699 599851 631419 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c6 : k ≤ 664651
  · exact nineFifths_step 1262839 631420 664651 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c7 : k ≤ 699624
  · exact nineFifths_step 1329287 664652 699624 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c8 : k ≤ 736436
  · exact nineFifths_step 1399231 699625 736436 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c9 : k ≤ 775193
  · exact nineFifths_step 1472869 736437 775193 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c10 : k ≤ 815992
  · exact nineFifths_step 1550387 775194 815992 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c11 : k ≤ 858930
  · exact nineFifths_step 1631969 815993 858930 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c12 : k ≤ 904136
  · exact nineFifths_step 1717861 858931 904136 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c13 : k ≤ 951719
  · exact nineFifths_step 1808269 904137 951719 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c14 : k ≤ 1001810
  · exact nineFifths_step 1903441 951720 1001810 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  by_cases c15 : k ≤ 1054536
  · exact nineFifths_step 2003621 1001811 1054536 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv
  exact nineFifths_step 2109067 1054537 1100000 (by norm_num) (by norm_num) (by norm_num) k (by omega) (by omega) v hv

/-- **Height `9k/5` on the range `74 ≤ k ≤ 1100000`.** Any `k` positive integer speeds, each
at most `9k/5`, have the lonely runner property (distinctness is not needed). Proof: Corollary P
along a chain of 192 primes. -/
theorem hasLR_of_height_nine_fifths (k : ℕ) (hlo : 74 ≤ k) (hhi : k ≤ 1100000)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 9 * k) : HasLR v := by
  by_cases d0 : k ≤ 245
  · exact nineFifths_chunk0 k (by omega) d0 v hv
  by_cases d1 : k ≤ 801
  · exact nineFifths_chunk1 k (by omega) d1 v hv
  by_cases d2 : k ≤ 2790
  · exact nineFifths_chunk2 k (by omega) d2 v hv
  by_cases d3 : k ≤ 9956
  · exact nineFifths_chunk3 k (by omega) d3 v hv
  by_cases d4 : k ≤ 35771
  · exact nineFifths_chunk4 k (by omega) d4 v hv
  by_cases d5 : k ≤ 128819
  · exact nineFifths_chunk5 k (by omega) d5 v hv
  by_cases d6 : k ≤ 464177
  · exact nineFifths_chunk6 k (by omega) d6 v hv
  exact nineFifths_chunk7 k (by omega) (by omega) v hv

/-- The height `7(k+1)/5` on the same range: a weaker consequence of
`hasLR_of_height_nine_fifths` (since `7(k+1) ≤ 9k` for `k ≥ 4`), recorded because it is the
"7/5" statement restricted to `74 ≤ k ≤ 1100000`. Not generated. -/
theorem hasLR_of_height_seven_fifths_range (k : ℕ) (hlo : 74 ≤ k) (hhi : k ≤ 1100000)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ 5 * v i ≤ 7 * (k + 1)) : HasLR v :=
  hasLR_of_height_nine_fifths k hlo hhi v fun i => ⟨(hv i).1, by have := (hv i).2; omega⟩

end Atlas.LinearHeight

#print axioms Atlas.LinearHeight.hasLR_of_prime_two_mul_add_one
#print axioms Atlas.LinearHeight.hasLR_of_prime_window
#print axioms Atlas.LinearHeight.hasLR_of_coprime_windows
#print axioms Atlas.LinearHeight.clears_seven_fifths_of_coprime_windows
#print axioms Atlas.LinearHeight.hasLR_of_height_nine_fifths
#print axioms Atlas.LinearHeight.hasLR_of_height_seven_fifths_range
