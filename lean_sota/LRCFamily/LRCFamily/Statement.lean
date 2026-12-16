import Mathlib

/-!
# The Lonely Runner Conjecture: canonical statements

This file fixes the statements. It is meant to be read by a referee. Every definition is
one line, and nothing below the `## Definitions` section is needed to understand
what the family targets say.

## Conventions (and why)

* **Distance to the nearest integer.** `distZ x := |x - round x|`.
  Mathlib's `round x` is `⌊x + 1/2⌋` (`round_eq`), and Mathlib proves
  `|x - round x| = min (fract x) (1 - fract x)` (`abs_sub_round_eq_min`) and
  `|x - round x| ≤ |x - z|` for every integer `z` (`round_le`). So `distZ x` is
  exactly `‖x‖ = min_{z ∈ ℤ} |x - z|`, the usual quantity in the LRC literature.
  We re-prove both facts below as `distZ_eq_min_fract` and `distZ_le_abs_sub_int`
  so that the reader does not have to trust the choice. (It is also the norm of
  `x` in `UnitAddCircle`, see `distZ_eq_norm`.)

* **Speeds.** A roster is a `Finset ℕ` of *positive* integers. We use `Finset ℕ` plus an
  explicit positivity hypothesis rather than `Finset ℕ+`, because the arithmetic in the
  proofs is ordinary ℕ arithmetic. The positivity hypothesis matters: a speed `0` would
  make every roster fail (`distZ 0 = 0`).

* **Normalisation.** The "k + 1 runners, one of them at speed 0" formulation is
  the same as "k positive speeds and a time `t` with `‖v t‖ ≥ 1/(k+1)` for all `v`".
  Integer speeds are the standard reduction (Bohman–Holzman–Kleitman); we state only the
  integer form, which is what every family theorem in the campaign is about.
-/

open Finset

namespace LRC

/-! ## Definitions -/

/-- Distance from `x` to the nearest integer, `‖x‖`. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - round x|

/-- The roster `S` (a finite set of speeds) satisfies the lonely runner bound for `k`:
some time `t` puts every runner at distance at least `1/(k+1)` from the origin.
(`k` is a parameter, normally `S.card`.) -/
def LonelyRunnerFor (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ S, (1 : ℝ) / (k + 1) ≤ distZ (v * t)

/-- LRC(k): every roster of `k` distinct positive integer speeds has a lonely time. -/
def LonelyRunner (k : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = k → (∀ v ∈ S, 0 < v) → LonelyRunnerFor k S

/-- The full conjecture. -/
def LonelyRunnerConjecture : Prop := ∀ k : ℕ, LonelyRunner k

/-! ## Family targets (statements only) -/

/-- Target 1: LRC(k) for every `k` with `2k+1` prime. -/
def FamilyTwoKPlusOnePrime : Prop := ∀ k : ℕ, (2 * k + 1).Prime → LonelyRunner k

/-- Target 2: LRC(k) for every `k` with `k+1` prime. -/
def FamilyKPlusOnePrime : Prop := ∀ k : ℕ, (k + 1).Prime → LonelyRunner k

/-- Bounded-height LRC: every `k`-roster inside `[1, H]` has a lonely time. -/
def LonelyRunnerHeight (k H : ℕ) : Prop :=
  ∀ S ⊆ Icc 1 H, S.card = k → LonelyRunnerFor k S

/-- Tao's question (max speed ≤ 2k), for every `k`. Open in general. -/
def TaoTwoK : Prop := ∀ k : ℕ, LonelyRunnerHeight k (2 * k)

/-- **Theorem A** of `FABLE_HEIGHT_FLOOR.md` (known true; proved in `LRCFamily.TheoremA`):
when `2k+1` is prime, every `k`-subset of `[1, 2k]` has a lonely time. -/
def TheoremAStatement : Prop :=
  ∀ k : ℕ, (2 * k + 1).Prime → ∀ S ⊆ Icc 1 (2 * k), S.card = k → LonelyRunnerFor k S

/-- `q`-free rosters (no speed divisible by `q`). -/
def QFree (q : ℕ) (S : Finset ℕ) : Prop := ∀ v ∈ S, ¬ q ∣ v

/-- **Theorem C** of `FABLE_HEIGHT_FLOOR.md` (stated, not formalized; the paper proof is
for `k ≥ 38` plus a computation): `q = 2k+1` prime, `S` `q`-free, max ≤ `3k+2`. -/
def TheoremCStatement : Prop :=
  ∀ k : ℕ, (2 * k + 1).Prime → ∀ S ⊆ Icc 1 (3 * k + 2), S.card = k →
    QFree (2 * k + 1) S → LonelyRunnerFor k S

/-- **Theorem B(i)** of `FABLE_HEIGHT_FLOOR.md` (stated, not formalized): `q = 2k+1 ≥ 11`
prime, `S` `q`-free, `1 ∉ S`, max ≤ `4k−2`. -/
def TheoremBiStatement : Prop :=
  ∀ k : ℕ, 5 ≤ k → (2 * k + 1).Prime → ∀ S ⊆ Icc 2 (4 * k - 2), S.card = k →
    QFree (2 * k + 1) S → LonelyRunnerFor k S

/-! ## Sanity lemmas about `distZ` -/

theorem distZ_eq_min_fract (x : ℝ) : distZ x = min (Int.fract x) (1 - Int.fract x) :=
  abs_sub_round_eq_min x

theorem distZ_le_abs_sub_int (x : ℝ) (z : ℤ) : distZ x ≤ |x - z| := round_le x z

theorem distZ_eq_norm (x : ℝ) : distZ x = ‖(x : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]; rfl

theorem distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

theorem distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

theorem distZ_add_int (x : ℝ) (n : ℤ) : distZ (x + n) = distZ x := by
  simp [distZ, round_add_intCast]

theorem distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  rw [distZ_eq_norm, distZ_eq_norm, AddCircle.coe_neg, norm_neg]

theorem distZ_intCast (n : ℤ) : distZ n = 0 := by simp [distZ]

theorem continuous_distZ : Continuous distZ := by
  have : distZ = fun x : ℝ => ‖(x : UnitAddCircle)‖ := funext distZ_eq_norm
  rw [this]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

/-- `distZ (m / n) = min (m % n) (n - m % n) / n` for naturals. -/
theorem distZ_natCast_div (m n : ℕ) :
    distZ ((m : ℝ) / n) = (min (m % n) (n - m % n) : ℕ) / n :=
  abs_sub_round_div_natCast_eq

/-! ## Sanity lemmas about the statements -/

/-- Periodicity: a lonely time can always be taken in `[0, 1)`. -/
theorem lonelyRunnerFor_iff_Ico (k : ℕ) (S : Finset ℕ) :
    LonelyRunnerFor k S ↔ ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ S, (1 : ℝ) / (k + 1) ≤ distZ (v * t) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, fun v hv => ?_⟩
    have : (v : ℝ) * Int.fract t = v * t + ((-(v * ⌊t⌋ : ℤ)) : ℤ) := by
      rw [Int.fract]; push_cast; ring
    rw [this, distZ_add_int]; exact ht v hv
  · rintro ⟨t, -, ht⟩; exact ⟨t, ht⟩

/-- Monotonicity in the roster. -/
theorem LonelyRunnerFor.mono {k : ℕ} {S T : Finset ℕ} (h : LonelyRunnerFor k T) (hST : S ⊆ T) :
    LonelyRunnerFor k S := by
  obtain ⟨t, ht⟩ := h; exact ⟨t, fun v hv => ht v (hST hv)⟩

/-- **Tightness.** The consecutive roster `{1, …, k}` cannot do better than `1/(k+1)`:
at every time some runner is within `1/(k+1)` of an integer (Dirichlet). -/
theorem consecutive_tight (k : ℕ) (hk : 0 < k) (t : ℝ) :
    ∃ v ∈ Icc 1 k, distZ (v * t) ≤ 1 / (k + 1) := by
  obtain ⟨j, n, hn0, hnk, h⟩ := Real.exists_int_int_abs_mul_sub_le t hk
  lift n to ℕ using hn0.le
  refine ⟨n, mem_Icc.2 ⟨by exact_mod_cast hn0, by exact_mod_cast hnk⟩, ?_⟩
  calc distZ (n * t) ≤ |(n : ℝ) * t - j| := distZ_le_abs_sub_int _ _
    _ = |((n : ℤ) : ℝ) * t - j| := by push_cast; rfl
    _ ≤ 1 / (k + 1) := h

theorem lonelyRunner_zero : LonelyRunner 0 := by
  intro S hS _
  rw [card_eq_zero] at hS; subst hS
  exact ⟨0, by simp⟩

theorem lonelyRunner_one : LonelyRunner 1 := by
  intro S hS hpos
  obtain ⟨v, rfl⟩ := card_eq_one.1 hS
  have hv : (0 : ℝ) < v := by exact_mod_cast hpos v (mem_singleton_self v)
  refine ⟨1 / (2 * v), fun w hw => ?_⟩
  rw [mem_singleton] at hw; subst hw
  have : (w : ℝ) * (1 / (2 * w)) = (1 : ℕ) / (2 : ℕ) := by field_simp; norm_num
  rw [this, distZ_natCast_div]; norm_num

end LRC
