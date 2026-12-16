import LNCover

/-!
# PHLib: rules, the finite check FC(r), rosters and gains for track PH

Track `LN2_lean_ph` of the campaign `campaigns/2026-12-08_unified_theory/`.  Core Lean 4.33 only
(no Mathlib).  Builds on LN's verified covering checker `LNCover` (track `LN_lean`, used unchanged).
Time is rational throughout (core Lean has no reals).

Conventions (PH §1, LN §1).  A runner `⟨v, s⟩ : LNCover.Runner` is at `v t − s`, so its phase is
`b = s` in PH's convention `‖v t − b‖`.  A *rule runner* `⟨x, α, β⟩` is a coefficient `x` with rule
phase `(α, β)`, meaning `b = α + β δ`.

Contents.
* `Rule`, `FC`: a rule `(R, S, A)` and the finite check FC(r) of PH §2.1, stated literally:
  for every `q ∈ R ∪ S`, every `k` with `0 ≤ k < q` and `gcd(k, q/2) = 1`, and every rational
  `z ∈ [−1, 1]`, some runner `y ∈ S ∪ A` has `x_y k/q ≡ α_y (mod 1)` and
  `(β_y − 1) q/x_y ≤ z ≤ (β_y + 1) q/x_y`.
* `fcB`, `fcB_sound`: a Boolean checker for FC(r) and its soundness (`fcB r = true → FC r`).
* `roster`: the modified roster of PH §2.1 (base velocities `2, 4, …, 2N` at phase 0,
  `δ = 1/(N+1)`, rule applications `(r, s)` at scales `s`); `schemeApps`: the layered scheme of
  PH §2.3 (which rule at which scale); `CombHyp`: the hypotheses of PH's combination lemma
  other than FC (decidable; checked per instance, the lemma itself is not formalized).
* `QCover`, `GainQ`: closed covers at every rational time, and the rational-time form of
  "`E(n) ≥ E`"; `qcover_pad`: covers survive adding runners.
-/

namespace PHL

open LNCover

/-! ## Rules and the finite check FC(r) -/

/-- A rule runner: coefficient `x` with rule phase `(α, β)`, i.e. phase `b = α + β δ`. -/
structure RR where
  x : Nat
  α : Rat
  β : Rat
deriving Repr, DecidableEq

/-- A local rule `(R, S, A)`: `R` removed (even), `S` rephased (even), `A` added (odd). -/
structure Rule where
  R : List Nat
  S : List RR
  A : List RR
deriving Repr, DecidableEq

/-- The affected even coefficients, `R ∪ S`. -/
def Rule.qs (r : Rule) : List Nat := r.R ++ r.S.map RR.x

/-- `x·k/q ≡ α (mod 1)`. -/
def Aligned (q k : Nat) (y : RR) : Prop :=
  ∃ m : Int, ((y.x * k : Nat) : Rat) / (q : Rat) - y.α = (m : Rat)

/-- Left end of `I_x = [(β − 1) q/x, (β + 1) q/x]`. -/
def zlo (q : Nat) (y : RR) : Rat := (y.β - 1) * (q : Rat) / (y.x : Rat)

/-- Right end of `I_x = [(β − 1) q/x, (β + 1) q/x]`. -/
def zhi (q : Nat) (y : RR) : Rat := (y.β + 1) * (q : Rat) / (y.x : Rat)

/-- **FC(r)** (PH §2.1): for every `q ∈ R ∪ S` and every `k mod q` (`0 ≤ k < q`) with
`gcd(k, q/2) = 1`, the closed intervals `I_x` of the runners `x ∈ S ∪ A` with
`x·k/q ≡ α_x (mod 1)` cover `[−1, 1]` (every rational point of it). -/
def FC (r : Rule) : Prop :=
  ∀ q ∈ r.qs, ∀ k : Nat, k < q → Nat.gcd k (q / 2) = 1 →
    ∀ z : Rat, -1 ≤ z → z ≤ 1 →
      ∃ y ∈ r.S ++ r.A, Aligned q k y ∧ zlo q y ≤ z ∧ z ≤ zhi q y

/-! ### A sorting-free interval cover checker -/

/-- Every `z ∈ [lo, r]` lies in an interval of `L`. -/
def CovUpTo (L : List Iv) (lo r : Rat) : Prop :=
  ∀ z : Rat, lo ≤ z → z ≤ r → ∃ I ∈ L, I.1 ≤ z ∧ z ≤ I.2

/-- One step: an interval starting at or before `max lo acc` extends the reach to its right end. -/
def growStep (lo : Rat) (acc : Rat) (I : Iv) : Rat :=
  if ((decide (I.1 ≤ lo) || decide (I.1 ≤ acc)) && decide (acc < I.2)) = true then I.2 else acc

/-- One pass over the intervals. -/
def grow (lo : Rat) (l : List Iv) (acc : Rat) : Rat := l.foldl (growStep lo) acc

/-- Iterate passes until the reach is `≥ hi` (success), stops growing, or fuel runs out. -/
def coverIvB (lo hi : Rat) (L : List Iv) : Nat → Rat → Bool
  | 0, acc => decide (hi ≤ acc)
  | fuel + 1, acc => decide (hi ≤ acc) ||
      (decide (acc < grow lo L acc) && coverIvB lo hi L fuel (grow lo L acc))

theorem covUpTo_step (L : List Iv) (lo acc : Rat) (I : Iv) (hI : I ∈ L) (h : CovUpTo L lo acc) :
    CovUpTo L lo (growStep lo acc I) := by
  unfold growStep
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    intro z hz1 hz2
    by_cases hza : z ≤ acc
    · exact h z hz1 hza
    · refine ⟨I, hI, ?_, hz2⟩
      rcases hc.1 with h1 | h1
      · exact Rat.le_trans h1 hz1
      · exact Rat.le_trans h1 (Rat.le_of_lt (Rat.not_le.mp hza))
  · exact h

theorem covUpTo_grow (L : List Iv) (lo : Rat) :
    ∀ (l : List Iv), (∀ I ∈ l, I ∈ L) → ∀ acc, CovUpTo L lo acc → CovUpTo L lo (grow lo l acc)
  | [], _, _, h => h
  | I :: rest, hsub, acc, h => by
    show CovUpTo L lo (grow lo rest (growStep lo acc I))
    exact covUpTo_grow L lo rest (fun J hJ => hsub J (List.mem_cons_of_mem _ hJ)) _
      (covUpTo_step L lo acc I (hsub I List.mem_cons_self) h)

theorem coverIvB_sound (lo hi : Rat) (L : List Iv) :
    ∀ (fuel : Nat) (acc : Rat), coverIvB lo hi L fuel acc = true → CovUpTo L lo acc →
      ∀ z : Rat, lo ≤ z → z ≤ hi → ∃ I ∈ L, I.1 ≤ z ∧ z ≤ I.2
  | 0, acc, h, hc, z, h1, h2 => by
    simp only [coverIvB, decide_eq_true_eq] at h
    exact hc z h1 (Rat.le_trans h2 h)
  | fuel + 1, acc, h, hc, z, h1, h2 => by
    simp only [coverIvB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨_, h⟩
    · exact hc z h1 (Rat.le_trans h2 h)
    · exact coverIvB_sound lo hi L fuel _ h (covUpTo_grow L lo L (fun _ hI => hI) acc hc) z h1 h2

theorem covUpTo_below (L : List Iv) (lo r : Rat) (h : r < lo) : CovUpTo L lo r := by
  intro z h1 h2
  exact absurd (Rat.le_trans h1 h2) (Rat.not_le.mpr h)

/-! ### The Boolean FC checker and its soundness -/

/-- `x·k/q − α` is an integer (denominator 1). -/
def alignedB (q k : Nat) (y : RR) : Bool :=
  (((y.x * k : Nat) : Rat) / (q : Rat) - y.α).den == 1

/-- The interval `I_x` of a rule runner. -/
def ivOf (q : Nat) (y : RR) : Iv := (zlo q y, zhi q y)

/-- The intervals of the runners of `S ∪ A` aligned at `(q, k)`. -/
def alignedIvs (r : Rule) (q k : Nat) : List Iv := ((r.S ++ r.A).filter (alignedB q k)).map (ivOf q)

/-- The class `(q, k)` passes: its aligned intervals cover `[−1, 1]`. -/
def classOK (r : Rule) (q k : Nat) : Bool :=
  coverIvB (-1) 1 (alignedIvs r q k) ((alignedIvs r q k).length + 1) (-2)

/-- **The FC checker.** -/
def fcB (r : Rule) : Bool :=
  r.qs.all fun q => (List.range q).all fun k => (Nat.gcd k (q / 2) != 1) || classOK r q k

theorem rat_eq_num_of_den_eq_one (w : Rat) (h : w.den = 1) : w = ((w.num : Int) : Rat) :=
  Rat.ext (Rat.num_intCast w.num).symm (h.trans (Rat.den_intCast w.num).symm)

theorem aligned_of_alignedB {q k : Nat} {y : RR} (h : alignedB q k y = true) : Aligned q k y := by
  unfold alignedB at h
  have hd : (((y.x * k : Nat) : Rat) / (q : Rat) - y.α).den = 1 := by simpa using h
  exact ⟨_, rat_eq_num_of_den_eq_one _ hd⟩

/-- FC(r) restricted to the coefficients `q ∈ qs` (so `FC r` is `FCon r r.qs`). -/
def FCon (r : Rule) (qs : List Nat) : Prop :=
  ∀ q ∈ qs, ∀ k : Nat, k < q → Nat.gcd k (q / 2) = 1 →
    ∀ z : Rat, -1 ≤ z → z ≤ 1 →
      ∃ y ∈ r.S ++ r.A, Aligned q k y ∧ zlo q y ≤ z ∧ z ≤ zhi q y

/-- The checker restricted to `q ∈ qs`. -/
def fcOnB (r : Rule) (qs : List Nat) : Bool :=
  qs.all fun q => (List.range q).all fun k => (Nat.gcd k (q / 2) != 1) || classOK r q k

theorem fcOnB_sound (r : Rule) (qs : List Nat) (h : fcOnB r qs = true) : FCon r qs := by
  intro q hq k hk hg z hz1 hz2
  simp only [fcOnB, List.all_eq_true] at h
  have h2 := h q hq k (List.mem_range.mpr hk)
  have hc : classOK r q k = true := by
    simpa [hg] using h2
  unfold classOK at hc
  obtain ⟨I, hI, hz⟩ := coverIvB_sound (-1) 1 _ _ _ hc
    (covUpTo_below _ _ _ (by decide +kernel)) z hz1 hz2
  simp only [alignedIvs, List.mem_map, List.mem_filter] at hI
  obtain ⟨y, ⟨hy, hal⟩, rfl⟩ := hI
  exact ⟨y, hy, aligned_of_alignedB hal, hz.1, hz.2⟩

theorem FCon.append {r : Rule} {l1 l2 : List Nat} (h1 : FCon r l1) (h2 : FCon r l2) :
    FCon r (l1 ++ l2) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact h1 q h
  · exact h2 q h

theorem fc_of_fcon (r : Rule) (l : List Nat) (hl : r.qs = l) (h : FCon r l) : FC r := by
  subst hl; exact h

/-- **Soundness of the FC checker.** -/
theorem fcB_sound (r : Rule) (h : fcB r = true) : FC r :=
  fcOnB_sound r r.qs h

/-! ## Rosters (PH §2.1) and the layered scheme (PH §2.3) -/

/-- Action of the application `(r, s)` on the velocity `v` at radius `δ`: `none` if `v` is not
in its velocity set `{x s : x ∈ R ∪ S ∪ A}`; `some none` if `v` is removed; `some (some b)` if
`v` is present with phase `b = α + β δ`. -/
def actOn (δ : Rat) (r : Rule) (s v : Nat) : Option (Option Rat) :=
  if r.R.any (fun x => x * s == v) then some none
  else match r.S.find? (fun y => y.x * s == v) with
    | some y => some (some (y.α + y.β * δ))
    | none => match r.A.find? (fun y => y.x * s == v) with
      | some y => some (some (y.α + y.β * δ))
      | none => none

/-- Fractional part, `b mod 1 ∈ [0, 1)`. -/
def fract (b : Rat) : Rat := b - (b.floor : Rat)

/-- **The modified roster** of PH §2.1, listed by increasing speed: base velocities
`2, 4, …, 2N` at phase 0, radius `δ = 1/(N+1)`; a velocity in the velocity set of an
application `(r, s)` is removed (`x ∈ R`), rephased (`x ∈ S`) or added (`x ∈ A`, odd) with phase
`(α + β δ) mod 1` (the first application containing it decides; in PH's scheme they are
disjoint).  This is PH's `combo_proof.build`. -/
def roster (N : Nat) (apps : List (Rule × Nat)) : List Runner :=
  (List.range (2 * N)).filterMap fun i =>
    match apps.findSome? (fun a => actOn (1 / ((N + 1 : Nat) : Rat)) a.1 a.2 (i + 1)) with
    | some none => none
    | some (some b) => some ⟨i + 1, fract b⟩
    | none => if (i + 1) % 2 == 0 then some ⟨i + 1, 0⟩ else none

/-- Remove factors `p` from `s` (at most `fuel` of them). -/
def stripPow (p : Nat) : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s => if s ≠ 0 && s % p == 0 then stripPow p fuel (s / p) else s

/-- PH §2.3 scales: odd `s = 243^i 25^j b` with `gcd(b, 30) = 1`. -/
def isScale (s : Nat) : Bool :=
  s % 2 == 1 && Nat.gcd (stripPow 25 s (stripPow 243 s s)) 30 == 1

/-- **The layered scheme** (PH §2.3): at each scale `s` with `192 s ≤ 2N`, apply `r3` (24→21) if
`432 s ≤ 2N`, otherwise `r2` (19→17) if `240 s ≤ 2N`, otherwise `r1` (9→8). -/
def schemeApps (r3 r2 r1 : Rule) (N : Nat) : List (Rule × Nat) :=
  ((List.range (2 * N / 192 + 1)).filter isScale).filterMap fun s =>
    if 432 * s ≤ 2 * N then some (r3, s)
    else if 240 * s ≤ 2 * N then some (r2, s)
    else if 192 * s ≤ 2 * N then some (r1, s)
    else none

/-- The velocity set `{x s : x ∈ R ∪ S ∪ A}` of an application `(r, s)`. -/
def velSet (a : Rule × Nat) : List Nat := ((a.1.R ++ a.1.S.map RR.x) ++ a.1.A.map RR.x).map (· * a.2)

/-- `L = max(R ∪ S)` of a rule. -/
def Rule.L (r : Rule) : Nat := r.qs.foldl max 0

/-- The hypotheses of PH's combination lemma (§2.1) on a list of applications at `N`, apart
from FC: rule shape (coefficients of `R ∪ S` even, of `A` odd), odd scales, `L s ≤ 2N`, and
pairwise disjoint velocity sets (`List.Pairwise`, so a repeated application also fails). -/
def CombHyp (N : Nat) (apps : List (Rule × Nat)) : Prop :=
  (∀ a ∈ apps, ((∀ q ∈ a.1.qs, q % 2 = 0) ∧ ∀ y ∈ a.1.A, y.x % 2 = 1) ∧
    a.2 % 2 = 1 ∧ a.1.L * a.2 ≤ 2 * N) ∧
  apps.Pairwise fun a b => ∀ v ∈ velSet a, v ∉ velSet b

instance CombHyp.dec (N : Nat) (apps : List (Rule × Nat)) : Decidable (CombHyp N apps) :=
  inferInstanceAs (Decidable ((∀ a ∈ apps, ((∀ q ∈ a.1.qs, q % 2 = 0) ∧ ∀ y ∈ a.1.A, y.x % 2 = 1) ∧
    a.2 % 2 = 1 ∧ a.1.L * a.2 ≤ 2 * N) ∧
    apps.Pairwise fun a b => ∀ v ∈ velSet a, v ∉ velSet b))

/-! ## Covers and gains (rational time) -/

/-- Closed `δ`-cover at every rational time: every rational `t` has a runner with
`‖v t − s‖ ≤ δ`. -/
def QCover (sys : List Runner) (δ : Rat) : Prop :=
  ∀ t : Rat, ∃ r ∈ sys, nd ((r.v : Rat) * t - r.s) ≤ δ

/-- "`E(n) ≥ E`", rational-time form: some system of `n` distinct positive integer speeds with
phases is a closed `1/(n+1+E)`-cover at every rational time (equivalently, no rational time has
all runners at distance `> 1/(n+1+E)`). -/
def GainQ (n : Nat) (E : Rat) : Prop :=
  ∃ sys : List Runner, sys.length = n ∧ (sys.map Runner.v).Nodup ∧ (∀ r ∈ sys, 0 < r.v) ∧
    QCover sys (1 / ((n : Rat) + 1 + E))

/-- A closed cover stays a cover when runners are added (padding). -/
theorem qcover_pad {sys : List Runner} {δ : Rat} (h : QCover sys δ) (X : List Runner) :
    QCover (sys ++ X) δ := by
  intro t
  obtain ⟨r, hr, hn⟩ := h t
  exact ⟨r, List.mem_append_left _ hr, hn⟩

/-- Monotonicity in the radius. -/
theorem qcover_mono {sys : List Runner} {δ δ' : Rat} (h : QCover sys δ) (hδ : δ ≤ δ') :
    QCover sys δ' := by
  intro t
  obtain ⟨r, hr, hn⟩ := h t
  exact ⟨r, hr, Rat.le_trans hn hδ⟩

/-- A cover at `δ < ρ` means no rational time clears `ρ` even in the closed sense. -/
theorem qcover_no_clear {sys : List Runner} {δ ρ : Rat} (h : QCover sys δ) (hδ : δ < ρ) :
    ∀ t : Rat, ∃ r ∈ sys, nd ((r.v : Rat) * t - r.s) < ρ := by
  intro t
  obtain ⟨r, hr, hn⟩ := h t
  exact ⟨r, hr, le_lt_trans hn hδ⟩

/-- Speeds `> 0` from a Boolean check. -/
theorem pos_of_all {sys : List Runner} (h : sys.all (fun r => decide (0 < r.v)) = true) :
    ∀ r ∈ sys, 0 < r.v := by
  simpa using h

end PHL
