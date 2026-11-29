module

public import Mathlib
public import LonelyRunner.LRC6

@[expose] public section

/-!
# `LRC 7`: shared definitions and splitting lemmas

The `K = 7` sieve certificates are too large to be replayed by one `decide +kernel` call per
prime (kernel memory).  Each certificate is therefore split along its search tree: the children
list of a branch node is written as an append `kg₁ ++ kg₂ ++ …` of separately defined groups,
and the checker run on each group is a separate `decide +kernel` theorem.  The lemmas below
(`dfs_b_intro`, `loopX_append`, `loopX_single`, `checkPrime_of`) reassemble these pieces into
`checkPrime 7 q orbits7 pk cert = true`; they are pure unfoldings of the executable checker of
`LRC5.lean`, whose soundness (`prime_dvd_of_checkPrime`) is used unchanged.
-/

namespace LonelyRunner

namespace Sieve567

/-- No orbit leaves at `K = 7`: every leaf is closed by a dyadic lifting tree. -/
def orbits7 : List (List ℕ) := []

/-- The orbit hypothesis is vacuous for the empty orbit list (an orbit lift of the empty
orbit forces `q ∣ v`, impossible for primitive `v`). -/
theorem horb7 {q : ℕ} (hq : q.Prime) :
    ∀ o : ℕ, ∀ v : Fin 7 → ℕ, IsPrimitive v →
      IsTightOrbitLift 7 q (fun j => (orbits7.getD o []).getD j 0) (fun i => (v i : ℤ)) →
        HasLR v := by
  intro o v hprim hlift
  exfalso
  obtain ⟨b, b', ε, σ, -, -, hw⟩ := hlift
  have hall : ∀ i, q ∣ v i := by
    intro i
    have h2 : ((v i : ℕ) : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by simpa [orbits7] using hw i
    exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h2)
  exact hq.one_lt.ne' (hprim q hall)

/-- The forbidden mask after running `loopX` over a list of children. -/
def forbAfter (f : ℕ) : List (ℕ × Cert) → ℕ
  | [] => f
  | (x, _) :: r => forbAfter (f ||| (1 <<< x)) r

theorem loopX_append (step : ℕ → ℕ → Cert → Bool) :
    ∀ (l1 l2 : List (ℕ × Cert)) (f : ℕ), loopX step l1 f = true →
      loopX step l2 (forbAfter f l1) = true → loopX step (l1 ++ l2) f = true := by
  intro l1
  induction l1 with
  | nil => intro l2 f _ h2; simpa [forbAfter] using h2
  | cons a l1 ih =>
    intro l2 f h1 h2
    obtain ⟨x, c⟩ := a
    simp only [loopX, Bool.and_eq_true] at h1
    simp only [List.cons_append, loopX, Bool.and_eq_true]
    exact ⟨h1.1, ih l2 _ h1.2 h2⟩

theorem loopX_single (step : ℕ → ℕ → Cert → Bool) (x f : ℕ) (c : Cert)
    (h : step x f c = true) : loopX step [(x, c)] f = true := by
  simp [loopX, h]

/-- One branch node of the covering search, from its head check and its children. -/
theorem dfs_b_intro (leafOk : List ℕ → Cert → Bool) (pk M full r : ℕ) (P : List ℕ)
    (mask forb t : ℕ) (kids : List (ℕ × Cert))
    (h0 : (mask &&& full == full) = false)
    (h1 : (Nat.testBit (full ^^^ (mask &&& full)) t &&
      ((look pk M t ^^^ (look pk M t &&& forb)) &&& orXs kids 0 ==
        (look pk M t ^^^ (look pk M t &&& forb)))) = true)
    (h2 : loopX (fun x f c' => dfs leafOk pk M full r (x :: P) (mask ||| look pk M x) f c')
      kids forb = true) :
    dfs leafOk pk M full (r + 1) P mask forb (.b t kids) = true := by
  rw [dfs]
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨h1, h2⟩

/-- `checkPrime` from the table check and the root search. -/
theorem checkPrime_of (K q : ℕ) (orbits : List (List ℕ)) (pk : ℕ) (cert : Cert)
    (hpk : (pk == packList (2 ^ ((q - 1) / 2 + 2))
      ((List.range ((q - 1) / 2 + 1)).map (badMask K q))) = true)
    (hd : dfs (leafChk K q orbits) pk (2 ^ ((q - 1) / 2 + 2)) ((1 <<< ((q - 1) / 2 + 1)) - 2)
      (K - 1) [1] (look pk (2 ^ ((q - 1) / 2 + 2)) 1) 2 cert = true) :
    checkPrime K q orbits pk cert = true := by
  unfold checkPrime
  simp only [Bool.and_eq_true]
  exact ⟨hpk, hd⟩

/-- Per-prime divisibility from a split certificate check. -/
theorem dvd7_of_check {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) {pk : ℕ} {cert : Cert}
    (hchk : checkPrime 7 q orbits7 pk cert = true)
    (v : Fin 7 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) : q ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_seven hq hq3 (by norm_num) hchk (horb7 hq) hv hprim

end Sieve567

end LonelyRunner
