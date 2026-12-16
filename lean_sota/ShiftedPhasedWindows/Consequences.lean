import Roster120
import Roster216

/-!
# Consequences: the finite core of PH §2.4(a) (light-line failures), rational time

PH §2.4(a) builds, for k ≥ 95, a roster of k speeds by padding the modified roster at N = k + 1
(n = N − G(N) speeds, a closed 1/(N+1)-cover) with o = G(k+1) − 1 further speeds; the *strict
variant* pads the roster at N = k with o = G(k) speeds.  The finite fact behind each instance is
the closed cover of the unpadded roster (`Roster120.lean`, `Roster216.lean`), which survives any
padding (`PHL.qcover_pad`).  This file states three instances in PH's words, with arbitrary padding
runners (any speeds, any phases):
* `fail_k119`: k = 119, N = 120, o = 1 (PH's line fraction 118/119);
* `fail_k215`: k = 215, N = 216, o = 2 (PH's smallest line fraction, 213/215);
* `strict_k120`: the strict variant at k = 120, N = 120, o = 2 (PH's 59/60).
The same holds at k = 671 and k = 839 (`ph672_pad_fails`, `ph840_pad_fails`).

Not formalized here: the light-line structure (n_1(T) = n for T ∈ [2k+2, T₀]) and hence the line
fractions themselves; that PH's padding speeds Q, Q², … (Q > 12 T₀ k²) are new and distinct; real
time (by closedness).

Hand-written (not generated).  Convention: runner `⟨v, s⟩` is at `v t − s`; `nd x = ‖x‖`.
-/

open LNCover PHL

namespace PHConsequences

/-- **Closed clearance fails at k = 119** (PH §2.4(a), N = k + 1 = 120, o = G(120) − 1 = 1): the
118 speeds of `ph120` with any one further runner are 119 runners, and no rational time has all
of them at distance ≥ 1/(k+1) = 1/120. -/
theorem fail_k119 (X : List Runner) (hX : X.length = 1) :
    (PHRoster120.ph120 ++ X).length = 119 ∧
    ¬ ∃ t : Rat, ∀ r ∈ PHRoster120.ph120 ++ X, 1/120 ≤ nd ((r.v : Rat) * t - r.s) := by
  refine ⟨by rw [List.length_append, PHRoster120.ph120_length, hX], ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨r, hr, hlt⟩ := PHRoster120.ph120_pad_fails X t
  exact absurd (ht r hr) (Rat.not_le.mpr hlt)

/-- **Closed clearance fails at k = 215** (PH §2.4(a), N = 216, o = G(216) − 1 = 2): the 213
speeds of `ph216` with any two further runners are 215 runners, and no rational time has all of
them at distance ≥ 1/(k+1) = 1/216. -/
theorem fail_k215 (X : List Runner) (hX : X.length = 2) :
    (PHRoster216.ph216 ++ X).length = 215 ∧
    ¬ ∃ t : Rat, ∀ r ∈ PHRoster216.ph216 ++ X, 1/216 ≤ nd ((r.v : Rat) * t - r.s) := by
  refine ⟨by rw [List.length_append, PHRoster216.ph216_length, hX], ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨r, hr, hlt⟩ := PHRoster216.ph216_pad_fails X t
  exact absurd (ht r hr) (Rat.not_le.mpr hlt)

/-- **Strict variant at k = 120** (PH §2.4(a), `combo_tables_strict.txt`: N = k = 120,
o = G(120) = 2): the 118 speeds of `ph120` with any two further runners are 120 runners, and no
rational time has all of them at distance > 1/(k+1) = 1/121 (no t strictly clears 1/121). -/
theorem strict_k120 (X : List Runner) (hX : X.length = 2) :
    (PHRoster120.ph120 ++ X).length = 120 ∧
    ¬ ∃ t : Rat, ∀ r ∈ PHRoster120.ph120 ++ X, 1/121 < nd ((r.v : Rat) * t - r.s) := by
  refine ⟨by rw [List.length_append, PHRoster120.ph120_length, hX], ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨r, hr, hle⟩ := PHRoster120.ph120_pad X t
  exact absurd hle (Rat.not_le.mpr (ht r hr))

end PHConsequences

#print axioms PHConsequences.fail_k119
#print axioms PHConsequences.fail_k215
#print axioms PHConsequences.strict_k120
