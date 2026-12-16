import PHRules

/-!
# SchemeGain: the gain function G(N) of PH's layered scheme (§2.3)

`G N` is the total gain `Σ g(r_i)` of the applications of the layered scheme at `N`
(`PHL.scheme N`, the same function that builds the rosters of `Roster*.lean`); by PH §2.3 the
modified roster at `N` has `N − G N` speeds and is a closed 1/(N+1)-cover (combination lemma,
not formalized).  PH writes `G(N) = Σ_{m = 243^i 25^j} [C(N/96m) + C(N/120m) + C(N/216m)]`: a
scale `s` contributes 1 if `192 s ≤ 2N`, one more if `240 s ≤ 2N` and one more if `432 s ≤ 2N`,
which is `g(9→8) = 1`, `g(19→17) = 2`, `g(24→21) = 3` (`gains`).
Checked here:
* `G_values`: PH's values G(10³) = 5, G(10⁴) = 66, G(10⁵) = 654, G(10⁶) = 6521;
* `thresholds_exact`: for each entry `(E, n_E)` of PH's threshold table
  (1, 95), (2, 118), (3, 213), (4, 668), (5, 835), (6, 1050), (7, 1241), (8, 1312), (9, 1503),
  (10, 1550), (20, 2788): the scheme at `N = n_E + E` has gain exactly `E` (so `n_E` speeds), and
  every `N` whose scheme has gain `≥ E` has `N − G N ≥ n_E` (so no roster of the scheme with fewer
  than `n_E` speeds reaches gain `E`: the thresholds are the exact minima of the construction).
  The range `N ≤ 3000` is checked by evaluation, larger `N` by the bound `G N ≤ 3 (2N/192 + 1)`.
Not formalized: monotonicity of `G` (which gives "for all n ≥ n_E"), the combination lemma, the
asymptotics `κ = 101/15488`.

Hand-written (not generated).
-/

open PHL

-- Synchronous elaboration keeps the memory of successive kernel checks flat (as in LN_lean).
set_option Elab.async false

namespace PHSchemeGain

/-- Gain `g = |R| − |A|` of a rule. -/
def gain (r : Rule) : Nat := r.R.length - r.A.length

/-- PH's `G(N)`: the total gain of the layered scheme at `N`. -/
def G (N : Nat) : Nat := ((scheme N).map fun a => gain a.1).sum

theorem gains : gain sec3 = 1 ∧ gain t1917 = 2 ∧ gain t2421 = 3 := by decide +kernel

/-- PH §2.3 "Values". -/
theorem G_values : G 1000 = 5 ∧ G 10000 = 66 ∧ G 100000 = 654 ∧ G 1000000 = 6521 := by
  decide +kernel

/-- PH §2.3 threshold table: `(E, n_E)`, "E_n ≥ E for all n ≥ n_E". -/
def thresholdTable : List (Nat × Nat) :=
  [(1, 95), (2, 118), (3, 213), (4, 668), (5, 835), (6, 1050), (7, 1241), (8, 1312), (9, 1503),
   (10, 1550), (20, 2788)]

theorem thresholds_attained : thresholdTable.all (fun p => G (p.2 + p.1) == p.1) = true := by
  decide +kernel

/-- For `N`, with `g = G N`: every threshold `(E, n_E)` with `E ≤ g` has `n_E + g ≤ N`. -/
def minOK (N g : Nat) : Bool :=
  thresholdTable.all fun p => !(decide (p.1 ≤ g)) || decide (p.2 + g ≤ N)

theorem thresholds_min_upto : (List.range 3001).all (fun N => minOK N (G N)) = true := by
  decide +kernel

theorem sum_le_mul (c : Nat) : ∀ l : List Nat, (∀ x ∈ l, x ≤ c) → l.sum ≤ c * l.length
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_le_mul c xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem gain_le_three (N : Nat) : ∀ a ∈ scheme N, gain a.1 ≤ 3 := by
  intro a ha
  simp only [scheme, schemeApps, List.mem_filterMap] at ha
  obtain ⟨s, -, hs⟩ := ha
  split at hs
  · cases hs; exact (by decide +kernel : gain t2421 ≤ 3)
  · split at hs
    · cases hs; exact (by decide +kernel : gain t1917 ≤ 3)
    · split at hs
      · cases hs; exact (by decide +kernel : gain sec3 ≤ 3)
      · cases hs

theorem scheme_length_le (N : Nat) : (scheme N).length ≤ 2 * N / 192 + 1 := by
  simp only [scheme, schemeApps]
  refine Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_trans (List.length_filter_le _ _) ?_)
  simp

theorem G_le (N : Nat) : G N ≤ 3 * (2 * N / 192 + 1) := by
  have h1 := sum_le_mul 3 ((scheme N).map fun a => gain a.1) (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact gain_le_three N a ha)
  rw [List.length_map] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 3 (scheme_length_le N))

/-- **The thresholds of PH §2.3 are exactly those of the construction**: for every `(E, n_E)` of
the table, the scheme at `N = n_E + E` has gain `E`, and every `N` whose scheme has gain `≥ E`
has `N − G N ≥ n_E`. -/
theorem thresholds_exact : ∀ p ∈ thresholdTable,
    G (p.2 + p.1) = p.1 ∧ ∀ N : Nat, p.1 ≤ G N → p.2 + G N ≤ N := by
  intro p hp
  refine ⟨?_, ?_⟩
  · have h := thresholds_attained
    rw [List.all_eq_true] at h
    simpa using h p hp
  · intro N hN
    by_cases hsmall : N < 3001
    · have h := thresholds_min_upto
      rw [List.all_eq_true] at h
      have h2 := h N (List.mem_range.mpr hsmall)
      simp only [minOK, List.all_eq_true] at h2
      have h3 := h2 p hp
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h3
      rcases h3 with h3 | h3
      · exact absurd hN h3
      · exact h3
    · have hb := G_le N
      have hp2 : p.2 ≤ 2788 := by
        have h : thresholdTable.all (fun q => decide (q.2 ≤ 2788)) = true := by decide +kernel
        rw [List.all_eq_true] at h
        simpa using h p hp
      omega

end PHSchemeGain

#print axioms PHSchemeGain.G_values
#print axioms PHSchemeGain.thresholds_exact
