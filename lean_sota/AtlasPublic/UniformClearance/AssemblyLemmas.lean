module

public import Mathlib
public import Atlas.UniformClearance.Assembly
public import Atlas.UniformClearance.Prices

@[expose] public section

/-!
# All-count uniform clearance: from the outputs of lemmas (A)-(F) to the main inequality

Source: `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md` and `FINITE_LEMMAS.md`.

`Assembly.lean` takes the displayed relations (2), (4), (6), (8) as inputs. This file moves the
boundary one step up: relations (2), `h < .05`, `m ≤ m_*` and (4) are now derived (by
`Prices.lean`) from the inequalities that lemmas (A), (B), (C) of `FINITE_LEMMAS.md` output.

* `LemmaOutputs k δ y` : the record of those outputs, plus (D), (6), `Q_* ≤ 1` and the pair count,
  which are still inputs;
* `chain_of_lemmaOutputs` : it yields the `Chain` of `Assembly.lean`;
* `allCountTheorem_of_lemmaOutputs` : the all-count theorem, if the case `k = 2` holds and every
  failure of (1) at `k ≥ 3` produces a `LemmaOutputs`.

No field of `LemmaOutputs` is proved here. The list of fields is the precise list of what is not
formalized.
-/

namespace Atlas.UniformClearance

open _root_.UniformClearance

/-- What lemmas (A)-(F), §3 of `ALL_COUNTS.md` and `ALL_COUNTS_GRAPH.md` assert for one set of `k`
speeds at one `δ`, when (1) fails. `L = 1 + δ`, `y` the vacancy.

Masses: `l₂ = x_{J_2}`; `c₂`, `c_p` the mass at or below the median valuation at 2 and at
`p ∈ {3,5,7,11,13}`, so `h = L - c₂` and `h_p = L - c_p`; `m` the deleted mass; `a_p` the proportion
of rows assigned to the first high prime `p`. -/
structure LemmaOutputs (k : ℕ) (δ y : ℝ) where
  W : Finset ℕ
  U : Finset ℕ
  Qstar : ℕ → ℕ → ℝ
  l₂ : ℝ
  c₂ : ℝ
  h : ℝ
  c3 : ℝ
  c5 : ℝ
  c7 : ℝ
  c11 : ℝ
  c13 : ℝ
  m : ℝ
  a3 : ℝ
  a5 : ℝ
  a7 : ℝ
  a11 : ℝ
  a13 : ℝ
  eW : ℝ
  gH : ℝ
  t : ℝ
  b₂ : ℝ
  Ag : ℝ
  U_sub_W : U ⊆ W
  /-- `h = x_H = L - c₂`. -/
  h_def : h = 1 + δ - c₂
  /-- medians: at most half of the mass is strictly below, at least half at or below. -/
  l₂_nonneg : 0 ≤ l₂
  l₂_med : l₂ ≤ (1 + δ) / 2
  c₂_med : (1 + δ) / 2 ≤ c₂
  c₂_le : c₂ ≤ 1 + δ
  c3_med : (1 + δ) / 2 ≤ c3
  c5_med : (1 + δ) / 2 ≤ c5
  c7_med : (1 + δ) / 2 ≤ c7
  c11_med : (1 + δ) / 2 ≤ c11
  c13_med : (1 + δ) / 2 ≤ c13
  /-- (A) at 2 with `K_2 ≤ 2`, for the two cuts at the median (`ALL_COUNTS.md:43`). -/
  A_l₂ : l₂ - 2 * l₂ ^ 2 ≤ δ + 2 * y
  A_c₂ : c₂ - 2 * c₂ ^ 2 ≤ δ + 2 * y
  /-- (A) at 2 with the inner-half weight and the kernel bound `17/20` (`ALL_COUNTS.md:50-57`). -/
  A_l₂' : l₂ / 2 - 17 / 20 * l₂ ^ 2 ≤ δ + 2 * y
  A_c₂' : c₂ / 2 - 17 / 20 * c₂ ^ 2 ≤ δ + 2 * y
  /-- (A) at the odd primes through 13 with `K_p ≤ 1/(1 - 1/p)`. -/
  A_c3 : c3 - c3 ^ 2 / (1 - 1 / 3) ≤ δ + 2 * y
  A_c5 : c5 - c5 ^ 2 / (1 - 1 / 5) ≤ δ + 2 * y
  A_c7 : c7 - c7 ^ 2 / (1 - 1 / 7) ≤ δ + 2 * y
  A_c11 : c11 - c11 ^ 2 / (1 - 1 / 11) ≤ δ + 2 * y
  A_c13 : c13 - c13 ^ 2 / (1 - 1 / 13) ≤ δ + 2 * y
  m_nonneg : 0 ≤ m
  /-- (B) and the unique-hit accounting (`ALL_COUNTS.md:65-68`). -/
  B_acc : 979 / 1000 * m ≤ 2 * (δ + y) + y * Real.log (1 / y) + 54 / 100 * y
  /-- (C) with only `H` assigned at 2 (`ALL_COUNTS.md:81`). -/
  C_two : h * (1 / 2 - h) / 2 ≤ δ + 3 / 2 * y
  a3_nonneg : 0 ≤ a3
  a5_nonneg : 0 ≤ a5
  a7_nonneg : 0 ≤ a7
  a11_nonneg : 0 ≤ a11
  a13_nonneg : 0 ≤ a13
  /-- (C) = (3) with `H` at 2 and first high primes among `3,5,7,11,13` (`ALL_COUNTS.md:77,81`). -/
  C_thirteen : (1 + δ) * (1 - 1 / 2 - h) * (h / (1 + δ)) / 2 +
      (1 + δ) * (1 - 1 / 3 - (1 + δ - c3)) * a3 / 3 +
      (1 + δ) * (1 - 1 / 5 - (1 + δ - c5)) * a5 / 5 +
      (1 + δ) * (1 - 1 / 7 - (1 + δ - c7)) * a7 / 7 +
      (1 + δ) * (1 - 1 / 11 - (1 + δ - c11)) * a11 / 11 +
      (1 + δ) * (1 - 1 / 13 - (1 + δ - c13)) * a13 / 13 ≤
      δ + (1 + (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13)) * y
  /-- the rows split into `H`, deleted rows, assigned rows and `U` (`ALL_COUNTS.md:61,81`). -/
  partition : (U.card : ℝ) / k = 1 - h / (1 + δ) - m / (1 + δ) - (a3 + a5 + a7 + a11 + a13)
  mass : (1 + δ) * ((W.card : ℝ) / k) = 1 + δ - h - l₂
  gH_nonneg : 0 ≤ gH
  t_nonneg : 0 ≤ t
  union : 1 - y = eW + (h - gH) - t + b₂
  /-- (D). -/
  doubling : Ag ≤ t + b₂ + y
  b₂_le_l₂ : b₂ ≤ l₂
  b₂_le : b₂ ≤ 2 * l₂ ^ 2 + y
  Qstar_le_one : ∀ a ∈ W, ∀ b ∈ W, Qstar a b ≤ 1
  /-- (6), from (D), (E), (F). -/
  six : 1 ≤ (1 - eW) + 165 / 16 * Ag + 181 / 16 * ((1 + δ) * ((W.card : ℝ) / k) - eW)
      + 361 / 352 * (1 + δ) ^ 2 * ((∑ p ∈ W ×ˢ W, Qstar p.1 p.2) / (k : ℝ) ^ 2)
  /-- the count of good pairs: graph bound (2) of `ALL_COUNTS_GRAPH.md` and `M_y(u)`. -/
  eight :
    (k < 50 ∧ (((U ×ˢ U).filter fun p => 1 / 3 < Qstar p.1 p.2).card : ℝ) ≤
      (48 / 100 * ((U.card : ℝ) / k) + primeSumR primesIn14_80 y) * (k : ℝ) ^ 2) ∨
    (50 ≤ k ∧ k < 10 ^ 11 ∧ (((U ×ˢ U).filter fun p => 1 / 3 < Qstar p.1 p.2).card : ℝ) ≤
      (27 / 100 * ((U.card : ℝ) / k) + primeSumR primesIn14_200 y +
        5 * ((U.card : ℝ) / k) * (1 / 200 + 203 / 100 * (1 / 100) - 2812 / 1000 * y)) *
        (k : ℝ) ^ 2) ∨
    (10 ^ 11 ≤ k ∧ (((U ×ˢ U).filter fun p => 1 / 3 < Qstar p.1 p.2).card : ℝ) ≤
      (52 / 100 * ((U.card : ℝ) / k * Real.sqrt ((U.card : ℝ) / k)) +
        min (primeSumR primesIn14_500 y)
          (primeSumR primesIn44_500 y +
            (43 * (60 / 100 * y + 635 / 10000 * ((U.card : ℝ) / k - uStartR y)) /
              (86 / 100)) ^ 2)) * (k : ℝ) ^ 2)

/-- The lemma outputs give the displayed relations of `Assembly.lean`. -/
noncomputable def chain_of_lemmaOutputs {k : ℕ} {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y)
    (hsum : δ + 12 / 5 * y ≤ 1 / 100) (o : LemmaOutputs k δ y) : Chain k δ y := by
  have h2 := two_cut_bounds hδ hy hsum o.l₂_med o.c₂_med o.A_l₂ o.A_l₂' o.A_c₂ o.A_c₂'
  have hh45 : o.h ≤ 45 / 100 := by rw [o.h_def]; exact h2.2
  have hh0 : 0 ≤ o.h := by rw [o.h_def]; linarith [o.c₂_le]
  have hh : o.h ≤ 1 / 20 := (h_lt_of_price hy hsum hh45 o.C_two).le
  have hm := deleted_mass_le hy hsum o.B_acc
  have he0 : (0 : ℝ) ≤ δ + 2 * y := by linarith
  have hmed0 : (0 : ℝ) ≤ (1 + δ) / 2 := by linarith
  have h3 := (odd_cut_bounds (p := 3) (by norm_num) hδ hy hsum (l := 0) (c := o.c3) hmed0
    o.c3_med (by simpa using he0) (by rw [Nat.cast_ofNat]; exact o.A_c3)).2
  have h5 := (odd_cut_bounds (p := 5) (by norm_num) hδ hy hsum (l := 0) (c := o.c5) hmed0
    o.c5_med (by simpa using he0) (by rw [Nat.cast_ofNat]; exact o.A_c5)).2
  have h7 := (odd_cut_bounds (p := 7) (by norm_num) hδ hy hsum (l := 0) (c := o.c7) hmed0
    o.c7_med (by simpa using he0) (by rw [Nat.cast_ofNat]; exact o.A_c7)).2
  have h11 := (odd_cut_bounds (p := 11) (by norm_num) hδ hy hsum (l := 0) (c := o.c11) hmed0
    o.c11_med (by simpa using he0) (by rw [Nat.cast_ofNat]; exact o.A_c11)).2
  have h13 := (odd_cut_bounds (p := 13) (by norm_num) hδ hy hsum (l := 0) (c := o.c13) hmed0
    o.c13_med (by simpa using he0) (by rw [Nat.cast_ofNat]; exact o.A_c13)).2
  rw [Nat.cast_ofNat] at h3 h5 h7 h11 h13
  have hfour := core_proportion hδ hy hsum hh0 hh o.m_nonneg hm o.a3_nonneg o.a5_nonneg
    o.a7_nonneg o.a11_nonneg o.a13_nonneg h3 h5 h7 h11 h13 o.partition o.C_thirteen
  exact
    { W := o.W, U := o.U, Qstar := o.Qstar, h := o.h, l₂ := o.l₂, eW := o.eW, gH := o.gH,
      t := o.t, b₂ := o.b₂, Ag := o.Ag
      U_sub_W := o.U_sub_W
      l₂_nonneg := o.l₂_nonneg
      l₂_le := h2.1
      h_nonneg := hh0
      h_le := hh
      mass := o.mass
      gH_nonneg := o.gH_nonneg
      t_nonneg := o.t_nonneg
      union := o.union
      doubling := o.doubling
      b₂_le_l₂ := o.b₂_le_l₂
      b₂_le := o.b₂_le
      Qstar_le_one := o.Qstar_le_one
      six := o.six
      four := hfour
      eight := o.eight }

/-- The lemma outputs are inconsistent with `δ + (12/5) y ≤ 1/100`. -/
theorem false_of_lemmaOutputs {k : ℕ} (hk : 0 < k) {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y)
    (hsum : δ + 12 / 5 * y ≤ 1 / 100) (o : LemmaOutputs k δ y) : False :=
  false_of_chain hk hδ hy hsum (chain_of_lemmaOutputs hδ hy hsum o)

/-- The all-count theorem from its unformalized parts: the case `k = 2` and, for `k ≥ 3`, the
outputs of lemmas (A)-(F), of §3 of `ALL_COUNTS.md` and of `ALL_COUNTS_GRAPH.md`. -/
theorem allCountTheorem_of_lemmaOutputs
    (htwo : ∀ V : Finset ℕ, V.card = 2 → (∀ v ∈ V, 0 < v) → MainInequality V)
    (hout : ∀ V : Finset ℕ, 3 ≤ V.card → (∀ v ∈ V, 0 < v) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
        δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ))) ≤ 1 / 100 →
        Nonempty (LemmaOutputs V.card δ (vacancy V ((1 + δ) / (2 * (V.card : ℝ)))))) :
    AllCountTheorem := by
  refine allCountTheorem_of_chain htwo ?_
  intro V hk hpos δ hδ0 hδ1 hfail
  obtain ⟨o⟩ := hout V hk hpos δ hδ0 hδ1 hfail
  exact ⟨chain_of_lemmaOutputs hδ0 (vacancy_nonneg _ _) hfail o⟩

/-- End to end: the clearance `ML(V) > 101/(200k)` and the vacancy `> 1/240` for every set of
`k ≥ 2` distinct positive integers, from the same two unformalized parts. -/
theorem uniform_clearance_of_lemmaOutputs
    (htwo : ∀ V : Finset ℕ, V.card = 2 → (∀ v ∈ V, 0 < v) → MainInequality V)
    (hout : ∀ V : Finset ℕ, 3 ≤ V.card → (∀ v ∈ V, 0 < v) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
        δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ))) ≤ 1 / 100 →
        Nonempty (LemmaOutputs V.card δ (vacancy V ((1 + δ) / (2 * (V.card : ℝ))))))
    (V : Finset ℕ) (hk : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) :
    101 / (200 * (V.card : ℝ)) < ML V ∧ 1 / 240 < vacancy V (1 / (2 * (V.card : ℝ))) :=
  let h := uniform_clearance_of_allCount (allCountTheorem_of_lemmaOutputs htwo hout) V hk hpos
  ⟨h.2.1, h.2.2⟩

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.false_of_lemmaOutputs
#print axioms Atlas.UniformClearance.uniform_clearance_of_lemmaOutputs
