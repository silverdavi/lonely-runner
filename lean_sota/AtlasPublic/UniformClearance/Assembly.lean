module

public import Mathlib
public import Atlas.UniformClearance.AllCounts
public import Atlas.UniformClearance.MainInequality

@[expose] public section

/-!
# All-count uniform clearance: from the displayed relations to the main inequality

Source: `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md` §4 (lines 150-189).

`AllCounts.lean` proves that the upper bound (7) and each of the three lower bounds (8) on the
pair proportion `N` contradict each other. Here the two bounds are derived from the relations the
note displays before them, and `N` is an actual count of pairs:

* `sum_le_card_sub_bad`  : `∑ Q ≤ |P| - (2/3) #{Q ≤ 1/3}` when `Q ≤ 1` (line 152);
* `eq7_of_eq6`           : (6), the union identity, (D) and the `b_2` bounds give (7)
  (lines 152-165), including `h + A_0 L^2 w^2 ≤ A_0 L^2 - 2 l_2` and the coefficient `32.5`;
* `bad_pairs_lower`      : pairs of `U^2` that are not good are among the pairs counted by `N`
  (line 167, first sentence, and (8));
* `Chain k δ y`          : a record of the displayed relations (2) at the prime 2, (4), (6), (8)
  and the identities of §4, for one speed set at one `δ`;
* `false_of_chain`       : a `Chain` is impossible when `δ + (12/5) y ≤ 1/100`;
* `mainInequality_of_chain`, `allCountTheorem_of_chain` : hence the main inequality, if the
  failure of (1) always produces a `Chain` (which is what the note's lemmas (A)-(F), its §3 and
  `ALL_COUNTS_GRAPH.md` assert) and the case `k = 2` holds.

Nothing here proves that a `Chain` exists. Each field of `Chain` is an unformalized input, tagged
with the line of the note that states it.
-/

namespace Atlas.UniformClearance

open _root_.UniformClearance

/-! ### The upper bound (7) -/

/-- If `Q ≤ 1` on `P`, then `∑ Q ≤ |P| - (2/3) · #{i ∈ P : Q i ≤ 1/3}`. -/
theorem sum_le_card_sub_bad {ι : Type*} (P : Finset ι) (Q : ι → ℝ) (hQ : ∀ i ∈ P, Q i ≤ 1) :
    ∑ i ∈ P, Q i ≤ (P.card : ℝ) - 2 / 3 * ((P.filter fun i => Q i ≤ 1 / 3).card : ℝ) := by
  have h : ∀ i ∈ P, Q i ≤ 1 - 2 / 3 * (if Q i ≤ 1 / 3 then (1 : ℝ) else 0) := by
    intro i hi
    split_ifs with hq
    · linarith
    · linarith [hQ i hi]
  calc ∑ i ∈ P, Q i ≤ ∑ i ∈ P, (1 - 2 / 3 * (if Q i ≤ 1 / 3 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum h
    _ = (P.card : ℝ) - 2 / 3 * ((P.filter fun i => Q i ≤ 1 / 3).card : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
        simp

/-- `ALL_COUNTS.md` lines 152-165: inequality (6) together with the union identity, (D), the
`b_2` bounds and the pair count gives the upper bound (7). Here `L = 1 + δ`, `w = |W|/k`,
`eW = |E_W|`, so `E = 1 - eW` and `g = g_W = L w - eW`; `S` is `k^{-2} ∑_{W^2} Q_*`. -/
theorem eq7_of_eq6 {δ y h l₂ w N S eW gH t b₂ Ag : ℝ}
    (hδ : 0 ≤ δ) (hy : 0 ≤ y)
    (hl0 : 0 ≤ l₂) (hl : l₂ ≤ 11 / 1000)
    (hh0 : 0 ≤ h) (hh : h ≤ 1 / 20)
    (hmass : (1 + δ) * w = 1 + δ - h - l₂)
    (hgH : 0 ≤ gH) (ht : 0 ≤ t)
    (hunion : 1 - y = eW + (h - gH) - t + b₂)
    (hAg : Ag ≤ t + b₂ + y)
    (hb1 : b₂ ≤ l₂) (hb2 : b₂ ≤ 2 * l₂ ^ 2 + y)
    (hS : S ≤ w ^ 2 - 2 / 3 * N)
    (h6 : 1 ≤ (1 - eW) + 165 / 16 * Ag + 181 / 16 * ((1 + δ) * w - eW)
            + 361 / 352 * (1 + δ) ^ 2 * S) :
    N ≤ (181 / 16 * δ + 65 / 2 * y + 361 / 352 * (1 + δ) ^ 2 - 1) /
        (2 / 3 * (361 / 352) * (1 + δ) ^ 2) := by
  have hLpos : 0 < 1 + δ := by linarith
  have hL2 : 0 < (1 + δ) ^ 2 := pow_pos hLpos 2
  -- first three terms of (6): `E + Y A_g + G g ≤ G δ + h - G l_2 + 2G (b_2 + y)`
  have e1 : (1 - eW) + 165 / 16 * Ag + 181 / 16 * ((1 + δ) * w - eW) ≤
      181 / 16 * δ + h - 181 / 16 * l₂ + 2 * (181 / 16) * (b₂ + y) := by
    rw [hmass]
    linarith
  -- the pair sum
  have e2 : 361 / 352 * (1 + δ) ^ 2 * S ≤ 361 / 352 * ((1 + δ) * w) ^ 2
      - 2 / 3 * (361 / 352) * (1 + δ) ^ 2 * N := by
    have hc : 0 ≤ 361 / 352 * (1 + δ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hS hc
    nlinarith [this]
  -- `h + A_0 L^2 w^2 ≤ A_0 (L - l_2)^2 ≤ A_0 L^2 - 2 l_2`
  have e3 : h + 361 / 352 * ((1 + δ) * w) ^ 2 ≤ 361 / 352 * (1 + δ) ^ 2 - 2 * l₂ := by
    rw [hmass]
    have key1 : 0 ≤ h * (361 / 352 * (2 * (1 + δ - l₂) - h) - 1) :=
      mul_nonneg hh0 (by linarith)
    have key2 : 0 ≤ l₂ * (361 / 352 * (2 * (1 + δ) - l₂) - 2) :=
      mul_nonneg hl0 (by linarith)
    have hid : 361 / 352 * (1 + δ) ^ 2 - 2 * l₂ - (h + 361 / 352 * (1 + δ - h - l₂) ^ 2) =
        h * (361 / 352 * (2 * (1 + δ - l₂) - h) - 1) +
        l₂ * (361 / 352 * (2 * (1 + δ) - l₂) - 2) := by ring
    linarith
  -- `2G b_2 - (G+2) l_2 ≤ (G-2) y / (1 - .022)`, the intersection of the two affine bounds
  have hb2' : b₂ ≤ 22 / 1000 * l₂ + y := by
    have : l₂ * l₂ ≤ l₂ * (11 / 1000) := mul_le_mul_of_nonneg_left hl hl0
    nlinarith [this]
  have e4 : 2 * (181 / 16) * b₂ - (181 / 16 + 2) * l₂ ≤ 18625 / 1956 * y := by
    linarith
  have hfin : 2 / 3 * (361 / 352) * (1 + δ) ^ 2 * N ≤
      181 / 16 * δ + 65 / 2 * y + 361 / 352 * (1 + δ) ^ 2 - 1 := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### The lower bound (8): counting pairs -/

/-- Pairs of `U^2` with `Q_* ≤ 1/3` are among the pairs of `W^2` with `Q_* ≤ 1/3`. -/
theorem bad_pairs_lower {W U : Finset ℕ} (hUW : U ⊆ W) (Q : ℕ → ℕ → ℝ) :
    ((U.card : ℝ)) ^ 2 - (((U ×ˢ U).filter fun p => 1 / 3 < Q p.1 p.2).card : ℝ) ≤
      (((W ×ˢ W).filter fun p => Q p.1 p.2 ≤ 1 / 3).card : ℝ) := by
  have hsplit : ((U ×ˢ U).filter fun p => 1 / 3 < Q p.1 p.2).card +
      ((U ×ˢ U).filter fun p => ¬ 1 / 3 < Q p.1 p.2).card = (U ×ˢ U).card :=
    Finset.card_filter_add_card_filter_not _
  have hsub : ((U ×ˢ U).filter fun p => ¬ 1 / 3 < Q p.1 p.2) ⊆
      ((W ×ˢ W).filter fun p => Q p.1 p.2 ≤ 1 / 3) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hUW hp.1.1, hUW hp.1.2⟩, not_lt.1 hp.2⟩
  have hle := Finset.card_le_card hsub
  have hcard : (U ×ˢ U).card = U.card ^ 2 := by rw [Finset.card_product, sq]
  have h1 : (((U ×ˢ U).filter fun p => 1 / 3 < Q p.1 p.2).card : ℝ) +
      (((U ×ˢ U).filter fun p => ¬ 1 / 3 < Q p.1 p.2).card : ℝ) = ((U.card : ℝ)) ^ 2 := by
    exact_mod_cast hsplit.trans hcard
  have h2 : (((U ×ˢ U).filter fun p => ¬ 1 / 3 < Q p.1 p.2).card : ℝ) ≤
      (((W ×ˢ W).filter fun p => Q p.1 p.2 ≤ 1 / 3).card : ℝ) := by exact_mod_cast hle
  linarith

/-! ### The record of displayed relations -/

/-- The relations displayed in `ALL_COUNTS.md` for one set of `k` speeds at one `δ`, under the
assumption that (1) fails. `y` is the vacancy, `L = 1 + δ`. Every field is an input taken from
the note; none is proved in Lean.

* `W` is the median class at 2, `U ⊆ W` the clean core (line 81), `Qstar` the crossing score of a
  pair (lines 108-112);
* `h = x_H`, `l₂ = x_{J_2}`, `eW = |E_W|`, `gH = g_H`, `t = |E_W ∩ E_H|`, `b₂` the measure where only
  `J_2` hits, `Ag = |E_W(2)| - |E_W|`. -/
structure Chain (k : ℕ) (δ y : ℝ) where
  W : Finset ℕ
  U : Finset ℕ
  Qstar : ℕ → ℕ → ℝ
  h : ℝ
  l₂ : ℝ
  eW : ℝ
  gH : ℝ
  t : ℝ
  b₂ : ℝ
  Ag : ℝ
  /-- line 81: `U ⊂ W`. -/
  U_sub_W : U ⊆ W
  l₂_nonneg : 0 ≤ l₂
  /-- line 57: `l_2 ≤ 1.03 D`. -/
  l₂_le : l₂ ≤ 103 / 100 * (1 / 100)
  h_nonneg : 0 ≤ h
  /-- line 81: `h < .05`. -/
  h_le : h ≤ 1 / 20
  /-- masses: `x_W = x_V - x_H - x_{J_2}` (line 39). -/
  mass : (1 + δ) * ((W.card : ℝ) / k) = 1 + δ - h - l₂
  gH_nonneg : 0 ≤ gH
  t_nonneg : 0 ≤ t
  /-- line 154, union identity: `1 - y = |E_W| + |E_H| - t + b_2`, `|E_H| = h - g_H`. -/
  union : 1 - y = eW + (h - gH) - t + b₂
  /-- (D), line 155: `A_g ≤ t + b_2 + y`. -/
  doubling : Ag ≤ t + b₂ + y
  /-- line 162: `b_2 ≤ l_2`. -/
  b₂_le_l₂ : b₂ ≤ l₂
  /-- line 152: `b_2 ≤ 2 l_2^2 + y`. -/
  b₂_le : b₂ ≤ 2 * l₂ ^ 2 + y
  /-- line 131: `Q_* ≤ 1`. -/
  Qstar_le_one : ∀ a ∈ W, ∀ b ∈ W, Qstar a b ≤ 1
  /-- (6), line 115, with `E = 1 - eW`, `g = L w - eW`, `Y = 165/16`, `G = 181/16`,
  `A_0 = 361/352`. -/
  six : 1 ≤ (1 - eW) + 165 / 16 * Ag + 181 / 16 * ((1 + δ) * ((W.card : ℝ) / k) - eW)
      + 361 / 352 * (1 + δ) ^ 2 * ((∑ p ∈ W ×ˢ W, Qstar p.1 p.2) / (k : ℝ) ^ 2)
  /-- (4), line 83: `u ≥ u_0(y) = 1 - m_*(y) - (D - .05 y)/.0635`. -/
  four : uStartR y ≤ (U.card : ℝ) / k
  /-- The count of good pairs of `U^2` in the three ranges of `k`: (2) of `ALL_COUNTS_GRAPH.md`
  plus the shared-prime bounds `M_y(u)` of lines 173-186. -/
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

/-- The displayed relations are inconsistent with `δ + (12/5) y ≤ 1/100`. -/
theorem false_of_chain {k : ℕ} (hk : 0 < k) {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y)
    (hsum : δ + 12 / 5 * y ≤ 1 / 100) (c : Chain k δ y) : False := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkR 2
  set N : ℝ := (((c.W ×ˢ c.W).filter fun p => c.Qstar p.1 p.2 ≤ 1 / 3).card : ℝ) / (k : ℝ) ^ 2
    with hN
  set u : ℝ := (c.U.card : ℝ) / k with hu
  set w : ℝ := (c.W.card : ℝ) / k with hw
  -- the pair sum is at most `w^2 - (2/3) N`
  have hS : (∑ p ∈ c.W ×ˢ c.W, c.Qstar p.1 p.2) / (k : ℝ) ^ 2 ≤ w ^ 2 - 2 / 3 * N := by
    have h1 := sum_le_card_sub_bad (c.W ×ˢ c.W) (fun p => c.Qstar p.1 p.2) (by
      intro p hp
      rw [Finset.mem_product] at hp
      exact c.Qstar_le_one p.1 hp.1 p.2 hp.2)
    have hcard : ((c.W ×ˢ c.W).card : ℝ) = (c.W.card : ℝ) ^ 2 := by
      rw [Finset.card_product]; push_cast; ring
    rw [hcard] at h1
    have h2 := div_le_div_of_nonneg_right h1 hk2.le
    have h3 : ((c.W.card : ℝ) ^ 2 - 2 / 3 *
        (((c.W ×ˢ c.W).filter fun p => c.Qstar p.1 p.2 ≤ 1 / 3).card : ℝ)) / (k : ℝ) ^ 2 =
        w ^ 2 - 2 / 3 * N := by
      rw [hw, hN]; field_simp
    linarith
  -- (7)
  have h7 := eq7_of_eq6 hδ hy c.l₂_nonneg (c.l₂_le.trans (by norm_num)) c.h_nonneg c.h_le
    c.mass c.gH_nonneg c.t_nonneg c.union c.doubling c.b₂_le_l₂ c.b₂_le hS c.six
  -- (8)
  have hbad := bad_pairs_lower c.U_sub_W c.Qstar
  have hNlow : u ^ 2 - (((c.U ×ˢ c.U).filter fun p => 1 / 3 < c.Qstar p.1 p.2).card : ℝ) /
      (k : ℝ) ^ 2 ≤ N := by
    have h2 := div_le_div_of_nonneg_right hbad hk2.le
    have h3 : ((c.U.card : ℝ) ^ 2 -
        (((c.U ×ˢ c.U).filter fun p => 1 / 3 < c.Qstar p.1 p.2).card : ℝ)) / (k : ℝ) ^ 2 =
        u ^ 2 - (((c.U ×ˢ c.U).filter fun p => 1 / 3 < c.Qstar p.1 p.2).card : ℝ) /
          (k : ℝ) ^ 2 := by
      rw [hu]; field_simp
    linarith
  have hu0 : 0 ≤ u := by positivity
  -- constants of `AllCounts.lean`
  have cG : ((G_const : ℚ) : ℝ) = 181 / 16 := by unfold G_const; norm_num
  have cA : ((A0 : ℚ) : ℝ) = 361 / 352 := by unfold A0; norm_num
  have cD : ((D_const : ℚ) : ℝ) = 1 / 100 := by unfold D_const; norm_num
  have cS : ((slope_const : ℚ) : ℝ) = 12 / 5 := by unfold slope_const; norm_num
  have cR : ((rate_const : ℚ) : ℝ) = 635 / 10000 := by unfold rate_const; norm_num
  have cStar : ((star_norm : ℚ) : ℝ) = 48 / 100 := by unfold star_norm; norm_num
  have cCap : ((cap_const : ℚ) : ℝ) = 52 / 100 := by unfold cap_const; norm_num
  refine all_counts_contradiction (δ := δ) (y := y) (u := u) (N := N) hδ hy
    (by rw [cS, cD]; exact hsum) c.four (by rw [cG, cA]; exact h7) ?_
  rcases c.eight with ⟨-, hg⟩ | ⟨-, -, hg⟩ | ⟨-, hg⟩
  · left
    rw [cStar]
    have h2 := div_le_div_of_nonneg_right hg hk2.le
    rw [mul_div_assoc, div_self hk2.ne', mul_one] at h2
    linarith
  · right; left
    have h2 := div_le_div_of_nonneg_right hg hk2.le
    rw [mul_div_assoc, div_self hk2.ne', mul_one] at h2
    have hy1 : 0 ≤ 5 * u * (2812 / 1000 * y) := by positivity
    nlinarith [h2, hy1]
  · right; right
    rw [cCap, cR]
    have h2 := div_le_div_of_nonneg_right hg hk2.le
    rw [mul_div_assoc, div_self hk2.ne', mul_one] at h2
    linarith

/-- The main inequality for `V`, if every failure of (1) yields the displayed relations. -/
theorem mainInequality_of_chain (V : Finset ℕ) (hk : 0 < V.card)
    (hchain : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
      δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ))) ≤ 1 / 100 →
      Nonempty (Chain V.card δ (vacancy V ((1 + δ) / (2 * (V.card : ℝ)))))) :
    MainInequality V := by
  intro δ hδ0 hδ1
  by_contra hcon
  push Not at hcon
  obtain ⟨c⟩ := hchain δ hδ0 hδ1 hcon
  exact false_of_chain hk hδ0 (vacancy_nonneg _ _) hcon c

/-- The all-count theorem from its two unformalized parts: the case `k = 2` and, for `k ≥ 3`, the
derivation of the displayed relations from the failure of (1). -/
theorem allCountTheorem_of_chain
    (htwo : ∀ V : Finset ℕ, V.card = 2 → (∀ v ∈ V, 0 < v) → MainInequality V)
    (hchain : ∀ V : Finset ℕ, 3 ≤ V.card → (∀ v ∈ V, 0 < v) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
        δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ))) ≤ 1 / 100 →
        Nonempty (Chain V.card δ (vacancy V ((1 + δ) / (2 * (V.card : ℝ)))))) :
    AllCountTheorem := by
  intro V hk hpos
  rcases Nat.lt_or_ge V.card 3 with h | h
  · exact htwo V (by omega) hpos
  · exact mainInequality_of_chain V (by omega) (hchain V h hpos)

end Atlas.UniformClearance

#print axioms Atlas.UniformClearance.eq7_of_eq6
#print axioms Atlas.UniformClearance.false_of_chain
#print axioms Atlas.UniformClearance.allCountTheorem_of_chain
