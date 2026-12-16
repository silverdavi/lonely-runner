module

public import Mathlib

/-!
# The iterated-logarithm count behind the deletion-spacing bound

Source: `campaigns/2026-12-14_acg_library/volumes/V19_clearance_inequalities/Deletion_spacing.tex`,
page 4 ("How many deletions can coexist?"); atlas entry `atlas/deletion_spacing/THEOREM.md`.

The draft lists the deletion offsets `d₁ < ⋯ < d_r` of a tight set and uses its separation theorem
in the form `d_{i+1} ≥ exp(d_i / 2)` for all `d_i` above an absolute threshold. It then concludes
`r ≤ log* N + O(1)`, where `log* x` is the least number of iterated natural logarithms needed to
reach a value at most one.

This file proves exactly that last counting step, with an explicit constant:

* `logStar` is defined as in the draft, and `exists_iterate_log_le_one` shows the defining set is
  never empty (so `logStar` is a genuine minimum);
* `card_le_logStar_add` : if `d : ℕ → ℕ` is strictly increasing on `[0, r)`, every `d i < N`, and
  `exp (d i / 2) ≤ d (i + 1)` whenever `D₀ ≤ d i` and `i + 1 < r`, then `r ≤ logStar N + max D₀ 7`.

The exponential-separation hypothesis is an **input** here. It stands for the separation theorem
(pages 2–3 of the draft, which uses Dusart's prime number theorem estimate) combined with Alvarez's
classification. Neither is formalized in this file.
-/

@[expose] public section

namespace Atlas.DeletionSpacing

open Real

/-- Some iterate of the natural logarithm is at most one. -/
theorem exists_iterate_log_le_one (x : ℝ) : ∃ m : ℕ, log^[m] x ≤ 1 := by
  suffices h : ∀ n : ℕ, ∀ y : ℝ, y ≤ n → ∃ m : ℕ, log^[m] y ≤ 1 by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact h n x hn
  intro n
  induction n with
  | zero => intro y hy; exact ⟨0, by simpa using le_trans hy (by norm_num)⟩
  | succ n ih =>
    intro y hy
    rcases le_or_gt y 1 with h1 | h1
    · exact ⟨0, by simpa using h1⟩
    · have hlog : log y ≤ n := by
        have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y)
        push_cast at hy; linarith
      obtain ⟨m, hm⟩ := ih (log y) hlog
      exact ⟨m + 1, by simpa [Function.iterate_succ_apply] using hm⟩

/-- `log* x`: the least number of iterated natural logarithms needed to reach a value `≤ 1`. -/
noncomputable def logStar (x : ℝ) : ℕ := sInf {m : ℕ | log^[m] x ≤ 1}

theorem iterate_log_logStar_le_one (x : ℝ) : log^[logStar x] x ≤ 1 :=
  Nat.sInf_mem (s := {m : ℕ | log^[m] x ≤ 1}) (exists_iterate_log_le_one x)

/-- If the first `m + 1` iterates (`j = 0, …, m`) all exceed one, then `m < log* x`. -/
theorem lt_logStar_of_forall (x : ℝ) (m : ℕ) (h : ∀ j ≤ m, 1 < log^[j] x) : m < logStar x := by
  by_contra hcon
  have := h (logStar x) (not_lt.mp hcon)
  linarith [iterate_log_logStar_le_one x]

/-- Tower lemma: if `x 0 > 1`, `exp (x i) ≤ x (i + 1)` for `i < m`, and `x m ≤ y`, then the first
`m + 1` iterated logarithms of `y` dominate `x m, x (m - 1), …, x 0`. -/
theorem iterate_log_ge (x : ℕ → ℝ) (m : ℕ) (y : ℝ) (h0 : 1 < x 0)
    (hstep : ∀ i < m, exp (x i) ≤ x (i + 1)) (hy : x m ≤ y) :
    ∀ j ≤ m, x (m - j) ≤ log^[j] y := by
  have hpos : ∀ i ≤ m, 1 < x i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := hstep i hi
      have h3 := add_one_le_exp (x i)
      linarith
  intro j
  induction j with
  | zero => intro _; simpa using hy
  | succ j ih =>
    intro hj
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 := ih hj'
    have hidx : m - j = (m - (j + 1)) + 1 := by omega
    have h2 : exp (x (m - (j + 1))) ≤ x (m - j) := by
      rw [hidx]; exact hstep _ (by omega)
    have hposx : 0 < x (m - j) := by linarith [hpos (m - j) (Nat.sub_le m j)]
    have h3 : x (m - (j + 1)) ≤ log (x (m - j)) := by
      have := log_le_log (exp_pos _) h2
      rwa [log_exp] at this
    have h4 : log (x (m - j)) ≤ log (log^[j] y) := log_le_log hposx h1
    rw [Function.iterate_succ_apply']
    linarith

/-- A tower of `m + 1` terms below `y` forces `m + 1 ≤ log* y`. -/
theorem succ_le_logStar_of_tower (x : ℕ → ℝ) (m : ℕ) (y : ℝ) (h0 : 1 < x 0)
    (hstep : ∀ i < m, exp (x i) ≤ x (i + 1)) (hy : x m ≤ y) : m + 1 ≤ logStar y := by
  have hge := iterate_log_ge x m y h0 hstep hy
  have hpos : ∀ i ≤ m, 1 < x i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := hstep i hi
      have h3 := add_one_le_exp (x i)
      linarith
  exact lt_logStar_of_forall y m (fun j hj =>
    lt_of_lt_of_le (hpos (m - j) (Nat.sub_le m j)) (hge j hj))

/-- **The counting step of the deletion-spacing bound.** Let `d 0 < d 1 < ⋯ < d (r-1)` be natural
numbers below `N` (the deletion offsets), and suppose that consecutive offsets are exponentially
separated above a threshold: `exp (d i / 2) ≤ d (i + 1)` whenever `D₀ ≤ d i`. Then
`r ≤ log* N + max D₀ 7`. -/
theorem card_le_logStar_add (r N D₀ : ℕ) (d : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < r → d i < d j)
    (hN : ∀ i < r, d i < N)
    (hsep : ∀ i, i + 1 < r → D₀ ≤ d i → exp ((d i : ℝ) / 2) ≤ (d (i + 1) : ℝ)) :
    r ≤ logStar (N : ℝ) + max D₀ 7 := by
  set T := max D₀ 7 with hT
  rcases le_or_gt r T with hr | hr
  · exact le_trans hr (Nat.le_add_left _ _)
  -- `d i ≥ i` on `[0, r)`
  have hid : ∀ i < r, i ≤ d i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.lt_of_succ_lt hi)
      have h2 := hmono i (i + 1) (Nat.lt_succ_self i) hi
      omega
  -- the tail `x j = d (T + j) / 3`, `j = 0, …, m`, with `m = r - 1 - T`
  set m := r - 1 - T with hm
  have hTm : T + m = r - 1 := by omega
  let x : ℕ → ℝ := fun j => (d (T + j) : ℝ) / 3
  have hdT : ∀ j ≤ m, T ≤ d (T + j) := fun j hj =>
    le_trans (Nat.le_add_right T j) (hid (T + j) (by omega))
  have h7 : 7 ≤ T := le_max_right _ _
  have hD : D₀ ≤ T := le_max_left _ _
  have h0 : 1 < x 0 := by
    have : (7 : ℝ) ≤ (d (T + 0) : ℝ) := by exact_mod_cast le_trans h7 (hdT 0 (Nat.zero_le _))
    change 1 < (d (T + 0) : ℝ) / 3
    linarith
  have hstep : ∀ i < m, exp (x i) ≤ x (i + 1) := by
    intro i hi
    have hge : T ≤ d (T + i) := hdT i hi.le
    have hs := hsep (T + i) (by omega) (le_trans hD hge)
    have h7' : (7 : ℝ) ≤ (d (T + i) : ℝ) := by exact_mod_cast le_trans h7 hge
    -- `exp (a/3) * 3 ≤ exp (a/2)` for `a ≥ 7`, since `exp (a/6) ≥ exp (7/6) ≥ 3`
    have hsplit : exp ((d (T + i) : ℝ) / 2) = exp ((d (T + i) : ℝ) / 3) * exp ((d (T + i) : ℝ) / 6) := by
      rw [← exp_add]; congr 1; ring
    have h3 : (3 : ℝ) ≤ exp ((d (T + i) : ℝ) / 6) := by
      have h2 : exp ((7 : ℝ) / 6) ≤ exp ((d (T + i) : ℝ) / 6) := exp_le_exp.mpr (by linarith)
      have h4 : (3 : ℝ) ≤ exp (7 / 6) := by
        have h5 : exp ((7 : ℝ) / 6) = exp 1 * exp (1 / 6) := by
          rw [← exp_add]; congr 1; ring
        have h6 : (1 : ℝ) + 1 / 6 ≤ exp (1 / 6) := by linarith [add_one_le_exp ((1 : ℝ) / 6)]
        have h8 : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
        nlinarith
      linarith
    have hpos : 0 < exp ((d (T + i) : ℝ) / 3) := exp_pos _
    change exp ((d (T + i) : ℝ) / 3) ≤ (d (T + (i + 1)) : ℝ) / 3
    have hidx : T + (i + 1) = T + i + 1 := by ring
    rw [hidx]
    nlinarith
  have hy : x m ≤ (N : ℝ) := by
    have h1 : d (T + m) < N := hN (T + m) (by omega)
    have h2 : (d (T + m) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1.le
    change (d (T + m) : ℝ) / 3 ≤ (N : ℝ)
    have h3 : (0 : ℝ) ≤ (d (T + m) : ℝ) := Nat.cast_nonneg _
    linarith
  have := succ_le_logStar_of_tower x m (N : ℝ) h0 hstep hy
  omega

end Atlas.DeletionSpacing

#print axioms Atlas.DeletionSpacing.card_le_logStar_add
