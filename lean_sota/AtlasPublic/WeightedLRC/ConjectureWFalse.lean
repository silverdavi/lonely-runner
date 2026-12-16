module

public import Atlas.LonelyRunner.Defs

/-!
# H6a-083 (W1): the weighted (individual-gap) Conjecture W is false at `k = 3`

Source: `campaigns/2026-12-13_weighted_lrc/NOTES.md` (W1).
Only the refutation with the explicit witness is proved. The exact description of the feasible
region `F(1,2,3)`, the local structure near the LRC point and the Farey-pair necessary condition
are not formalized.
-/

@[expose] public section

namespace Atlas.ConjectureWFalse

/-! ### Certificate checker for clearances of integer-speed runners with rational starts

Runner `i` has integer speed `v i`, start `S i / D` and threshold `E i / D`.
A segment `(A, B, i, m)` asserts that for `t ∈ [A/P, B/P]` runner `i` is within `E i / D`
of the integer `m`. -/

/-- A segment `(A, B, v, S, E, m)`: on `[A/P, B/P]` the runner with speed `v` and start `S/D`
is within `E/D` of the integer `m`. -/
abbrev Seg := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- Both endpoints of the segment are within `E/D` of `m` (cleared of denominators). -/
def segOK (P D : ℤ) (g : Seg) : Bool :=
  decide (-(g.2.2.2.2.1 * P) ≤ g.2.2.1 * g.1 * D + g.2.2.2.1 * P - g.2.2.2.2.2 * P * D) &&
  decide (g.2.2.1 * g.1 * D + g.2.2.2.1 * P - g.2.2.2.2.2 * P * D ≤ g.2.2.2.2.1 * P) &&
  decide (-(g.2.2.2.2.1 * P) ≤ g.2.2.1 * g.2.1 * D + g.2.2.2.1 * P - g.2.2.2.2.2 * P * D) &&
  decide (g.2.2.1 * g.2.1 * D + g.2.2.2.1 * P - g.2.2.2.2.2 * P * D ≤ g.2.2.2.2.1 * P)

/-- The segments form a chain covering `[c/P, 1]`. -/
def chain (P D : ℤ) : ℤ → List Seg → Bool
  | c, [] => decide (P ≤ c)
  | c, g :: r => decide (g.1 ≤ c) && segOK P D g && chain P D g.2.1 r

theorem dist1_ge_of (x δ : ℝ) (m : ℤ) (h1 : (m : ℝ) + δ ≤ x) (h2 : x ≤ (m : ℝ) + 1 - δ) :
    δ ≤ LonelyRunner.dist1 x := by
  unfold LonelyRunner.dist1
  rcases le_or_gt (round x) m with h | h
  · have : ((round x : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (m : ℝ) + 1 ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

theorem seg_sound (P D : ℤ) (hP : 0 < P) (hD : 0 < D) (g : Seg) (h : segOK P D g = true)
    (t : ℝ) (h1 : (g.1 : ℝ) / P ≤ t) (h2 : t ≤ (g.2.1 : ℝ) / P) :
    LonelyRunner.dist1 (t * (g.2.2.1 : ℝ) + (g.2.2.2.1 : ℝ) / D) ≤ (g.2.2.2.2.1 : ℝ) / D := by
  obtain ⟨A, B, v, S, E, m⟩ := g
  simp only [segOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a1, a2⟩, b1⟩, b2⟩ := h
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have a1r : -((E : ℝ) * P) ≤ v * A * D + S * P - m * P * D := by exact_mod_cast a1
  have a2r : (v : ℝ) * A * D + S * P - m * P * D ≤ E * P := by exact_mod_cast a2
  have b1r : -((E : ℝ) * P) ≤ v * B * D + S * P - m * P * D := by exact_mod_cast b1
  have b2r : (v : ℝ) * B * D + S * P - m * P * D ≤ E * P := by exact_mod_cast b2
  simp only at h1 h2 ⊢
  have h1' : (A : ℝ) ≤ t * P := by rwa [div_le_iff₀ hPr] at h1
  have h2' : t * P ≤ (B : ℝ) := by rwa [le_div_iff₀ hPr] at h2
  refine le_trans (LonelyRunner.dist1_le_abs_sub_int _ m) ?_
  -- multiply through by P > 0
  have goalP : 0 ≤ (t * v * D + S - m * D - -E) * P ∧ 0 ≤ (E - (t * v * D + S - m * D)) * P := by
    rcases le_total 0 (v : ℝ) with hv | hv
    · have m1 : (v : ℝ) * D * A ≤ v * D * (t * P) :=
        mul_le_mul_of_nonneg_left h1' (mul_nonneg hv hDr.le)
      have m2 : (v : ℝ) * D * (t * P) ≤ v * D * B :=
        mul_le_mul_of_nonneg_left h2' (mul_nonneg hv hDr.le)
      constructor <;> nlinarith
    · have m1 : (v : ℝ) * D * (t * P) ≤ v * D * A :=
        mul_le_mul_of_nonpos_left h1' (mul_nonpos_of_nonpos_of_nonneg hv hDr.le)
      have m2 : (v : ℝ) * D * B ≤ v * D * (t * P) :=
        mul_le_mul_of_nonpos_left h2' (mul_nonpos_of_nonpos_of_nonneg hv hDr.le)
      constructor <;> nlinarith
  have g1 : -(E : ℝ) ≤ t * v * D + S - m * D := by
    have := nonneg_of_mul_nonneg_left goalP.1 hPr; linarith
  have g2 : t * v * D + S - m * D ≤ (E : ℝ) := by
    have := nonneg_of_mul_nonneg_left goalP.2 hPr; linarith
  have hy : t * (v : ℝ) + S / D - m = (t * v * D + S - m * D) / D := by field_simp
  rw [hy, abs_le, ← neg_div]
  exact ⟨div_le_div_of_nonneg_right g1 hDr.le, div_le_div_of_nonneg_right g2 hDr.le⟩

theorem chain_sound (P D : ℤ) (hP : 0 < P) (hD : 0 < D) :
    ∀ (l : List Seg) (c : ℤ), chain P D c l = true → ∀ t : ℝ, (c : ℝ) / P ≤ t → t < 1 →
      ∃ g ∈ l, LonelyRunner.dist1 (t * (g.2.2.1 : ℝ) + (g.2.2.2.1 : ℝ) / D)
        ≤ (g.2.2.2.2.1 : ℝ) / D := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  intro l
  induction l with
  | nil =>
    intro c h t h1 h2
    simp only [chain, decide_eq_true_eq] at h
    have : (P : ℝ) ≤ c := by exact_mod_cast h
    rw [div_le_iff₀ hPr] at h1
    nlinarith
  | cons g r ih =>
    intro c h t h1 h2
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hg⟩, hr⟩ := h
    rcases le_or_gt t ((g.2.1 : ℝ) / P) with ht | ht
    · refine ⟨g, List.mem_cons_self, seg_sound P D hP hD g hg t ?_ ht⟩
      have : (g.1 : ℝ) ≤ c := by exact_mod_cast hc
      exact le_trans (div_le_div_of_nonneg_right this hPr.le) h1
    · obtain ⟨g', hg', h'⟩ := ih g.2.1 hr t ht.le h2
      exact ⟨g', List.mem_cons_of_mem _ hg', h'⟩

/-- Covering certificate: every real time has a runner within its threshold of an integer. -/
theorem covered_of_cert {k : ℕ} (v S E : Fin k → ℤ) (P D : ℤ) (hP : 0 < P) (hD : 0 < D)
    (l : List Seg) (hc : chain P D 0 l = true)
    (hr : ∀ g ∈ l, ∃ i, g.2.2.1 = v i ∧ g.2.2.2.1 = S i ∧ g.2.2.2.2.1 = E i) :
    ∀ t : ℝ, ∃ i, LonelyRunner.dist1 (t * (v i : ℝ) + (S i : ℝ) / D) ≤ (E i : ℝ) / D := by
  intro t
  obtain ⟨g, hg, h⟩ := chain_sound P D hP hD l 0 hc (Int.fract t) (by simp)
    (Int.fract_lt_one t)
  obtain ⟨i, h1, h2, h3⟩ := hr g hg
  refine ⟨i, ?_⟩
  rw [h1, h2, h3] at h
  have e : t * (v i : ℝ) + (S i : ℝ) / D
      = Int.fract t * (v i : ℝ) + (S i : ℝ) / D + ((⌊t⌋ * v i : ℤ) : ℝ) := by
    push_cast
    have h0 : t = ⌊t⌋ + Int.fract t := (Int.floor_add_fract t).symm
    linear_combination (v i : ℝ) * h0
  rw [e, LonelyRunner.dist1_add_int]
  exact h

/-- Witness certificate: at time `T/Q` every runner is at least its threshold from the
integers. -/
theorem far_of_cert {k : ℕ} (v S E : Fin k → ℤ) (T Q D : ℤ) (hQ : 0 < Q) (hD : 0 < D)
    (h : ∀ i, ((v i * T * D + S i * Q) / (Q * D)) * (Q * D) + E i * Q ≤ v i * T * D + S i * Q ∧
      v i * T * D + S i * Q + E i * Q ≤ ((v i * T * D + S i * Q) / (Q * D) + 1) * (Q * D)) :
    ∀ i, (E i : ℝ) / D ≤ LonelyRunner.dist1 ((T : ℝ) / Q * (v i : ℝ) + (S i : ℝ) / D) := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set m : ℤ := (v i * T * D + S i * Q) / (Q * D) with hm
  have h1r : (m : ℝ) * (Q * D) + E i * Q ≤ v i * T * D + S i * Q := by exact_mod_cast h1
  have h2r : (v i : ℝ) * T * D + S i * Q + E i * Q ≤ (m + 1) * (Q * D) := by exact_mod_cast h2
  have ex : (T : ℝ) / Q * (v i : ℝ) + (S i : ℝ) / D = (v i * T * D + S i * Q) / (Q * D) := by
    field_simp
  have ee : (E i : ℝ) / D = (E i * Q) / (Q * D) := by field_simp
  have hpos : (0 : ℝ) < Q * D := mul_pos hQr hDr
  apply dist1_ge_of _ _ m
  · rw [ex, ee, ← sub_nonneg]
    have : (v i * T * D + S i * Q : ℝ) / (Q * D) - (m + E i * Q / (Q * D))
        = (v i * T * D + S i * Q - (m * (Q * D) + E i * Q)) / (Q * D) := by field_simp
    rw [this]; exact div_nonneg (by linarith) hpos.le
  · rw [ex, ee, ← sub_nonneg]
    have : (m : ℝ) + 1 - E i * Q / (Q * D) - (v i * T * D + S i * Q) / (Q * D)
        = ((m + 1) * (Q * D) - (v i * T * D + S i * Q + E i * Q)) / (Q * D) := by
      field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hpos.le

/-- `Covered v s e`: at every real time some runner `i` (speed `v i`, start `s i`) is within
`e i` of an integer. -/
def Covered {k : ℕ} (v : Fin k → ℤ) (s e : Fin k → ℚ) : Prop :=
  ∀ t : ℝ, ∃ i, LonelyRunner.dist1 (t * (v i : ℝ) + (s i : ℝ)) ≤ (e i : ℝ)

/-- `Feasible v s e`: at some real time every runner `i` is at distance at least `e i` from the
integers. -/
def Feasible {k : ℕ} (v : Fin k → ℤ) (s e : Fin k → ℚ) : Prop :=
  ∃ t : ℝ, ∀ i, (e i : ℝ) ≤ LonelyRunner.dist1 (t * (v i : ℝ) + (s i : ℝ))

/-- The clearance `max_t min_i ‖v_i t + s_i‖` equals `L` (and is attained). -/
def ClearanceEq {k : ℕ} (v : Fin k → ℤ) (s : Fin k → ℚ) (L : ℚ) : Prop :=
  Feasible v s (fun _ => L) ∧ Covered v s (fun _ => L)

theorem covered_of_cert' {k : ℕ} (v : Fin k → ℤ) (s e : Fin k → ℚ) (S E : Fin k → ℤ)
    (P D : ℤ) (hP : 0 < P) (hD : 0 < D) (l : List Seg) (hc : chain P D 0 l = true)
    (hr : ∀ g ∈ l, ∃ i, g.2.2.1 = v i ∧ g.2.2.2.1 = S i ∧ g.2.2.2.2.1 = E i)
    (hs : ∀ i, s i = S i / D) (he : ∀ i, e i = E i / D) : Covered v s e := by
  intro t
  obtain ⟨i, hi⟩ := covered_of_cert v S E P D hP hD l hc hr t
  refine ⟨i, ?_⟩
  rw [hs i, he i]; push_cast; exact hi

theorem feasible_of_cert' {k : ℕ} (v : Fin k → ℤ) (s e : Fin k → ℚ) (S E : Fin k → ℤ)
    (T Q D : ℤ) (hQ : 0 < Q) (hD : 0 < D)
    (h : ∀ i, ((v i * T * D + S i * Q) / (Q * D)) * (Q * D) + E i * Q ≤ v i * T * D + S i * Q ∧
      v i * T * D + S i * Q + E i * Q ≤ ((v i * T * D + S i * Q) / (Q * D) + 1) * (Q * D))
    (hs : ∀ i, s i = S i / D) (he : ∀ i, e i = E i / D) : Feasible v s e := by
  refine ⟨(T : ℝ) / Q, fun i => ?_⟩
  have := far_of_cert v S E T Q D hQ hD h i
  rw [hs i, he i]; push_cast; exact this

/-- A covering with strictly smaller thresholds rules out feasibility. -/
theorem not_feasible_of_covered {k : ℕ} (v : Fin k → ℤ) (s e e' : Fin k → ℚ)
    (hlt : ∀ i, e' i < e i) (hc : Covered v s e') : ¬ Feasible v s e := by
  rintro ⟨t, ht⟩
  obtain ⟨i, hi⟩ := hc t
  have h1 : ((e' i : ℚ) : ℝ) < (e i : ℝ) := by exact_mod_cast hlt i
  linarith [ht i]

theorem cov123 : Covered ![1, 2, 3] ![0, 0, 0] ![51/200, 19/100, 51/200] :=
  covered_of_cert' _ _ _ ![0, 0, 0] ![51, 38, 51] 600 200 (by decide) (by decide)
    [(-153, 153, 1, 0, 51, 0),
     (149, 251, 3, 0, 51, 1),
     (243, 357, 2, 0, 38, 1),
     (349, 451, 3, 0, 51, 2),
     (447, 753, 1, 0, 51, 1)]
    (by decide +kernel) (by decide +kernel)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)

/-- No time has `‖t‖ ≥ 13/50`, `‖2t‖ ≥ 1/5` and `‖3t‖ ≥ 13/50`. -/
theorem not_feasible_123 : ¬ Feasible ![1, 2, 3] ![0, 0, 0] ![13/50, 1/5, 13/50] :=
  not_feasible_of_covered _ _ _ _ (by intro i; fin_cases i <;> norm_num) cov123

/-- H6a-083 (W1): Conjecture W ("`e` is feasible for every `V` whenever
`max e + sum e ≤ 1`") is false. Witness: `V = (1,2,3)`, `e = (13/50, 1/5, 13/50)`, for which
`max e + sum e = 49/50`. -/
theorem conjecture_W_false :
    ¬ ∀ (k : ℕ) (v : Fin k → ℤ) (e : Fin k → ℚ), Function.Injective v → (∀ i, 0 < v i) →
      (∀ i, 0 ≤ e i) → (∀ j, e j + ∑ i, e i ≤ 1) → Feasible v 0 e := by
  intro h
  refine not_feasible_123 ?_
  have := h 3 ![1, 2, 3] ![13/50, 1/5, 13/50] (by decide) (by decide)
    (by intro i; fin_cases i <;> norm_num)
    (by intro j; fin_cases j <;> simp [Fin.sum_univ_succ] <;> norm_num)
  convert this using 1
  ext i; fin_cases i <;> rfl

end Atlas.ConjectureWFalse

#print axioms Atlas.ConjectureWFalse.conjecture_W_false
