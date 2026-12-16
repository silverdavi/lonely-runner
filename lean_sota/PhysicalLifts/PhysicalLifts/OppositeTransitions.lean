module

public import Mathlib
public import PhysicalLifts.Fibers

@[expose] public section

/-!
# §3  Two-Time Opposite Transitions and Shared-Root Exclusion

Formalizes the new two-time opposite-transition mechanism (Section 3, Lemmas 3.1–3.4 of the
manuscript):

1. **Transition indicators and exact multiplicity difference (`leavingCountNat`, `enteringCountNat`,
   `badCount_sub_eq_leaving_sub_entering`, `nat_le_abs_sub_add_mul`):**
   * `C(t) - C(t + h) = R(t, h) - P(t, h)` identically for all `t, h : ℝ`.
   * Pointwise integer inequality `R ≤ |(R : ℤ) - P| + R * P` for nonnegative counts `R, P : ℕ`.
2. **Lemma 3.1 — Shared-root exclusion (`leaving_mul_entering_eq_one_iff`,
   `shared_root_opposite_transition_impossible`, `shared_root_leaving_mul_entering_eq_zero`):**
   * Rewrites `leavingIndNat * enteringIndNat = 1 ↔ t ∈ A_u \ A_v ∧ t + h ∈ A_v \ A_u`.
   * Around any shared rational root `z` (`z = a / u = b / v`), the centered components
     `(z - r / u, z + r / u)` and `(z - r / v, z + r / v)` are concentric and therefore nested,
     excluding simultaneous leaving and entering attached to `z` across arbitrary windings.
3. **Lemma 3.2 — Symmetric decreasing `Q`-grid quadrature and the `4 / N^2` pair bound
   (`symm_antitone_grid_sum_le`, `opposite_transition_gcd_cancellation`):**
   * For any nonnegative function `F : ℝ → ℝ` on `[0, 1]` symmetric (`F (1 - x) = F x`) and
     antitone on `[0, 1 / 2]`, the sum over nonzero `Q`-grid points `j / Q` (`1 ≤ j ≤ Q - 1`)
     is bounded above by `Q * ∫ x in (0:ℝ)..1, F x`.
   * Multiplying by multiplicity `d = Nat.gcd u v` at `Q = u * v / d` (`d * Q = u * v`) cancels
     `u * v` against the circular convolution integral `4 * r^2 / (u * v)` to give `4 * r^2 = 4 / N^2`
     regardless of `gcd(u, v)`.
4. **Lemma 3.4 — Base-return Cauchy–Schwarz and contradiction engine
   (`sq_integral_le_mul_integral_sq`, `opposite_transition_contradiction`):**
   * Proves `(∫ s in (0:ℝ)..ℓ, g s)^2 ≤ ℓ * ∫ s in (0:ℝ)..ℓ, (g s)^2` (yielding
     `𝔼_h |G ∩ (G - M h)| ≥ |G|^2`) and the core parameter contradiction `0 < ξ < z * κ^2 / 4`
     ruling out recurring bad base sets.
-/

namespace PhysicalLifts

open LonelyRunner MeasureTheory

/-! ## §3.1  Row indicators, opposite transitions, and exact integer inequalities -/

/-- Indicator of the open bad set `{t : dist1 (u * t) < r}` valued in `ℕ` (`0` or `1`). -/
noncomputable def badIndNat (u : ℕ) (r t : ℝ) : ℕ :=
  by classical exact if dist1 ((u : ℝ) * t) < r then 1 else 0

/-- Leaving indicator `R_u(t, h) = 1_{A_u}(t) * (1 - 1_{A_u}(t + h))` valued in `ℕ`. -/
noncomputable def leavingIndNat (u : ℕ) (r t h : ℝ) : ℕ :=
  badIndNat u r t * (1 - badIndNat u r (t + h))

/-- Entering indicator `P_u(t, h) = (1 - 1_{A_u}(t)) * 1_{A_u}(t + h)` valued in `ℕ`. -/
noncomputable def enteringIndNat (u : ℕ) (r t h : ℝ) : ℕ :=
  (1 - badIndNat u r t) * badIndNat u r (t + h)

/-- Total bad multiplicity `C(t)` across a finite speed set `U`. -/
noncomputable def badCountNat (U : Finset ℕ) (r t : ℝ) : ℕ :=
  ∑ u ∈ U, badIndNat u r t

/-- Total leaving count `R(t, h)` across `U`. -/
noncomputable def leavingCountNat (U : Finset ℕ) (r t h : ℝ) : ℕ :=
  ∑ u ∈ U, leavingIndNat u r t h

/-- Total entering count `P(t, h)` across `U`. -/
noncomputable def enteringCountNat (U : Finset ℕ) (r t h : ℝ) : ℕ :=
  ∑ u ∈ U, enteringIndNat u r t h

theorem badIndNat_le_one (u : ℕ) (r t : ℝ) : badIndNat u r t ≤ 1 := by
  classical
  unfold badIndNat
  split_ifs <;> omega

/-- Per-row identity `1_{A_u}(t) - 1_{A_u}(t + h) = R_u(t, h) - P_u(t, h)` in `ℤ`. -/
theorem row_bad_sub_eq_leaving_sub_entering (u : ℕ) (r t h : ℝ) :
    (badIndNat u r t : ℤ) - (badIndNat u r (t + h) : ℤ) =
      (leavingIndNat u r t h : ℤ) - (enteringIndNat u r t h : ℤ) := by
  classical
  unfold leavingIndNat enteringIndNat badIndNat
  by_cases h1 : dist1 ((u : ℝ) * t) < r <;> by_cases h2 : dist1 ((u : ℝ) * (t + h)) < r <;>
    simp [h1, h2]

/-- **Exact global transition balance:** `C(t) - C(t + h) = R(t, h) - P(t, h)` in `ℤ`. -/
theorem badCount_sub_eq_leaving_sub_entering (U : Finset ℕ) (r t h : ℝ) :
    (badCountNat U r t : ℤ) - (badCountNat U r (t + h) : ℤ) =
      (leavingCountNat U r t h : ℤ) - (enteringCountNat U r t h : ℤ) := by
  unfold badCountNat leavingCountNat enteringCountNat
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun u _ => row_bad_sub_eq_leaving_sub_entering u r t h)

/-- **Pointwise integer inequality `R ≤ |R - P| + R * P`** for all `R, P : ℕ`, used to deduce
`0 ≥ 𝔼∫ R - 𝔼∫ |R - P| - 𝔼∫ R * P` on recurring bad bases. -/
theorem nat_le_abs_sub_add_mul (R P : ℕ) :
    (R : ℤ) ≤ |(R : ℤ) - (P : ℤ)| + (R : ℤ) * (P : ℤ) := by
  by_cases hP : P = 0
  · subst hP
    simp
  · have hP1 : (1 : ℤ) ≤ (P : ℤ) := by omega
    have hRP : (R : ℤ) ≤ (R : ℤ) * (P : ℤ) := by nlinarith
    have hnn : (0 : ℤ) ≤ |(R : ℤ) - (P : ℤ)| := abs_nonneg _
    linarith

/-- Self-pair opposite transitions vanish identically (`R_u(t, h) * P_u(t, h) = 0`). -/
theorem leaving_mul_entering_self_eq_zero (u : ℕ) (r t h : ℝ) :
    leavingIndNat u r t h * enteringIndNat u r t h = 0 := by
  classical
  unfold leavingIndNat enteringIndNat badIndNat
  by_cases h1 : dist1 ((u : ℝ) * t) < r <;> by_cases h2 : dist1 ((u : ℝ) * (t + h)) < r <;>
    simp [h1, h2]

/-- **Exact set-difference factorization of an opposing pair (Referee Report §1):**
`R_u(t, h) * P_v(t, h) = 1` iff `t ∈ A_u \ A_v` and `t + h ∈ A_v \ A_u`. -/
theorem leaving_mul_entering_eq_one_iff (u v : ℕ) (r t h : ℝ) :
    leavingIndNat u r t h * enteringIndNat v r t h = 1 ↔
      (dist1 ((u : ℝ) * t) < r ∧ r ≤ dist1 ((v : ℝ) * t)) ∧
      (dist1 ((v : ℝ) * (t + h)) < r ∧ r ≤ dist1 ((u : ℝ) * (t + h))) := by
  classical
  unfold leavingIndNat enteringIndNat badIndNat
  by_cases hu0 : dist1 ((u : ℝ) * t) < r <;>
  by_cases hu1 : dist1 ((u : ℝ) * (t + h)) < r <;>
  by_cases hv0 : dist1 ((v : ℝ) * t) < r <;>
  by_cases hv1 : dist1 ((v : ℝ) * (t + h)) < r <;>
  simp [hu0, hu1, hv0, hv1]; exact ⟨not_lt.mp hv0, not_lt.mp hu1⟩

/-! ## §3.2  Lemma 3.1 — Shared-root exclusion -/

/-- **Lemma 3.1(a) (Shared-root exclusion, distance form).**
Around any shared center `z ∈ ℝ` (or any common periodic representative `z + k` across windings),
if `t` lies inside `u`'s arc `|t - z| < r / u` and `t + h` lies inside `v`'s concentric arc
`|t + h - z| < r / v`, then `t + h` cannot simultaneously lie outside `u`'s arc (`r / u ≤ |t + h - z|`)
while `t` lies outside `v`'s arc (`r / v ≤ |t - z|`). -/
theorem shared_root_opposite_transition_impossible {u v : ℕ} {r t h z : ℝ}
    (_hu : 0 < u) (_hv : 0 < v)
    (ht_in : |t - z| < r / (u : ℝ))
    (hth_in : |t + h - z| < r / (v : ℝ))
    (hth_out : r / (u : ℝ) ≤ |t + h - z|)
    (ht_out : r / (v : ℝ) ≤ |t - z|) : False := by
  linarith

/-- **Lemma 3.1(b) (Shared-root exclusion, nested physical bad sets across arbitrary windings).**
Suppose `a / u = b / v` is a common rational root (`a * v = b * u` in `ℤ` with `u, v > 0`), and
at time `t` the hit `dist1 (u * t) < r` is witnessed by `a` (`|u * t - a| < r`) while at time
`t + h` (plus any integer winding shift `k : ℤ` of the circle, so `b' = b + v * k` corresponds to
`a' = a + u * k` with `a' / u = b' / v`) the hit `|v * (t + h) - (b + v * k)| < r` holds.
Then `leavingIndNat u r t h * enteringIndNat v r t h = 0`. -/
theorem shared_root_leaving_mul_entering_eq_zero {u v : ℕ} {a b k : ℤ} {r t h : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hroot : a * (v : ℤ) = b * (u : ℤ))
    (ht_u : |(u : ℝ) * t - (a : ℝ)| < r)
    (hth_v : |(v : ℝ) * (t + h) - ((b + (v : ℤ) * k : ℤ) : ℝ)| < r) :
    leavingIndNat u r t h * enteringIndNat v r t h = 0 := by
  have hur : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hvr : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hroot_r : (a : ℝ) * (v : ℝ) = (b : ℝ) * (u : ℝ) := by exact_mod_cast hroot
  by_contra hne
  have hone : leavingIndNat u r t h * enteringIndNat v r t h = 1 := by
    have hle1 : leavingIndNat u r t h ≤ 1 := by
      unfold leavingIndNat
      exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by simpa using badIndNat_le_one u r t)
    have hle2 : enteringIndNat v r t h ≤ 1 := by
      unfold enteringIndNat
      exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (by simpa using badIndNat_le_one v r (t + h))
    have hprod_le : leavingIndNat u r t h * enteringIndNat v r t h ≤ 1 := by nlinarith
    omega
  obtain ⟨⟨_, hv0_ge⟩, ⟨_, hu1_ge⟩⟩ := (leaving_mul_entering_eq_one_iff u v r t h).mp hone
  -- `dist1 (v * t) ≥ r` implies `|v * t - b| ≥ r`
  have hvt_ge : r ≤ |(v : ℝ) * t - (b : ℝ)| :=
    hv0_ge.trans (dist1_le_abs_sub_int ((v : ℝ) * t) b)
  -- `dist1 (u * (t + h)) ≥ r` implies `|u * (t + h) - (a + u * k)| ≥ r`
  have huth_ge : r ≤ |(u : ℝ) * (t + h) - ((a + (u : ℤ) * k : ℤ) : ℝ)| :=
    hu1_ge.trans (dist1_le_abs_sub_int ((u : ℝ) * (t + h)) (a + (u : ℤ) * k))
  -- Rescale all four inequalities by `v > 0` and `u > 0`
  have h1 : (v : ℝ) * |(u : ℝ) * t - (a : ℝ)| < (v : ℝ) * r :=
    mul_lt_mul_of_pos_left ht_u hvr
  have h2 : (u : ℝ) * r ≤ (u : ℝ) * |(v : ℝ) * t - (b : ℝ)| :=
    mul_le_mul_of_nonneg_left hvt_ge hur.le
  have h3 : (u : ℝ) * |(v : ℝ) * (t + h) - ((b + (v : ℤ) * k : ℤ) : ℝ)| < (u : ℝ) * r :=
    mul_lt_mul_of_pos_left hth_v hur
  have h4 : (v : ℝ) * r ≤ (v : ℝ) * |(u : ℝ) * (t + h) - ((a + (u : ℤ) * k : ℤ) : ℝ)| :=
    mul_le_mul_of_nonneg_left huth_ge hvr.le
  have eqA : (v : ℝ) * |(u : ℝ) * t - (a : ℝ)| = (u : ℝ) * |(v : ℝ) * t - (b : ℝ)| := by
    calc (v : ℝ) * |(u : ℝ) * t - (a : ℝ)|
        = |(v : ℝ)| * |(u : ℝ) * t - (a : ℝ)| := by rw [abs_of_pos hvr]
      _ = |(v : ℝ) * ((u : ℝ) * t - (a : ℝ))| := (abs_mul _ _).symm
      _ = |(u : ℝ) * ((v : ℝ) * t - (b : ℝ))| := by
          congr 1; linear_combination -hroot_r
      _ = |(u : ℝ)| * |(v : ℝ) * t - (b : ℝ)| := abs_mul _ _
      _ = (u : ℝ) * |(v : ℝ) * t - (b : ℝ)| := by rw [abs_of_pos hur]
  have eqB : (u : ℝ) * |(v : ℝ) * (t + h) - ((b + (v : ℤ) * k : ℤ) : ℝ)| =
      (v : ℝ) * |(u : ℝ) * (t + h) - ((a + (u : ℤ) * k : ℤ) : ℝ)| := by
    calc (u : ℝ) * |(v : ℝ) * (t + h) - ((b + (v : ℤ) * k : ℤ) : ℝ)|
        = |(u : ℝ)| * |(v : ℝ) * (t + h) - ((b + (v : ℤ) * k : ℤ) : ℝ)| := by rw [abs_of_pos hur]
      _ = |(u : ℝ) * ((v : ℝ) * (t + h) - ((b + (v : ℤ) * k : ℤ) : ℝ))| := (abs_mul _ _).symm
      _ = |(v : ℝ) * ((u : ℝ) * (t + h) - ((a + (u : ℤ) * k : ℤ) : ℝ))| := by
          congr 1; push_cast; linear_combination hroot_r
      _ = |(v : ℝ)| * |(u : ℝ) * (t + h) - ((a + (u : ℤ) * k : ℤ) : ℝ)| := abs_mul _ _
      _ = (v : ℝ) * |(u : ℝ) * (t + h) - ((a + (u : ℤ) * k : ℤ) : ℝ)| := by rw [abs_of_pos hvr]
  linarith

/-! ## §3.3  Lemma 3.2 — Symmetric decreasing `Q`-grid quadrature and `4 / N^2` cancellation -/

/-- **Lemma 3.2(a) (Symmetric decreasing `Q`-grid quadrature on `[0, 1]`).**
Let `F : ℝ → ℝ` be continuous (hence interval-integrable) on `[0, 1]`, nonnegative on `[0, 1]`,
symmetric (`F (1 - x) = F x` for `x ∈ [0, 1]`), and antitone on `[0, 1 / 2]`.
Then for every integer `Q ≥ 1`,
`∑ j ∈ Finset.Icc 1 (Q - 1), F ((j : ℝ) / Q) ≤ Q * ∫ x in (0 : ℝ)..1, F x`. -/
theorem symm_antitone_grid_sum_le {F : ℝ → ℝ} {Q : ℕ} (hQ : 1 ≤ Q)
    (hcont : ContinuousOn F (Set.Icc 0 1))
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F x)
    (hsym : ∀ x ∈ Set.Icc (0 : ℝ) 1, F (1 - x) = F x)
    (hanti : AntitoneOn F (Set.Icc 0 (1 / 2))) :
    ∑ j ∈ Finset.Icc 1 (Q - 1), F ((j : ℝ) / (Q : ℝ)) ≤
      (Q : ℝ) * ∫ x in (0 : ℝ)..1, F x := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQne : (Q : ℝ) ≠ 0 := hQpos.ne'
  by_cases hQ1 : Q = 1
  · subst hQ1
    simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty,
      Nat.cast_one, one_mul]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx => hnn x hx)
  · -- Map each `j ∈ [1, Q - 1]` to a subinterval `[a_j, a_j + 1 / Q] ⊆ [0, 1]` on which `F ≥ F(j/Q)`:
    -- for `2 * j ≤ Q`, use `[(j - 1) / Q, j / Q]`; for `2 * j > Q`, use `[j / Q, (j + 1) / Q]`.
    -- Note that at the midpoint `2 * j = Q` (even `Q`), `[(j - 1) / Q, j / Q]` has index `j - 1`,
    -- while for `2 * j > Q` (`j ≥ Q / 2 + 1`), `[j / Q, (j + 1) / Q]` has index `j ≥ Q / 2 + 1 > j_mid - 1`,
    -- so all `Q - 1` chosen subintervals `[(idx j) / Q, (idx j + 1) / Q]` have pairwise distinct indices
    -- in `Finset.range Q`!
    let idx : ℕ → ℕ := fun j => if 2 * j ≤ Q then j - 1 else j
    have hidx_mem : ∀ j ∈ Finset.Icc 1 (Q - 1), idx j ∈ Finset.range Q := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      dsimp [idx]
      split_ifs <;> omega
    have hidx_inj : Set.InjOn idx (Finset.Icc 1 (Q - 1) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp [idx] at heq
      split_ifs at heq <;> omega
    have hpiece_int : ∀ k ∈ Finset.range Q,
        IntervalIntegrable F volume ((k : ℝ) / (Q : ℝ)) (((k + 1 : ℕ) : ℝ) / (Q : ℝ)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hab : (k : ℝ) / (Q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ k)) hQpos.le
      have hsub : Set.Icc ((k : ℝ) / (Q : ℝ)) (((k + 1 : ℕ) : ℝ) / (Q : ℝ)) ⊆ Set.Icc 0 1 := by
        intro x hx
        refine ⟨le_trans (by positivity) hx.1, ?_⟩
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hk
        exact hx.2.trans ((div_le_one hQpos).mpr hk1)
      exact (hcont.mono hsub).intervalIntegrable_of_Icc hab
    have hdom_j : ∀ j ∈ Finset.Icc 1 (Q - 1),
        F ((j : ℝ) / (Q : ℝ)) ≤
          (Q : ℝ) * ∫ x in ((idx j : ℝ) / (Q : ℝ))..(((idx j + 1 : ℕ) : ℝ) / (Q : ℝ)), F x := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hab : (idx j : ℝ) / (Q : ℝ) ≤ ((idx j + 1 : ℕ) : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ (idx j))) hQpos.le
      have hbound : ∀ x ∈ Set.Icc ((idx j : ℝ) / (Q : ℝ)) (((idx j + 1 : ℕ) : ℝ) / (Q : ℝ)),
          F ((j : ℝ) / (Q : ℝ)) ≤ F x := by
        intro x hx
        by_cases h2j : 2 * j ≤ Q
        · -- Left half: `idx j = j - 1`, `0 ≤ (j - 1) / Q ≤ x ≤ j / Q ≤ 1 / 2`
          have hidx_eq : idx j = j - 1 := by simp [idx, h2j]
          rw [hidx_eq] at hx
          have hx_hi : x ≤ (j : ℝ) / (Q : ℝ) := by
            have h1 := hx.2
            rwa [show ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast (by omega : j - 1 + 1 = j)] at h1
          have hj_half : (j : ℝ) / (Q : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast (by omega : j * 2 ≤ 1 * Q)
          have hx_lo : 0 ≤ x := le_trans (by positivity) hx.1
          exact hanti ⟨hx_lo, hx_hi.trans hj_half⟩ ⟨by positivity, hj_half⟩ hx_hi
        · -- Right half: `2 * j > Q`, `idx j = j`, `1 / 2 < j / Q ≤ x ≤ (j + 1) / Q ≤ 1`
          have hidx_eq : idx j = j := by simp [idx, h2j]
          rw [hidx_eq] at hx
          have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ Q)
          have hx_le1 : x ≤ 1 := hx.2.trans ((div_le_one hQpos).mpr hj1_le)
          have hj_le1 : (j : ℝ) / (Q : ℝ) ≤ 1 :=
            (div_le_one hQpos).mpr (by exact_mod_cast (by omega : j ≤ Q))
          have hx_ge0 : 0 ≤ x := le_trans (by positivity) hx.1
          have hj_ge0 : 0 ≤ (j : ℝ) / (Q : ℝ) := by positivity
          rw [← hsym ((j : ℝ) / (Q : ℝ)) ⟨hj_ge0, hj_le1⟩, ← hsym x ⟨hx_ge0, hx_le1⟩]
          have h1j_half : 1 - (j : ℝ) / (Q : ℝ) ≤ 1 / 2 := by
            have : (1 : ℝ) / 2 < (j : ℝ) / (Q : ℝ) := by
              rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hQpos]
              exact_mod_cast (by omega : 1 * Q < j * 2)
            linarith
          exact hanti ⟨by linarith, by linarith [hx.1]⟩ ⟨by linarith, h1j_half⟩ (by linarith [hx.1])
      have hint_const : ∫ _ in ((idx j : ℝ) / (Q : ℝ))..(((idx j + 1 : ℕ) : ℝ) / (Q : ℝ)),
          F ((j : ℝ) / (Q : ℝ)) = F ((j : ℝ) / (Q : ℝ)) / (Q : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : ((idx j + 1 : ℕ) : ℝ) / (Q : ℝ) - (idx j : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) := by
          push_cast; field_simp; ring
        rw [hlen]
        ring
      have hmono := intervalIntegral.integral_mono_on hab (intervalIntegrable_const)
        (hpiece_int (idx j) (hidx_mem j (Finset.mem_Icc.mpr hj))) hbound
      rw [hint_const] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono hQpos.le
      rwa [show (Q : ℝ) * (F ((j : ℝ) / (Q : ℝ)) / (Q : ℝ)) = F ((j : ℝ) / (Q : ℝ)) by
        field_simp] at hmul
    calc ∑ j ∈ Finset.Icc 1 (Q - 1), F ((j : ℝ) / (Q : ℝ))
        ≤ ∑ j ∈ Finset.Icc 1 (Q - 1),
            (Q : ℝ) * ∫ x in ((idx j : ℝ) / (Q : ℝ))..(((idx j + 1 : ℕ) : ℝ) / (Q : ℝ)), F x :=
          Finset.sum_le_sum hdom_j
      _ = (Q : ℝ) * ∑ j ∈ Finset.Icc 1 (Q - 1),
            ∫ x in ((idx j : ℝ) / (Q : ℝ))..(((idx j + 1 : ℕ) : ℝ) / (Q : ℝ)), F x := by
          rw [← Finset.mul_sum]
      _ = (Q : ℝ) * ∑ k ∈ (Finset.Icc 1 (Q - 1)).image idx,
            ∫ x in ((k : ℝ) / (Q : ℝ))..(((k + 1 : ℕ) : ℝ) / (Q : ℝ)), F x := by
          rw [Finset.sum_image (fun a ha b hb hab => hidx_inj ha hb hab)]
      _ ≤ (Q : ℝ) * ∑ k ∈ Finset.range Q,
            ∫ x in ((k : ℝ) / (Q : ℝ))..(((k + 1 : ℕ) : ℝ) / (Q : ℝ)), F x := by
          apply mul_le_mul_of_nonneg_left _ hQpos.le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
            exact hidx_mem j hj
          · intro k hk _
            rw [Finset.mem_range] at hk
            exact intervalIntegral.integral_nonneg
              (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ k)) hQpos.le)
              (fun x hx => hnn x ⟨le_trans (by positivity) hx.1,
                hx.2.trans ((div_le_one hQpos).mpr (by exact_mod_cast hk))⟩)
      _ = (Q : ℝ) * ∫ x in (0 : ℝ)..1, F x := by
          congr 1
          have hadj := intervalIntegral.sum_integral_adjacent_intervals
            (a := fun k : ℕ => (k : ℝ) / (Q : ℝ)) (n := Q) (μ := volume) (f := F)
            (fun k hk => hpiece_int k (Finset.mem_range.mpr hk))
          simpa [div_self hQne] using hadj

/-- **Lemma 3.2(b) (Exact GCD cancellation in the `4 / N^2` opposite-transition bound).**
For any `u, v > 0`, `d = Nat.gcd u v`, and `Q = (u * v) / d`, multiplying the `Q`-grid bound
`Q * (4 * r^2 / (u * v))` by the root-difference multiplicity `d` yields *exactly* `4 * r^2`,
completely independent of `gcd(u, v)` and the heights of `u, v`. -/
theorem opposite_transition_gcd_cancellation {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (r : ℝ) :
    (Nat.gcd u v : ℝ) * (((u * v) / Nat.gcd u v : ℕ) : ℝ) *
      (4 * r ^ 2 / ((u : ℝ) * (v : ℝ))) = 4 * r ^ 2 := by
  set d := Nat.gcd u v
  have hd_dvd : d ∣ u * v := dvd_mul_of_dvd_left (Nat.gcd_dvd_left u v) v
  have hd_mul : d * ((u * v) / d) = u * v := Nat.mul_div_cancel' hd_dvd
  have huv_ne : (u : ℝ) * (v : ℝ) ≠ 0 := by positivity
  have hcast : (d : ℝ) * (((u * v) / d : ℕ) : ℝ) = (u : ℝ) * (v : ℝ) := by
    exact_mod_cast hd_mul
  rw [hcast]
  field_simp

/-! ## §3.4  Lemma 3.4 — Cauchy–Schwarz return and contradiction inequality -/

/-- **Jensen / Cauchy–Schwarz on `[0, ℓ]` (`(∫_0^ℓ g)^2 ≤ ℓ * ∫_0^ℓ g^2`):**
Key algebraic ingredient of the triangular return bound `𝔼_h |G ∩ (G - M h)| ≥ |G|^2`. -/
theorem sq_integral_le_mul_integral_sq {g : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcont : ContinuousOn g (Set.Icc 0 ℓ)) :
    (∫ s in (0 : ℝ)..ℓ, g s) ^ 2 ≤ ℓ * ∫ s in (0 : ℝ)..ℓ, (g s) ^ 2 := by
  set μ : ℝ := (∫ s in (0 : ℝ)..ℓ, g s) / ℓ
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  have hint_g : IntervalIntegrable g volume 0 ℓ := hcont.intervalIntegrable_of_Icc hℓ.le
  have hint_g2 : IntervalIntegrable (fun s => (g s) ^ 2) volume 0 ℓ :=
    (hcont.pow 2).intervalIntegrable_of_Icc hℓ.le
  have hint_sq : IntervalIntegrable (fun s => (g s - μ) ^ 2) volume 0 ℓ :=
    ((hcont.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hℓ.le
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..ℓ, (g s - μ) ^ 2 :=
    intervalIntegral.integral_nonneg hℓ.le (fun s _ => sq_nonneg _)
  have hexp : (fun s => (g s - μ) ^ 2) = (fun s => (g s) ^ 2 - (2 * μ * g s - μ ^ 2)) := by
    funext s; ring
  have hint_lin : IntervalIntegrable (fun s => 2 * μ * g s - μ ^ 2) volume 0 ℓ :=
    (hint_g.const_mul (2 * μ)).sub intervalIntegrable_const
  rw [hexp, intervalIntegral.integral_sub hint_g2 hint_lin,
    intervalIntegral.integral_sub (hint_g.const_mul (2 * μ)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hnn
  have hμ : ℓ * μ = ∫ s in (0 : ℝ)..ℓ, g s := by dsimp [μ]; field_simp
  nlinarith [sq_nonneg (∫ s in (0 : ℝ)..ℓ, g s)]

/-- **Core contradiction of the opposite-transition method (Section 4 & Section 5):**
Whenever a recurring bad set supplies `z * ξ * κ^2 / 4 - err₁ ≤ R_bar`, `diff_bar ≤ err₂`,
and `RP_bar ≤ ξ^2 + err₃` while `R_bar ≤ diff_bar + RP_bar` (from `nat_le_abs_sub_add_mul`),
choosing `0 < ξ < z * κ^2 / 4` and total error `err₁ + err₂ + err₃ < ξ * (z * κ^2 / 4 - ξ)`
is impossible. -/
theorem opposite_transition_contradiction {z ξ κ R_bar diff_bar RP_bar err₁ err₂ err₃ : ℝ}
    (_hξ_pos : 0 < ξ) (_hξ_hi : ξ < z * κ ^ 2 / 4)
    (hR_lo : z * ξ * κ ^ 2 / 4 - err₁ ≤ R_bar)
    (hdiff_hi : diff_bar ≤ err₂)
    (hRP_hi : RP_bar ≤ ξ ^ 2 + err₃)
    (hpointwise : R_bar ≤ diff_bar + RP_bar)
    (herr : err₁ + err₂ + err₃ < ξ * (z * κ ^ 2 / 4 - ξ)) : False := by
  nlinarith

end PhysicalLifts
