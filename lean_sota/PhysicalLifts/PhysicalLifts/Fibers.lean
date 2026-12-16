module

public import Mathlib
public import LonelyRunner.Defs

@[expose] public section

/-!
# §2  Physical Fiber Disintegration and Sheet Blocking Bounds

Formalizes the physical `N`-sheeted covering `t_j(x) = (x + j) / N` over `x = N t mod 1`
(Section 2, Lemma 2.1 of the manuscript), reusing `LonelyRunner.dist1` from `LonelyRunner.Defs`:

1. **Exact characterization of `dist1` balls (`dist1_lt_iff_exists_int`, `dist1_le_iff_exists_int`)**
   and interval/fractional-part bounds.
2. **Base invariance of upper multiples (`dist1_upper_lift`):**
   Every multiple `N * w` with arbitrary starting phase `θ` satisfies
   `dist1 ((N * w) * liftTime N x j + θ) = dist1 (w * x + θ)` across all `N` sheets `j`.
3. **Haar disintegration (`integral_fiber_sum`):**
   `∫ x in (0:ℝ)..1, ∑ j ∈ Finset.range N, f (liftTime N x j) = N * ∫ t in (0:ℝ)..1, f t`.
4. **Unit fiber blocking bounds (`fiber_bad_closed_card_le_three`, `fiber_bad_open_card_eq_two`):**
   * At any closed radius `r ≥ 0` with `2 * N * r < 3`, a speed `u` coprime to `N` blocks at most
     `3` of the `N` physical sheets above *every* base `x ∈ ℝ`.
   * At open radius `r = 1 / N`, for every `x ∈ ℝ` with `u * x` non-integral, a speed `u` coprime
     to `N` blocks *exactly* `2` of the `N` physical sheets above `x`.
-/

namespace PhysicalLifts

open LonelyRunner MeasureTheory

/-! ## §2.1  Helper lemmas for `dist1` -/

theorem le_dist1_of_forall_int {x c : ℝ} (h : ∀ z : ℤ, c ≤ |x - (z : ℝ)|) :
    c ≤ dist1 x :=
  h (round x)

theorem dist1_lt_iff_exists_int (x r : ℝ) :
    dist1 x < r ↔ ∃ z : ℤ, |x - (z : ℝ)| < r := by
  constructor
  · intro h
    exact ⟨round x, h⟩
  · rintro ⟨z, hz⟩
    exact (dist1_le_abs_sub_int x z).trans_lt hz

theorem dist1_le_iff_exists_int (x r : ℝ) :
    dist1 x ≤ r ↔ ∃ z : ℤ, |x - (z : ℝ)| ≤ r := by
  constructor
  · intro h
    exact ⟨round x, h⟩
  · rintro ⟨z, hz⟩
    exact (dist1_le_abs_sub_int x z).trans hz

theorem dist1_ge_of_mem_Icc {x c : ℝ} (hc : 0 ≤ c) (h1 : c ≤ x) (h2 : x ≤ 1 - c) :
    c ≤ dist1 x := by
  apply le_dist1_of_forall_int
  intro z
  by_cases hz : z ≤ 0
  · have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hz1 : (1 : ℤ) ≤ z := by omega
    have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem dist1_gt_of_mem_Ioo {x c : ℝ} (hc : 0 ≤ c) (h1 : c < x) (h2 : x < 1 - c) :
    c < dist1 x := by
  set z := round x
  change c < |x - (z : ℝ)|
  by_cases hz : z ≤ 0
  · have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hz1 : (1 : ℤ) ≤ z := by omega
    have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem dist1_le_fract (x : ℝ) : dist1 x ≤ Int.fract x := by
  have h := dist1_le_abs_sub_int x ⌊x⌋
  have hsub : x - (⌊x⌋ : ℝ) = Int.fract x := rfl
  rw [hsub, abs_of_nonneg (Int.fract_nonneg x)] at h
  exact h

theorem dist1_le_one_sub_fract (x : ℝ) : dist1 x ≤ 1 - Int.fract x := by
  have h := dist1_le_abs_sub_int x (⌊x⌋ + 1)
  have hlt : Int.fract x < 1 := Int.fract_lt_one x
  have hsub : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
    change x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - (x - (⌊x⌋ : ℝ)))
    push_cast
    ring
  rw [hsub, abs_neg, abs_of_nonneg (by linarith)] at h
  exact h

/-! ## §2.2  Physical `N`-sheeted lifts and upper-multiple base invariance -/

/-- The `j`-th physical lift `(x + j) / N` above quotient base `x`. -/
noncomputable def liftTime (N : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (x + (j : ℝ)) / (N : ℝ)

/-- **Lemma 2.1(b) (Base invariance of upper multiples).**
Every upper multiple `N * w` with phase `θ` takes the identical circular distance `dist1 (w * x + θ)`
on all sheets `j` above `x`. -/
theorem dist1_upper_lift {N w j : ℕ} (hN : 0 < N) (x θ : ℝ) :
    dist1 (((N * w : ℕ) : ℝ) * liftTime N x j + θ) = dist1 ((w : ℝ) * x + θ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrew : ((N * w : ℕ) : ℝ) * liftTime N x j + θ =
      ((w : ℝ) * x + θ) + (((w * j : ℕ) : ℤ) : ℝ) := by
    unfold liftTime
    push_cast
    field_simp
    ring
  rw [hrew, dist1_add_int]

private theorem integral_finset_sum_aux {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hg₀ : IntervalIntegrable (g i₀) volume a b := hg i₀ (Finset.mem_insert_self i₀ s)
    have hgs : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
      fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hg_sum : IntervalIntegrable (fun x => ∑ i ∈ s, g i x) volume a b := by
      clear hg hi₀ ih
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        have hj1 := hgs j (Finset.mem_insert_self j t)
        have ht1 := iht (fun k hk => hgs k (Finset.mem_insert_of_mem hk))
        have heq : (fun x => ∑ i ∈ insert j t, g i x) = (fun x => g j x + ∑ i ∈ t, g i x) := by
          funext x; exact Finset.sum_insert hj
        rw [heq]
        exact hj1.add ht1
    have heq : (fun x => ∑ i ∈ insert i₀ s, g i x) = (fun x => g i₀ x + ∑ i ∈ s, g i x) := by
      funext x; exact Finset.sum_insert hi₀
    rw [heq, intervalIntegral.integral_add hg₀ hg_sum, Finset.sum_insert hi₀, ih hgs]

/-- **Lemma 2.1(a) (Haar disintegration across the `N` physical sheets).**
For any integrable function `f` on `[0, 1]` whose piece and lift restrictions are
interval-integrable (for example any `AE StronglyMeasurable` bounded or continuous `f`),
integrating its sum over the `N` physical lifts `liftTime N x j` recovers `N` times the
physical integral on `[0, 1]`. -/
theorem integral_fiber_sum {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : ∀ j ∈ Finset.range N,
      IntervalIntegrable f volume ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)))
    (hflift : ∀ j ∈ Finset.range N,
      IntervalIntegrable (fun x => f (liftTime N x j)) volume 0 1) :
    ∫ x in (0 : ℝ)..1, (∑ j ∈ Finset.range N, f (liftTime N x j)) =
      (N : ℝ) * ∫ t in (0 : ℝ)..1, f t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hinv_ne : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero hNne
  rw [integral_finset_sum_aux (Finset.range N) hflift]
  have hterm : ∀ j ∈ Finset.range N,
      ∫ x in (0 : ℝ)..1, f (liftTime N x j) =
        (N : ℝ) * ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
    intro j _
    have heq : (fun x : ℝ => f (liftTime N x j)) =
        (fun x : ℝ => f ((N : ℝ)⁻¹ * x + (j : ℝ) / (N : ℝ))) := by
      funext x; unfold liftTime; ring_nf
    rw [heq, intervalIntegral.integral_comp_mul_add f hinv_ne]
    simp only [inv_inv, mul_zero, zero_add, smul_eq_mul]
    congr 2
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) / (N : ℝ)) (n := N) (μ := volume) (f := f)
    (fun j hj => hf j (Finset.mem_range.mpr hj))
  simpa [div_self hNne] using hadj

/-! ## §2.3  Unit fiber blocking bounds (`≤ 3` at `r < 3/(2N)` and `= 2` at `r = 1/N`) -/

/-- Closed bad-sheet set above base `x` for speed `u` at radius `r`. -/
noncomputable def closedBadSheets (N u : ℕ) (r x : ℝ) : Finset ℕ :=
  (Finset.range N).filter (fun j => dist1 ((u : ℝ) * liftTime N x j) ≤ r)

/-- Open bad-sheet set above base `x` for speed `u` at radius `r`. -/
noncomputable def openBadSheets (N u : ℕ) (r x : ℝ) : Finset ℕ :=
  (Finset.range N).filter (fun j => dist1 ((u : ℝ) * liftTime N x j) < r)

/-- Modular cancellation helper: if `N` is coprime to `u` and `N ∣ (u * j₁ - u * j₂)` in `ℤ`
for `j₁, j₂ < N`, then `j₁ = j₂`. -/
private theorem eq_of_coprime_dvd_mul_sub {N u j₁ j₂ : ℕ} (hcop : Nat.Coprime u N)
    (hj₁ : j₁ < N) (hj₂ : j₂ < N) (hdvd : (N : ℤ) ∣ (u : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ))) :
    j₁ = j₂ := by
  wlog hle : j₂ ≤ j₁ generalizing j₁ j₂
  · exact (this hj₂ hj₁ (by
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨-k, ?_⟩
      linarith) (by omega)).symm
  have hsub : (u : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)) = ((u * (j₁ - j₂) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hle]
  rw [hsub] at hdvd
  have hdvdN : N ∣ u * (j₁ - j₂) := Int.ofNat_dvd.mp hdvd
  have hdvd_diff : N ∣ (j₁ - j₂) := hcop.symm.dvd_of_dvd_mul_left hdvdN
  by_contra hne
  have hpos : 0 < j₁ - j₂ := by omega
  have hge := Nat.le_of_dvd hpos hdvd_diff
  omega

/-- **Lemma 2.1(c)(ii) (Unit closed-arc 3-sheet cap).**
For any `N > 0`, `u` coprime to `N`, `r ≥ 0` with `2 * N * r < 3`, and *every* base `x ∈ ℝ`,
at most `3` sheets `j ∈ {0, …, N - 1}` satisfy `dist1 (u * liftTime N x j) ≤ r`. -/
theorem fiber_bad_closed_card_le_three {N u : ℕ} {r : ℝ} (hN : 0 < N)
    (hcop : Nat.Coprime u N) (_hr_nn : 0 ≤ r) (hr_hi : 2 * (N : ℝ) * r < 3) (x : ℝ) :
    (closedBadSheets N u r x).card ≤ 3 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set A : ℝ := (u : ℝ) * x - (N : ℝ) * r
  set B : ℝ := (u : ℝ) * x + (N : ℝ) * r
  set z₀ : ℤ := ⌈A⌉
  let pickQ : ℕ → ℤ := fun j => round ((u : ℝ) * liftTime N x j)
  let mapZ : ℕ → ℤ := fun j => (N : ℤ) * pickQ j - (u : ℤ) * (j : ℤ)
  have hmaps : ∀ j ∈ closedBadSheets N u r x, mapZ j ∈ Finset.Icc z₀ (z₀ + 2) := by
    intro j hj
    rw [closedBadSheets, Finset.mem_filter] at hj
    have hq : |(u : ℝ) * liftTime N x j - (pickQ j : ℝ)| ≤ r := hj.2
    have hmul := mul_le_mul_of_nonneg_left hq hNpos.le
    have hrew : (N : ℝ) * |(u : ℝ) * liftTime N x j - (pickQ j : ℝ)| =
        |(u : ℝ) * x - (mapZ j : ℝ)| := by
      rw [← abs_of_pos hNpos, ← abs_mul]
      congr 1
      dsimp [mapZ, liftTime]
      push_cast
      field_simp
      ring
    rw [hrew, abs_le] at hmul
    have hlo_r : A ≤ (mapZ j : ℝ) := by dsimp [A]; linarith
    have hhi_r : (mapZ j : ℝ) ≤ B := by dsimp [B]; linarith
    have hz_lo : z₀ ≤ mapZ j := Int.ceil_le.mpr hlo_r
    have hA_le_z0 : A ≤ (z₀ : ℝ) := Int.le_ceil A
    have hB_lt : B < (z₀ : ℝ) + 3 := by
      have hdiff : B - A = 2 * (N : ℝ) * r := by dsimp [A, B]; ring
      linarith
    have hz_lt3 : (mapZ j : ℝ) < ((z₀ + 3 : ℤ) : ℝ) := by
      push_cast; linarith
    have hz_le2 : mapZ j ≤ z₀ + 2 := by
      have : mapZ j < z₀ + 3 := by exact_mod_cast hz_lt3
      omega
    exact Finset.mem_Icc.mpr ⟨hz_lo, hz_le2⟩
  have hinj : Set.InjOn mapZ (closedBadSheets N u r x : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁_lt : j₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    have hj₂_lt : j₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
    apply eq_of_coprime_dvd_mul_sub hcop hj₁_lt hj₂_lt
    refine ⟨pickQ j₁ - pickQ j₂, ?_⟩
    dsimp [mapZ] at heq
    linarith
  have hcard := Finset.card_le_card_of_injOn mapZ hmaps hinj
  have hicc : (Finset.Icc z₀ (z₀ + 2)).card = 3 := by
    rw [Int.card_Icc]
    omega
  omega

/-- Multiplicative inverse modulo `N > 0`: for `Nat.Coprime u N` and any `z : ℤ`, there exists
`j < N` with `N ∣ (u * j + z)` in `ℤ`. -/
private theorem exists_lt_dvd_mul_add {N u : ℕ} (hN : 0 < N) (hcop : Nat.Coprime u N) (z : ℤ) :
    ∃ j < N, (N : ℤ) ∣ ((u : ℤ) * (j : ℤ) + z) := by
  by_cases hN1 : N = 1
  · subst hN1
    exact ⟨0, by omega, one_dvd _⟩
  · have hbez : (1 : ℤ) = (u : ℤ) * Nat.gcdA u N + (N : ℤ) * Nat.gcdB u N := by
      have h := Nat.gcd_eq_gcd_ab u N
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h
    have hNpos : (0 : ℤ) < (N : ℤ) := by omega
    set r : ℤ := (-z * Nat.gcdA u N) % (N : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hNpos.ne'
    have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos _ hNpos
    refine ⟨r.toNat, by omega, ?_⟩
    have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
    rw [hr_cast]
    have hdiv : (N : ℤ) * ((-z * Nat.gcdA u N) / (N : ℤ)) + r = -z * Nat.gcdA u N :=
      Int.mul_ediv_add_emod (-z * Nat.gcdA u N) (N : ℤ)
    refine ⟨z * Nat.gcdB u N - (u : ℤ) * ((-z * Nat.gcdA u N) / (N : ℤ)), ?_⟩
    have hr_eq : r = -z * Nat.gcdA u N - (N : ℤ) * ((-z * Nat.gcdA u N) / (N : ℤ)) := by linarith
    have hub : (u : ℤ) * Nat.gcdA u N = 1 - (N : ℤ) * Nat.gcdB u N := by linarith
    calc (u : ℤ) * r + z
        = (u : ℤ) * (-z * Nat.gcdA u N - (N : ℤ) * ((-z * Nat.gcdA u N) / (N : ℤ))) + z := by
          rw [hr_eq]
      _ = -z * ((u : ℤ) * Nat.gcdA u N) + z -
          (N : ℤ) * ((u : ℤ) * ((-z * Nat.gcdA u N) / (N : ℤ))) := by ring
      _ = -z * (1 - (N : ℤ) * Nat.gcdB u N) + z -
          (N : ℤ) * ((u : ℤ) * ((-z * Nat.gcdA u N) / (N : ℤ))) := by rw [hub]
      _ = (N : ℤ) * (z * Nat.gcdB u N - (u : ℤ) * ((-z * Nat.gcdA u N) / (N : ℤ))) := by ring

/-- **Lemma 2.1(c)(i) (Exact 2-sheet blocking for units off the finite boundary).**
For `N ≥ 2`, `Nat.Coprime u N`, and any `x ∈ ℝ` such that `u * x` is not an integer
(`Int.fract (u * x) ≠ 0`), *exactly* `2` sheets `j ∈ {0, …, N - 1}` satisfy
`dist1 (u * liftTime N x j) < 1 / N`. -/
theorem fiber_bad_open_card_eq_two {N u : ℕ} (hN : 2 ≤ N) (hcop : Nat.Coprime u N)
    {x : ℝ} (hnonint : Int.fract ((u : ℝ) * x) ≠ 0) :
    (openBadSheets N u (1 / (N : ℝ)) x).card = 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set ux := (u : ℝ) * x
  set m : ℤ := ⌊ux⌋
  have hfract_pos : 0 < Int.fract ux :=
    lt_of_le_of_ne (Int.fract_nonneg ux) hnonint.symm
  have hfract_lt : Int.fract ux < 1 := Int.fract_lt_one ux
  have hux_gt : (m : ℝ) < ux := by
    have : Int.fract ux = ux - (m : ℝ) := rfl
    linarith
  have hux_lt : ux < (m : ℝ) + 1 := Int.lt_floor_add_one ux
  -- Obtain the two distinct residues `j₀, j₁ < N` corresponding to `z = m` and `z = m + 1`
  obtain ⟨j₀, hj₀_lt, q₀, hq₀⟩ := exists_lt_dvd_mul_add (by omega) hcop m
  obtain ⟨j₁, hj₁_lt, q₁, hq₁⟩ := exists_lt_dvd_mul_add (by omega) hcop (m + 1)
  have hj_ne : j₀ ≠ j₁ := by
    intro heq
    subst heq
    have hdiff : (N : ℤ) * (q₁ - q₀) = 1 := by linarith
    have hdvd1 : (N : ℤ) ∣ 1 := ⟨q₁ - q₀, hdiff.symm⟩
    have hNle1 : N ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) hdvd1)
    omega
  -- Show `openBadSheets N u (1 / N) x = {j₀, j₁}`
  suffices hset : openBadSheets N u (1 / (N : ℝ)) x = ({j₀, j₁} : Finset ℕ) by
    rw [hset, Finset.card_pair hj_ne]
  ext j
  simp only [openBadSheets, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hj_lt, hbad⟩
    obtain ⟨q, hq⟩ := (dist1_lt_iff_exists_int _ _).mp hbad
    have hmul := mul_lt_mul_of_pos_left hq hNpos
    have hrew : (N : ℝ) * |(u : ℝ) * liftTime N x j - (q : ℝ)| =
        |ux + (u : ℝ) * (j : ℝ) - (N : ℤ) * (q : ℝ)| := by
      rw [← abs_of_pos hNpos, ← abs_mul]
      congr 1
      dsimp [ux, liftTime]
      push_cast
      field_simp
    have hmul1 : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
    rw [hrew, hmul1, abs_lt] at hmul
    set z : ℤ := (N : ℤ) * q - (u : ℤ) * (j : ℤ)
    have hz_r : (z : ℝ) = (N : ℝ) * (q : ℝ) - (u : ℝ) * (j : ℝ) := by
      dsimp [z]; push_cast; rfl
    have hz_gt : ((m - 1 : ℤ) : ℝ) < (z : ℝ) := by
      push_cast at hmul ⊢; linarith
    have hz_lt : (z : ℝ) < ((m + 2 : ℤ) : ℝ) := by
      push_cast at hmul ⊢; linarith
    have hz_gt_i : m - 1 < z := by exact_mod_cast hz_gt
    have hz_lt_i : z < m + 2 := by exact_mod_cast hz_lt
    have hcases : z = m ∨ z = m + 1 := by omega
    rcases hcases with hzm | hzm1
    · left
      apply eq_of_coprime_dvd_mul_sub hcop hj_lt hj₀_lt
      refine ⟨q - q₀, ?_⟩
      dsimp [z] at hzm
      linarith
    · right
      apply eq_of_coprime_dvd_mul_sub hcop hj_lt hj₁_lt
      refine ⟨q - q₁, ?_⟩
      dsimp [z] at hzm1
      linarith
  · intro hj_mem
    rcases hj_mem with hjeq0 | hjeq1
    · subst j
      refine ⟨hj₀_lt, (dist1_lt_iff_exists_int _ _).mpr ⟨q₀, ?_⟩⟩
      have hq₀_r : (u : ℝ) * (j₀ : ℝ) + (m : ℝ) = (N : ℝ) * (q₀ : ℝ) := by
        have hcast : (((u : ℤ) * (j₀ : ℤ) + m : ℤ) : ℝ) = (((N : ℤ) * q₀ : ℤ) : ℝ) :=
          congrArg Int.cast hq₀
        push_cast at hcast
        exact hcast
      have hsub : (u : ℝ) * liftTime N x j₀ - (q₀ : ℝ) = (ux - (m : ℝ)) / (N : ℝ) := by
        dsimp [ux, liftTime]
        field_simp
        linarith
      rw [hsub, abs_div, abs_of_pos hNpos, abs_of_pos (by linarith)]
      exact div_lt_div_of_pos_right (by linarith) hNpos
    · subst j
      refine ⟨hj₁_lt, (dist1_lt_iff_exists_int _ _).mpr ⟨q₁, ?_⟩⟩
      have hq₁_r : (u : ℝ) * (j₁ : ℝ) + ((m : ℝ) + 1) = (N : ℝ) * (q₁ : ℝ) := by
        have hcast : (((u : ℤ) * (j₁ : ℤ) + (m + 1) : ℤ) : ℝ) = (((N : ℤ) * q₁ : ℤ) : ℝ) :=
          congrArg Int.cast hq₁
        push_cast at hcast
        exact hcast
      have hsub : (u : ℝ) * liftTime N x j₁ - (q₁ : ℝ) = (ux - ((m : ℝ) + 1)) / (N : ℝ) := by
        dsimp [ux, liftTime]
        field_simp
        linarith
      rw [hsub, abs_div, abs_of_pos hNpos, abs_of_neg (by linarith)]
      exact div_lt_div_of_pos_right (by linarith) hNpos

end PhysicalLifts
