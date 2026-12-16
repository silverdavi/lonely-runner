module

public import Atlas.UniformClearance.AssemblyLemmas
public import Atlas.UniformClearance.MainInequality
public import Atlas.LonelyRunner.SmallLemmas

/-!
# Uniform clearance: the case of two speeds, the reduced end-to-end theorem, near-cover size

Sources: `atlas/uniform_clearance/THEOREM.md` (all-count theorem, "Near-cover size"),
`atlas/uniform_clearance/PROOF.md` step 1, `campaigns/2026-12-13_uniform_clearance/ALL_COUNTS.md`
§1 (lines 25-31, the case `k = 2`) and `campaigns/2026-12-13_uniform_clearance/COROLLARIES.md`
lines 35-45 ("How many speeds must a near-cover contain?").

Convention: `V` is a finite set of `k = |V|` distinct positive integer speeds; distances are
`LonelyRunner.dist1`; `clearSet`, `vacancy`, `ML`, `MainInequality`, `AllCountTheorem` are the
definitions of `Atlas/UniformClearance/MainInequality.lean` (vacancy = Lebesgue measure of the times
in `[0,1)` at which every speed is at distance `> r` from the integers).

Proved, with no hypothesis beyond those of the source:
* `vacancy_pair_ge` (lemma): two distinct positive speeds have vacancy `≥ (1/3 - r)/2` at every
  radius `0 ≤ r < 1/3`. Proof: with `g = gcd(a,b)`, `a = gA`, `b = gB`, `N = A + B`, the `g · #M`
  points `J/(a+b)`, `J = iN + (m u mod N)` (`i < g`, `N/3 ≤ m ≤ 2N/3`, `A u ≡ 1 mod N`) have
  `‖a J/(a+b)‖ = ‖b J/(a+b)‖ = ‖m/N‖ ≥ 1/3`; disjoint intervals of half-width
  `(1/3 - r)/(a+b)` around them are clear, and `4 #M ≥ N`.
* `excess_two_ge`: for two speeds, `δ + y ≥ 1/24 + 7δ/8` (radius `(1+δ)/4`). The source states the
  stronger `δ + y = g_V ≥ 1/8` via an exact overlap formula; that formula is not formalized here.
* `mainInequality_two` (full, the case `k = 2` of the all-count theorem): statement (1) of
  `ALL_COUNTS.md`, `δ + (12/5) y > 1/100` for `0 ≤ δ ≤ 1/100`, for every pair of distinct positive
  integers. This discharges the hypothesis `htwo` of `uniform_clearance_of_lemmaOutputs`.
* `uniform_clearance_two` (full for `k = 2`): `ML(V) > 101/400` and `vacancy V (1/4) > 1/240`.
* `allCountTheorem_of_hout`, `uniform_clearance_of_hout` (core): the all-count theorem and its
  corollaries for every `k ≥ 2` from the single remaining hypothesis `hout` of
  `AssemblyLemmas.lean` (for `k ≥ 3`, a failure of (1) yields the outputs of lemmas (A)-(F),
  inequality (6) and the good-pair bound; not formalized).
* `nearCover_of_mainInequality` (lemma, derivation proved in full from statement (1) for the speed
  set `U`), and `nearCover_of_hout` (core): if `s = |U| ≥ 2` and the vacancy `y` of `U` at radius
  `1/(k+1)` is `≤ 1/240`, then `s > (k+1)(101/200 - (6/5) y)`.
-/

@[expose] public section

namespace Atlas.UniformClearance.TwoSpeeds

open MeasureTheory LonelyRunner

theorem dist1_add_ge (x y : ℝ) : dist1 x - |y| ≤ dist1 (x + y) := by
  have h := dist1_le_abs_sub_int x (round (x + y))
  have h2 : |x - (round (x + y) : ℝ)| ≤ |x + y - round (x + y)| + |-y| := by
    calc |x - (round (x + y) : ℝ)| = |(x + y - round (x + y)) + (-y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h3 : dist1 (x + y) = |x + y - round (x + y)| := rfl
  rw [abs_neg] at h2
  linarith

theorem mod_eq (A N u i m : ℕ) (hu : A * u % N = 1) (hm : m < N) :
    A * (i * N + m * u % N) % N = m := by
  rw [show A * (i * N + m * u % N) = N * (A * i) + A * (m * u % N) by ring, Nat.mul_add_mod,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show A * (m * u) = m * (A * u) by ring,
    Nat.mul_mod, hu, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hm]

theorem dist1_grid (A B N J m : ℕ) (hN : N = A + B) (hN0 : 0 < N) (hm : A * J % N = m) :
    dist1 ((A : ℝ) * J / N) = dist1 ((m : ℝ) / N) ∧
    dist1 ((B : ℝ) * J / N) = dist1 ((m : ℝ) / N) := by
  have hdiv := Nat.div_add_mod (A * J) N
  rw [hm] at hdiv
  generalize A * J / N = q at hdiv
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hcast : (A : ℝ) * J = N * (q : ℝ) + m := by exact_mod_cast hdiv.symm
  have hNc : (N : ℝ) = A + B := by rw [hN]; push_cast; ring
  constructor
  · have : (A : ℝ) * J / N = m / N + ((q : ℤ) : ℝ) := by
      rw [hcast]; field_simp; push_cast; ring
    rw [this, dist1_add_int]
  · have : (B : ℝ) * J / N = -(m / N) + ((((J : ℤ) - (q : ℤ)) : ℤ) : ℝ) := by
      have hB : (B : ℝ) * J = N * J - A * J := by rw [hNc]; ring
      rw [hB, hcast]; field_simp; push_cast; ring
    rw [this, dist1_add_int, dist1_neg]


/-- A time within `w` of a centre `c` with `‖c v‖ ≥ 1/3` clears radius `r` when `v w ≤ 1/3 - r`. -/
theorem clear_near {v : ℕ} (hv : 0 < v) {c t w r : ℝ} (hc : 1 / 3 ≤ dist1 (c * v))
    (hw : (v : ℝ) * w ≤ 1 / 3 - r) (ht : |t - c| < w) : r < dist1 (t * v) := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have h1 := dist1_add_ge (c * v) ((t - c) * v)
  rw [show c * v + (t - c) * v = t * v by ring, abs_mul, abs_of_pos hvr] at h1
  have h2 : |t - c| * v < w * v := mul_lt_mul_of_pos_right ht hvr
  linarith

theorem dist1_third {m N : ℕ} (hN : 0 < N) (h1 : N ≤ 3 * m) (h2 : 3 * m ≤ 2 * N) :
    1 / 3 ≤ dist1 ((m : ℝ) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1r : (N : ℝ) ≤ 3 * m := by exact_mod_cast h1
  have h2r : 3 * (m : ℝ) ≤ 2 * N := by exact_mod_cast h2
  apply dist1_ge_of_mem_Icc (by norm_num)
  · rw [le_div_iff₀ hNr]; linarith
  · rw [div_le_iff₀ hNr]; linarith

/-- Two distinct positive speeds: the clear set at radius `r < 1/3` has measure at least
`(1/3 - r)/2`. -/
theorem vacancy_pair_ge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1 / 3) : (1 / 3 - r) / 2 ≤ vacancy {a, b} r := by
  set g := Nat.gcd a b with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set A := a / g with hAdef
  set B := b / g with hBdef
  have haA : a = g * A := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hbB : b = g * B := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg0
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [h] at haA; omega
    · exact h
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h] at hbB; omega
    · exact h
  have hAB : A ≠ B := by intro h; apply hab; rw [haA, hbB, h]
  set N := A + B with hNdef
  have hN3 : 3 ≤ N := by omega
  have hcopN : Nat.Coprime A N := Nat.coprime_self_add_right.2 hcop
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopN (by omega)
  set M := Finset.Icc ((N + 2) / 3) (2 * N / 3) with hMdef
  have hMmem : ∀ m ∈ M, 1 ≤ m ∧ m < N ∧ N ≤ 3 * m ∧ 3 * m ≤ 2 * N := by
    intro m hm
    rw [hMdef, Finset.mem_Icc] at hm
    omega
  have hMcard : N ≤ 4 * M.card := by
    rw [hMdef, Nat.card_Icc]; omega
  let Jf : ℕ × ℕ → ℕ := fun p => p.1 * N + p.2 * u % N
  have hJmod : ∀ p ∈ Finset.range g ×ˢ M, A * Jf p % N = p.2 := fun p hp =>
    mod_eq A N u p.1 p.2 hu (hMmem p.2 (Finset.mem_product.1 hp).2).2.1
  have hJdiv : ∀ p : ℕ × ℕ, Jf p / N = p.1 := by
    intro p
    show (p.1 * N + p.2 * u % N) / N = p.1
    rw [show p.1 * N + p.2 * u % N = N * p.1 + p.2 * u % N by ring, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
  have hinj : Set.InjOn Jf ↑(Finset.range g ×ˢ M) := by
    intro p hp q hq hpq
    have h1 : p.2 = q.2 := by rw [← hJmod p hp, ← hJmod q hq, hpq]
    have h2 : p.1 = q.1 := by rw [← hJdiv p, ← hJdiv q, hpq]
    exact Prod.ext h2 h1
  set S := (Finset.range g ×ˢ M).image Jf with hSdef
  have hScard : S.card = g * M.card := by
    rw [hSdef, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  -- the centres
  set n : ℕ := g * N with hndef
  have hn0 : 0 < n := Nat.mul_pos hg0 (by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set w : ℝ := (1 / 3 - r) / n with hwdef
  have hnw : (n : ℝ) * w = 1 / 3 - r := by rw [hwdef]; field_simp
  have hw0 : 0 < w := by rw [hwdef]; exact div_pos (by linarith) hnr
  -- facts about each element of `S`
  have hSfacts : ∀ J ∈ S, 1 ≤ J ∧ J + 1 ≤ n ∧ 1 / 3 ≤ dist1 ((J : ℝ) / n * a) ∧
      1 / 3 ≤ dist1 ((J : ℝ) / n * b) := by
    intro J hJ
    rw [hSdef, Finset.mem_image] at hJ
    obtain ⟨p, hp, rfl⟩ := hJ
    have hm := hMmem p.2 (Finset.mem_product.1 hp).2
    have hi := Finset.mem_range.1 (Finset.mem_product.1 hp).1
    have hmod := hJmod p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h0
      have : Jf p = 0 := by omega
      rw [this, mul_zero, Nat.zero_mod] at hmod
      omega
    · show p.1 * N + p.2 * u % N + 1 ≤ g * N
      have := Nat.mod_lt (p.2 * u) (show 0 < N by omega)
      have : (p.1 + 1) * N ≤ g * N := Nat.mul_le_mul_right _ hi
      nlinarith
    · have hd := (dist1_grid A B N (Jf p) p.2 hNdef (by omega) hmod).1
      have heq : ((Jf p : ℕ) : ℝ) / n * a = (A : ℝ) * (Jf p : ℕ) / N := by
        rw [hndef, haA]; push_cast
        have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
        have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        field_simp
      rw [heq, hd]
      exact dist1_third (by omega) hm.2.2.1 hm.2.2.2
    · have hd := (dist1_grid A B N (Jf p) p.2 hNdef (by omega) hmod).2
      have heq : ((Jf p : ℕ) : ℝ) / n * b = (B : ℝ) * (Jf p : ℕ) / N := by
        rw [hndef, hbB]; push_cast
        have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
        have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        field_simp
      rw [heq, hd]
      exact dist1_third (by omega) hm.2.2.1 hm.2.2.2
  -- the union of the intervals lies in the clear set
  let I : ℕ → Set ℝ := fun J => Set.Ioo ((J : ℝ) / n - w) ((J : ℝ) / n + w)
  have hsub : (⋃ J ∈ S, I J) ⊆ clearSet {a, b} r := by
    intro t ht
    rw [Set.mem_iUnion₂] at ht
    obtain ⟨J, hJ, htJ⟩ := ht
    obtain ⟨h1, h2, hda, hdb⟩ := hSfacts J hJ
    have hlo : (J : ℝ) / n - w < t := htJ.1
    have hhi : t < (J : ℝ) / n + w := htJ.2
    have habs : |t - (J : ℝ) / n| < w := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have h1r : (1 : ℝ) ≤ J := by exact_mod_cast h1
    have h2r : (J : ℝ) + 1 ≤ n := by exact_mod_cast h2
    have hwn : w < 1 / n := by
      rw [hwdef]; exact div_lt_div_of_pos_right (by linarith) hnr
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (1 : ℝ) / n ≤ J / n := div_le_div_of_nonneg_right h1r hnr.le
      linarith
    · have : (J : ℝ) / n ≤ 1 - 1 / n := by
        rw [div_le_iff₀ hnr, sub_mul, one_div_mul_cancel hnr.ne']; linarith
      linarith
    · have han : (a : ℝ) ≤ n := by
        rw [hndef, haA]; push_cast
        have : (A : ℝ) ≤ N := by exact_mod_cast (show A ≤ N by omega)
        have : (0 : ℝ) ≤ g := by positivity
        nlinarith
      have hbn : (b : ℝ) ≤ n := by
        rw [hndef, hbB]; push_cast
        have : (B : ℝ) ≤ N := by exact_mod_cast (show B ≤ N by omega)
        have : (0 : ℝ) ≤ g := by positivity
        nlinarith
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact clear_near ha hda (by nlinarith) habs
      · rw [Finset.mem_singleton.1 hv]
        exact clear_near hb hdb (by nlinarith) habs
  have hdisj : (↑S : Set ℕ).PairwiseDisjoint I := by
    intro J _ J' _ hne
    refine Set.disjoint_left.2 fun t ht ht' => ?_
    have e1 : (J : ℝ) / n - w < t := ht.1
    have e2 : t < (J : ℝ) / n + w := ht.2
    have e3 : (J' : ℝ) / n - w < t := ht'.1
    have e4 : t < (J' : ℝ) / n + w := ht'.2
    have k1 : ((J' : ℝ) - J) / n < 2 * w := by rw [sub_div]; linarith
    have k2 : ((J : ℝ) - J') / n < 2 * w := by rw [sub_div]; linarith
    rw [div_lt_iff₀ hnr] at k1 k2
    have hwn2 : 2 * w * n = 2 * (1 / 3 - r) := by rw [← hnw]; ring
    rw [hwn2] at k1 k2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (J : ℝ) + 1 ≤ J' := by exact_mod_cast h
      linarith
    · have : (J' : ℝ) + 1 ≤ J := by exact_mod_cast h
      linarith
  have hvol : volume (⋃ J ∈ S, I J) = (S.card : ENNReal) * ENNReal.ofReal (2 * w) := by
    rw [measure_biUnion_finset hdisj (fun J _ => measurableSet_Ioo)]
    have h2w : ∀ J ∈ S, volume (I J) = ENNReal.ofReal (2 * w) := by
      intro J _
      simp only [I, Real.volume_Ioo]
      congr 1
      ring
    rw [Finset.sum_congr rfl h2w, Finset.sum_const, nsmul_eq_mul]
  have hle : (volume (⋃ J ∈ S, I J)).toReal ≤ vacancy {a, b} r :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (volume_clearSet_le_one _ _))
      (measure_mono hsub)
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_natCast,
    hScard] at hle
  refine le_trans ?_ hle
  have hMr : (N : ℝ) ≤ 4 * M.card := by exact_mod_cast hMcard
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have key : ((g * M.card : ℕ) : ℝ) * (2 * w) = M.card * (2 * (1 / 3 - r)) / N := by
    have hncast : (n : ℝ) = g * N := by rw [hndef]; push_cast; ring
    rw [eq_div_iff hNr.ne']
    calc ((g * M.card : ℕ) : ℝ) * (2 * w) * N = 2 * M.card * ((g * N) * w) := by push_cast; ring
      _ = M.card * (2 * (1 / 3 - r)) := by rw [← hncast, hnw]; ring
  rw [key, le_div_iff₀ hNr]
  nlinarith


/-! ### The main inequality for two speeds -/

/-- For two distinct positive speeds and `0 ≤ δ < 1/3`, with `y` the vacancy at radius
`(1+δ)/4`: `δ + y ≥ 1/24 + 7δ/8`. (Weaker than the source's `g_V ≥ 1/8`, `ALL_COUNTS.md` line 27,
but enough for statement (1).) -/
theorem excess_two_ge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 3) :
    1 / 24 + 7 / 8 * δ ≤ δ + vacancy {a, b} ((1 + δ) / 4) := by
  have h := vacancy_pair_ge ha hb hab (r := (1 + δ) / 4) (by linarith) (by linarith)
  linarith

/-- **Level: full (the case `k = 2` of the all-count theorem).** Source: `ALL_COUNTS.md` statement
(1) and §1 lines 25-31; `atlas/uniform_clearance/PROOF.md` step 1. For every set `V` of two distinct
positive integers and every `0 ≤ δ ≤ 1/100`, `δ + (12/5) · vacancy V ((1+δ)/4) > 1/100`. -/
theorem mainInequality_two {V : Finset ℕ} (hV : V.card = 2) (hpos : ∀ v ∈ V, 0 < v) :
    MainInequality V := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hV
  intro δ hδ0 hδ1
  rw [hV]
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have h := vacancy_pair_ge ha hb hab (r := (1 + δ) / (2 * ((2 : ℕ) : ℝ)))
    (by positivity) (by push_cast; linarith)
  push_cast at h ⊢
  linarith

example : MainInequality ({1, 2} : Finset ℕ) :=
  mainInequality_two (by decide) (by decide)

/-- **Level: full for `k = 2`.** Source: `atlas/uniform_clearance/THEOREM.md` (corollaries of the
all-count theorem), at `k = 2`: `ML(V) > 101/400` and `vacancy V (1/4) > 1/240` for every pair of
distinct positive integers. -/
theorem uniform_clearance_two {V : Finset ℕ} (hV : V.card = 2) (hpos : ∀ v ∈ V, 0 < v) :
    101 / (200 * (V.card : ℝ)) < ML V ∧ 1 / 240 < vacancy V (1 / (2 * (V.card : ℝ))) := by
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  have h := mainInequality_two hV hpos
  exact ⟨ML_gt_of_mainInequality hne h, vacancy_gt_of_mainInequality h⟩

/-! ### The end-to-end theorem with `htwo` discharged -/

/-- **Level: core.** Source: `ALL_COUNTS.md`, `FINITE_LEMMAS.md`, `ALL_COUNTS_GRAPH.md`. The
all-count theorem (statement (1) for every `V` with `k ≥ 2`) from one hypothesis `hout`, the same as
in `AssemblyLemmas.allCountTheorem_of_lemmaOutputs`: for `k ≥ 3`, every failure of (1) yields a
`LemmaOutputs` record (outputs of lemmas (A)-(F), inequality (6), the `Q_* ≤ 1` bound and the
good-pair count). The hypothesis `htwo` of that theorem is proved here (`mainInequality_two`). -/
theorem allCountTheorem_of_hout
    (hout : ∀ V : Finset ℕ, 3 ≤ V.card → (∀ v ∈ V, 0 < v) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
        δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ))) ≤ 1 / 100 →
        Nonempty (LemmaOutputs V.card δ (vacancy V ((1 + δ) / (2 * (V.card : ℝ)))))) :
    AllCountTheorem :=
  allCountTheorem_of_lemmaOutputs (fun _ hV hpos => mainInequality_two hV hpos) hout

/-- **Level: core.** Source: `atlas/uniform_clearance/THEOREM.md`, all-count theorem. For every set
`V` of `k ≥ 2` distinct positive integers, `ML(V) > 101/(200k)` and `vacancy V (1/(2k)) > 1/240`,
assuming only `hout` (see `allCountTheorem_of_hout`). -/
theorem uniform_clearance_of_hout
    (hout : ∀ V : Finset ℕ, 3 ≤ V.card → (∀ v ∈ V, 0 < v) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
        δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ))) ≤ 1 / 100 →
        Nonempty (LemmaOutputs V.card δ (vacancy V ((1 + δ) / (2 * (V.card : ℝ))))))
    (V : Finset ℕ) (hk : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) :
    101 / (200 * (V.card : ℝ)) < ML V ∧ 1 / 240 < vacancy V (1 / (2 * (V.card : ℝ))) :=
  uniform_clearance_of_lemmaOutputs (fun _ hV hpos => mainInequality_two hV hpos) hout V hk hpos

/-! ### Near-cover size -/

/-- The vacancy is antitone in the radius. -/
theorem vacancy_anti (V : Finset ℕ) {r r' : ℝ} (h : r' ≤ r) : vacancy V r ≤ vacancy V r' :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (volume_clearSet_le_one _ _))
    (measure_mono fun _ ht => ⟨ht.1, fun v hv => lt_of_le_of_lt h (ht.2 v hv)⟩)

/-- **Level: lemma (the deduction of the source, proved in full from statement (1) for `U`).**
Source: `COROLLARIES.md` lines 37-39 and 45; `atlas/uniform_clearance/THEOREM.md`, "Near-cover
size". If `U` has `s ≥ 2` elements, satisfies statement (1), and its vacancy `y` at radius
`1/(k+1)` is at most `1/240`, then `s > (k+1)(101/200 - (6/5) y)`. -/
theorem nearCover_of_mainInequality {U : Finset ℕ} (hmain : MainInequality U) (hs : 2 ≤ U.card)
    (k : ℕ) (hy : vacancy U (1 / ((k : ℝ) + 1)) ≤ 1 / 240) :
    ((k : ℝ) + 1) * (101 / 200 - 6 / 5 * vacancy U (1 / ((k : ℝ) + 1))) < U.card := by
  set y := vacancy U (1 / ((k : ℝ) + 1)) with hydef
  set s : ℝ := (U.card : ℝ) with hsdef
  have hs2 : (2 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hs
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hy0 : 0 ≤ y := vacancy_nonneg _ _
  set δ : ℝ := 2 * s / ((k : ℝ) + 1) - 1 with hδdef
  have hrad : (1 + δ) / (2 * s) = 1 / ((k : ℝ) + 1) := by
    rw [hδdef]; field_simp; ring
  have hδK : (1 + δ) * ((k : ℝ) + 1) = 2 * s := by
    rw [hδdef]; field_simp; ring
  rcases lt_or_ge δ 0 with hneg | hnn
  · exfalso
    have h0 := hmain 0 le_rfl (by norm_num)
    have hmono : vacancy U ((1 + 0) / (2 * s)) ≤ y := by
      show vacancy U _ ≤ vacancy U (1 / ((k : ℝ) + 1))
      apply vacancy_anti
      rw [← hrad]
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rcases le_or_gt δ (1 / 100) with hle | hgt
    · have h1 := hmain δ hnn hle
      rw [hrad] at h1
      nlinarith
    · nlinarith

/-- **Level: core.** The near-cover size bound for every `U` with `|U| ≥ 2`, from the hypothesis
`hout` of `allCountTheorem_of_hout`. -/
theorem nearCover_of_hout
    (hout : ∀ V : Finset ℕ, 3 ≤ V.card → (∀ v ∈ V, 0 < v) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 100 →
        δ + 12 / 5 * vacancy V ((1 + δ) / (2 * (V.card : ℝ))) ≤ 1 / 100 →
        Nonempty (LemmaOutputs V.card δ (vacancy V ((1 + δ) / (2 * (V.card : ℝ))))))
    (U : Finset ℕ) (hs : 2 ≤ U.card) (hpos : ∀ v ∈ U, 0 < v) (k : ℕ)
    (hy : vacancy U (1 / ((k : ℝ) + 1)) ≤ 1 / 240) :
    ((k : ℝ) + 1) * (101 / 200 - 6 / 5 * vacancy U (1 / ((k : ℝ) + 1))) < U.card :=
  nearCover_of_mainInequality (allCountTheorem_of_hout hout U hs hpos) hs k hy

end Atlas.UniformClearance.TwoSpeeds

#print axioms Atlas.UniformClearance.TwoSpeeds.vacancy_pair_ge
#print axioms Atlas.UniformClearance.TwoSpeeds.mainInequality_two
#print axioms Atlas.UniformClearance.TwoSpeeds.uniform_clearance_two
#print axioms Atlas.UniformClearance.TwoSpeeds.allCountTheorem_of_hout
#print axioms Atlas.UniformClearance.TwoSpeeds.uniform_clearance_of_hout
#print axioms Atlas.UniformClearance.TwoSpeeds.nearCover_of_mainInequality
#print axioms Atlas.UniformClearance.TwoSpeeds.nearCover_of_hout
