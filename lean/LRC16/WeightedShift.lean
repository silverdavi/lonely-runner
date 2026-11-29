import Mathlib

/-!
# The weighted shift lemma (REPORT Part II, Lemma 1)

General-`K` weighted shift lemma (`Lemma 1`) and modular shift-cost bound.

Notation used in this file.

* `nd x = |x - round x|` is the distance from the real `x` to the nearest integer
  (`round` is Mathlib's rounding to the nearest integer). `nd_eq_min_fract` shows it is
  `min (fract x) (1 - fract x)` and `le_nd_iff` shows `δ ≤ nd x ↔ ∀ z : ℤ, δ ≤ |x - z|`,
  so the definition is the usual `‖x‖`.
* `cost N d u = g * ((2 * (d / g) + (N - 1)) / N)` with `g = gcd(u, d)` and natural-number
  division. `cost_eq_ceil` shows it equals `g * ⌈2d / (N g)⌉`, the cost of the paper
  (there `N = 17`).

Main results (all without `sorry`).

* `card_bad_le`: among the `d` shifts `j = 0, …, d-1`, at most `cost N d u` have
  `nd (x₀ + j u / d) < 1 / N`. This is the counting step of the proof.
* `weighted_shift`: the lemma for any finite index type and any `N ≥ 1`, with the
  hypothesis (H) replaced by an explicit real `t₀` that is good for the coordinates
  divisible by `d`.
* `lemma1_of_t0`: the case of sixteen positive integers and `N = 17`, same form.
* `lemma1`: Lemma 1 as stated in the paper, under the hypothesis `LRCUpTo 15`
  (the lonely runner conjecture for `1 ≤ m ≤ 15` distinct positive integers), which is
  the paper's (H). (H) is a hypothesis of the theorem; it is not proved.
-/

namespace LRC16

/-- Distance from `x` to the nearest integer. -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

theorem nd_eq_min_fract (x : ℝ) : nd x = min (Int.fract x) (1 - Int.fract x) :=
  abs_sub_round_eq_min x

/-- `nd x` is the least distance from `x` to an integer. -/
theorem le_nd_iff (δ x : ℝ) : δ ≤ nd x ↔ ∀ z : ℤ, δ ≤ |x - z| :=
  ⟨fun h z => h.trans (round_le x z), fun h => h (round x)⟩

theorem nd_add_intCast (x : ℝ) (n : ℤ) : nd (x + n) = nd x := by
  unfold nd
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

/-- The cost of a speed `u` at modulus `d` for the open bad arc of length `2 / N`:
`g * ⌈2 (d / g) / N⌉` with `g = gcd(u, d)`, written with natural-number division. -/
def cost (N d : ℕ) (u : ℤ) : ℕ :=
  Int.gcd u d * ((2 * (d / Int.gcd u d) + (N - 1)) / N)

/-- `cost` is the paper's `g ⌈2d / (N g)⌉`. -/
theorem cost_eq_ceil (N : ℕ) (hN : 0 < N) (d : ℕ) (hd : 0 < d) (u : ℤ) :
    (cost N d u : ℤ) =
      (Int.gcd u d : ℤ) * ⌈(2 * (d : ℚ)) / ((N : ℚ) * (Int.gcd u d : ℚ))⌉ := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd u d := ⟨_, rfl⟩
  have hgpos : 0 < g := by
    rw [hg]; exact Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hd.ne')
  obtain ⟨M, hM⟩ : g ∣ d := by
    have : (g : ℤ) ∣ (d : ℤ) := by rw [hg]; exact Int.gcd_dvd_right u d
    exact_mod_cast this
  unfold cost
  rw [← hg, hM, Nat.mul_div_cancel_left _ hgpos]
  push_cast
  congr 1
  symm
  rw [Int.ceil_eq_iff]
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hgQ : (0 : ℚ) < g := by exact_mod_cast hgpos
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  have e : (2 * ((g : ℚ) * M)) / ((N : ℚ) * g) = (2 * M) / N := by field_simp
  have hsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  rw [e, hsub]
  set z : ℤ := (2 * (M : ℤ) + ((N : ℤ) - 1)) / N with hz
  have h1 : z * N ≤ 2 * (M : ℤ) + ((N : ℤ) - 1) := Int.ediv_mul_le _ hNZ.ne'
  have h2 : 2 * (M : ℤ) + ((N : ℤ) - 1) < (z + 1) * N := Int.lt_ediv_add_one_mul_self _ hNZ
  have h1' : (z : ℚ) * N ≤ 2 * (M : ℚ) + ((N : ℚ) - 1) := by exact_mod_cast h1
  have h2' : 2 * (M : ℤ) ≤ z * N := by nlinarith
  have h2'' : 2 * (M : ℚ) ≤ (z : ℚ) * N := by exact_mod_cast h2'
  constructor
  · rw [lt_div_iff₀ hNQ]; nlinarith
  · rw [div_le_iff₀ hNQ]; exact h2''

/-- **Counting step.** For a real `x₀`, an integer `u` and `d ≥ 1`, the number of shifts
`j ∈ {0, …, d-1}` with `‖x₀ + j u / d‖ < 1 / N` is at most `cost N d u`. -/
theorem card_bad_le (N : ℕ) (hN : 0 < N) (d : ℕ) (hd : 0 < d) (u : ℤ) (x₀ : ℝ) :
    ((Finset.range d).filter fun j : ℕ => nd (x₀ + (j : ℝ) * u / d) < 1 / (N : ℝ)).card
      ≤ cost N d u := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd u d := ⟨_, rfl⟩
  have hgpos : 0 < g := by
    rw [hg]; exact Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hd.ne')
  obtain ⟨M, hM⟩ : g ∣ d := by
    have : (g : ℤ) ∣ (d : ℤ) := by rw [hg]; exact Int.gcd_dvd_right u d
    exact_mod_cast this
  obtain ⟨u', hu'⟩ : (g : ℤ) ∣ u := by rw [hg]; exact Int.gcd_dvd_left u d
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hM; omega
    · exact h
  have hcop : IsCoprime (M : ℤ) u' := by
    have h1 : Int.gcd u d = g * Int.gcd u' M := by
      rw [hu', hM]; push_cast; rw [Int.gcd_mul_left]; simp
    have h2 : Int.gcd u' M = 1 := by
      rw [← hg] at h1
      have : g * 1 = g * Int.gcd u' M := by omega
      exact (Nat.eq_of_mul_eq_mul_left hgpos this).symm
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact h2
  have hcost : cost N d u = g * ((2 * M + (N - 1)) / N) := by
    unfold cost; rw [← hg, hM, Nat.mul_div_cancel_left _ hgpos]
  rw [hcost]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M * (-x₀ - 1 / N) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = (2 * M + (N - 1)) / N := ⟨_, rfl⟩
  rw [← hC]
  -- the injection: (which lattice point of the arc, which element of the fibre)
  let f : ℕ → ℤ × ℕ := fun j =>
    ((j : ℤ) * u' - round (x₀ + (j : ℝ) * u / d) * M - ⌊a⌋ - 1, j / M)
  have hmaps : Set.MapsTo f
      ↑((Finset.range d).filter fun j : ℕ => nd (x₀ + (j : ℝ) * u / d) < 1 / (N : ℝ))
      ↑(Finset.Ico (0 : ℤ) C ×ˢ Finset.range g) := by
    intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨hjd, hbad⟩ := hj
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico,
      Finset.mem_range, f]
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (x₀ + (j : ℝ) * u / d) := ⟨_, rfl⟩
    rw [← hn]
    obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (j : ℤ) * u' - n * M := ⟨_, rfl⟩
    rw [← hb]
    have key : x₀ + (j : ℝ) * u / d - n = x₀ + (b : ℝ) / M := by
      rw [hb, hu', hM]; push_cast; field_simp; ring
    unfold nd at hbad
    rw [← hn, key, abs_lt] at hbad
    obtain ⟨h1, h2⟩ := hbad
    have e : (M : ℝ) * (x₀ + b / M) = M * x₀ + b := by field_simp
    have hab : a < b := by
      have := mul_lt_mul_of_pos_left h1 hMR
      rw [e] at this
      rw [ha]; linarith
    have hba : (M : ℝ) * x₀ + b < M * (1 / N) := by
      have := mul_lt_mul_of_pos_left h2 hMR
      rw [e] at this
      exact this
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : ⌊a⌋ < b := Int.floor_lt.mpr hab
      omega
    · have hfl : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
      have h3 : ((b - ⌊a⌋ - 1 : ℤ) : ℝ) * N < 2 * M := by
        push_cast
        have h5 : (b : ℝ) - ⌊a⌋ - 1 < 2 * M / N := by
          have : (M : ℝ) * (1 / N) + M * (1 / N) = 2 * M / N := by ring
          have ha' : a = -((M : ℝ) * x₀) - M * (1 / N) := by rw [ha]; ring
          linarith
        calc ((b : ℝ) - ⌊a⌋ - 1) * N < 2 * M / N * N := mul_lt_mul_of_pos_right h5 hNR
          _ = 2 * M := by field_simp
      have h4 : (b - ⌊a⌋ - 1) * (N : ℤ) < 2 * M := by exact_mod_cast h3
      have hsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      rw [hC]; push_cast
      rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hNZ, hsub]
      nlinarith
    · apply Nat.div_lt_of_lt_mul
      rw [mul_comm, ← hM]; exact hjd
  have hinj : Set.InjOn f
      ↑((Finset.range d).filter fun j : ℕ => nd (x₀ + (j : ℝ) * u / d) < 1 / (N : ℝ)) := by
    intro j _ j' _ hff
    simp only [f, Prod.mk.injEq] at hff
    obtain ⟨h1, h2⟩ := hff
    have hdvd : (M : ℤ) ∣ ((j : ℤ) - j') * u' :=
      ⟨round (x₀ + (j : ℝ) * u / d) - round (x₀ + (j' : ℝ) * u / d), by linear_combination h1⟩
    have hdvd2 : (M : ℤ) ∣ (j : ℤ) - j' := hcop.dvd_of_dvd_mul_right hdvd
    have hmod : j' % M = j % M := Nat.modEq_iff_dvd.mpr hdvd2
    calc j = M * (j / M) + j % M := (Nat.div_add_mod j M).symm
      _ = M * (j' / M) + j' % M := by rw [h2, hmod]
      _ = j' := Nat.div_add_mod j' M
  calc _ ≤ (Finset.Ico (0 : ℤ) C ×ˢ Finset.range g).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = g * C := by simp [Finset.card_product, mul_comm]

/-- **Weighted shift lemma, general form.** Let `u i` (`i` in a finite type) be integers,
`d ≥ 1`, `N ≥ 1`, and let `t₀` be a real with `‖t₀ u i‖ ≥ 1 / N` for every `i` with
`d ∣ u i`. If the costs of the coordinates not divisible by `d` sum to less than `d`, then
some shift `t = t₀ + j / d` with `0 ≤ j < d` has `‖t u i‖ ≥ 1 / N` for every `i`. -/
theorem weighted_shift {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N) (d : ℕ) (hd : 0 < d)
    (u : ι → ℤ) (t₀ : ℝ)
    (H : ∀ i, (d : ℤ) ∣ u i → 1 / (N : ℝ) ≤ nd (t₀ * u i))
    (hcost : ∑ i with ¬ (d : ℤ) ∣ u i, cost N d (u i) < d) :
    ∃ j : ℕ, j < d ∧ ∀ i, 1 / (N : ℝ) ≤ nd ((t₀ + (j : ℝ) / d) * u i) := by
  classical
  let B : ι → Finset ℕ := fun i =>
    (Finset.range d).filter fun j : ℕ => nd (t₀ * u i + (j : ℝ) * u i / d) < 1 / (N : ℝ)
  let E : Finset ι := Finset.univ.filter fun i => ¬ (d : ℤ) ∣ u i
  have hcard : (E.biUnion B).card < (Finset.range d).card := by
    calc (E.biUnion B).card ≤ ∑ i ∈ E, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ E, cost N d (u i) :=
        Finset.sum_le_sum fun i _ => card_bad_le N hN d hd (u i) (t₀ * u i)
      _ < d := hcost
      _ = (Finset.range d).card := (Finset.card_range d).symm
  obtain ⟨j, hjd, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨j, Finset.mem_range.mp hjd, fun i => ?_⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hi : (d : ℤ) ∣ u i
  · obtain ⟨m, hm⟩ := hi
    have : (t₀ + (j : ℝ) / d) * u i = t₀ * u i + ((j * m : ℤ) : ℝ) := by
      rw [hm]; push_cast; field_simp
    rw [this, nd_add_intCast]
    exact H i ⟨m, hm⟩
  · have hnot : j ∉ B i := fun h =>
      hjB (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, h⟩)
    have : (t₀ + (j : ℝ) / d) * u i = t₀ * u i + (j : ℝ) * u i / d := by ring
    rw [this]
    by_contra hlt
    exact hnot (Finset.mem_filter.mpr ⟨hjd, lt_of_not_ge hlt⟩)

/-- **Lemma 1 with (H) replaced by its output.** Sixteen positive integers `u i`, `d ≥ 2`,
`E = {i : d ∤ u i}` non-empty, the costs `g_i ⌈2d / (17 g_i)⌉` over `E` summing to less
than `d`, and a real `t₀` with `‖t₀ u i‖ ≥ 1/17` for the `i` with `d ∣ u i`. Then some
real `t` has `‖t u i‖ ≥ 1/17` for all `i`. (Positivity, `d ≥ 2` and `E ≠ ∅` are the
paper's hypotheses; the proof uses only `d ≥ 1`.) -/
theorem lemma1_of_t0 (u : Fin 16 → ℕ) (_hpos : ∀ i, 0 < u i) (d : ℕ) (hd : 2 ≤ d)
    (_hE : ∃ i, ¬ d ∣ u i)
    (hcost : ∑ i with ¬ d ∣ u i, cost 17 d (u i) < d)
    (t₀ : ℝ) (H : ∀ i, d ∣ u i → (1 : ℝ) / 17 ≤ nd (t₀ * u i)) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 17 ≤ nd (t * u i) := by
  have hsum : ∑ i with ¬ (d : ℤ) ∣ ((u i : ℕ) : ℤ), cost 17 d ((u i : ℕ) : ℤ) < d := by
    simpa only [Int.natCast_dvd_natCast] using hcost
  obtain ⟨j, -, hj⟩ := weighted_shift 17 (by norm_num) d (by omega) (fun i => (u i : ℤ)) t₀
    (fun i hi => by
      have := H i (Int.natCast_dvd_natCast.mp hi)
      simpa using this) hsum
  exact ⟨t₀ + (j : ℝ) / d, fun i => by simpa using hj i⟩

/-- The lonely runner conjecture for exactly `m` distinct positive integers. -/
def LRC (m : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s) → S.card = m →
    ∃ t : ℝ, ∀ s ∈ S, 1 / ((m : ℝ) + 1) ≤ nd (t * s)

/-- The paper's hypothesis (H) with bound `K`: `LRC m` for `1 ≤ m ≤ K`. -/
def LRCUpTo (K : ℕ) : Prop := ∀ m, 1 ≤ m → m ≤ K → LRC m

/-- **Lemma 1 (weighted shift, sixteen speeds), as in the paper.** Assume (H), that is
`LRCUpTo 15`. Let `u` be sixteen positive integers, `d ≥ 2`, `E = {i : d ∤ u i}` non-empty,
and `∑_{i ∈ E} g_i ⌈2d / (17 g_i)⌉ < d` with `g_i = gcd(u i, d)`. Then some real `t` has
`‖t u i‖ ≥ 1/17` for all `i`. -/
theorem lemma1 (hH : LRCUpTo 15) (u : Fin 16 → ℕ) (hpos : ∀ i, 0 < u i) (d : ℕ)
    (hd : 2 ≤ d) (hE : ∃ i, ¬ d ∣ u i)
    (hcost : ∑ i with ¬ d ∣ u i, cost 17 d (u i) < d) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / 17 ≤ nd (t * u i) := by
  classical
  -- the distinct values among the coordinates divisible by `d`
  let F : Finset (Fin 16) := Finset.univ.filter fun i => d ∣ u i
  let S : Finset ℕ := F.image u
  have hF : F.card ≤ 15 := by
    obtain ⟨i₀, hi₀⟩ := hE
    have hss : F ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
        have : i₀ ∈ F := h ▸ Finset.mem_univ i₀
        exact hi₀ (Finset.mem_filter.mp this).2⟩
    have := Finset.card_lt_card hss
    simp at this
    omega
  have hS : S.card ≤ 15 := Finset.card_image_le.trans hF
  have ht₀ : ∃ t₀ : ℝ, ∀ i, d ∣ u i → (1 : ℝ) / 17 ≤ nd (t₀ * u i) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos'
    · refine ⟨0, fun i hi => ?_⟩
      have : u i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    · obtain ⟨t₀, ht₀⟩ := hH S.card hpos' hS S (fun s hs => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
        exact hpos i) rfl
      refine ⟨t₀, fun i hi => ?_⟩
      have hmem : u i ∈ S :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      refine le_trans ?_ (ht₀ (u i) hmem)
      have h1 : ((S.card : ℝ) + 1) ≤ 17 := by
        have : (S.card : ℝ) ≤ 15 := by exact_mod_cast hS
        linarith
      have h2 : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
      exact one_div_le_one_div_of_le h2 h1
  obtain ⟨t₀, H⟩ := ht₀
  exact lemma1_of_t0 u hpos d hd hE hcost t₀ H

end LRC16

#print axioms LRC16.card_bad_le
#print axioms LRC16.weighted_shift
#print axioms LRC16.lemma1
