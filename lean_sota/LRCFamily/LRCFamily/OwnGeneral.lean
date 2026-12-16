import LRCFamily.OwnFormulaProof

/-!
# General rows: Theorems 1, 3 and 4 of `OWN_DIVISOR_FORMULA.md`

Setting: `q = 2k+1` prime, `Q = q²`, roster `{1..k}`, row `1 ≤ j ≤ k`, `s = k - j`.

* `Crit k j y` is the arithmetic test of Theorem 1 for `1 ≤ y ≤ 4k`:
  (a) `gcd(y, j) = 1`; (b) if `2j ≤ k` then `y > 2k`; (c) some `i ∈ (k-j, k]` has
  `i y ≡ Q (mod j)` and `i y ≤ Q - j (2q-1)`. (Given (a), the `i` in (c) is unique: it is the
  paper's `i₀(y)`.)
* `rowFreeJ_iff_crit` : rows `i ≠ j` leave the clocks `j l ≡ ± y (mod Q)` alone iff `Crit k j y`.
* `private_iff` (**Theorem 1**): a unit clock `l` is private to row `j` iff
  `j l ≡ ± y (mod Q)` for some `y ∈ YJ k j = {1 ≤ y ≤ 4k : q ∤ y, Crit k j y}`.
* `ownSet_eq_J` : the private columns of row `j` are the classes `± y / j mod q`, `y ∈ YJ k j`.
* `own_theorem3` (**Theorem 3**): the private columns of row `j` are the classes
  `± n / i mod q` over the pairs `(n, i)` of `T3 k j`.
* `one_two_mem_ownSet`, `own_ge_two` (**Theorem 4**): columns `±1` and `±2` are private to
  every row `j`, so `own(j) ≥ 2`. No small-prime table is needed (the witnesses are explicit:
  `y = q ∓ j, q ∓ 2j` for `2j > k`, and `y = q + j, q + 2j` for `2j ≤ k`).
-/

open Finset

namespace LRC
namespace Own

/-- Rows `i ≠ j` leave alone a clock with `j l ≡ ± y (mod Q)`. -/
def RowFreeJ (k j y : ℕ) : Prop :=
  ∀ i ∈ Icc 1 k, i ≠ j →
    ¬ ∃ w : ℤ, |w| ≤ 4 * k ∧ (2 * (k : ℤ) + 1) ^ 2 ∣ (i : ℤ) * y - j * w

/-- The test of Theorem 1 of `OWN_DIVISOR_FORMULA.md` (conditions (a), (b), (c)). -/
def Crit (k j y : ℕ) : Prop :=
  Nat.Coprime y j ∧ (2 * j ≤ k → 2 * k < y) ∧
    ∃ i ∈ Ioc (k - j) k, (j : ℤ) ∣ (2 * (k : ℤ) + 1) ^ 2 - i * y ∧
      i * y + j * (4 * k + 1) ≤ (2 * k + 1) ^ 2

instance (k j y : ℕ) : Decidable (Crit k j y) := by unfold Crit; infer_instance

section
variable {k j : ℕ}

theorem rowFreeJ_of_crit (hj1 : 1 ≤ j) (hjk : j ≤ k) {y : ℕ} (hy1 : 1 ≤ y) (hy4 : y ≤ 4 * k)
    (h : Crit k j y) : RowFreeJ k j y := by
  obtain ⟨hcop, hb, i0, hi0, hdiv, hle⟩ := h
  rw [mem_Ioc] at hi0
  rintro i hi hij ⟨w, hw, hdvd⟩
  rw [mem_Icc] at hi
  rw [abs_le] at hw
  have hjZ : (1 : ℤ) ≤ j ∧ (j : ℤ) ≤ k := ⟨by exact_mod_cast hj1, by exact_mod_cast hjk⟩
  have hiZ : (1 : ℤ) ≤ i ∧ (i : ℤ) ≤ k := ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  have hyZ : (1 : ℤ) ≤ y ∧ (y : ℤ) ≤ 4 * k := ⟨by exact_mod_cast hy1, by exact_mod_cast hy4⟩
  have hb1 : (i : ℤ) * y ≤ k * (4 * k) := by nlinarith
  have hb2 : 0 < (i : ℤ) * y := by nlinarith
  have hb3 : (j : ℤ) * w ≤ k * (4 * k) := by nlinarith
  have hb4 : -(k * (4 * k)) ≤ (j : ℤ) * w := by nlinarith
  rcases eq_of_dvd_small (by positivity) hdvd (by nlinarith) (by nlinarith) with h | h | h
  · nlinarith
  · -- i y = j w, so j ∣ i, i = m j with m ≥ 2, w = m y > 4k
    have h1 : (j : ℤ) ∣ i * y := ⟨w, by linarith⟩
    have h2 : (j : ℤ) ∣ i :=
      (Nat.isCoprime_iff_coprime.2 hcop.symm).dvd_of_dvd_mul_right h1
    have h3 : j ∣ i := by exact_mod_cast h2
    obtain ⟨m, rfl⟩ := h3
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m <;> simp at hi hij
      · exact hm
    have h2j : 2 * j ≤ k := by
      calc 2 * j = j * 2 := by ring
        _ ≤ j * m := Nat.mul_le_mul_left j hm2
        _ ≤ k := hi.2
    have hy2 := hb h2j
    have hw' : w = m * y := by
      have : (j : ℤ) * w = j * (m * y) := by push_cast at h; linarith
      exact mul_left_cancel₀ (by omega) this
    have hm2Z : (2 : ℤ) ≤ m := by exact_mod_cast hm2
    have hy2Z : (2 : ℤ) * k < y := by exact_mod_cast hy2
    nlinarith
  · -- i y - j w = Q: i ≡ i0 (mod j), so i ≤ i0 and w ≤ -(4k+1)
    have h1 : (j : ℤ) ∣ ((i : ℤ) - i0) * y := by
      have e : ((i : ℤ) - i0) * y = ((2 * (k : ℤ) + 1) ^ 2 - i0 * y) + j * w := by linarith
      rw [e]; exact dvd_add hdiv (dvd_mul_right _ _)
    have h2 : (j : ℤ) ∣ (i : ℤ) - i0 :=
      (Nat.isCoprime_iff_coprime.2 hcop.symm).dvd_of_dvd_mul_right h1
    obtain ⟨m, hm⟩ := h2
    have hi0Z : (k : ℤ) - j < i0 := by omega
    have hm0 : m ≤ 0 := by
      by_contra hm0; push Not at hm0
      nlinarith
    have hii : (i : ℤ) ≤ i0 := by nlinarith
    have hleZ : (i0 : ℤ) * y + j * (4 * k + 1) ≤ (2 * k + 1) ^ 2 := by exact_mod_cast hle
    have : (i : ℤ) * y ≤ i0 * y := by nlinarith
    nlinarith

/-- For `y` coprime to `j`, the window `(k-j, k]` contains an `i` with `i y ≡ Q (mod j)`. -/
theorem exists_i0 (hj1 : 1 ≤ j) (hjk : j ≤ k) {y : ℕ} (hcop : Nat.Coprime y j) :
    ∃ i ∈ Ioc (k - j) k, (j : ℤ) ∣ (2 * (k : ℤ) + 1) ^ 2 - i * y := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  set Q : ℤ := (2 * (k : ℤ) + 1) ^ 2 with hQ
  have hjpos : (0 : ℤ) < j := by exact_mod_cast hj1
  set r := ((k : ℤ) - Q * a) % j with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrj : r < j := Int.emod_lt_of_pos _ hjpos
  have hdm := Int.mul_ediv_add_emod ((k : ℤ) - Q * a) j
  set d := ((k : ℤ) - Q * a) / j with hd
  have hjkZ : (j : ℤ) ≤ k := by exact_mod_cast hjk
  have hi_nonneg : 0 ≤ (k : ℤ) - r := by omega
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hi_nonneg
  refine ⟨i, mem_Ioc.2 ⟨by omega, by omega⟩, ?_⟩
  refine ⟨Q * b - d * y, ?_⟩
  have hi' : (i : ℤ) = Q * a + j * d := by rw [← hi]; rw [← hr] at hdm; linarith
  rw [hi']
  linear_combination (-Q) * hab

theorem not_dvd_sq_of_lt (hq : (2 * k + 1).Prime) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    ¬ j ∣ (2 * k + 1) ^ 2 := by
  intro h
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hq).1 h
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at hm; omega
  · have : 2 * k + 1 ≤ j := by
      rw [hm]; exact Nat.le_self_pow (by omega) _
    omega

theorem coprime_q (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    Nat.Coprime (2 * k + 1) j :=
  (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => by
    have := Nat.le_of_dvd (by omega) h; omega

theorem crit_of_rowFreeJ (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {y : ℕ} (hy1 : 1 ≤ y) (hy4 : y ≤ 4 * k) (h : RowFreeJ k j y) : Crit k j y := by
  -- (a)
  have hcop : Nat.Coprime y j := by
    by_contra hg
    set g := Nat.gcd y j with hgdef
    have hg2 : 2 ≤ g := by
      have : g ≠ 1 := hg
      have : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_right y j
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_left y j
    rw [← hgdef] at ha hb
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have haj : a < j := by
      rw [ha]; calc a = 1 * a := (one_mul a).symm
        _ < g * a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    refine h a (mem_Icc.2 ⟨ha1, by omega⟩) (by omega) ⟨b, ?_, ⟨0, ?_⟩⟩
    · have : b ≤ y := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this.trans hy4
    · rw [mul_zero, sub_eq_zero]
      have : ((a * y : ℕ) : ℤ) = ((j * b : ℕ) : ℤ) := by rw [ha, hb]; ring_nf
      exact_mod_cast this
  refine ⟨hcop, ?_, ?_⟩
  · -- (b)
    intro h2j
    by_contra hy2; push Not at hy2
    refine h (2 * j) (mem_Icc.2 ⟨by omega, h2j⟩) (by omega) ⟨2 * y, ?_, ⟨0, ?_⟩⟩
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 2 * y ≤ 4 * k)
    · push_cast; ring
  · -- (c)
    obtain ⟨i0, hi0, hdiv⟩ := exists_i0 hj1 hjk hcop
    refine ⟨i0, hi0, hdiv, ?_⟩
    rw [mem_Ioc] at hi0
    have hi0j : i0 ≠ j := by
      rintro rfl
      rcases Nat.lt_or_ge i0 2 with h2 | h2
      · omega
      · apply not_dvd_sq_of_lt hq h2 hjk
        have : (i0 : ℤ) ∣ (2 * (k : ℤ) + 1) ^ 2 := by
          have := dvd_add hdiv (dvd_mul_right (i0 : ℤ) (y : ℤ))
          rwa [sub_add_cancel] at this
        exact_mod_cast this
    by_contra hle; push Not at hle
    have hlt : i0 * y < (2 * k + 1) ^ 2 := by
      have : i0 * y ≤ k * (4 * k) := Nat.mul_le_mul hi0.2 hy4
      nlinarith
    obtain ⟨d, hd⟩ := hdiv
    have hjZ : (0 : ℤ) < j := by exact_mod_cast hj1
    have hleZ : (2 * (k : ℤ) + 1) ^ 2 < i0 * y + j * (4 * k + 1) := by exact_mod_cast hle
    have hltZ : (i0 : ℤ) * y < (2 * (k : ℤ) + 1) ^ 2 := by exact_mod_cast hlt
    have hd1 : 0 < d := by
      by_contra hd0; push Not at hd0
      nlinarith
    have hd2 : d ≤ 4 * k := by
      by_contra hd0; push Not at hd0
      nlinarith
    refine h i0 (mem_Icc.2 ⟨by omega, hi0.2⟩) hi0j ⟨-d, ?_, ⟨1, ?_⟩⟩
    · rw [abs_neg, abs_of_pos hd1]; exact hd2
    · linear_combination -hd

/-- **Theorem 1 of `OWN_DIVISOR_FORMULA.md`** (arithmetic core). -/
theorem rowFreeJ_iff_crit (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {y : ℕ} (hy1 : 1 ≤ y) (hy4 : y ≤ 4 * k) : RowFreeJ k j y ↔ Crit k j y :=
  ⟨crit_of_rowFreeJ hk hq hj1 hjk hy1 hy4, rowFreeJ_of_crit hj1 hjk hy1 hy4⟩

end

/-! ### Theorem 1, clock form -/

section
variable {k j : ℕ}

theorem isCoprime_Q_j (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    IsCoprime ((2 * (k : ℤ) + 1) ^ 2) (j : ℤ) := by
  have : IsCoprime (((2 * k + 1 : ℕ) : ℤ)) (j : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (coprime_q hq hj1 hjk)
  push_cast at this
  exact this.pow_left

theorem int_q_prime (hq : (2 * k + 1).Prime) : Prime (2 * (k : ℤ) + 1) := by
  have := Nat.prime_iff_prime_int.1 hq
  push_cast at this
  exact this

theorem int_q_not_dvd (hj1 : 1 ≤ j) (hjk : j ≤ k) : ¬ (2 * (k : ℤ) + 1) ∣ (j : ℤ) := by
  intro h
  have : (2 * k + 1) ∣ j := by exact_mod_cast h
  have := Nat.le_of_dvd (by omega) this
  omega

theorem unit_iffJ (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) {l n : ℕ} {y : ℤ}
    (hy : y = n ∨ y = -n) (hdy : (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l - y) :
    l % (2 * k + 1) ≠ 0 ↔ ¬ (2 * k + 1) ∣ n := by
  have hq' : (2 * (k : ℤ) + 1) ∣ (j : ℤ) * l - y := (dvd_pow_self _ two_ne_zero).trans hdy
  have hyn : (2 * (k : ℤ) + 1) ∣ y ↔ (2 * k + 1) ∣ n := by
    rcases hy with rfl | rfl
    · exact_mod_cast Iff.rfl
    · rw [dvd_neg]; exact_mod_cast Iff.rfl
  rw [Ne, ← Nat.dvd_iff_mod_eq_zero, ← hyn, not_iff_not]
  constructor
  · intro h
    have : (2 * (k : ℤ) + 1) ∣ (j : ℤ) * l := dvd_mul_of_dvd_right (by exact_mod_cast h) _
    have := dvd_sub this hq'
    rwa [sub_sub_cancel] at this
  · intro h
    have : (2 * (k : ℤ) + 1) ∣ (j : ℤ) * l := by
      have := dvd_add hq' h; rwa [sub_add_cancel] at this
    rcases (int_q_prime hq).dvd_or_dvd this with h' | h'
    · exact absurd h' (int_q_not_dvd hj1 hjk)
    · exact_mod_cast h'

theorem others_iffJ (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) {l n : ℕ} {y : ℤ}
    (hy : y = n ∨ y = -n) (hdy : (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l - y) :
    (∀ i ∈ Icc 1 k, i ≠ j → GridGood k ((2 * k + 1) ^ 2) l i) ↔ RowFreeJ k j n := by
  constructor
  · intro h i hi hij ⟨w, hw, hdw⟩
    obtain ⟨w', hw', hdw'⟩ : ∃ w' : ℤ, |w'| ≤ 4 * k ∧
        (2 * (k : ℤ) + 1) ^ 2 ∣ (i : ℤ) * y - j * w' := by
      rcases hy with rfl | rfl
      · exact ⟨w, hw, hdw⟩
      · refine ⟨-w, by rwa [abs_neg], ?_⟩
        rw [show (i : ℤ) * -n - j * -w = -((i : ℤ) * n - j * w) by ring, dvd_neg]; exact hdw
    have : (2 * (k : ℤ) + 1) ^ 2 ∣ ((i : ℤ) * l - w') * j := by
      rw [show ((i : ℤ) * l - w') * j = i * ((j : ℤ) * l - y) + ((i : ℤ) * y - j * w') by ring]
      exact dvd_add (dvd_mul_of_dvd_right hdy _) hdw'
    have := (isCoprime_Q_j hq hj1 hjk).dvd_of_dvd_mul_right this
    exact (not_gridGood_iff k i l).2 ⟨w', hw', this⟩ (h i hi hij)
  · intro h i hi hij
    by_contra hb
    obtain ⟨w, hw, hdw⟩ := (not_gridGood_iff k i l).1 hb
    refine h i hi hij ?_
    have e : (2 * (k : ℤ) + 1) ^ 2 ∣ (i : ℤ) * y - j * w := by
      rw [show (i : ℤ) * y - j * w = j * ((i : ℤ) * l - w) - i * ((j : ℤ) * l - y) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hdw _) (dvd_mul_of_dvd_right hdy _)
    rcases hy with rfl | rfl
    · exact ⟨w, hw, e⟩
    · refine ⟨-w, by rwa [abs_neg], ?_⟩
      rw [show (i : ℤ) * n - j * -w = -((i : ℤ) * -n - j * w) by ring, dvd_neg]; exact e

/-- Every `y` is `j l mod Q` for some clock `l` (`j` is a unit mod `Q`). -/
theorem exists_clock (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) (y : ℕ) :
    ∃ l : ℕ, l < (2 * k + 1) ^ 2 ∧ (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l - y := by
  obtain ⟨a, b, hab⟩ := isCoprime_Q_j hq hj1 hjk
  set Q : ℤ := (2 * (k : ℤ) + 1) ^ 2 with hQ
  have hQpos : 0 < Q := by positivity
  have hr0 : 0 ≤ ((y : ℤ) * b) % Q := Int.emod_nonneg _ (by omega)
  have hrQ : ((y : ℤ) * b) % Q < Q := Int.emod_lt_of_pos _ hQpos
  have hdm := Int.mul_ediv_add_emod ((y : ℤ) * b) Q
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hr0
  rw [hl] at hrQ hdm
  refine ⟨l, ?_, ⟨-(y * a) - j * (((y : ℤ) * b) / Q), ?_⟩⟩
  · have : ((l : ℕ) : ℤ) < (((2 * k + 1) ^ 2 : ℕ) : ℤ) := by push_cast; rw [← hQ]; exact hrQ
    exact_mod_cast this
  · linear_combination (j : ℤ) * hdm + (y : ℤ) * hab

/-- Representatives `y = |j l mod Q|` of the unit clocks private to row `j`. -/
def YJ (k j : ℕ) : Finset ℕ :=
  (Icc 1 (4 * k)).filter (fun y => ¬ (2 * k + 1) ∣ y ∧ Crit k j y)

/-- **Theorem 1 of `OWN_DIVISOR_FORMULA.md`.** For `q = 2k+1` prime and `1 ≤ j ≤ k`, the clock
`l` is a unit clock private to row `j` iff `j l ≡ ± y (mod q²)` for some `1 ≤ y ≤ 4k` with
`q ∤ y` satisfying conditions (a), (b), (c) (`Crit k j y`). -/
theorem private_iff (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) (l : ℕ) :
    (l % (2 * k + 1) ≠ 0 ∧ Private k (2 * k + 1) j l) ↔
      ∃ y ∈ YJ k j, (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l - y ∨
        (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l + y := by
  simp only [YJ, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hlu, hpj, hoth⟩
    obtain ⟨y, hy, hdy⟩ := (not_gridGood_iff k j l).1 hpj
    set n := y.natAbs with hn
    have hny : y = n ∨ y = -n := by
      rcases Int.natAbs_eq y with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hnabs : (n : ℤ) = |y| := Int.natCast_natAbs y
    have hnu := (unit_iffJ hq hj1 hjk hny hdy).1 hlu
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact absurd (h0 ▸ dvd_zero _) hnu
      · exact h0
    have hn4 : n ≤ 4 * k := by
      have : (n : ℤ) ≤ 4 * k := hnabs ▸ hy
      exact_mod_cast this
    have hrf := (others_iffJ hq hj1 hjk hny hdy).1 hoth
    refine ⟨n, ⟨⟨hn1, hn4⟩, hnu, (rowFreeJ_iff_crit hk hq hj1 hjk hn1 hn4).1 hrf⟩, ?_⟩
    rcases hny with h | h
    · left; rw [← h]; exact hdy
    · right; rw [h, sub_neg_eq_add] at hdy; exact hdy
  · rintro ⟨n, ⟨⟨hn1, hn4⟩, hnu, hcrit⟩, hd⟩
    obtain ⟨y, hny, hdy⟩ : ∃ y : ℤ, (y = n ∨ y = -n) ∧
        (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l - y := by
      rcases hd with hd | hd
      · exact ⟨n, Or.inl rfl, hd⟩
      · exact ⟨-n, Or.inr rfl, by rw [sub_neg_eq_add]; exact hd⟩
    refine ⟨(unit_iffJ hq hj1 hjk hny hdy).2 hnu, ?_,
      (others_iffJ hq hj1 hjk hny hdy).2 ((rowFreeJ_iff_crit hk hq hj1 hjk hn1 hn4).2 hcrit)⟩
    refine (not_gridGood_iff k j l).2 ⟨y, ?_, hdy⟩
    rcases hny with rfl | rfl
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn4
    · rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hn4

end

end Own
end LRC
