import LRCFamily.OwnFormula

/-!
# Proof of Theorem 2 of `OWN_DIVISOR_FORMULA.md`: `own(k) = #{d ≥ 3 : d ∣ k+1} + #{d ≥ 3 : d ∣ 3k+1}`

Route (the paper's Theorem 1 specialised to `j = k`, then the coincidence count of Theorem 2,
reorganised for formalisation):

1. `not_gridGood_iff`: row `i` blocks `l` iff `i l ≡ w (mod Q)` for some integer `|w| ≤ 4k`.
2. A clock blocked by row `k` has `k l ≡ y (mod Q)`, `1 ≤ |y| ≤ 4k`. Rows `i < k` leave it alone
   iff `n = |y|` satisfies `RowFree n`, and (`rowFree_iff`) that holds iff
   `c n ∈ {1, k+1, 2k+1, 3k+1}` for some `1 ≤ c ≤ k-1`.
3. (`ownSet_eq`) The private columns are the image of
   `Ynat = {n ∈ [1,4k] : q ∤ n, ∃ c ∈ [1,k-1], c n ∈ {1,k+1,2k+1,3k+1}}`
   under `f n = cls q (2n)` (column of `l` is `±2y mod q`, since `2k ≡ -1`).
4. (`image_Ynat_eq`, `injOn_Ypp`) `f(Ynat) = f(Y'')` where
   `Y'' = {e ∣ k+1 : 3e ≤ k+1} ∪ {d ∣ 3k+1 : d ≥ 3}`, and `f` is injective on `Y''`.
   `e ↦ (k+1)/e` matches the first part with `{d ∣ k+1 : d ≥ 3}`.
-/

open Finset

namespace LRC
namespace Own

section
variable {k : ℕ}

theorem sq_le_mul_iff (k r : ℕ) : (2 * k + 1) ^ 2 ≤ (k + 1) * r ↔ 4 * k < r := by
  constructor
  · intro h; by_contra h'; push Not at h'
    have := Nat.mul_le_mul_left (k + 1) h'; nlinarith
  · intro h; have := Nat.mul_le_mul_left (k + 1) h; nlinarith

theorem gridGood_iff_window (k l i : ℕ) :
    GridGood k ((2 * k + 1) ^ 2) l i ↔
      4 * k < (i * l) % (2 * k + 1) ^ 2 ∧ 4 * k < (2 * k + 1) ^ 2 - (i * l) % (2 * k + 1) ^ 2 := by
  unfold GridGood; rw [sq_le_mul_iff, sq_le_mul_iff]

/-- If `Q ∣ x` and `|x| < 2Q` then `x ∈ {-Q, 0, Q}`. -/
theorem eq_of_dvd_small {Q x : ℤ} (hQ : 0 < Q) (h : Q ∣ x) (hx1 : x < 2 * Q) (hx2 : -(2 * Q) < x) :
    x = -Q ∨ x = 0 ∨ x = Q := by
  obtain ⟨m, rfl⟩ := h
  have h1 : m < 2 := by by_contra h'; push Not at h'; nlinarith
  have h2 : -2 < m := by by_contra h'; push Not at h'; nlinarith
  interval_cases m <;> simp

theorem not_gridGood_iff (k i l : ℕ) :
    ¬ GridGood k ((2 * k + 1) ^ 2) l i ↔
      ∃ w : ℤ, |w| ≤ 4 * k ∧ (2 * (k : ℤ) + 1) ^ 2 ∣ (i : ℤ) * l - w := by
  rw [gridGood_iff_window]
  set Q := (2 * k + 1) ^ 2 with hQ
  have hQ4 : 4 * k < Q := by rw [hQ]; nlinarith
  have hQZ : ((Q : ℕ) : ℤ) = (2 * (k : ℤ) + 1) ^ 2 := by rw [hQ]; push_cast; ring
  set r := (i * l) % Q with hr
  have hrQ : r < Q := Nat.mod_lt _ (by omega)
  have hdiv : ((i : ℤ) * l) = (Q : ℤ) * ((i * l / Q : ℕ) : ℤ) + r := by
    have h := Nat.div_add_mod (i * l) Q
    generalize i * l / Q = d at h ⊢
    rw [hr]; exact_mod_cast h.symm
  rw [← hQZ]
  constructor
  · intro h
    by_cases hr4 : r ≤ 4 * k
    · refine ⟨r, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hr4, ?_⟩
      exact ⟨(i * l / Q : ℕ), by rw [hdiv]; ring⟩
    · have : Q - r ≤ 4 * k := by omega
      refine ⟨(r : ℤ) - Q, ?_, ?_⟩
      · rw [abs_of_neg (by omega)]; omega
      · exact ⟨(i * l / Q : ℕ) + 1, by rw [hdiv]; ring⟩
  · rintro ⟨w, hw, hdvd⟩ ⟨h1, h2⟩
    rw [abs_le] at hw
    have : (Q : ℤ) ∣ (r : ℤ) - w := by
      have : (r : ℤ) - w = ((i : ℤ) * l - w) - (Q : ℤ) * ((i * l / Q : ℕ) : ℤ) := by rw [hdiv]; ring
      rw [this]; exact dvd_sub hdvd (dvd_mul_right _ _)
    rcases eq_of_dvd_small (by omega) this (by omega) (by omega) with h | h | h <;> omega

/-- Rows `1..k-1` leave alone a clock with `k l ≡ ± n (mod Q)`. -/
def RowFree (k n : ℕ) : Prop :=
  ∀ i ∈ Icc 1 (k - 1), ¬ ∃ w : ℤ, |w| ≤ 4 * k ∧ (2 * (k : ℤ) + 1) ^ 2 ∣ (i : ℤ) * n - k * w

/-- The divisor condition of Theorem 1 at `j = k`. -/
def CofactorCond (k n : ℕ) : Prop :=
  ∃ c ∈ Icc 1 (k - 1), c * n = 1 ∨ c * n = k + 1 ∨ c * n = 2 * k + 1 ∨ c * n = 3 * k + 1

instance (k n : ℕ) : Decidable (CofactorCond k n) := by unfold CofactorCond; infer_instance

theorem rowFree_of_cofactor (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4 * k)
    (h : CofactorCond k n) : RowFree k n := by
  obtain ⟨c, hc, hcn⟩ := h
  rw [mem_Icc] at hc
  -- c n = 1 + j k with j ≤ 3
  obtain ⟨j, hj3, hj⟩ : ∃ j : ℕ, j ≤ 3 ∧ c * n = 1 + j * k := by
    rcases hcn with h | h | h | h
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
  rintro i hi ⟨w, hw, hdvd⟩
  rw [mem_Icc] at hi
  rw [abs_le] at hw
  have hkZ : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hiZ : (1 : ℤ) ≤ i ∧ (i : ℤ) ≤ k - 1 := by constructor <;> [exact_mod_cast hi.1; omega]
  have hnZ : (1 : ℤ) ≤ n ∧ (n : ℤ) ≤ 4 * k := ⟨by exact_mod_cast hn, by exact_mod_cast hn4⟩
  have hcnZ : (c : ℤ) * n = 1 + j * k := by exact_mod_cast hj
  have hb1 : (i : ℤ) * n ≤ (k - 1) * (4 * k) := by nlinarith
  have hb2 : 0 < (i : ℤ) * n := by nlinarith
  have hb3 : (k : ℤ) * w ≤ k * (4 * k) := by nlinarith
  have hb4 : -(k * (4 * k)) ≤ (k : ℤ) * w := by nlinarith
  rcases eq_of_dvd_small (by positivity) hdvd (by nlinarith) (by nlinarith) with h | h | h
  · nlinarith
  · -- k ∣ i n, so k ∣ i
    have h1 : (k : ℤ) ∣ i * n := ⟨w, by linarith⟩
    have h2 : (k : ℤ) ∣ i := by
      have : (k : ℤ) ∣ c * (i * n) := dvd_mul_of_dvd_right h1 _
      have e : (c : ℤ) * (i * n) = i + k * (i * j) := by linear_combination (i : ℤ) * hcnZ
      rw [e] at this
      exact (dvd_add_left (dvd_mul_right _ _)).1 this
    have := Int.le_of_dvd (by omega) h2
    omega
  · -- i n = Q + k w ≡ 1 (mod k), so i = c, and then i n ≥ 4k+1 > 3k+1 ≥ c n
    have h1 : (k : ℤ) ∣ i * n - 1 := ⟨4 * k + 4 + w, by linear_combination h⟩
    have h2 : (k : ℤ) ∣ (i : ℤ) - c := by
      have : (k : ℤ) ∣ c * (i * n - 1) - i * j * k := dvd_sub (dvd_mul_of_dvd_right h1 _)
        (dvd_mul_left _ _)
      have e : (c : ℤ) * (i * n - 1) - i * j * k = i - c := by linear_combination (i : ℤ) * hcnZ
      rwa [e] at this
    have hc' : (1 : ℤ) ≤ c ∧ (c : ℤ) ≤ k - 1 := by constructor <;> [exact_mod_cast hc.1; omega]
    obtain ⟨m, hm⟩ := h2
    have hm0 : m = 0 := by
      have : -(k : ℤ) < k * m ∧ (k : ℤ) * m < k := by constructor <;> linarith
      by_contra hm0
      rcases lt_or_gt_of_ne hm0 with hm1 | hm1 <;> nlinarith
    subst hm0
    have hic : (i : ℤ) = c := by linarith
    have hj3' : (j : ℤ) ≤ 3 := by exact_mod_cast hj3
    rw [hic] at h
    nlinarith

theorem cofactor_of_rowFree (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4 * k)
    (h : RowFree k n) : CofactorCond k n := by
  -- gcd(n, k) = 1
  have hcop : Nat.Coprime n k := by
    by_contra hg
    set g := Nat.gcd n k with hgdef
    have hg2 : 2 ≤ g := by
      have : g ≠ 1 := hg
      have : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_right n k
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_left n k
    rw [← hgdef] at ha hb
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hak : a < k := by
      rw [ha]; calc a = 1 * a := (one_mul a).symm
        _ < g * a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    refine h a (mem_Icc.2 ⟨ha1, by omega⟩) ⟨b, ?_, ⟨0, ?_⟩⟩
    · have : b ≤ n := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this.trans hn4
    · rw [mul_zero, sub_eq_zero]
      have : ((a * n : ℕ) : ℤ) = ((k * b : ℕ) : ℤ) := by rw [ha, hb]; ring_nf
      exact_mod_cast this
  -- the inverse c of n mod k
  have : NeZero k := ⟨by omega⟩
  have hunit : (n : ZMod k) * (n : ZMod k)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one n hcop
  set c := ((n : ZMod k)⁻¹).val with hcdef
  have hcZ : ((c * n : ℕ) : ZMod k) = 1 := by
    rw [Nat.cast_mul, hcdef, ZMod.natCast_zmod_val, mul_comm, hunit]
  have hmod : (c * n) % k = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (c * n) 1 k).1 (by rw [hcZ, Nat.cast_one])
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hck : c < k := ZMod.val_lt _
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, zero_mul, Nat.zero_mod] at hmod; omega
    · exact h0
  obtain ⟨j, hcn⟩ : ∃ j, c * n = 1 + j * k := by
    have := Nat.div_add_mod (c * n) k
    rw [hmod, mul_comm] at this
    exact ⟨_, this.symm.trans (add_comm _ _)⟩
  -- j ≤ 3, else row c blocks
  have hj : j ≤ 3 := by
    by_contra hj; push Not at hj
    refine h c (mem_Icc.2 ⟨hc1, by omega⟩) ⟨(j : ℤ) - (4 * k + 4), ?_, ⟨1, ?_⟩⟩
    · have hcnb : c * n ≤ (k - 1) * (4 * k) := Nat.mul_le_mul (by omega) hn4
      have h5 : c * n < (4 * k + 4) * k := by
        calc c * n ≤ (k - 1) * (4 * k) := hcnb
          _ ≤ k * (4 * k) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ < (4 * k + 4) * k := by nlinarith
      have : j * k < (4 * k + 4) * k := by rw [hcn] at h5; linarith
      have : j < 4 * k + 4 := Nat.lt_of_mul_lt_mul_right this
      rw [abs_le]; constructor <;> push_cast <;> omega
    · have : ((c * n : ℕ) : ℤ) = 1 + j * k := by exact_mod_cast hcn
      push_cast at this; linear_combination this
  refine ⟨c, mem_Icc.2 ⟨hc1, by omega⟩, ?_⟩
  interval_cases j <;> omega

theorem rowFree_iff (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4 * k) :
    RowFree k n ↔ CofactorCond k n :=
  ⟨cofactor_of_rowFree hk hn hn4, rowFree_of_cofactor hk hn hn4⟩

end

/-! ### Stage 2: private clocks of row `k` ↔ `Ynat` -/

theorem cls_congr {q a b : ℕ} (h : (q : ℤ) ∣ (a : ℤ) - b) : cls q a = cls q b := by
  have : b ≡ a [MOD q] := (Nat.modEq_iff_dvd).2 h
  unfold cls; rw [this]

theorem cls_neg {q a b : ℕ} (hq : 0 < q) (h : (q : ℤ) ∣ (a : ℤ) + b) : cls q a = cls q b := by
  have ha := Nat.div_add_mod a q
  have hb := Nat.div_add_mod b q
  have h1 : (q : ℤ) ∣ ((a % q : ℕ) : ℤ) + ((b % q : ℕ) : ℤ) := by
    have e : ((a % q : ℕ) : ℤ) + ((b % q : ℕ) : ℤ) =
        ((a : ℤ) + b) - q * ((a / q : ℕ) + (b / q : ℕ) : ℤ) := by
      have ha' : (a : ℤ) = q * ((a / q : ℕ) : ℤ) + ((a % q : ℕ) : ℤ) := by
        generalize a / q = d at ha ⊢; generalize a % q = r at ha ⊢; exact_mod_cast ha.symm
      have hb' : (b : ℤ) = q * ((b / q : ℕ) : ℤ) + ((b % q : ℕ) : ℤ) := by
        generalize b / q = d at hb ⊢; generalize b % q = r at hb ⊢; exact_mod_cast hb.symm
      rw [ha', hb']; ring
    rw [e]; exact dvd_sub h (dvd_mul_right _ _)
  have h2 := Nat.mod_lt a hq
  have h3 := Nat.mod_lt b hq
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rcases eq_of_dvd_small hq' h1 (by push_cast; omega) (by push_cast; omega) with h4 | h4 | h4 <;>
    · unfold cls; push_cast at h4; omega

/-- The set `Ynat` of positive representatives `n = |y|` of private clocks of row `k`. -/
def Ynat (k : ℕ) : Finset ℕ :=
  (Icc 1 (4 * k)).filter (fun n => ¬ (2 * k + 1) ∣ n ∧ CofactorCond k n)

/-- The signed column of the clock with `k l ≡ ±n (mod Q)`. -/
def colOf (k n : ℕ) : ℕ := cls (2 * k + 1) (2 * n)

section
variable {k : ℕ}

theorem isCoprime_Q_k (k : ℕ) : IsCoprime ((2 * (k : ℤ) + 1) ^ 2) (k : ℤ) := by
  have : IsCoprime (2 * (k : ℤ) + 1) (k : ℤ) := ⟨1, -2, by ring⟩
  exact this.pow_left

theorem col_eq {l n : ℕ} {y : ℤ} (hy : y = n ∨ y = -n)
    (hdy : (2 * (k : ℤ) + 1) ^ 2 ∣ (k : ℤ) * l - y) : cls (2 * k + 1) l = colOf k n := by
  have hq : (2 * (k : ℤ) + 1) ∣ (k : ℤ) * l - y := (dvd_pow_self _ two_ne_zero).trans hdy
  have h2 : (2 * (k : ℤ) + 1) ∣ (l : ℤ) + 2 * y := by
    have : (l : ℤ) + 2 * y = (2 * k + 1) * l - 2 * ((k : ℤ) * l - y) := by ring
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hq _)
  unfold colOf
  rcases hy with rfl | rfl
  · apply cls_neg (by omega); push_cast; exact h2
  · apply cls_congr; push_cast; rw [show (l : ℤ) - 2 * n = l + 2 * -(n : ℤ) by ring]; exact_mod_cast h2

theorem unit_iff (hq : (2 * k + 1).Prime) {l n : ℕ} {y : ℤ} (hy : y = n ∨ y = -n)
    (hdy : (2 * (k : ℤ) + 1) ^ 2 ∣ (k : ℤ) * l - y) (hk : 1 ≤ k) :
    l % (2 * k + 1) ≠ 0 ↔ ¬ (2 * k + 1) ∣ n := by
  have hq' : (2 * (k : ℤ) + 1) ∣ (k : ℤ) * l - y := (dvd_pow_self _ two_ne_zero).trans hdy
  have hqk : ¬ (2 * k + 1) ∣ k := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hyn : (2 * (k : ℤ) + 1) ∣ y ↔ (2 * k + 1) ∣ n := by
    rcases hy with rfl | rfl
    · exact_mod_cast Iff.rfl
    · rw [dvd_neg]; exact_mod_cast Iff.rfl
  rw [Ne, ← Nat.dvd_iff_mod_eq_zero, ← hyn, not_iff_not]
  constructor
  · intro h
    have : (2 * (k : ℤ) + 1) ∣ (k : ℤ) * l := dvd_mul_of_dvd_right (by exact_mod_cast h) _
    have := dvd_sub this hq'
    rwa [sub_sub_cancel] at this
  · intro h
    have : (2 * (k : ℤ) + 1) ∣ (k : ℤ) * l := by
      have := dvd_add hq' h; rwa [sub_add_cancel] at this
    have : (2 * k + 1) ∣ k * l := by exact_mod_cast this
    rcases (Nat.Prime.dvd_mul hq).1 this with h' | h'
    · exact absurd h' hqk
    · exact h'

theorem others_iff (hk : 2 ≤ k) {l n : ℕ} {y : ℤ} (hy : y = n ∨ y = -n)
    (hdy : (2 * (k : ℤ) + 1) ^ 2 ∣ (k : ℤ) * l - y) :
    (∀ i ∈ Icc 1 k, i ≠ k → GridGood k ((2 * k + 1) ^ 2) l i) ↔ RowFree k n := by
  constructor
  · intro h i hi ⟨w, hw, hdw⟩
    rw [mem_Icc] at hi
    -- a `w'` for `y`
    obtain ⟨w', hw', hdw'⟩ : ∃ w' : ℤ, |w'| ≤ 4 * k ∧
        (2 * (k : ℤ) + 1) ^ 2 ∣ (i : ℤ) * y - k * w' := by
      rcases hy with rfl | rfl
      · exact ⟨w, hw, hdw⟩
      · refine ⟨-w, by rwa [abs_neg], ?_⟩
        rw [show (i : ℤ) * -n - k * -w = -((i : ℤ) * n - k * w) by ring, dvd_neg]; exact hdw
    have : (2 * (k : ℤ) + 1) ^ 2 ∣ ((i : ℤ) * l - w') * k := by
      rw [show ((i : ℤ) * l - w') * k = i * ((k : ℤ) * l - y) + ((i : ℤ) * y - k * w') by ring]
      exact dvd_add (dvd_mul_of_dvd_right hdy _) hdw'
    have := (isCoprime_Q_k k).dvd_of_dvd_mul_right this
    exact (not_gridGood_iff k i l).2 ⟨w', hw', this⟩ (h i (mem_Icc.2 ⟨hi.1, by omega⟩) (by omega))
  · intro h i hi hik
    by_contra hb
    obtain ⟨w, hw, hdw⟩ := (not_gridGood_iff k i l).1 hb
    rw [mem_Icc] at hi
    refine h i (mem_Icc.2 ⟨hi.1, by omega⟩) ?_
    have e : (2 * (k : ℤ) + 1) ^ 2 ∣ (i : ℤ) * y - k * w := by
      rw [show (i : ℤ) * y - k * w = k * ((i : ℤ) * l - w) - i * ((k : ℤ) * l - y) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hdw _) (dvd_mul_of_dvd_right hdy _)
    rcases hy with rfl | rfl
    · exact ⟨w, hw, e⟩
    · refine ⟨-w, by rwa [abs_neg], ?_⟩
      rw [show (i : ℤ) * n - k * -w = -((i : ℤ) * -n - k * w) by ring, dvd_neg]; exact e

theorem ownSet_eq (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) :
    ownSet k k = (Ynat k).image (colOf k) := by
  ext col
  simp only [ownSet, Ynat, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨l, ⟨hlQ, hlu, hpk, hoth⟩, rfl⟩
    obtain ⟨y, hy, hdy⟩ := (not_gridGood_iff k k l).1 hpk
    set n := y.natAbs with hn
    have hny : y = n ∨ y = -n := by
      rcases Int.natAbs_eq y with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hnabs : (n : ℤ) = |y| := Int.natCast_natAbs y
    have hnu := (unit_iff hq hny hdy (by omega)).1 hlu
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact absurd (h0 ▸ dvd_zero _) hnu
      · exact h0
    have hn4 : n ≤ 4 * k := by
      have : (n : ℤ) ≤ 4 * k := hnabs ▸ hy
      exact_mod_cast this
    have hrf := (others_iff hk hny hdy).1 hoth
    exact ⟨n, ⟨⟨hn1, hn4⟩, hnu, (rowFree_iff hk hn1 hn4).1 hrf⟩, (col_eq hny hdy).symm⟩
  · rintro ⟨n, ⟨⟨hn1, hn4⟩, hnu, hcof⟩, rfl⟩
    set Q := (2 * k + 1) ^ 2 with hQ
    have hQ2 : 2 * (2 * k + 1) + 2 ≤ Q := by rw [hQ]; nlinarith
    set l := (n * (Q - 2 * (2 * k + 1) - 2)) % Q with hl
    have hdy : (2 * (k : ℤ) + 1) ^ 2 ∣ (k : ℤ) * l - (n : ℤ) := by
      have h1 : (Q : ℤ) ∣ ((n * (Q - 2 * (2 * k + 1) - 2) : ℕ) : ℤ) - (l : ℤ) :=
        (Nat.modEq_iff_dvd).1 (Nat.mod_modEq _ _)
      have hQZ : ((Q : ℕ) : ℤ) = (2 * (k : ℤ) + 1) ^ 2 := by rw [hQ]; push_cast; ring
      rw [hQZ] at h1
      have e : ((n * (Q - 2 * (2 * k + 1) - 2) : ℕ) : ℤ) =
          (n : ℤ) * ((2 * (k : ℤ) + 1) ^ 2 - 2 * (2 * k + 1) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hQZ]; push_cast; ring
      rw [e] at h1
      have : (k : ℤ) * l - n = (2 * (k : ℤ) + 1) ^ 2 * (n * (k - 1)) -
          k * ((n : ℤ) * ((2 * (k : ℤ) + 1) ^ 2 - 2 * (2 * k + 1) - 2) - l) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h1 _)
    have hny : (n : ℤ) = n ∨ (n : ℤ) = -n := Or.inl rfl
    refine ⟨l, ⟨Nat.mod_lt _ (by omega), (unit_iff hq hny hdy (by omega)).2 hnu, ?_,
      (others_iff hk hny hdy).2 ((rowFree_iff hk hn1 hn4).2 hcof)⟩, col_eq hny hdy⟩
    exact (not_gridGood_iff k k l).2 ⟨n, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn4, hdy⟩

end

/-! ### Stage 3: counting columns -/

/-- Divisors `e` of `k+1` with cofactor `≥ 3`. -/
def A1 (k : ℕ) : Finset ℕ := (Nat.divisors (k + 1)).filter (fun e => 3 * e ≤ k + 1)
/-- Divisors `≥ 3` of `k+1`. -/
def A (k : ℕ) : Finset ℕ := (Nat.divisors (k + 1)).filter (3 ≤ ·)
/-- Divisors `≥ 3` of `3k+1`. -/
def B (k : ℕ) : Finset ℕ := (Nat.divisors (3 * k + 1)).filter (3 ≤ ·)
/-- Representatives, one per private column. -/
def Ypp (k : ℕ) : Finset ℕ := A1 k ∪ B k

section
variable {k : ℕ}

theorem card_A1 (k : ℕ) : (A1 k).card = (A k).card := by
  apply Finset.card_nbij' (fun e => (k + 1) / e) (fun d => (k + 1) / d)
  · intro e he
    simp only [A1, A, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he ⊢
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
    exact ⟨⟨Nat.div_dvd_of_dvd he.1.1, by omega⟩, (Nat.le_div_iff_mul_le he0).2 (by linarith [he.2])⟩
  · intro d hd
    simp only [A1, A, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, by omega⟩, ?_⟩
    have := Nat.div_mul_cancel hd.1.1
    calc 3 * ((k + 1) / d) ≤ d * ((k + 1) / d) := Nat.mul_le_mul_right _ hd.2
      _ = k + 1 := by rw [mul_comm]; exact this
  · intro e he
    simp only [A1, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he
    exact Nat.div_div_self he.1.1 (by omega)
  · intro d hd
    simp only [A, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)

theorem disjoint_A1_B (k : ℕ) : Disjoint (A1 k) (B k) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [A1, B, Finset.mem_filter, Nat.mem_divisors] at he he'
  have h1 : e ∣ 3 * k + 1 + 2 := by
    rw [show 3 * k + 1 + 2 = 3 * (k + 1) by ring]; exact dvd_mul_of_dvd_right he.1.1 _
  have h2 : e ∣ 2 := (Nat.dvd_add_right he'.1.1).1 h1
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem colOf_small {y : ℕ} (hy : y ≤ k) : colOf k y = min (2 * y) (2 * k + 1 - 2 * y) := by
  unfold colOf cls; rw [Nat.mod_eq_of_lt (by omega)]

theorem colOf_top (hk : 1 ≤ k) : colOf k (3 * k + 1) = 1 := by
  unfold colOf cls
  rw [show 2 * (3 * k + 1) = 2 * k + (2 * k + 1) * 2 by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem colOf_half {y : ℕ} (hy : 2 * y = 3 * k + 1) : colOf k y = k := by
  unfold colOf cls
  rw [hy, show 3 * k + 1 = k + (2 * k + 1) * 1 by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem colOf_N (hk : 1 ≤ k) : colOf k (k + 1) = 1 := by
  unfold colOf cls
  rw [show 2 * (k + 1) = 1 + (2 * k + 1) * 1 by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Elements of `Y''` are small (`< k`, and not `(k+1)/2`), or `3k+1`, or `(3k+1)/2`. -/
theorem ypp_classify (hk : 2 ≤ k) {y : ℕ} (hy : y ∈ Ypp k) :
    (1 ≤ y ∧ y < k ∧ 2 * y ≠ k + 1) ∨ y = 3 * k + 1 ∨ 2 * y = 3 * k + 1 := by
  simp only [Ypp, A1, B, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors] at hy
  rcases hy with ⟨⟨hd, -⟩, h3⟩ | ⟨⟨⟨c, hc⟩, -⟩, h3⟩
  · have := Nat.pos_of_dvd_of_pos hd (by omega)
    left; omega
  · have hc' : 3 * k + 1 = y * c := hc
    rcases Nat.lt_or_ge c 3 with hc3 | hc3
    · interval_cases c
      · omega
      · right; left; omega
      · right; right; omega
    · left
      have h4 : y * 3 ≤ y * c := Nat.mul_le_mul_left y hc3
      rcases Nat.lt_or_ge c 4 with hc4 | hc4
      · have : c = 3 := by omega
        subst this; omega
      · have h5 : y * 4 ≤ y * c := Nat.mul_le_mul_left y hc4
        rcases Nat.lt_or_ge c 6 with hc6 | hc6
        · interval_cases c <;> omega
        · have h6 : y * 6 ≤ y * c := Nat.mul_le_mul_left y hc6
          omega

theorem ypp_col (hk : 2 ≤ k) {z : ℕ} (hz : z ∈ Ypp k) :
    ((1 ≤ z ∧ z < k ∧ 2 * z ≠ k + 1) ∧ colOf k z = min (2 * z) (2 * k + 1 - 2 * z)) ∨
      (z = 3 * k + 1 ∧ colOf k z = 1) ∨ (2 * z = 3 * k + 1 ∧ colOf k z = k) := by
  rcases ypp_classify hk hz with h | h | h
  · exact Or.inl ⟨h, colOf_small (by omega)⟩
  · exact Or.inr (Or.inl ⟨h, by rw [h]; exact colOf_top (by omega)⟩)
  · exact Or.inr (Or.inr ⟨h, colOf_half h⟩)

theorem injOn_Ypp (hk : 2 ≤ k) : Set.InjOn (colOf k) (Ypp k) := by
  intro y hy y' hy' heq
  rcases ypp_col hk hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases ypp_col hk hy' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
  · rw [h2, h2'] at heq; omega

end

/-! ### Stage 4: `f(Ynat) = f(Y'')` and the formula -/

section
variable {k : ℕ}

theorem Ypp_subset_Ynat (hk : 2 ≤ k) : Ypp k ⊆ Ynat k := by
  intro y hy
  simp only [Ypp, A1, B, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors] at hy
  rw [Ynat, Finset.mem_filter, Finset.mem_Icc]; unfold CofactorCond
  rcases hy with ⟨⟨⟨c, hc⟩, -⟩, h3⟩ | ⟨⟨⟨c, hc⟩, -⟩, h3⟩
  · -- y ∣ k+1, 3y ≤ k+1
    have hy1 : 1 ≤ y := by rcases Nat.eq_zero_or_pos y with h | h <;> [simp [h] at hc; exact h]
    refine ⟨⟨hy1, by omega⟩, fun hq => by have := Nat.le_of_dvd (by omega) hq; omega, ?_⟩
    rcases Nat.eq_or_lt_of_le hy1 with h1 | h1
    · subst h1; exact ⟨1, Finset.mem_Icc.2 ⟨le_refl _, by omega⟩, Or.inl rfl⟩
    · have hc2 : c * 2 ≤ c * y := Nat.mul_le_mul_left c h1
      have hc1 : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with h | h <;> [simp [h] at hc; exact h]
      have : y * c = c * y := mul_comm _ _
      exact ⟨c, Finset.mem_Icc.2 ⟨hc1, by omega⟩, Or.inr (Or.inl (by omega))⟩
  · -- y ∣ 3k+1, y ≥ 3
    have hc1 : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with h | h <;> [simp [h] at hc; exact h]
    have hyc : y ≤ y * c := Nat.le_mul_of_pos_right y hc1
    have h3c : 3 * c ≤ y * c := Nat.mul_le_mul_right c h3
    refine ⟨⟨by omega, by omega⟩, fun hq => ?_, ⟨c, Finset.mem_Icc.2 ⟨hc1, ?_⟩, ?_⟩⟩
    · obtain ⟨j, hj⟩ := hq
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · interval_cases j
        · omega
        · -- y = q, q c = 3k+1
          rw [mul_one] at hj; subst hj
          rcases Nat.lt_or_ge c 2 with h2 | h2
          · interval_cases c; omega
          · have := Nat.mul_le_mul_left (2 * k + 1) h2; omega
      · have := Nat.mul_le_mul_left (2 * k + 1) hj2; omega
    · by_contra hck; push Not at hck
      rcases Nat.lt_or_ge y 4 with hy4 | hy4
      · interval_cases y; omega
      · have := Nat.mul_le_mul_right c hy4; omega
    · right; right; right; rw [hc, mul_comm]

theorem image_Ynat_subset (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) :
    (Ynat k).image (colOf k) ⊆ (Ypp k).image (colOf k) := by
  intro col hcol
  simp only [Finset.mem_image] at hcol ⊢
  obtain ⟨n, hn, rfl⟩ := hcol
  rw [Ynat, Finset.mem_filter, Finset.mem_Icc] at hn; unfold CofactorCond at hn
  obtain ⟨⟨hn1, hn4⟩, hnq, c, hcI, hcn⟩ := hn
  obtain ⟨hc1, hck⟩ := Finset.mem_Icc.1 hcI
  have hnc : n ≤ c * n := Nat.le_mul_of_pos_left n hc1
  have memA1 : ∀ e, e ∣ k + 1 → 3 * e ≤ k + 1 → e ∈ Ypp k := fun e he h3 => by
    simp only [Ypp, A1, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    exact Or.inl ⟨⟨he, by omega⟩, h3⟩
  have memB : ∀ d, d ∣ 3 * k + 1 → 3 ≤ d → d ∈ Ypp k := fun d hd h3 => by
    simp only [Ypp, B, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    exact Or.inr ⟨⟨hd, by omega⟩, h3⟩
  rcases hcn with h | h | h | h
  · -- c n = 1
    have : n = 1 := by omega
    subst this
    exact ⟨1, memA1 1 (one_dvd _) (by omega), rfl⟩
  · -- c n = k+1
    by_cases h3 : 3 * n ≤ k + 1
    · exact ⟨n, memA1 n ⟨c, by rw [← h, mul_comm]⟩ h3, rfl⟩
    · have hc3 : c < 3 := by
        by_contra hc3; push Not at hc3
        have := Nat.mul_le_mul_right n hc3; omega
      interval_cases c
      · -- n = k+1, partner 3k+1
        refine ⟨3 * k + 1, memB _ (dvd_refl _) (by omega), ?_⟩
        rw [colOf_top (by omega), show n = k + 1 by omega, colOf_N (by omega)]
      · -- 2n = k+1, partner 3n-1 = (3k+1)/2
        refine ⟨3 * n - 1, memB _ ⟨2, by omega⟩ (by omega), ?_⟩
        rw [colOf_half (by omega), colOf_small (by omega)]; omega
  · -- c n = q: impossible
    rcases (Nat.Prime.eq_one_or_self_of_dvd hq n ⟨c, by rw [← h, mul_comm]⟩) with h1 | h1
    · subst h1; omega
    · exact absurd (h1 ▸ dvd_refl _) hnq
  · -- c n = 3k+1: n ∈ B
    have hn3 : 3 ≤ n := by
      by_contra hn3; push Not at hn3
      have := Nat.mul_le_mul_left c (show n ≤ 2 by omega); omega
    exact ⟨n, memB n ⟨c, by rw [← h, mul_comm]⟩ hn3, rfl⟩

/-- **Theorem 2 of `OWN_DIVISOR_FORMULA.md`.** For `q = 2k+1` prime, `k ≥ 2`:
`own(k) = #{d ≥ 3 : d ∣ k+1} + #{d ≥ 3 : d ∣ 3k+1}`. -/
theorem own_formula : OwnFormulaStatement := by
  intro k hk hq
  have h1 : (Ynat k).image (colOf k) = (Ypp k).image (colOf k) :=
    Finset.Subset.antisymm (image_Ynat_subset hk hq) (Finset.image_subset_image (Ypp_subset_Ynat hk))
  rw [own, ownSet_eq hk hq, h1, Finset.card_image_of_injOn (injOn_Ypp hk), Ypp,
    Finset.card_union_of_disjoint (disjoint_A1_B k), card_A1, ownFormulaRHS, A, B]

end

end Own
end LRC
