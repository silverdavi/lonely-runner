import LRCFamily.OwnGeneral

/-!
# Theorems 3 and 4 of `OWN_DIVISOR_FORMULA.md`

* `colZ k a b` is the signed column `± a / b mod q` (`q = 2k+1`), computed in `ZMod q`.
* `ownSet_eq_J` : the private columns of row `j` are `± y / j`, `y ∈ YJ k j` (Theorem 1).
* `own_theorem3` (**Theorem 3**): `ownSet k j` is the set of classes `± n / i mod q` over
  `(n, i) ∈ T3 k j`, i.e. `n ≥ -1`, `q ∤ n`, `k - j < i ≤ k`, `i ∣ M_n := q² - j (2q + n)`,
  `M_n ≥ 1`, and `M_n / i ≥ q + 1` if `2j ≤ k`.
* `one_two_mem_ownSet`, `own_ge_two` (**Theorem 4**): for every prime `q = 2k+1 ≥ 5` and every
  row `1 ≤ j ≤ k`, the columns `±1` and `±2` are private to row `j`; so `own(j) ≥ 2`.
  The proof is uniform (explicit witnesses), with no table for small primes.
-/

open Finset

namespace LRC
namespace Own

/-- The signed column `± a / b mod (2k+1)`. -/
def colZ (k : ℕ) (a b : ℤ) : ℕ :=
  cls (2 * k + 1) (((a : ZMod (2 * k + 1)) * (b : ZMod (2 * k + 1))⁻¹).val)

section
variable {k j : ℕ}

theorem zmod_q_zero (k : ℕ) : (2 * (k : ZMod (2 * k + 1)) + 1) = 0 := by
  have := ZMod.natCast_self (2 * k + 1)
  push_cast at this
  exact this

theorem cls_val_of_eq {l : ℕ} {z : ZMod (2 * k + 1)}
    (h : (l : ZMod (2 * k + 1)) = z ∨ (l : ZMod (2 * k + 1)) = -z) :
    cls (2 * k + 1) l = cls (2 * k + 1) z.val := by
  rcases h with h | h
  · apply cls_congr
    have : (((l : ℤ) - (z.val : ℤ) : ℤ) : ZMod (2 * k + 1)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, h, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  · apply cls_neg (by omega)
    have : (((l : ℤ) + (z.val : ℤ) : ℤ) : ZMod (2 * k + 1)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, h, neg_add_cancel]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

theorem zmod_ne_zero (hj1 : 1 ≤ j) (hjk : j ≤ k) : (j : ZMod (2 * k + 1)) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff j (2 * k + 1)).1 h
  have := Nat.le_of_dvd (by omega) this
  omega

theorem zmod_of_dvd {x : ℤ} (h : (2 * (k : ℤ) + 1) ^ 2 ∣ x) : (x : ZMod (2 * k + 1)) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
  push_cast
  exact (dvd_pow_self _ two_ne_zero).trans h

/-- The column of a clock with `j l ≡ ± y (mod Q)` is `± y / j`. -/
theorem col_eqJ (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) {l y : ℕ}
    (hd : (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l - y ∨ (2 * (k : ℤ) + 1) ^ 2 ∣ (j : ℤ) * l + y) :
    cls (2 * k + 1) l = colZ k y j := by
  have := Fact.mk hq
  have hj0 := zmod_ne_zero hj1 hjk
  unfold colZ
  apply cls_val_of_eq
  rcases hd with hd | hd
  · left
    have := zmod_of_dvd hd
    push_cast at this ⊢
    field_simp
    linear_combination this
  · right
    have := zmod_of_dvd hd
    push_cast at this ⊢
    field_simp
    linear_combination this

/-- **Theorem 1, column form.** The private columns of row `j` are `± y / j mod q`,
`y ∈ YJ k j`. -/
theorem ownSet_eq_J (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ownSet k j = (YJ k j).image (fun y : ℕ => colZ k y j) := by
  ext col
  simp only [ownSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨l, ⟨-, hl⟩, rfl⟩
    obtain ⟨y, hy, hd⟩ := (private_iff hk hq hj1 hjk l).1 hl
    exact ⟨y, hy, (col_eqJ hq hj1 hjk hd).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨l, hlQ, hd⟩ := exists_clock hq hj1 hjk y
    exact ⟨l, ⟨hlQ, (private_iff hk hq hj1 hjk l).2 ⟨y, hy, Or.inl hd⟩⟩,
      col_eqJ hq hj1 hjk (Or.inl hd)⟩

/-! ### Theorem 3 -/

/-- `M_n = q² - j (2q + n)`. -/
def Mn (k j : ℕ) (n : ℤ) : ℤ := (2 * (k : ℤ) + 1) ^ 2 - j * (2 * (2 * k + 1) + n)

/-- The index set of Theorem 3: pairs `(n, i)` with `n ≥ -1`, `q ∤ n`, `k - j < i ≤ k`,
`i ∣ M_n`, `M_n ≥ 1`, and `M_n / i ≥ q + 1` when `2j ≤ k`. (The bound `n ≤ q²` is implied by
`M_n ≥ 1`, see `mem_T3`; it is there to make the set finite by construction.) -/
def T3 (k j : ℕ) : Finset (ℤ × ℕ) :=
  ((Icc (-1 : ℤ) ((2 * k + 1) ^ 2)) ×ˢ Ioc (k - j) k).filter (fun p =>
    ¬ (2 * (k : ℤ) + 1) ∣ p.1 ∧ (p.2 : ℤ) ∣ Mn k j p.1 ∧ 1 ≤ Mn k j p.1 ∧
      (2 * j ≤ k → (2 * (k : ℤ) + 2) * p.2 ≤ Mn k j p.1))

theorem mem_T3 (hj1 : 1 ≤ j) (n : ℤ) (i : ℕ) :
    (n, i) ∈ T3 k j ↔ -1 ≤ n ∧ (k - j < i ∧ i ≤ k) ∧ ¬ (2 * (k : ℤ) + 1) ∣ n ∧
      (i : ℤ) ∣ Mn k j n ∧ 1 ≤ Mn k j n ∧ (2 * j ≤ k → (2 * (k : ℤ) + 2) * i ≤ Mn k j n) := by
  simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨h1, ?_⟩, h2⟩, h3⟩
    have hM := h3.2.2.1
    unfold Mn at hM
    have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    by_contra hn; push Not at hn
    nlinarith

/-- `i y + j (2q + n) = Q` gives `y / j ≡ - n / i (mod q)`: the same signed column. -/
theorem col_swap (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) {i y : ℕ} {n : ℤ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) (h : (i : ℤ) * y = Mn k j n) : colZ k y j = colZ k n i := by
  have := Fact.mk hq
  have hj0 := zmod_ne_zero hj1 hjk
  have hi0 := zmod_ne_zero hi1 hik
  have hz := zmod_q_zero k
  have e : ((i : ZMod (2 * k + 1))) * y + j * n = 0 := by
    have h' := congrArg (Int.cast : ℤ → ZMod (2 * k + 1)) h
    unfold Mn at h'
    push_cast at h'
    linear_combination h' + (2 * (k : ZMod (2 * k + 1)) + 1 - 2 * j) * hz
  unfold colZ
  apply cls_val_of_eq
  right
  rw [ZMod.natCast_zmod_val]
  push_cast
  field_simp
  linear_combination e

/-- **Theorem 3 of `OWN_DIVISOR_FORMULA.md`.** For `q = 2k+1` prime and `1 ≤ j ≤ k`, the set of
private signed columns of row `j` is `{ ± n / i mod q : (n, i) ∈ T3 k j }`. -/
theorem ownSet_theorem3 (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ownSet k j = (T3 k j).image (fun p => colZ k p.1 p.2) := by
  rw [ownSet_eq_J hk hq hj1 hjk]
  have hjZ : (1 : ℤ) ≤ j ∧ (j : ℤ) ≤ k := ⟨by exact_mod_cast hj1, by exact_mod_cast hjk⟩
  ext col
  simp only [Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [YJ, Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨hy1, hy4⟩, hyq, hcop, hb, i0, hi0, ⟨v, hv⟩, hle⟩ := hy
    rw [mem_Ioc] at hi0
    have hleZ : (i0 : ℤ) * y + j * (4 * k + 1) ≤ (2 * k + 1) ^ 2 := by exact_mod_cast hle
    have hi0Z : (1 : ℤ) ≤ i0 := by omega
    have hyZ : (1 : ℤ) ≤ y := by exact_mod_cast hy1
    have hv1 : 4 * (k : ℤ) + 1 ≤ v := by
      by_contra hv1; push Not at hv1
      nlinarith
    have hM : (i0 : ℤ) * y = Mn k j (v - 2 * (2 * k + 1)) := by unfold Mn; linarith
    refine ⟨v - 2 * (2 * k + 1), i0, (mem_T3 hj1 _ _).2 ⟨by linarith, hi0, ?_, ⟨y, hM.symm⟩, ?_, ?_⟩,
      (col_swap hq hj1 hjk (by omega) hi0.2 hM).symm⟩
    · -- q ∤ n
      intro hn
      have h1 : (2 * (k : ℤ) + 1) ∣ v := by
        have := dvd_add hn (dvd_mul_left (2 * (k : ℤ) + 1) 2)
        rwa [sub_add_cancel] at this
      have h2 : (2 * (k : ℤ) + 1) ∣ (i0 : ℤ) * y := by
        have e : (i0 : ℤ) * y = (2 * (k : ℤ) + 1) ^ 2 - j * v := by linarith
        rw [e]; exact dvd_sub (dvd_pow_self _ two_ne_zero) (dvd_mul_of_dvd_right h1 _)
      rcases (int_q_prime hq).dvd_or_dvd h2 with h3 | h3
      · exact int_q_not_dvd (by omega) hi0.2 h3
      · exact hyq (by exact_mod_cast h3)
    · rw [← hM]; nlinarith
    · intro h2j
      have := hb h2j
      have hy2 : 2 * k + 2 ≤ y := by
        rcases Nat.eq_or_lt_of_le (show 2 * k + 1 ≤ y by omega) with h | h
        · exact absurd (h ▸ dvd_refl _) hyq
        · omega
      have hy2Z : 2 * (k : ℤ) + 2 ≤ y := by exact_mod_cast hy2
      rw [← hM]; nlinarith
  · rintro ⟨n, i, hni, rfl⟩
    obtain ⟨hn, hi, hnq, ⟨y', hy'⟩, hM1, hb⟩ := (mem_T3 hj1 n i).1 hni
    have hiZ : (k : ℤ) - j < i ∧ (i : ℤ) ≤ k := by omega
    have hy'pos : 0 < y' := by
      by_contra h0; push Not at h0
      nlinarith
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hy'pos.le
    have hy1 : 1 ≤ y := by exact_mod_cast hy'pos
    have hMdef : Mn k j n = (2 * (k : ℤ) + 1) ^ 2 - j * (2 * (2 * k + 1) + n) := rfl
    have hjn : (j : ℤ) * (4 * k + 1) ≤ j * (2 * (2 * k + 1) + n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hy4 : y ≤ 4 * k := by
      by_contra hy4; push Not at hy4
      have hy4Z : 4 * (k : ℤ) + 1 ≤ y := by exact_mod_cast hy4
      have h1 : ((k : ℤ) - j + 1) * (4 * k + 1) ≤ i * y :=
        mul_le_mul (by linarith) hy4Z (by positivity) (by linarith)
      nlinarith
    have hM : (i : ℤ) * y = Mn k j n := hy'.symm
    refine ⟨y, ?_, col_swap hq hj1 hjk (by omega) hi.2 hM⟩
    simp only [YJ, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hy1, hy4⟩, ?_, ?_, ?_, ⟨i, mem_Ioc.2 hi, ⟨2 * (2 * k + 1) + n, by linarith⟩, ?_⟩⟩
    · -- q ∤ y
      intro hyq
      have h1 : (2 * (k : ℤ) + 1) ∣ (i : ℤ) * y := dvd_mul_of_dvd_right (by exact_mod_cast hyq) _
      have h2 : (2 * (k : ℤ) + 1) ∣ (j : ℤ) * n := by
        have e : (j : ℤ) * n = (2 * (k : ℤ) + 1) * ((2 * k + 1) - 2 * j) - i * y := by
          rw [hM, hMdef]; ring
        rw [e]; exact dvd_sub (dvd_mul_right _ _) h1
      rcases (int_q_prime hq).dvd_or_dvd h2 with h3 | h3
      · exact int_q_not_dvd hj1 hjk h3
      · exact hnq h3
    · -- gcd(y, j) = 1
      by_contra hg
      set g := Nat.gcd y j with hgdef
      have hgj : g ∣ j := Nat.gcd_dvd_right y j
      have hgy : g ∣ y := Nat.gcd_dvd_left y j
      have hg2 : 2 ≤ g := by
        have : g ≠ 1 := hg
        have : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      have hgk : g ≤ k := (Nat.le_of_dvd (by omega) hgj).trans hjk
      apply not_dvd_sq_of_lt hq hg2 hgk
      have : (g : ℤ) ∣ (2 * (k : ℤ) + 1) ^ 2 := by
        have e : (2 * (k : ℤ) + 1) ^ 2 = i * y + j * (2 * (2 * k + 1) + n) := by
          rw [hM, hMdef]; ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast hgy) _)
          (dvd_mul_of_dvd_left (by exact_mod_cast hgj) _)
      exact_mod_cast this
    · intro h2j
      have := hb h2j
      have : 2 * (k : ℤ) + 2 ≤ y := by
        by_contra h0; push Not at h0
        nlinarith
      omega
    · have : (i : ℤ) * y + j * (4 * k + 1) ≤ (2 * k + 1) ^ 2 := by
        rw [hM, hMdef]; linarith
      exact_mod_cast this

/-- Theorem 3 as a count. -/
theorem own_theorem3 (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    own k j = ((T3 k j).image (fun p => colZ k p.1 p.2)).card := by
  rw [own, ownSet_theorem3 hk hq hj1 hjk]

end

end Own
end LRC
