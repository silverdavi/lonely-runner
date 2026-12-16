import LRCFamily.OwnGeTwo

/-!
# Conjecture A for one-row deletions of the consecutive roster (Corollary 4.1), and S1-B

**Conjecture A** (`FABLE_CONJ_A.md`): `q = 2k+1` prime, `U` a set of `m < k` units mod `q²`
(distinct up to sign). `F(U)` is the number of signed columns `a ∈ F_q^*/±` all of whose unit
clocks are blocked by some row of `U`. Claim: `F(U) ≤ m - 1`.

Here:
* `BlockedBy`, `deadCols`, `F`, `UnitRoster`, `ConjectureA` : the statement (open in general).
* `delRoster k j c = c · ({1..k} \ {j})`.
* `conjA_delRoster` (**Corollary 4.1 of `OWN_DIVISOR_FORMULA.md`**): for `q = 2k+1 ≥ 5` prime,
  `1 ≤ j ≤ k` and `c` coprime to `q`, `delRoster k j c` is a unit roster of `m = k-1` rows and
  `F ≤ k - 2 = m - 1`.
* `s1b`, `own_k_ge_two_direct` (**Proposition S1-B of `TOY_CONCEPTUAL.md`**): row `k` alone blocks
  the clocks `4k+1, 4k+3, 4k+4`, whose columns are `±1, ±1, ±2`; so `own(k) ≥ 2` for every
  `k ≥ 2` (`2k+1` need not be prime).
-/

open Finset

namespace LRC
namespace Own

/-! ### Statement of Conjecture A -/

/-- Some row of `U` blocks the clock `l / q²` (`q = 2k+1`). -/
def BlockedBy (k : ℕ) (U : Finset ℕ) (l : ℕ) : Prop :=
  ∃ u ∈ U, ¬ GridGood k ((2 * k + 1) ^ 2) l u

instance (k : ℕ) (U : Finset ℕ) (l : ℕ) : Decidable (BlockedBy k U l) := by
  unfold BlockedBy; infer_instance

/-- Real-number form: some `u ∈ U` has `‖u l / q²‖ < 1/(k+1)`. -/
theorem blockedBy_iff_real (k : ℕ) (U : Finset ℕ) (l : ℕ) :
    BlockedBy k U l ↔ ∃ u ∈ U, BlocksReal k (2 * k + 1) u l := by
  unfold BlockedBy
  simp only [blocks_iff_not_gridGood k (2 * k + 1) _ l (by omega)]

/-- Real-number form of `Private`. -/
theorem private_iff_real (k j l : ℕ) :
    Private k (2 * k + 1) j l ↔ BlocksReal k (2 * k + 1) j l ∧
      ∀ i ∈ Icc 1 k, i ≠ j → ¬ BlocksReal k (2 * k + 1) i l := by
  unfold Private
  simp only [blocks_iff_not_gridGood k (2 * k + 1) _ l (by omega), not_not]

/-- Column `a` is dead for `U`: every unit clock `l` in the signed column `a` is blocked. -/
def DeadCol (k : ℕ) (U : Finset ℕ) (a : ℕ) : Prop :=
  ∀ l ∈ Finset.range ((2 * k + 1) ^ 2),
    l % (2 * k + 1) ≠ 0 → cls (2 * k + 1) l = a → BlockedBy k U l

instance (k : ℕ) (U : Finset ℕ) (a : ℕ) : Decidable (DeadCol k U a) := by
  unfold DeadCol; infer_instance

/-- The dead columns of `U`: signed columns `a ∈ [1, k]` in which every unit clock is blocked. -/
def deadCols (k : ℕ) (U : Finset ℕ) : Finset ℕ := (Icc 1 k).filter (DeadCol k U)

/-- `F(U)`: the number of dead columns. -/
def F (k : ℕ) (U : Finset ℕ) : ℕ := (deadCols k U).card

/-- `U` is a set of units mod `q²`, pairwise distinct up to sign. -/
def UnitRoster (k : ℕ) (U : Finset ℕ) : Prop :=
  (∀ u ∈ U, Nat.Coprime u (2 * k + 1)) ∧
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ (2 * (k : ℤ) + 1) ^ 2 ∣ (u : ℤ) - v ∧
      ¬ (2 * (k : ℤ) + 1) ^ 2 ∣ (u : ℤ) + v

/-- **Conjecture A** (statement only; open). -/
def ConjectureA : Prop :=
  ∀ k : ℕ, (2 * k + 1).Prime → ∀ U : Finset ℕ, UnitRoster k U → U.card < k →
    F k U ≤ U.card - 1

/-- The roster `c · ({1..k} \ {j})`. -/
def delRoster (k j c : ℕ) : Finset ℕ := ((Icc 1 k).erase j).image (fun i => c * i)

/-! ### Proof for one-row deletions -/

section
variable {k j c : ℕ}

theorem cls_eq_imp {q a b : ℕ} (hq : 0 < q) (h : cls q a = cls q b) :
    (q : ℤ) ∣ (a : ℤ) - b ∨ (q : ℤ) ∣ (a : ℤ) + b := by
  unfold cls at h
  have ha := Nat.mod_lt a hq
  have hb := Nat.mod_lt b hq
  have : a % q = b % q ∨ a % q + b % q = q := by omega
  rcases this with h1 | h1
  · left
    have : (q : ℤ) ∣ (b : ℤ) - a := (Nat.modEq_iff_dvd).1 h1
    rwa [dvd_sub_comm]
  · right
    have : (a + b) % q = 0 := by rw [Nat.add_mod, h1, Nat.mod_self]
    exact_mod_cast Nat.dvd_of_mod_eq_zero this

theorem cls_mem_Icc {l : ℕ} (hl : l % (2 * k + 1) ≠ 0) : cls (2 * k + 1) l ∈ Icc 1 k := by
  have := Nat.mod_lt l (show 0 < 2 * k + 1 by omega)
  unfold cls; rw [mem_Icc]; omega

theorem card_delRoster (hj : j ∈ Icc 1 k) (hc : 0 < c) : (delRoster k j c).card = k - 1 := by
  unfold delRoster
  rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hc h),
    Finset.card_erase_of_mem hj, Nat.card_Icc]
  omega

theorem pos_of_coprime (hk : 1 ≤ k) (hc : Nat.Coprime c (2 * k + 1)) : 0 < c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; rw [Nat.coprime_zero_left] at hc; omega
  · exact h

theorem unitRoster_delRoster (hq : (2 * k + 1).Prime)
    (hc : Nat.Coprime c (2 * k + 1)) : UnitRoster k (delRoster k j c) := by
  have hcZ : IsCoprime ((2 * (k : ℤ) + 1) ^ 2) (c : ℤ) := by
    have : IsCoprime (((2 * k + 1 : ℕ) : ℤ)) (c : ℤ) := Nat.isCoprime_iff_coprime.2 hc.symm
    push_cast at this
    exact this.pow_left
  have hQ : (4 * (k : ℤ)) < (2 * (k : ℤ) + 1) ^ 2 := by nlinarith
  constructor
  · intro u hu
    simp only [delRoster, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc] at hu
    obtain ⟨i, ⟨-, hi1, hik⟩, rfl⟩ := hu
    exact Nat.Coprime.mul_left hc (coprime_q hq hi1 hik).symm
  · intro u hu v hv huv
    simp only [delRoster, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc] at hu hv
    obtain ⟨i, ⟨-, hi1, hik⟩, rfl⟩ := hu
    obtain ⟨i', ⟨-, hi1', hik'⟩, rfl⟩ := hv
    have hii : i ≠ i' := fun h => huv (by rw [h])
    constructor
    · intro h
      have h1 : (2 * (k : ℤ) + 1) ^ 2 ∣ ((i : ℤ) - i') * c := by
        rw [show ((i : ℤ) - i') * c = ((c * i : ℕ) : ℤ) - ((c * i' : ℕ) : ℤ) by push_cast; ring]
        exact h
      have h2 := hcZ.dvd_of_dvd_mul_right h1
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
      omega
    · intro h
      have h1 : (2 * (k : ℤ) + 1) ^ 2 ∣ ((i : ℤ) + i') * c := by
        rw [show ((i : ℤ) + i') * c = ((c * i : ℕ) : ℤ) + ((c * i' : ℕ) : ℤ) by push_cast; ring]
        exact h
      have h2 := hcZ.dvd_of_dvd_mul_right h1
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
      omega

/-- A clock private to row `j` of `{1..k}` gives, after dividing by the unit `c`, a unit clock
that no row of `c · ({1..k} \ {j})` blocks. -/
theorem alive_clock (hk : 1 ≤ k) (hc : Nat.Coprime c (2 * k + 1)) {l : ℕ}
    (hlu : l % (2 * k + 1) ≠ 0) (hp : Private k (2 * k + 1) j l) :
    ∃ l', l' < (2 * k + 1) ^ 2 ∧ l' % (2 * k + 1) ≠ 0 ∧ ¬ BlockedBy k (delRoster k j c) l' ∧
      (2 * (k : ℤ) + 1) ∣ (c : ℤ) * l' - l := by
  set Q := (2 * k + 1) ^ 2 with hQ
  have hQ1 : 1 < Q := by rw [hQ]; nlinarith
  obtain ⟨c', -, hc'⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hc.pow_right 2) hQ1
  have hmod : c * (c' * l % Q) ≡ l [MOD Q] := by
    have h1 : c * c' ≡ 1 [MOD Q] := by
      rw [Nat.ModEq, hc', Nat.mod_eq_of_lt hQ1]
    calc c * (c' * l % Q) ≡ c * (c' * l) [MOD Q] := (Nat.mod_modEq _ _).mul_left c
      _ = (c * c') * l := by ring
      _ ≡ 1 * l [MOD Q] := h1.mul_right l
      _ = l := one_mul l
  set l' := c' * l % Q with hl'
  have hdQ : ((Q : ℕ) : ℤ) ∣ ((c * l' : ℕ) : ℤ) - (l : ℕ) := by
    have := (Nat.modEq_iff_dvd).1 hmod.symm
    exact this
  have hdq : (2 * (k : ℤ) + 1) ∣ (c : ℤ) * l' - l := by
    have : (2 * (k : ℤ) + 1) ∣ ((Q : ℕ) : ℤ) := by rw [hQ]; push_cast; exact dvd_pow_self _ two_ne_zero
    have := this.trans hdQ
    push_cast at this
    exact this
  refine ⟨l', Nat.mod_lt _ (by omega), ?_, ?_, hdq⟩
  · intro h0
    apply hlu
    have h1 : (2 * (k : ℤ) + 1) ∣ (l' : ℤ) := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h2 : (2 * (k : ℤ) + 1) ∣ (l : ℤ) := by
      have := dvd_sub (dvd_mul_of_dvd_right h1 (c : ℤ)) hdq
      rwa [sub_sub_cancel] at this
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h2)
  · rintro ⟨u, hu, hng⟩
    simp only [delRoster, Finset.mem_image, Finset.mem_erase] at hu
    obtain ⟨i, ⟨hij, hi⟩, rfl⟩ := hu
    apply hng
    have hg := hp.2 i hi hij
    have e : (c * i * l') % Q = (i * l) % Q := by
      have : c * i * l' = i * (c * l') := by ring
      rw [this]; exact hmod.mul_left i
    unfold GridGood at hg ⊢
    rw [e]; exact hg

/-- `F(c · ({1..k} \ {j})) ≤ k - 2`. -/
theorem F_delRoster_le (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj : j ∈ Icc 1 k)
    (hc : Nat.Coprime c (2 * k + 1)) : F k (delRoster k j c) ≤ k - 2 := by
  obtain ⟨hj1, hjk⟩ := mem_Icc.1 hj
  obtain ⟨h1, h2⟩ := one_two_mem_ownSet hk hq hj1 hjk
  simp only [ownSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h1 h2
  obtain ⟨l1, ⟨-, hu1, hp1⟩, hc1⟩ := h1
  obtain ⟨l2, ⟨-, hu2, hp2⟩, hc2⟩ := h2
  obtain ⟨m1, hm1Q, hm1u, hm1b, hd1⟩ := alive_clock (c := c) (by omega) hc hu1 hp1
  obtain ⟨m2, hm2Q, hm2u, hm2b, hd2⟩ := alive_clock (c := c) (by omega) hc hu2 hp2
  set a1 := cls (2 * k + 1) m1 with ha1
  set a2 := cls (2 * k + 1) m2 with ha2
  have hne : a1 ≠ a2 := by
    intro h
    have hcl : cls (2 * k + 1) l1 = cls (2 * k + 1) l2 := by
      rcases cls_eq_imp (by omega) h with h3 | h3
      · apply cls_congr
        have e : (l1 : ℤ) - l2 = (c : ℤ) * ((m1 : ℤ) - m2) - ((c : ℤ) * m1 - l1) +
            ((c : ℤ) * m2 - l2) := by ring
        rw [e]
        refine dvd_add (dvd_sub (dvd_mul_of_dvd_right ?_ _) ?_) ?_ <;>
          first | exact_mod_cast h3 | exact hd1 | exact hd2
      · apply cls_neg (by omega)
        have e : (l1 : ℤ) + l2 = (c : ℤ) * ((m1 : ℤ) + m2) - ((c : ℤ) * m1 - l1) -
            ((c : ℤ) * m2 - l2) := by ring
        rw [e]
        refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right ?_ _) ?_) ?_ <;>
          first | exact_mod_cast h3 | exact hd1 | exact hd2
    rw [hc1, hc2] at hcl
    omega
  have hsub : deadCols k (delRoster k j c) ⊆ ((Icc 1 k).erase a1).erase a2 := by
    intro a ha
    simp only [deadCols, DeadCol, Finset.mem_filter, Finset.mem_range] at ha
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, ha.1⟩⟩
    · rintro rfl; exact hm2b (ha.2 m2 hm2Q hm2u rfl)
    · rintro rfl; exact hm1b (ha.2 m1 hm1Q hm1u rfl)
  have hcard : (((Icc 1 k).erase a1).erase a2).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, cls_mem_Icc hm2u⟩),
      Finset.card_erase_of_mem (cls_mem_Icc hm1u), Nat.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans hcard.le

/-- **Corollary 4.1 of `OWN_DIVISOR_FORMULA.md`: Conjecture A on one-row deletions.**
For every prime `q = 2k+1 ≥ 5`, every row `1 ≤ j ≤ k` and every `c` coprime to `q`, the roster
`U = c · ({1..k} \ {j})` is a set of `m = k - 1 < k` units mod `q²`, distinct up to sign, and
`F(U) ≤ m - 1`. -/
theorem conjA_delRoster (hk : 2 ≤ k) (hq : (2 * k + 1).Prime) (hj : j ∈ Icc 1 k)
    (hc : Nat.Coprime c (2 * k + 1)) :
    UnitRoster k (delRoster k j c) ∧ (delRoster k j c).card < k ∧
      F k (delRoster k j c) ≤ (delRoster k j c).card - 1 := by
  have hcard := card_delRoster hj (pos_of_coprime (by omega) hc)
  refine ⟨unitRoster_delRoster hq hc, by omega, ?_⟩
  rw [hcard]
  exact (F_delRoster_le hk hq hj hc).trans (by omega)

end

/-! ### Proposition S1-B of `TOY_CONCEPTUAL.md` -/

section
variable {k : ℕ}

/-- Row `k` alone blocks the clocks `l ∈ [4k+1, 4k+4]` (real time `l/q² ∈ (1/(k+1), 1/k)`). -/
theorem s1b_private (hk : 2 ≤ k) {l : ℕ} (hl : 4 * k + 1 ≤ l) (hl' : l ≤ 4 * k + 4) :
    Private k (2 * k + 1) k l := by
  have hQ : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := by ring
  have h1 : 4 * (k * k) + k ≤ k * l := by
    have := Nat.mul_le_mul_left k hl; nlinarith
  have h2 : k * l ≤ 4 * (k * k) + 4 * k := by
    have := Nat.mul_le_mul_left k hl'; nlinarith
  constructor
  · rw [gridGood_iff_window, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi hik
    rw [mem_Icc] at hi
    have h3 : (i + 1) * l ≤ k * l := Nat.mul_le_mul_right l (by omega)
    have h4 : (i + 1) * l = i * l + l := by ring
    have h5 : l ≤ i * l := Nat.le_mul_of_pos_left l (by omega)
    rw [gridGood_iff_window, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cls_4k1 (hk : 1 ≤ k) : cls (2 * k + 1) (4 * k + 1) = 1 := by
  unfold cls
  rw [show 4 * k + 1 = 2 * k + (2 * k + 1) * 1 by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem cls_4k3 (hk : 1 ≤ k) : cls (2 * k + 1) (4 * k + 3) = 1 := by
  unfold cls
  rw [show 4 * k + 3 = 1 + (2 * k + 1) * 2 by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem cls_4k4 (hk : 2 ≤ k) : cls (2 * k + 1) (4 * k + 4) = 2 := by
  unfold cls
  rw [show 4 * k + 4 = 2 + (2 * k + 1) * 2 by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Proposition S1-B of `TOY_CONCEPTUAL.md`.** For `k ≥ 2`, row `k` of `{1..k}` alone blocks
the clocks `4k+1`, `4k+3`, `4k+4` (mod `q²`, `q = 2k+1`); they are unit clocks and their signed
columns are `±1`, `±1`, `±2`. (`q` need not be prime.) -/
theorem s1b (hk : 2 ≤ k) :
    (Private k (2 * k + 1) k (4 * k + 1) ∧ Private k (2 * k + 1) k (4 * k + 3) ∧
      Private k (2 * k + 1) k (4 * k + 4)) ∧
    ((4 * k + 1) % (2 * k + 1) ≠ 0 ∧ (4 * k + 3) % (2 * k + 1) ≠ 0 ∧
      (4 * k + 4) % (2 * k + 1) ≠ 0) ∧
    (cls (2 * k + 1) (4 * k + 1) = 1 ∧ cls (2 * k + 1) (4 * k + 3) = 1 ∧
      cls (2 * k + 1) (4 * k + 4) = 2) := by
  refine ⟨⟨s1b_private hk (by omega) (by omega), s1b_private hk (by omega) (by omega),
    s1b_private hk (by omega) (by omega)⟩, ⟨?_, ?_, ?_⟩,
    ⟨cls_4k1 (by omega), cls_4k3 (by omega), cls_4k4 hk⟩⟩
  · rw [show 4 * k + 1 = 2 * k + (2 * k + 1) * 1 by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 4 * k + 3 = 1 + (2 * k + 1) * 2 by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 4 * k + 4 = 2 + (2 * k + 1) * 2 by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega

/-- `own(k) ≥ 2` without divisor counting, for every `k ≥ 2`. -/
theorem own_k_ge_two_direct (hk : 2 ≤ k) : 2 ≤ own k k := by
  obtain ⟨⟨p1, -, p4⟩, ⟨u1, -, u4⟩, ⟨c1, -, c4⟩⟩ := s1b hk
  have hQ : 4 * k + 4 < (2 * k + 1) ^ 2 := by nlinarith
  have : ({1, 2} : Finset ℕ) ⊆ ownSet k k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [ownSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl
    · exact ⟨4 * k + 1, ⟨by omega, u1, p1⟩, c1⟩
    · exact ⟨4 * k + 4, ⟨hQ, u4, p4⟩, c4⟩
  calc 2 = ({1, 2} : Finset ℕ).card := by decide
    _ ≤ own k k := Finset.card_le_card this

end

/-! ### `F({1..k} \ {j}) = k - own(j)` (the case `c = 1` of Corollary 4.1, as an equality) -/

section
variable {k j : ℕ}

/-- Dirichlet on the grid (`OWN_DIVISOR_FORMULA.md` §0): the roster `{1..k}` blocks every clock
`l / q²`. (Strictness uses `q² ≡ 1 (mod k+1)`.) -/
theorem dirichlet_grid (hk : 1 ≤ k) (l : ℕ) :
    ∃ i ∈ Icc 1 k, ¬ GridGood k ((2 * k + 1) ^ 2) l i := by
  obtain ⟨v, hv, hd⟩ := consecutive_tight k hk ((l : ℝ) / ((2 * k + 1) ^ 2 : ℕ))
  refine ⟨v, hv, fun hg => ?_⟩
  have hQpos : 0 < (2 * k + 1) ^ 2 := by positivity
  have h1 := (gridGood_iff hQpos l v).2 hg
  have heq := le_antisymm hd h1
  have e : (v : ℝ) * ((l : ℝ) / ((2 * k + 1) ^ 2 : ℕ)) = ((v * l : ℕ) : ℝ) / ((2 * k + 1) ^ 2 : ℕ) := by
    push_cast; ring
  rw [e, distZ_natCast_div] at heq
  set M := min ((v * l) % (2 * k + 1) ^ 2) ((2 * k + 1) ^ 2 - (v * l) % (2 * k + 1) ^ 2) with hM
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at heq
  have h2 : M * (k + 1) = (2 * k + 1) ^ 2 := by exact_mod_cast heq
  have h3 : (k + 1) ∣ 4 * k * (k + 1) + 1 := ⟨M, by rw [mul_comm (k + 1) M, h2]; ring⟩
  have h4 : (k + 1) ∣ 1 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 h3
  have := Nat.le_of_dvd (by omega) h4
  omega

theorem ownSet_subset_Icc (k j : ℕ) : ownSet k j ⊆ Icc 1 k := by
  intro a ha
  simp only [ownSet, Finset.mem_image, Finset.mem_filter] at ha
  obtain ⟨l, ⟨-, hu, -⟩, rfl⟩ := ha
  exact cls_mem_Icc hu

/-- A column is dead for `{1..k} \ {j}` iff it contains no unit clock private to row `j`. -/
theorem deadCol_iff (hk : 1 ≤ k) (a : ℕ) : DeadCol k (delRoster k j 1) a ↔ a ∉ ownSet k j := by
  have hmem : ∀ u, u ∈ delRoster k j 1 ↔ u ≠ j ∧ u ∈ Icc 1 k := by
    intro u; simp [delRoster]
  constructor
  · intro hdead ha
    simp only [ownSet, Finset.mem_image, Finset.mem_filter] at ha
    obtain ⟨l, ⟨hlQ, hu, hp⟩, rfl⟩ := ha
    obtain ⟨u, hu', hng⟩ := hdead l hlQ hu rfl
    obtain ⟨huj, huI⟩ := (hmem u).1 hu'
    exact hng (hp.2 u huI huj)
  · intro ha l hlQ hu hcl
    by_contra hnb
    apply ha
    simp only [ownSet, Finset.mem_image, Finset.mem_filter]
    refine ⟨l, ⟨hlQ, hu, ?_⟩, hcl⟩
    have hoth : ∀ i ∈ Icc 1 k, i ≠ j → GridGood k ((2 * k + 1) ^ 2) l i := by
      intro i hi hij
      by_contra hg
      exact hnb ⟨i, (hmem i).2 ⟨hij, hi⟩, hg⟩
    obtain ⟨i, hi, hng⟩ := dirichlet_grid hk l
    have hij : i = j := by
      by_contra hij; exact hng (hoth i hi hij)
    exact ⟨hij ▸ hng, hoth⟩

/-- `F({1..k} \ {j}) = k - own(j)`, for every `k ≥ 1` and every `j` (no primality needed). -/
theorem F_delRoster_one (hk : 1 ≤ k) : F k (delRoster k j 1) = k - own k j := by
  have : deadCols k (delRoster k j 1) = Icc 1 k \ ownSet k j := by
    ext a
    simp only [deadCols, Finset.mem_filter, Finset.mem_sdiff, deadCol_iff hk]
  rw [F, this, Finset.card_sdiff_of_subset (ownSet_subset_Icc k j), Nat.card_Icc, own]
  omega

end

/-! ### Kernel-checked instances -/

theorem F_q5_del1 : F 2 (delRoster 2 1 1) = 0 := by decide +kernel
theorem F_q11_del2 : F 5 (delRoster 5 2 1) = 3 := by decide +kernel
theorem F_q11_del2_times3 : F 5 (delRoster 5 2 3) = 3 := by decide +kernel
theorem F_q13_del6_times5 : F 6 (delRoster 6 6 5) = 4 := by decide +kernel

end Own
end LRC
