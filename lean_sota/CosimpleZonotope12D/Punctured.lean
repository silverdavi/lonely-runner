import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith

/-!
# A cosimple lattice zonotope containing no strong lonely runner zonotope

Adapted under MIT from Cinna Davis and OpenAI Codex, Solved Conjectures,
https://github.com/1337isnot1337/solved-conjectures/blob/018a0c0abe4f9dc2893a243a117bd18b4736949a/lean/Conjectures/CosimpleZonotopeContainment.lean
Copyright (c) 2026 Repository contributors. See LICENSE-Davis.txt.

For Blanco, Criado and Santos, Question 1.17 (arXiv:2603.24784v4), this file
reduces the explicit dimension from 36 to 12. The new steps are a sharp
weighted sunflower bound, label separation by intersecting two other triples,
and a different finite configuration and its certificates.

Let B consist of all integral solutions of x²+xy+y² < 9 except (1,-1) and (-1,1).
Take the set S of
14 representatives of the pairs {x, -x} of nonzero points of B, the Gale matrix
A with rows x in S, the lattice
`Λ = ℤ^S / Aℤ²` of rank 12 and its generators `u_x = e_x mod Aℤ²`. In the basis of `Λ`
given by the 12 non-unit rows these generators are `U : Fin 14 → Fin 12 → ℤ`
(`U_dependence_iff` shows that the dependences of `U` are exactly `Aℝ²`).

* `contained_cosimple_eq_up_to_signs`: for every finite list `w` of nonzero vectors of
  `ℤ^12` that spans `ℝ^12` and is cosimple, if some real translate of `Z[w]` lies in
  `Z[U]`, then `w` equals `U` up to signs and order.
* `question_1_17_negative`: `U` is reduced, spanning and cosimple, and no translate of a
  strong lonely runner zonotope with lattice generators lies in `Z[U]`.

The width method gives a label on each nonzero point using five triples
(`three_through`, `sunflower`, `exists_common`). A second label test
(`lab_ne`) permits the vanishing certificate `cert_ok`. The slopes of
differences with few representations are checked by `diff_check` in `no_13`.
Finite geometry checks use kernel reduction.
-/

open Finset

namespace CosimplePunctured

set_option maxHeartbeats 500000
set_option maxRecDepth 7000

abbrev Pt := Fin 29
def O : Pt := 14
def neg (x : Pt) : Pt := x.rev
def c1 : Pt → ℤ := ![-3, -3, -2, -2, -2, -2, -2, -1, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 3, 3]
def c2 : Pt → ℤ := ![1, 2, -1, 0, 1, 2, 3, -2, 3, -2, 2, -1, -1, 0, 0, 0, 1, 1, -2, 2, -3, 2, -3, -2, -1, 0, 1, -2, -1]
def b1 : Pt := 15
def b2 : Pt := 16

def coords : Fin 7 → Fin 7 → Pt :=
  ![![14, 14, 14, 14, 0, 1, 14],
    ![14, 14, 2, 3, 4, 5, 6],
    ![14, 7, 11, 13, 14, 10, 8],
    ![14, 9, 12, 14, 16, 19, 14],
    ![20, 18, 14, 15, 17, 21, 14],
    ![22, 23, 24, 25, 26, 14, 14],
    ![14, 27, 28, 14, 14, 14, 14]]
def atXY (a b : ℤ) : Pt :=
  coords (Fin.ofNat 7 (a + 3).toNat) (Fin.ofNat 7 (b + 3).toNat)

theorem unpack : ∀ p : Pt, atXY (c1 p) (c2 p) = p := by decide +kernel

theorem pt_eq_iff (x y : Pt) : x = y ↔ c1 x = c1 y ∧ c2 x = c2 y := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h, k⟩
    exact (unpack x).symm.trans (by rw [h, k, unpack])

@[simp] theorem neg_neg (x : Pt) : neg (neg x) = x := Fin.rev_rev _

theorem neg_inj {x y : Pt} : neg x = neg y ↔ x = y := by
  constructor
  · intro h; simpa using congrArg neg h
  · rintro rfl; rfl

@[simp] theorem c1_neg : ∀ x : Pt, c1 (neg x) = - c1 x := by decide +kernel
@[simp] theorem c2_neg : ∀ x : Pt, c2 (neg x) = - c2 x := by decide +kernel
@[simp] theorem neg_O : neg O = O := rfl
theorem neg_eq_O {x : Pt} : neg x = O ↔ x = O := by
  constructor
  · intro h; simpa using congrArg neg h
  · rintro rfl; rfl
@[simp] theorem c1_b1 : c1 b1 = 1 := rfl
@[simp] theorem c2_b1 : c2 b1 = 0 := rfl
@[simp] theorem c1_b2 : c1 b2 = 0 := rfl
@[simp] theorem c2_b2 : c2 b2 = 1 := rfl
@[simp] theorem b1_ne_O : b1 ≠ O := by decide
@[simp] theorem b2_ne_O : b2 ≠ O := by decide
@[simp] theorem c1_O : c1 O = 0 := rfl
@[simp] theorem c2_O : c2 O = 0 := rfl
macro "pt_omega" : tactic => `(tactic| (simp only [pt_eq_iff, c1_O, c2_O, c1_neg, c2_neg, ne_eq] at *; omega))

/-! ### The sunflower-type lemma -/

theorem two_common {α : Type*} [Fintype α] [DecidableEq α] (A B : α → ℕ)
    (h1 : ∑ c, min (A c) (B c) = 1) (a b : α) (hab : a ≠ b)
    (ha : 1 ≤ A a ∧ 1 ≤ B a) (hb : 1 ≤ A b ∧ 1 ≤ B b) : False := by
  have hsub : ∑ c ∈ ({a, b} : Finset α), min (A c) (B c) ≤ ∑ c, min (A c) (B c) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hab] at hsub
  have := le_min ha.1 ha.2
  have := le_min hb.1 hb.2
  omega

theorem exists_common_of_overlap {α : Type*} [Fintype α] (A B : α → ℕ)
    (h1 : ∑ c, min (A c) (B c) = 1) : ∃ c, 1 ≤ A c ∧ 1 ≤ B c := by
  by_contra h
  push Not at h
  have : ∑ c, min (A c) (B c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : 1 ≤ A c
    · have := h c hc; omega
    · omega
  omega

theorem card_supp_le {α : Type*} [Fintype α] (A : α → ℕ) :
    (univ.filter (fun c => 1 ≤ A c)).card ≤ ∑ c, A c := by
  calc (univ.filter (fun c => 1 ≤ A c)).card = ∑ c ∈ univ.filter (fun c => 1 ≤ A c), 1 := by simp
    _ ≤ ∑ c ∈ univ.filter (fun c => 1 ≤ A c), A c :=
        Finset.sum_le_sum (fun c hc => (mem_filter.1 hc).2)
    _ ≤ ∑ c, A c := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A zero-sum multiset of size three containing three distinct symbols
has exactly their three weights. -/
theorem three_weights {α : Type*} [Fintype α] [DecidableEq α] (C : α → ℕ) (f : α → ℝ)
    (h3 : ∑ a, C a = 3) (hw : ∑ a, (C a : ℝ) * f a = 0)
    {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : 1 ≤ C a) (hb : 1 ≤ C b) (hc : 1 ≤ C c) :
    f a + f b + f c = 0 := by
  let D : α → ℕ := fun i =>
    (if a = i then 1 else 0) + (if b = i then 1 else 0) + (if c = i then 1 else 0)
  have hle : ∀ i ∈ univ, D i ≤ C i := by
    intro i _
    unfold D
    split_ifs <;> subst_vars <;> first | omega | contradiction
  have heq : C = D := by
    funext i
    symm
    by_contra hne
    have hlt := Finset.sum_lt_sum hle
      ⟨i, mem_univ i, lt_of_le_of_ne (hle i (mem_univ _)) hne⟩
    simp [D, sum_add_distrib, h3] at hlt
  rw [heq] at hw
  simpa [D, add_mul, sum_add_distrib, ite_mul] using hw

/-- In a linear intersecting family of triples, a symbol occurring
in three triples can be omitted by at most one row when the weights are
injective and every row has sum zero. -/
theorem three_through {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]
    (s : Finset ι) (C : ι → α → ℕ)
    (h3 : ∀ i ∈ s, ∑ a, C i a = 3)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ a, min (C i a) (C j a) = 1)
    (f : α → ℝ) (fi : Function.Injective f)
    (hw : ∀ i ∈ s, ∑ a, (C i a : ℝ) * f a = 0)
    (hs : 5 ≤ s.card)
    (a : α) (ha : (s.filter (fun i => 1 ≤ C i a)).card ≤ 3) :
    (s.filter (fun i => 1 ≤ C i a)).card ≤ 2 := by
  let G := s.filter (fun i => 1 ≤ C i a)
  by_contra h
  have hG : G.card = 3 := by unfold G; omega
  have hm : 1 < (s \ G).card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hm
  simp only [G,mem_sdiff,mem_filter] at hi hj
  have hia : ¬ 1 ≤ C i a := fun e => hi.2 ⟨hi.1,e⟩
  have hja : ¬ 1 ≤ C j a := fun e => hj.2 ⟨hj.1,e⟩
  obtain ⟨b, hib, hjb⟩ := exists_common_of_overlap _ _ (h1 i hi.1 j hj.1 hij)
  have hab : a ≠ b := by intro e; subst b; contradiction
  let T := G.filter (fun t => 1 ≤ C t b)
  have ht : T.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro k hk l hl
    simp only [T,G,mem_filter] at hk hl
    by_contra hkl
    exact two_common _ _ (h1 k hk.1.1 l hl.1.1 hkl) a b hab
      ⟨hk.1.2,hl.1.2⟩ ⟨hk.2,hl.2⟩
  have hm2 : 1 < (G \ T).card := by
    unfold T at ht
    rw [card_sdiff_of_subset (filter_subset _ _)]
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.1 hm2
  simp only [T,mem_sdiff,mem_filter] at hk hl
  have hkb : ¬ 1 ≤ C k b := fun e => hk.2 ⟨hk.1,e⟩
  have hlb : ¬ 1 ≤ C l b := fun e => hl.2 ⟨hl.1,e⟩
  obtain ⟨hks,hka⟩ := mem_filter.mp hk.1
  obtain ⟨hls,hla⟩ := mem_filter.mp hl.1
  obtain ⟨u, hiu, hku⟩ := exists_common_of_overlap _ _
    (h1 i hi.1 k hks (by intro e; subst k; contradiction))
  obtain ⟨v, hjv, hkv⟩ := exists_common_of_overlap _ _
    (h1 j hj.1 k hks (by intro e; subst k; contradiction))
  obtain ⟨p, hip, hlp⟩ := exists_common_of_overlap _ _
    (h1 i hi.1 l hls (by intro e; subst l; contradiction))
  obtain ⟨q, hjq, hlq⟩ := exists_common_of_overlap _ _
    (h1 j hj.1 l hls (by intro e; subst l; contradiction))
  have hau : a ≠ u := by rintro rfl; contradiction
  have hav : a ≠ v := by rintro rfl; contradiction
  have hap : a ≠ p := by rintro rfl; contradiction
  have haq : a ≠ q := by rintro rfl; contradiction
  have hbu : b ≠ u := by rintro rfl; contradiction
  have hbv : b ≠ v := by rintro rfl; contradiction
  have hbp : b ≠ p := by rintro rfl; contradiction
  have hbq : b ≠ q := by rintro rfl; contradiction
  have huv : u ≠ v := by
    rintro rfl
    exact two_common _ _ (h1 i hi.1 j hj.1 hij) b u hbu ⟨hib,hjb⟩ ⟨hiu,hjv⟩
  have hpq : p ≠ q := by
    rintro rfl
    exact two_common _ _ (h1 i hi.1 j hj.1 hij) b p hbp ⟨hib,hjb⟩ ⟨hip,hjq⟩
  have hup : u ≠ p := by
    rintro rfl
    exact two_common _ _ (h1 k hks l hls hkl) a u hau ⟨hka,hla⟩ ⟨hku,hlp⟩
  have hvq : v ≠ q := by
    rintro rfl
    exact two_common _ _ (h1 k hks l hls hkl) a v hav ⟨hka,hla⟩ ⟨hkv,hlq⟩
  have ei := three_weights _ f (h3 i hi.1) (hw i hi.1) hbu hbp hup hib hiu hip
  have ej := three_weights _ f (h3 j hj.1) (hw j hj.1) hbv hbq hvq hjb hjv hjq
  have ek := three_weights _ f (h3 k hks) (hw k hks) hau hav huv hka hku hkv
  have el := three_weights _ f (h3 l hls) (hw l hls) hap haq hpq hla hlp hlq
  exact hab (fi (by linarith only [ei,ej,ek,el]))

/-- Five zero-sum three-element multisets with injective weights,
meeting pairwise in exactly one element, have a common element. -/

theorem sunflower {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]
    (s : Finset ι) (C : ι → α → ℕ)
    (h3 : ∀ i ∈ s, ∑ a, C i a = 3)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ a, min (C i a) (C j a) = 1)
    (f : α → ℝ) (fi : Function.Injective f)
    (hw : ∀ i ∈ s, ∑ a, (C i a : ℝ) * f a = 0)
    (hs : 5 ≤ s.card) : ∃ a, ∀ i ∈ s, 1 ≤ C i a := by
  by_contra hno
  push Not at hno
  have hA : ∀ a, (s.filter (fun i => 1 ≤ C i a)).card ≤ 3 := by
    intro a
    obtain ⟨N, hN, hNa⟩ := hno a
    calc (s.filter (fun i => 1 ≤ C i a)).card
        ≤ (univ.filter (fun c => 1 ≤ C N c)).card := by
          apply Finset.card_le_card_of_forall_subsingleton (fun i c => 1 ≤ C i c)
          · intro i hi
            rw [mem_filter] at hi
            have hne : i ≠ N := by rintro rfl; omega
            obtain ⟨c, hc1, hc2⟩ := exists_common_of_overlap _ _ (h1 i hi.1 N hN hne)
            exact ⟨c, by simp [hc2], hc1⟩
          · intro c hc i hi j hj
            simp only [Set.mem_ofPred_eq, mem_filter] at hi hj hc
            by_contra hij
            have hac : a ≠ c := by rintro rfl; omega
            exact two_common _ _ (h1 i hi.1.1 j hj.1.1 hij) a c hac ⟨hi.1.2, hj.1.2⟩
              ⟨hi.2, hj.2⟩
      _ ≤ ∑ c, C N c := card_supp_le _
      _ = 3 := h3 N hN
  obtain ⟨M, hM⟩ : s.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hcover : s ⊆ insert M ((univ.filter (fun c => 1 ≤ C M c)).biUnion
      (fun a => (s.filter (fun i => 1 ≤ C i a)).erase M)) := by
    intro i hi
    by_cases hiM : i = M
    · simp [hiM]
    · obtain ⟨c, hc1, hc2⟩ := exists_common_of_overlap _ _ (h1 i hi M hM hiM)
      apply mem_insert_of_mem
      rw [mem_biUnion]
      exact ⟨c, by simp [hc2], by simp [hiM, hi, hc1]⟩
  have hb : ∀ a ∈ univ.filter (fun c => 1 ≤ C M c),
      ((s.filter (fun i => 1 ≤ C i a)).erase M).card ≤ 1 := by
    intro a ha
    have hMa : M ∈ s.filter (fun i => 1 ≤ C i a) := by
      simp only [mem_filter, mem_univ, true_and] at ha
      simp [hM, ha]
    rw [card_erase_of_mem hMa]
    have := three_through s C h3 h1 f fi hw hs a (hA a)
    omega
  have := card_le_card hcover
  have h2 := card_insert_le M ((univ.filter (fun c => 1 ≤ C M c)).biUnion
      (fun a => (s.filter (fun i => 1 ≤ C i a)).erase M))
  have h4 := card_biUnion_le (s := univ.filter (fun c => 1 ≤ C M c))
      (t := fun a => (s.filter (fun i => 1 ≤ C i a)).erase M)
  have h5 := Finset.sum_le_card_nsmul _ _ 1 hb
  have h6 := card_supp_le (C M)
  rw [h3 M hM] at h6
  simp only [smul_eq_mul] at h5
  omega

/-- A common element of a family with two distinct members is unique. -/
theorem common_unique {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (C : ι → α → ℕ)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ a, min (C i a) (C j a) = 1)
    (hs : 2 ≤ s.card) (a b : α) (ha : ∀ i ∈ s, 1 ≤ C i a) (hb : ∀ i ∈ s, 1 ≤ C i b) :
    a = b := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
  by_contra hab
  exact two_common _ _ (h1 i hi j hj hij) a b hab ⟨ha i hi, ha j hj⟩ ⟨hb i hi, hb j hj⟩

/-! ### Signed units and multiplicities -/

theorem absc (a : ℤ) : (|a| = a ∧ 0 ≤ a) ∨ (|a| = -a ∧ a < 0) := by
  rcases le_or_gt 0 a with h | h
  · exact Or.inl ⟨abs_of_nonneg h, h⟩
  · exact Or.inr ⟨abs_of_neg h, h⟩

/-- Multiplicity of the signed unit `a = (j, b)` (sign `+` when `b = true`) in the
integer vector `v`, viewed as a multiset of signed units. -/
def cnt {m : ℕ} (v : Fin m → ℤ) (a : Fin m × Bool) : ℕ :=
  if a.2 then (v a.1).toNat else (-v a.1).toNat

def flip {m : ℕ} (a : Fin m × Bool) : Fin m × Bool := (a.1, !a.2)

theorem cnt_neg {m : ℕ} (v : Fin m → ℤ) (a : Fin m × Bool) : cnt (-v) a = cnt v (flip a) := by
  rcases a with ⟨j, b⟩
  cases b <;> simp [cnt, flip]

theorem sum_cnt {m : ℕ} (v : Fin m → ℤ) : ((∑ a, cnt v a : ℕ) : ℤ) = ∑ j, |v j| := by
  rw [Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool, cnt, Bool.false_eq_true, ↓reduceIte]
  rcases absc (v j) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem overlap_formula {m : ℕ} (v v' : Fin m → ℤ) :
    2 * ((∑ a, min (cnt v a) (cnt v' a) : ℕ) : ℤ) + ∑ j, |v j - v' j|
      = ∑ j, |v j| + ∑ j, |v' j| := by
  rw [Fintype.sum_prod_type]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool, cnt, Bool.false_eq_true, ↓reduceIte]
  rcases absc (v j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases absc (v' j) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases absc (v j - v' j) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> omega

theorem parity {m : ℕ} (v v' : Fin m → ℤ) :
    2 ∣ ∑ j, |v j - v' j| - ∑ j, |v j| - ∑ j, |v' j| := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rcases absc (v j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases absc (v' j) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases absc (v j - v' j) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> omega

/-- The signed unit vector `± e_j` for `a = (j, b)`. -/
def uv {m : ℕ} (a : Fin m × Bool) : Fin m → ℤ :=
  fun j => if a.1 = j then (if a.2 then 1 else -1) else 0

theorem uv_flip {m : ℕ} (a : Fin m × Bool) : uv (flip a) = - uv a := by
  rcases a with ⟨j, b⟩
  funext k
  cases b <;> by_cases h : j = k <;> simp [uv, flip, h]

theorem cnt_sub {m : ℕ} (v : Fin m → ℤ) (j : Fin m) :
    v j = (cnt v (j, true) : ℤ) - cnt v (j, false) := by
  simp only [cnt, Bool.false_eq_true, ↓reduceIte]
  omega

theorem uv_apply_eq {m : ℕ} (a : Fin m × Bool) (j : Fin m) :
    uv a j = (if a = (j, true) then 1 else 0) - (if a = (j, false) then 1 else 0) := by
  rcases a with ⟨k, b⟩
  cases b <;> by_cases h : k = j <;> simp [uv, h]

/-! ### Zero-sum triples of nonzero points -/

/-- `tv x y z`: the three nonzero points `x, y, z` sum to zero. -/
def tv (x y z : Pt) : Prop :=
  x ≠ O ∧ y ≠ O ∧ z ≠ O ∧ c1 x + c1 y + c1 z = 0 ∧ c2 x + c2 y + c2 z = 0

instance (x y z : Pt) : Decidable (tv x y z) := by unfold tv; infer_instance
def third (x y : Pt) : Pt := atXY (-c1 x - c1 y) (-c2 x - c2 y)
def lexle (y z : Pt) : Prop := y ≤ z
instance (y z : Pt) : Decidable (lexle y z) := by unfold lexle; infer_instance

/-- The unordered zero-sum triples through `x`, indexed by their lexicographically
smaller remaining point. -/
def fam (x : Pt) : Finset Pt := univ.filter (fun y => tv x y (third x y) ∧ lexle y (third x y))

theorem fam_card : ∀ x : Pt, x ≠ O → 5 ≤ (fam x).card := by decide +kernel

theorem tv_swap12 {x y z : Pt} (h : tv x y z) : tv y x z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; exact ⟨h2, h1, h3, by omega, by omega⟩
theorem tv_swap23 {x y z : Pt} (h : tv x y z) : tv x z y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; exact ⟨h1, h3, h2, by omega, by omega⟩
theorem tv_neg {x y z : Pt} (h : tv x y z) : tv (neg x) (neg y) (neg z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun e => h1 (neg_eq_O.1 e), fun e => h2 (neg_eq_O.1 e), fun e => h3 (neg_eq_O.1 e),
    ?_, ?_⟩ <;> simp only [c1_neg, c2_neg] <;> omega
theorem tv_third {x y z : Pt} (h : tv x y z) : z = third x y := by
  obtain ⟨_, _, _, h4, h5⟩ := h
  have h1 : -c1 x - c1 y = c1 z := by omega
  have h2 : -c2 x - c2 y = c2 z := by omega
  rw [third, h1, h2, unpack]

theorem lexle_total (y z : Pt) : lexle y z ∨ lexle z y := le_total _ _
theorem lexle_antisymm {y z : Pt} (h : lexle y z) (h' : lexle z y) : y = z := le_antisymm h h'

/-! ### The abstract width model

`Model m` packages what Section 1 of the proof extracts from the containment:
an additive map `Φ` sending a formal integer combination of signed points to
the values of the corresponding integral functional on the `m` generators of the
candidate, the containment width bound, and the lower bound coming from the
spanning and cosimplicity hypotheses. -/

def dlt (x : Pt) : Pt → ℤ := fun p => if p = x then 1 else 0

/-- A combination of points whose weighted coordinate sums vanish. -/
def Bal (g : Pt → ℤ) : Prop := ∑ p, g p * c1 p = 0 ∧ ∑ p, g p * c2 p = 0

structure Model (m : ℕ) where
  Φ : (Pt → ℤ) →+ (Fin m → ℤ)
  odd : ∀ g : Pt → ℤ, Φ (fun p => g (neg p)) = - Φ g
  upper : ∀ g, Bal g → ∑ j, |Φ g j| ≤ ∑ p, |g p|
  lower : ∀ g, Bal g → (∃ p, g p ≠ g (neg p)) → 3 ≤ ∑ j, |Φ g j|
  weights : ∃ f : Fin m × Bool → ℝ, Function.Injective f ∧
    ∀ g, ∑ a, (cnt (Φ g) a : ℝ) * f a = 0

theorem sum_dlt_mul (x : Pt) (f : Pt → ℤ) : ∑ p, dlt x p * f p = f x := by
  simp [dlt]

theorem dlt_nonneg (x p : Pt) : 0 ≤ dlt x p := by
  unfold dlt; split_ifs <;> norm_num

theorem sum_dlt (x : Pt) : ∑ p, dlt x p = 1 := by
  simp [dlt]

theorem bal_triple {x y z : Pt} (h : tv x y z) : Bal (dlt x + dlt y + dlt z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Bal
  simp only [Pi.add_apply, add_mul, sum_add_distrib, sum_dlt_mul]
  exact ⟨h4,h5⟩

theorem dlt_comp_neg (x : Pt) : (fun p => dlt x (neg p)) = dlt (neg x) := by
  funext p
  simp only [dlt]
  have : neg p = x ↔ p = neg x := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp [this]

section Combinatorics

variable {m : ℕ} (M : Model m)

def vT (x y z : Pt) : Fin m → ℤ := M.Φ (dlt x + dlt y + dlt z)

theorem Φ_dlt_neg (x : Pt) : M.Φ (dlt (neg x)) = - M.Φ (dlt x) := by
  rw [← dlt_comp_neg, M.odd]

theorem vT_neg (x y z : Pt) : vT M (neg x) (neg y) (neg z) = - vT M x y z := by
  simp only [vT, map_add, Φ_dlt_neg]; abel

theorem vT_perm12 (x y z : Pt) : vT M x y z = vT M y x z := by
  unfold vT; rw [add_comm (dlt x)]

theorem vT_perm23 (x y z : Pt) : vT M x y z = vT M x z y := by
  unfold vT; rw [add_assoc, add_comm (dlt y), ← add_assoc]

theorem norm_vT {x y z : Pt} (h : tv x y z) : ∑ j, |vT M x y z j| = 3 := by
  apply le_antisymm
  · calc _ ≤ ∑ p, |(dlt x + dlt y + dlt z) p| := M.upper _ (bal_triple h)
      _ = ∑ p, (dlt x + dlt y + dlt z) p := by
          apply Finset.sum_congr rfl; intro p _
          apply abs_of_nonneg
          simp only [Pi.add_apply]
          have := dlt_nonneg x p; have := dlt_nonneg y p; have := dlt_nonneg z p
          omega
      _ = 3 := by simp only [Pi.add_apply, sum_add_distrib, sum_dlt]; norm_num
  · apply M.lower _ (bal_triple h)
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨x, ?_⟩
    have e1 : neg x ≠ x := by pt_omega
    have e2 : neg x ≠ y := by pt_omega
    have e3 : neg x ≠ z := by pt_omega
    have hz : (dlt x + dlt y + dlt z) (neg x) = 0 := by simp [dlt, e1, e2, e3]
    have hp : 1 ≤ (dlt x + dlt y + dlt z) x := by
      show 1 ≤ dlt x x + dlt y x + dlt z x
      have : dlt x x = 1 := by simp [dlt]
      linarith [dlt_nonneg y x, dlt_nonneg z x]
    omega

theorem cnt_sum_vT {x y z : Pt} (h : tv x y z) : ∑ a, cnt (vT M x y z) a = 3 := by
  have := sum_cnt (vT M x y z)
  rw [norm_vT M h] at this
  exact_mod_cast this

theorem diff_norm {x y z y' z' : Pt} (h : tv x y z) (h' : tv x y' z')
    (hd : ¬((y = y' ∧ z = z') ∨ (y = z' ∧ z = y'))) :
    ∑ j, |vT M x y z j - vT M x y' z' j| = 4 := by
  have e1 : neg y ≠ y := by obtain ⟨h1, h2, h3, h4, h5⟩ := h; clear hd; pt_omega
  have e2 : neg y ≠ z := by obtain ⟨h1, h2, h3, h4, h5⟩ := h; clear hd; pt_omega
  have hyy' : y ≠ y' := by
    intro e; subst e; apply hd; left; refine ⟨rfl, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨h1', h2', h3', h4', h5'⟩ := h'; clear hd; pt_omega
  have hyz' : y ≠ z' := by
    intro e; subst e; apply hd; right; refine ⟨rfl, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨h1', h2', h3', h4', h5'⟩ := h'; clear hd; pt_omega
  have hsub : vT M x y z - vT M x y' z' = M.Φ (dlt y + dlt z - (dlt y' + dlt z')) := by
    unfold vT; rw [← map_sub]; congr 1; abel
  have hj : ∀ j, vT M x y z j - vT M x y' z' j = M.Φ (dlt y + dlt z - (dlt y' + dlt z')) j :=
    fun j => by rw [← Pi.sub_apply, hsub]
  simp_rw [hj]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have hbal : Bal (dlt y + dlt z - (dlt y' + dlt z')) := by
    unfold Bal
    simp only [Pi.add_apply, Pi.sub_apply, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
      sum_dlt_mul]
    constructor <;> omega
  have hup : ∑ j, |M.Φ (dlt y + dlt z - (dlt y' + dlt z')) j| ≤ 4 := by
    have := M.upper _ hbal
    calc _ ≤ _ := this
      _ ≤ ∑ p, (dlt y p + dlt z p + dlt y' p + dlt z' p) := by
          apply Finset.sum_le_sum; intro p _
          simp only [Pi.add_apply, Pi.sub_apply]
          have := dlt_nonneg y p; have := dlt_nonneg z p
          have := dlt_nonneg y' p; have := dlt_nonneg z' p
          rcases absc (dlt y p + dlt z p - (dlt y' p + dlt z' p)) with ⟨e, _⟩ | ⟨e, _⟩ <;>
            rw [e] <;> omega
      _ = 4 := by simp only [sum_add_distrib, sum_dlt]; norm_num
  have hlow : 3 ≤ ∑ j, |M.Φ (dlt y + dlt z - (dlt y' + dlt z')) j| := by
    apply M.lower _ hbal ⟨y, ?_⟩
    have hp : 1 ≤ (dlt y + dlt z - (dlt y' + dlt z')) y := by
      simp only [Pi.add_apply, Pi.sub_apply, dlt, ↓reduceIte, hyy', hyz']
      split_ifs <;> omega
    have hn : (dlt y + dlt z - (dlt y' + dlt z')) (neg y) ≤ 0 := by
      simp only [Pi.add_apply, Pi.sub_apply, dlt, e1, e2, ↓reduceIte]
      split_ifs <;> omega
    omega
  have hpar := parity (vT M x y z) (vT M x y' z')
  rw [norm_vT M ⟨h1, h2, h3, h4, h5⟩, norm_vT M ⟨h1', h2', h3', h4', h5'⟩] at hpar
  simp_rw [hj] at hpar
  omega

theorem overlap_one {x y z y' z' : Pt} (h : tv x y z) (h' : tv x y' z')
    (hd : ¬((y = y' ∧ z = z') ∨ (y = z' ∧ z = y'))) :
    ∑ a, min (cnt (vT M x y z) a) (cnt (vT M x y' z') a) = 1 := by
  have := overlap_formula (vT M x y z) (vT M x y' z')
  rw [norm_vT M h, norm_vT M h', diff_norm M h h' hd] at this
  have : ((∑ a, min (cnt (vT M x y z) a) (cnt (vT M x y' z') a) : ℕ) : ℤ) = 1 := by omega
  exact_mod_cast this

theorem fam_overlap (x : Pt) : ∀ y ∈ fam x, ∀ y' ∈ fam x, y ≠ y' →
    ∑ a, min (cnt (vT M x y (third x y)) a) (cnt (vT M x y' (third x y')) a) = 1 := by
  intro y hy y' hy' hne
  simp only [fam, mem_filter, mem_univ, true_and] at hy hy'
  apply overlap_one M hy.1 hy'.1
  rintro (⟨e, _⟩ | ⟨e1, e2⟩)
  · exact hne e
  · apply hne
    have h1 := hy.2; have h2 := hy'.2
    rw [← e1] at h2; rw [← e2] at h2
    have := lexle_antisymm h1 h2
    rw [← e2, ← this]

/-- The signed unit common to every image of a triple through `x`. -/
def common (x : Pt) (a : Fin m × Bool) : Prop := ∀ y ∈ fam x, 1 ≤ cnt (vT M x y (third x y)) a

theorem exists_common {x : Pt} (hx : x ≠ O) : ∃ a, common M x a := by
  obtain ⟨f,fi,hw⟩ := M.weights
  exact sunflower (fam x) (fun y => cnt (vT M x y (third x y)))
    (fun y hy => cnt_sum_vT M (by simp only [fam, mem_filter] at hy; exact hy.2.1))
    (fam_overlap M x) f fi (fun _ _ => hw _) (fam_card x hx)

variable [NeZero m]

noncomputable def lab (x : Pt) : Fin m × Bool := Classical.epsilon (common M x)

theorem lab_common {x : Pt} (hx : x ≠ O) : common M x (lab M x) :=
  Classical.epsilon_spec (exists_common M hx)

theorem eq_lab_of_common {x : Pt} (hx : x ≠ O) {a : Fin m × Bool} (ha : common M x a) :
    a = lab M x :=
  common_unique (fam x) (fun y => cnt (vT M x y (third x y))) (fam_overlap M x)
    (le_trans (by norm_num) (fam_card x hx)) a (lab M x) ha (lab_common M hx)

theorem lab_mem {x y z : Pt} (h : tv x y z) : 1 ≤ cnt (vT M x y z) (lab M x) := by
  have hz := tv_third h
  rcases lexle_total y (third x y) with hl | hl
  · subst hz
    exact lab_common M h.1 y (by simp [fam, h, hl])
  · have h' : tv x z y := tv_swap23 h
    have hy := tv_third h'
    have hmem : z ∈ fam x := by
      simp only [fam, mem_filter, mem_univ, true_and]
      rw [← hy, hz]; exact ⟨hz ▸ h', hl⟩
    have := lab_common M h.1 z hmem
    rw [← hy, ← vT_perm23] at this
    exact this

theorem lab_neg {x : Pt} (hx : x ≠ O) : lab M (neg x) = flip (lab M x) := by
  symm
  apply eq_lab_of_common M (fun e => hx (neg_eq_O.1 e))
  intro y hy
  simp only [fam, mem_filter, mem_univ, true_and] at hy
  have h2 : tv x (neg y) (neg (third (neg x) y)) := by simpa using tv_neg hy.1
  have := lab_mem M h2
  have e : vT M x (neg y) (neg (third (neg x) y)) = - vT M (neg x) y (third (neg x) y) := by
    rw [← vT_neg]; simp
  rw [e, cnt_neg] at this
  exact this

/-- For distinct nonzero points, `nearPt x y` says their difference lies in B. -/
def nearPt (x y : Pt) : Prop := tv x (neg y) (third x (neg y))

instance (x y : Pt) : Decidable (nearPt x y) := by unfold nearPt; infer_instance

theorem nearPt_ne {x y : Pt} (hy : y ≠ O) (hc : nearPt x y) :
    lab M x ≠ lab M y := by
  let z := third x (neg y)
  have htv : tv x (neg y) z := hc
  have h1 := lab_mem M htv
  have h2 := lab_mem M (tv_swap12 htv)
  rw [← vT_perm12, lab_neg M hy] at h2
  intro heq
  rw [heq] at h1
  revert h1 h2
  generalize vT M x (neg y) z = v
  rcases lab M y with ⟨j, b⟩
  cases b <;> simp [cnt, flip] <;> omega

/-- Two triples through a common anchor also separate labels, provided
one of the tested points is already separated from the anchor. -/
def close (x y : Pt) : Prop :=
  nearPt x y ∨ ∃ u : Pt, tv u x (third u x) ∧ tv u y (third u y) ∧
      x ≠ third u y ∧ (nearPt u x ∨ nearPt u y)

instance (x y : Pt) : Decidable (close x y) := by unfold close; infer_instance

theorem lab_ne {x y : Pt} (hx : x ≠ O) (hy : y ≠ O) (hxy : x ≠ y) (hc : close x y) :
    lab M x ≠ lab M y := by
  rcases hc with h | ⟨u, h, h', hsep, huu⟩
  · exact nearPt_ne M hy h
  intro heq
  have hux : lab M u ≠ lab M x := by
    rcases huu with hux | huy
    · exact nearPt_ne M hx hux
    · rw [heq]
      exact nearPt_ne M hy huy
  have hdiff : ¬ ((x = y ∧ third u x = third u y) ∨ (x = third u y ∧ third u x = y)) := by
    rintro (h1 | h1)
    · exact hxy h1.1
    · exact hsep h1.1
  apply two_common _ _ (overlap_one M h h' hdiff) _ _ hux ⟨lab_mem M h,lab_mem M h'⟩
  constructor
  · rw [vT_perm12]; exact lab_mem M (tv_swap12 h)
  · rw [heq,vT_perm12]; exact lab_mem M (tv_swap12 h')

theorem vT_eq_uv {x y z : Pt} (h : tv x y z) (hxy : lab M x ≠ lab M y)
    (hxz : lab M x ≠ lab M z) (hyz : lab M y ≠ lab M z) :
    vT M x y z = uv (lab M x) + uv (lab M y) + uv (lab M z) := by
  set v := vT M x y z with hv
  let I : Fin m × Bool → ℕ := fun a => (if lab M x = a then 1 else 0) +
    (if lab M y = a then 1 else 0) + (if lab M z = a then 1 else 0)
  have hx1 := lab_mem M h
  have hy1 : 1 ≤ cnt v (lab M y) := by rw [hv, vT_perm12]; exact lab_mem M (tv_swap12 h)
  have hz1 : 1 ≤ cnt v (lab M z) := by
    rw [hv, vT_perm23, vT_perm12]; exact lab_mem M (tv_swap12 (tv_swap23 h))
  have hle : ∀ a, I a ≤ cnt v a := by
    intro a
    simp only [I]
    by_cases ha : lab M x = a
    · subst ha; simp [Ne.symm hxy, Ne.symm hxz]; exact hx1
    by_cases hb : lab M y = a
    · subst hb; simp [Ne.symm hyz, ha]; exact hy1
    by_cases hc : lab M z = a
    · subst hc; simp [ha, hb]; exact hz1
    simp [ha, hb, hc]
  have hsumI : ∑ a, I a = 3 := by
    simp only [I, sum_add_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  have hsumc : ∑ a, cnt v a = 3 := cnt_sum_vT M h
  have heq : ∀ a, I a = cnt v a := fun a =>
    (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 (by omega) a (mem_univ _)
  funext j
  rw [cnt_sub v j, ← heq, ← heq]
  simp only [I, Pi.add_apply, uv_apply_eq]
  push_cast
  ring

end Combinatorics

/-! ### Section 2: the assignment determines all widths -/

section Vanishing

variable {m : ℕ} (M : Model m) [NeZero m]

/-- The label vector of a point, with value `0` at the origin. -/
noncomputable def uvO (x : Pt) : Fin m → ℤ := if x = O then 0 else uv (lab M x)

/-- The combination `r_x = e_x - x₁ e_{b₁} - x₂ e_{b₂}` of the proof. -/
def gx (x : Pt) : Pt → ℤ := dlt x - c1 x • dlt b1 - c2 x • dlt b2

/-- `F(x) = (Φ - P)(r_x)`. -/
noncomputable def F (x : Pt) : Fin m → ℤ :=
  M.Φ (gx x) - uvO M x + c1 x • uvO M b1 + c2 x • uvO M b2

theorem uvO_neg (x : Pt) : uvO M (neg x) = - uvO M x := by
  unfold uvO
  by_cases hx : x = O
  · subst hx; simp
  · have hx' : neg x ≠ O := fun e => hx (neg_eq_O.1 e)
    simp only [hx', hx, ↓reduceIte, lab_neg M hx, uv_flip]

omit [NeZero m] in
theorem Φ_gx_neg (x : Pt) : M.Φ (gx (neg x)) = - M.Φ (gx x) := by
  have e : gx (neg x) = dlt (neg x) + c1 x • dlt b1 + c2 x • dlt b2 := by
    funext p; simp only [gx, c1_neg, c2_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [e, map_add, map_add, map_zsmul, map_zsmul, Φ_dlt_neg]
  simp only [gx, map_sub, map_zsmul]; abel

theorem F_neg (x : Pt) : F M (neg x) = - F M x := by
  simp only [F, Φ_gx_neg, uvO_neg, c1_neg, c2_neg, neg_smul]; abel

theorem F_b1 : F M b1 = 0 := by
  simp [F, gx]

theorem F_b2 : F M b2 = 0 := by
  simp [F, gx]

theorem F_O : F M O = 0 := by
  have h0 : M.Φ (dlt O) = 0 := by
    have := Φ_dlt_neg M O
    rw [neg_O] at this
    funext j
    have := congrFun this j
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]; omega
  simp [F, gx, uvO, h0]

theorem F_step {x y z : Pt} (h : tv y z (neg x)) (hyz : lab M y ≠ lab M z)
    (hyx : lab M y ≠ lab M (neg x)) (hzx : lab M z ≠ lab M (neg x))
    (hy : F M y = 0) (hz : F M z = 0) : F M x = 0 := by
  have hv := vT_eq_uv M h hyz hyx hzx
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hx : x ≠ O := fun e => h3 (by rw [e]; rfl)
  have hc1 : c1 x = c1 y + c1 z := by rw [c1_neg] at h4; omega
  have hc2 : c2 x = c2 y + c2 z := by rw [c2_neg] at h5; omega
  have key : F M y + F M z - F M x =
      vT M y z (neg x) - (uv (lab M y) + uv (lab M z) + uv (lab M (neg x))) := by
    simp only [F, gx, vT, map_sub, map_add, map_zsmul, Φ_dlt_neg, uvO, h1, h2,
      hx, lab_neg M hx, uv_flip, hc1, hc2, add_smul, b1_ne_O, b2_ne_O, ↓reduceIte]
    abel
  rw [hv, sub_self, hy, hz] at key
  simpa using key

/-! The vanishing certificate assigns each non-base point a rank and one splitting.
Every splitting and rank is checked in Lean, independently of how the table is found. -/
def certT : Pt → ℕ × Pt × Pt :=
  ![(5, 4, 13),
    (5, 3, 10),
    (2, 11, 13),
    (3, 2, 16),
    (4, 3, 16),
    (5, 4, 16),
    (6, 5, 16),
    (2, 11, 12),
    (6, 5, 17),
    (3, 7, 15),
    (4, 3, 21),
    (1, 13, 12),
    (0, 14, 14),
    (0, 14, 14),
    (0, 14, 14),
    (0, 14, 14),
    (0, 14, 14),
    (1, 16, 15),
    (4, 9, 15),
    (3, 13, 21),
    (5, 12, 18),
    (2, 16, 17),
    (6, 12, 23),
    (5, 18, 15),
    (6, 16, 23),
    (7, 16, 24),
    (2, 15, 17),
    (6, 15, 23),
    (7, 15, 24)]

def rank (x : Pt) : ℕ := (certT x).1
def sy (x : Pt) : Pt := (certT x).2.1
def sz (x : Pt) : Pt := (certT x).2.2

def base (x : Pt) : Prop := x = O ∨ x = b1 ∨ x = b2 ∨ x = neg b1 ∨ x = neg b2

/-- A lower-ranked splitting of x whose three labels are pairwise distinct. -/
def stepOK (x : Pt) : Prop :=
  rank (sy x) < rank x ∧ rank (sz x) < rank x ∧ tv (sy x) (sz x) (neg x) ∧
  sy x ≠ sz x ∧ sy x ≠ neg x ∧ sz x ≠ neg x ∧
  close (sy x) (sz x) ∧ close (sy x) (neg x) ∧ close (sz x) (neg x)

instance (x : Pt) : Decidable (base x) := by unfold base; infer_instance
instance (x : Pt) : Decidable (stepOK x) := by unfold stepOK; infer_instance

theorem cert_ok : ∀ x : Pt, (rank x = 0 → base x) ∧ (0 < rank x → stepOK x) := by decide +kernel

theorem F_zero_of_rank (n : ℕ) : ∀ x, rank x = n → F M x = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx
  obtain ⟨hb, hs⟩ := cert_ok x
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rcases hb (hx ▸ h0) with e | e | e | e | e <;> subst e
    · exact F_O M
    · exact F_b1 M
    · exact F_b2 M
    · rw [F_neg, F_b1, neg_zero]
    · rw [F_neg, F_b2, neg_zero]
  · obtain ⟨r1, r2, htv, hk⟩ := hs (by omega)
    have Fy := ih (rank (sy x)) (by omega) (sy x) rfl
    have Fz := ih (rank (sz x)) (by omega) (sz x) rfl
    have hy0 := htv.1; have hz0 := htv.2.1; have hn0 := htv.2.2.1
    obtain ⟨n1, n2, n3, l1, l2, l3⟩ := hk
    exact F_step M htv (lab_ne M hy0 hz0 n1 l1) (lab_ne M hy0 hn0 n2 l2)
      (lab_ne M hz0 hn0 n3 l3) Fy Fz

theorem F_zero (x : Pt) : F M x = 0 := F_zero_of_rank M _ x rfl

end Vanishing

/-! ## The explicit lattice zonotope

The rows of the Gale matrix are the 14 representatives `x` of the pairs `{x, -x}` of
nonzero points of B, listed by `gpt` with the two unit rows first.
The functions `c1` and `c2` give the integer coordinates of each index.
The lattice `ℤ^S / Aℤ²` is written in the basis given by the images of the 12
non-unit coordinate vectors, so it is `ℤ^12`, and the image of `e_x` is `U`. -/

/-- Representatives of the nonzero points up to sign. -/
def gpt : Fin 14 → Pt := ![15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

/-- The 12 non-unit representatives, indexing the coordinates of the lattice `ℤ^12`. -/
def bpt (i : Fin 12) : Pt := gpt i.succ.succ

/-- The generators `u_x`: the unit rows map to minus the corresponding coordinate of
every other row, and every other row is a coordinate vector of `ℤ^12`. -/
def U (s : Fin 14) (i : Fin 12) : ℤ :=
  Fin.cases (-c1 (bpt i)) (fun s' => Fin.cases (-c2 (bpt i)) (fun k => if k = i then 1 else 0) s') s

@[simp] theorem U_zero (i : Fin 12) : U 0 i = -c1 (bpt i) := rfl
@[simp] theorem U_one (i : Fin 12) : U 1 i = -c2 (bpt i) := rfl
@[simp] theorem U_ss (k i : Fin 12) : U k.succ.succ i = if k = i then 1 else 0 := rfl
@[simp] theorem gpt_zero : gpt 0 = b1 := rfl
@[simp] theorem gpt_one : gpt 1 = b2 := rfl
@[simp] theorem gpt_ss (k : Fin 12) : gpt k.succ.succ = bpt k := rfl

theorem sum14 {M : Type*} [AddCommMonoid M] (f : Fin 14 → M) :
    ∑ s, f s = f 0 + f 1 + ∑ k : Fin 12, f k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [add_assoc]

theorem bpt_inj : Function.Injective bpt := by decide
theorem bpt_ne_b1 : ∀ i, bpt i ≠ b1 := by decide
theorem bpt_ne_b2 : ∀ i, bpt i ≠ b2 := by decide
theorem bpt_ne_O : ∀ i, bpt i ≠ O := by decide
theorem gpt_ne_O : ∀ s, gpt s ≠ O := by decide
theorem neg_bpt_ne_bpt : ∀ i i', neg (bpt i) ≠ bpt i' := by decide
theorem neg_bpt_ne_b1 : ∀ i, neg (bpt i) ≠ b1 := by decide
theorem neg_bpt_ne_b2 : ∀ i, neg (bpt i) ≠ b2 := by decide
theorem pt_cases : ∀ x : Pt, x = O ∨ ∃ s, x = gpt s ∨ x = neg (gpt s) := by decide

def dec : (Fin 14 ⊕ Fin 14) ⊕ Unit → Pt
  | .inl (.inl s) => gpt s
  | .inl (.inr s) => neg (gpt s)
  | .inr _ => O

theorem dec_inj : Function.Injective dec := by decide

theorem dec_bij : Function.Bijective dec := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨dec_inj, by simp⟩

/-- The configuration is the disjoint union of the representatives, their negatives and the origin. -/
theorem sum_pt {M : Type*} [AddCommMonoid M] (φ : Pt → M) :
    ∑ x, φ x = ∑ s, φ (gpt s) + ∑ s, φ (neg (gpt s)) + φ O := by
  rw [← Function.Bijective.sum_comp dec_bij]
  simp [Fintype.sum_sum_type, dec]

/-! ### Integral functionals -/

/-- Integer dot product: the value of the integral functional `ψ` on `v`. -/
def dotZ (ψ v : Fin 12 → ℤ) : ℤ := ∑ i, ψ i * v i

/-- The integral functional on `ℤ^12` attached to a formal combination of signed points. -/
def psi (g : Pt → ℤ) : Fin 12 → ℤ := fun i => g (bpt i) - g (neg (bpt i))

/-- For a balanced combination `g`, the functional `psi g` takes the value
`g(x) - g(-x)` on the generator `u_x`. -/
theorem key_eval (g : Pt → ℤ) (hg : Bal g) (s : Fin 14) :
    dotZ (psi g) (U s) = g (gpt s) - g (neg (gpt s)) := by
  obtain ⟨h1, h2⟩ := hg
  rw [sum_pt (fun x => g x * c1 x), sum14, sum14] at h1
  rw [sum_pt (fun x => g x * c2 x), sum14, sum14] at h2
  simp only [gpt_zero, gpt_one, gpt_ss, c1_neg, c2_neg, c1_b1, c2_b1, c1_b2, c2_b2, c1_O, c2_O,
    mul_neg, mul_one, mul_zero, neg_zero, Finset.sum_neg_distrib] at h1 h2
  refine Fin.cases ?_ (fun s' => Fin.cases ?_ (fun k => ?_) s') s
  · simp only [dotZ, psi, U_zero, gpt_zero, mul_neg, Finset.sum_neg_distrib, sub_mul,
      Finset.sum_sub_distrib]
    linarith
  · simp only [dotZ, psi, Fin.succ_zero_eq_one, U_one, gpt_one, mul_neg, Finset.sum_neg_distrib,
      sub_mul, Finset.sum_sub_distrib]
    linarith
  · simp [dotZ, psi, U_ss, gpt_ss]

/-! ### Lattice zonotopes, spanning and cosimple lists -/

/-- Real coordinates of an integer vector. -/
def toR (v : Fin 12 → ℤ) : Fin 12 → ℝ := fun i => (v i : ℝ)

/-- The lattice zonotope `Z[v] = ∑ₖ [0, vₖ] ⊆ ℝ^12` generated by integer vectors. -/
def zonotope {ι : Type*} [Fintype ι] (v : ι → Fin 12 → ℤ) : Set (Fin 12 → ℝ) :=
  {p | ∃ c : ι → ℝ, (∀ k, 0 ≤ c k ∧ c k ≤ 1) ∧ p = ∑ k, c k • toR (v k)}

/-- The generators span `ℝ^12`, equivalently the zonotope is full-dimensional. -/
def Spanning {ι : Type*} [Fintype ι] (v : ι → Fin 12 → ℤ) : Prop :=
  Submodule.span ℝ (Set.range fun k => toR (v k)) = ⊤

/-- Cosimple list: a real linear dependence whose coefficients are nonzero and have
pairwise distinct absolute values. -/
def Cosimple {ι : Type*} [Fintype ι] (v : ι → Fin 12 → ℤ) : Prop :=
  ∃ lam : ι → ℝ, ∑ k, lam k • toR (v k) = 0 ∧ (∀ k, lam k ≠ 0) ∧
    ∀ k l, k ≠ l → |lam k| ≠ |lam l|

/-- Real linear form of an integral functional. -/
def lin (ψ : Fin 12 → ℤ) (p : Fin 12 → ℝ) : ℝ := ∑ i, (ψ i : ℝ) * p i

theorem lin_toR (ψ v : Fin 12 → ℤ) : lin ψ (toR v) = (dotZ ψ v : ℝ) := by
  simp [lin, toR, dotZ]

theorem lin_add (ψ : Fin 12 → ℤ) (p q : Fin 12 → ℝ) : lin ψ (p + q) = lin ψ p + lin ψ q := by
  simp [lin, mul_add, Finset.sum_add_distrib]

theorem lin_sum_smul {ι : Type*} [Fintype ι] (ψ : Fin 12 → ℤ) (c : ι → ℝ)
    (q : ι → Fin 12 → ℝ) : lin ψ (∑ k, c k • q k) = ∑ k, c k * lin ψ (q k) := by
  simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  ring

theorem abs_eq_max_sub_min (a : ℝ) : |a| = max a 0 - min a 0 := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, min_eq_left h]; ring
  · rw [abs_of_nonneg h, max_eq_left h, min_eq_right h]; ring

/-- Widths add under Minkowski sums, so containment of a translate bounds them. -/
theorem width_le {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → Fin 12 → ℤ)
    (u : κ → Fin 12 → ℤ) (t : Fin 12 → ℝ) (hc : ∀ p ∈ zonotope v, t + p ∈ zonotope u)
    (ψ : Fin 12 → ℤ) : ∑ k, |dotZ ψ (v k)| ≤ ∑ l, |dotZ ψ (u l)| := by
  have bound : ∀ q ∈ zonotope u, (∑ l, min (dotZ ψ (u l) : ℝ) 0) ≤ lin ψ q ∧
      lin ψ q ≤ ∑ l, max (dotZ ψ (u l) : ℝ) 0 := by
    rintro q ⟨c, hc01, rfl⟩
    rw [lin_sum_smul]
    constructor <;> apply Finset.sum_le_sum <;> intro l _ <;> obtain ⟨h0, h1⟩ := hc01 l <;>
      rw [lin_toR]
    · rcases le_total (dotZ ψ (u l) : ℝ) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · rcases le_total (dotZ ψ (u l) : ℝ) 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  set b : ι → ℝ := fun k => (dotZ ψ (v k) : ℝ) with hb
  have hpp : (∑ k, (if 0 < b k then (1 : ℝ) else 0) • toR (v k)) ∈ zonotope v :=
    ⟨_, fun k => by split_ifs <;> norm_num, rfl⟩
  have hpm : (∑ k, (if b k < 0 then (1 : ℝ) else 0) • toR (v k)) ∈ zonotope v :=
    ⟨_, fun k => by split_ifs <;> norm_num, rfl⟩
  obtain ⟨-, h2⟩ := bound _ (hc _ hpp)
  obtain ⟨h3, -⟩ := bound _ (hc _ hpm)
  rw [lin_add, lin_sum_smul] at h2 h3
  simp only [lin_toR] at h2 h3
  have e1 : ∑ k, (if 0 < b k then (1 : ℝ) else 0) * (dotZ ψ (v k) : ℝ) = ∑ k, max (b k) 0 := by
    apply Finset.sum_congr rfl; intro k _
    simp only [hb]
    split_ifs with h
    · rw [max_eq_left h.le]; ring
    · rw [max_eq_right (not_lt.1 h)]; ring
  have e2 : ∑ k, (if b k < 0 then (1 : ℝ) else 0) * (dotZ ψ (v k) : ℝ) = ∑ k, min (b k) 0 := by
    apply Finset.sum_congr rfl; intro k _
    simp only [hb]
    split_ifs with h
    · rw [min_eq_left h.le]; ring
    · rw [min_eq_right (not_lt.1 h)]; ring
  rw [e1] at h2
  rw [e2] at h3
  have goalR : (∑ k, |b k|) ≤ ∑ l, |(dotZ ψ (u l) : ℝ)| := by
    simp only [abs_eq_max_sub_min, Finset.sum_sub_distrib]
    linarith
  simp only [hb] at goalR
  exact_mod_cast goalR

theorem exists_ne_zero_of_span {ι : Type*} [Fintype ι] (v : ι → Fin 12 → ℤ) (hs : Spanning v)
    (ψ : Fin 12 → ℤ) (hψ : ψ ≠ 0) : ∃ k, dotZ ψ (v k) ≠ 0 := by
  by_contra h
  push Not at h
  apply hψ
  let L : (Fin 12 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := lin ψ
      map_add' := lin_add ψ
      map_smul' := fun r p => by
        simp only [lin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring }
  have hle : Submodule.span ℝ (Set.range fun k => toR (v k)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp [L, lin_toR, h k]
  rw [hs] at hle
  funext i
  have := hle (Submodule.mem_top (x := Pi.single i 1))
  simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, lin] at this
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at this
  simpa using this

/-- No nonzero integer vector of `ℓ¹`-norm at most two is orthogonal to a vector with
nonzero coordinates of distinct absolute values. -/
theorem three_le_of_cosimple {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hne : ∀ k, lam k ≠ 0) (hd : ∀ k l, k ≠ l → |lam k| ≠ |lam l|) (v : ι → ℤ)
    (hv : ∃ k, v k ≠ 0) (hsum : ∑ k, lam k * (v k : ℝ) = 0) : 3 ≤ ∑ k, |v k| := by
  by_contra hlt
  push Not at hlt
  set J := univ.filter (fun k => v k ≠ 0) with hJ
  have hsJ : ∑ k ∈ J, |v k| = ∑ k, |v k| := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [hJ, mem_filter, mem_univ, true_and, not_not] at hk
    simp [hk]
  have hcard : J.card ≤ ∑ k ∈ J, |v k| := by
    have : (J.card : ℤ) = ∑ k ∈ J, (1 : ℤ) := by simp
    rw [this]
    apply Finset.sum_le_sum
    intro k hk
    simp only [hJ, mem_filter, mem_univ, true_and] at hk
    rcases absc (v k) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  have hsum' : ∑ k ∈ J, lam k * (v k : ℝ) = 0 := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [hJ, mem_filter, mem_univ, true_and, not_not] at hk
    simp [hk]
  obtain ⟨a, ha⟩ := hv
  have haJ : a ∈ J := by simp [hJ, ha]
  have hJpos : 0 < J.card := Finset.card_pos.2 ⟨a, haJ⟩
  have hJ2 : J.card ≤ 2 := by omega
  rcases (by omega : J.card = 1 ∨ J.card = 2) with h1 | h2
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
    rw [hb, Finset.sum_singleton] at hsum'
    have hbJ : b ∈ J := by rw [hb]; exact mem_singleton_self b
    simp only [hJ, mem_filter, mem_univ, true_and] at hbJ
    rcases mul_eq_zero.1 hsum' with e | e
    · exact hne b e
    · exact hbJ (by exact_mod_cast e)
  · obtain ⟨b, c, hbc, hb⟩ := Finset.card_eq_two.1 h2
    rw [hb, Finset.sum_pair hbc] at hsum'
    have hbJ : b ∈ J := by rw [hb]; simp
    have hcJ : c ∈ J := by rw [hb]; simp
    simp only [hJ, mem_filter, mem_univ, true_and] at hbJ hcJ
    have hn : ∑ k ∈ J, |v k| = |v b| + |v c| := by rw [hb, Finset.sum_pair hbc]
    have hvb : |v b| = 1 := by
      rcases absc (v b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases absc (v c) with ⟨e', _⟩ | ⟨e', _⟩ <;>
        omega
    have hvc : |v c| = 1 := by
      rcases absc (v b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases absc (v c) with ⟨e', _⟩ | ⟨e', _⟩ <;>
        omega
    apply hd b c hbc
    have hvbR : |(v b : ℝ)| = 1 := by exact_mod_cast hvb
    have hvcR : |(v c : ℝ)| = 1 := by exact_mod_cast hvc
    have : |lam b * (v b : ℝ)| = |lam c * (v c : ℝ)| := by
      rw [show lam b * (v b : ℝ) = -(lam c * v c) by linarith, abs_neg]
    rw [abs_mul, abs_mul, hvbR, hvcR, mul_one, mul_one] at this
    exact this

/-! ### The width model of a contained cosimple zonotope -/

section Geometry

variable {m : ℕ} (w : Fin m → Fin 12 → ℤ)

/-- `Φ(g)`: the values on the candidate generators of the functional `psi g`. -/
def PhiHom : (Pt → ℤ) →+ (Fin m → ℤ) where
  toFun g j := dotZ (psi g) (w j)
  map_zero' := by funext j; simp [dotZ, psi]
  map_add' g g' := by
    funext j
    simp only [dotZ, psi, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring

theorem PhiHom_apply (g : Pt → ℤ) (j : Fin m) : PhiHom w g j = dotZ (psi g) (w j) := rfl

theorem abs_sub_le' (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  rcases absc a with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases absc b with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rcases absc (a - b) with ⟨e'', _⟩ | ⟨e'', _⟩ <;> omega

/-- The signed value `±λ_j` of a signed unit against a dependence `λ`. -/
def val (lam : Fin m → ℝ) (a : Fin m × Bool) : ℝ := (if a.2 then 1 else -1) * lam a.1

theorem val_eq_sum (lam : Fin m → ℝ) (a : Fin m × Bool) :
    val lam a = ∑ j, lam j * (uv a j : ℝ) := by
  rcases a with ⟨k, b⟩
  simp only [val, uv]
  rw [Finset.sum_eq_single k]
  · cases b <;> simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem val_flip (lam : Fin m → ℝ) (a : Fin m × Bool) : val lam (flip a) = - val lam a := by
  rcases a with ⟨k, b⟩; cases b <;> simp [val, flip]

theorem val_ne_zero (lam : Fin m → ℝ) (hne : ∀ k, lam k ≠ 0) (a : Fin m × Bool) :
    val lam a ≠ 0 := by
  rcases a with ⟨k, b⟩
  have := hne k
  cases b <;> simp [val, this]

theorem val_inj (lam : Fin m → ℝ) (hne : ∀ k, lam k ≠ 0) (hd : ∀ k l, k ≠ l → |lam k| ≠ |lam l|)
    {a a' : Fin m × Bool} (h : val lam a = val lam a') : a = a' := by
  rcases a with ⟨k, b⟩
  rcases a' with ⟨k', b'⟩
  have hk : k = k' := by
    by_contra hkk
    apply hd k k' hkk
    have := congrArg abs h
    cases b <;> cases b' <;> simpa [val, abs_neg] using this
  subst hk
  have := hne k
  cases b <;> cases b' <;> simp [val] at h ⊢ <;>
    (apply this; linarith)

theorem sum_signed (lam : Fin m → ℝ) (v : Fin m → ℤ) :
    ∑ a, (cnt v a : ℝ) * val lam a = ∑ j, lam j * (v j : ℝ) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have hv : (((v j).toNat : ℝ) - ((-v j).toNat : ℝ)) = (v j : ℝ) := by
    have : (((v j).toNat : ℤ) - ((-v j).toNat : ℤ)) = v j := by omega
    exact_mod_cast this
  simp only [Fintype.sum_bool, cnt, val, Bool.false_eq_true, ↓reduceIte]
  rw [← hv]
  ring

/-- The width model of a translate of `Z[w]` inside `Z[U]`, for a spanning cosimple
list `w`. -/
def model (hspan : Spanning w) (hcos : Cosimple w)
    (hcont : ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U) : Model m where
  Φ := PhiHom w
  weights := by
    obtain ⟨lam, hsum, hlne, hld⟩ := hcos
    refine ⟨val lam, fun _ _ h => val_inj lam hlne hld h, ?_⟩
    intro g
    rw [sum_signed]
    have := congrArg (lin (psi g)) hsum
    rw [lin_sum_smul] at this
    simp only [lin_toR] at this
    simp only [PhiHom_apply, this]
    simp [lin]
  odd g := by
    funext j
    simp only [PhiHom_apply, Pi.neg_apply, dotZ, psi, neg_neg, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  upper g hg := by
    obtain ⟨t, ht⟩ := hcont
    calc ∑ j, |PhiHom w g j| = ∑ j, |dotZ (psi g) (w j)| := rfl
      _ ≤ ∑ s, |dotZ (psi g) (U s)| := width_le w U t ht _
      _ = ∑ s, |g (gpt s) - g (neg (gpt s))| := by simp only [key_eval g hg]
      _ ≤ ∑ s, (|g (gpt s)| + |g (neg (gpt s))|) :=
          Finset.sum_le_sum (fun s _ => abs_sub_le' _ _)
      _ ≤ ∑ x, |g x| := by
          rw [sum_pt (fun x => |g x|), Finset.sum_add_distrib]
          linarith [abs_nonneg (g O)]
  lower g hg hne := by
    obtain ⟨p, hp⟩ := hne
    have hpsi : psi g ≠ 0 := by
      intro h0
      have hz : ∀ s, g (gpt s) - g (neg (gpt s)) = 0 := fun s => by
        rw [← key_eval g hg s, h0]; simp [dotZ]
      rcases pt_cases p with rfl | ⟨s, rfl | rfl⟩
      · exact hp rfl
      · have := hz s; omega
      · rw [neg_neg] at hp; have := hz s; omega
    obtain ⟨lam, hsum, hlne, hld⟩ := hcos
    have h0 : ∑ j, lam j * ((dotZ (psi g) (w j) : ℤ) : ℝ) = 0 := by
      have := congrArg (lin (psi g)) hsum
      rw [lin_sum_smul] at this
      simp only [lin_toR] at this
      rw [this]; simp [lin]
    exact three_le_of_cosimple lam hlne hld _ (exists_ne_zero_of_span w hspan _ hpsi) h0

end Geometry

/-! ### Section 3: excluding a proper grouping -/

/-- Membership in the punctured triangular disk. -/
def inbox (a b : ℤ) : Prop :=
  c1 (atXY a b) = a ∧ c2 (atXY a b) = b

instance (a b : ℤ) : Decidable (inbox a b) := by unfold inbox; infer_instance

/-- Checks the table against the punctured triangular disk
inside the square of radius three. The theorem `ranges` bounds all its entries. -/
theorem diagram : ∀ i j : Fin 7,
    let x := (i.val : ℤ) - 3
    let y := (j.val : ℤ) - 3
    inbox x y ↔ x*x + x*y + y*y < 9 ∧ (x,y) ≠ (1,-1) ∧ (x,y) ≠ (-1,1) := by
  decide +kernel

theorem inbox_pt (x : Pt) : inbox (c1 x) (c2 x) := by simp [inbox, unpack]

def mkPt (a b : ℤ) (_h : inbox a b) : Pt := atXY a b

@[simp] theorem c1_mkPt (a b : ℤ) (h : inbox a b) : c1 (mkPt a b h) = a := h.1
@[simp] theorem c2_mkPt (a b : ℤ) (h : inbox a b) : c2 (mkPt a b h) = b := h.2

theorem pt_eq_of_c {x y : Pt} (h1 : c1 x = c1 y) (h2 : c2 x = c2 y) : x = y :=
  (pt_eq_iff x y).2 ⟨h1, h2⟩

theorem ranges : ∀ x : Pt, -3 ≤ c1 x ∧ c1 x ≤ 3 ∧ -3 ≤ c2 x ∧ c2 x ≤ 3 := by decide +kernel

theorem data_bounds (a b : ℤ) (h : inbox a b) : -3 ≤ a ∧ a ≤ 3 ∧ -3 ≤ b ∧ b ≤ 3 := by
  have := ranges (atXY a b)
  rw [h.1,h.2] at this
  exact this

def Eset (d1 d2 : ℤ) : Finset Pt := univ.filter (fun q => inbox (c1 q - d1) (c2 q - d2))

/-- Every realized nonzero difference with at most two representations
is parallel to a nonzero point in the configuration. -/
theorem diff_check : ∀ a b : Fin 13,
    let d1 := (a.val : ℤ) - 6
    let d2 := (b.val : ℤ) - 6
    d1 ≠ 0 ∨ d2 ≠ 0 →
    1 ≤ (Eset d1 d2).card →
    (Eset d1 d2).card ≤ 2 →
    ∃ z : Pt, z ≠ O ∧ d1 * c2 z = d2 * c1 z := by
  decide +kernel

section Main

variable {m : ℕ} (w : Fin m → Fin 12 → ℤ)

/-- A spanning list in dimension 12 with a dependence with nonzero coefficients has at
least 13 vectors. -/
theorem card_ge_13 (hspan : Spanning w) (hcos : Cosimple w) : 13 ≤ m := by
  obtain ⟨lam, hsum, hne, -⟩ := hcos
  by_contra hlt
  push Not at hlt
  have h12 : 12 ≤ m := by
    have h := finrank_range_le_card (R := ℝ) (fun k => toR (w k))
    unfold Set.finrank at h
    rw [hspan, finrank_top, Module.finrank_fin_fun] at h
    simpa using h
  have hm : m = 12 := by omega
  have hli : LinearIndependent ℝ (fun k => toR (w k)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp [hm])
  exact hne _ (Fintype.linearIndependent_iff.1 hli lam hsum ⟨0, by omega⟩)

/-- Equation (1) of the proof: each candidate generator is a signed sum of the
original generators, `w_j = ∑ₓ σ(x)_j u_x`. -/
theorem eq_one (M : Model m) [NeZero m] (hΦ : ∀ g j, M.Φ g j = dotZ (psi g) (w j))
    (i : Fin 12) (j : Fin m) : w j i = ∑ s, uv (lab M (gpt s)) j * U s i := by
  have hF := congrFun (F_zero M (bpt i)) j
  simp only [F, uvO, bpt_ne_O, b1_ne_O, b2_ne_O, ↓reduceIte, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hF
  have hpsi : psi (gx (bpt i)) = fun i' => if i' = i then 1 else 0 := by
    funext i'
    simp only [psi, gx, dlt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bpt_inj.eq_iff,
      bpt_ne_b1, bpt_ne_b2, neg_bpt_ne_bpt, neg_bpt_ne_b1, neg_bpt_ne_b2, ↓reduceIte]
    ring
  have hg : M.Φ (gx (bpt i)) j = w j i := by
    rw [hΦ, hpsi]; simp [dotZ]
  rw [sum14]
  simp only [gpt_zero, gpt_one, gpt_ss, U_zero, U_one, U_ss, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

/-- The excluded case: a cosimple spanning list with 13 vectors cannot satisfy
equation (1) with every coordinate used. -/
theorem no_13 (M : Model m) [NeZero m] (hm : m = 13) (lam : Fin m → ℝ)
    (hsum : ∑ j, lam j • toR (w j) = 0) (hne : ∀ k, lam k ≠ 0)
    (hd : ∀ k l, k ≠ l → |lam k| ≠ |lam l|)
    (h1 : ∀ i j, w j i = ∑ s, uv (lab M (gpt s)) j * U s i)
    (hsurj : Function.Surjective fun s => (lab M (gpt s)).1) : False := by
  set c : Fin 14 → ℝ := fun s => val lam (lab M (gpt s)) with hc
  -- the values on the generators form a dependence of `U`
  have hdep : ∀ i, ∑ s, c s * (U s i : ℝ) = 0 := by
    intro i
    have hi := congrFun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply] at hi
    rw [← hi]
    simp only [hc, val_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [h1 i j]; push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    ring
  -- hence it is given by a linear form on the configuration
  set f : Pt → ℝ := fun x => (c1 x : ℝ) * c 0 + (c2 x : ℝ) * c 1 with hf
  have hf_gpt : ∀ s, f (gpt s) = c s := by
    intro s
    refine Fin.cases ?_ (fun s' => Fin.cases ?_ (fun k => ?_) s') s
    · simp [hf]
    · simp [hf]
    · have := hdep k
      rw [sum14] at this
      simp only [U_zero, U_one, U_ss, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
      simp only [hf, gpt_ss]
      linarith
  have hf_neg : ∀ x, f (neg x) = - f x := by
    intro x; simp only [hf, c1_neg, c2_neg]; push_cast; ring
  have hf_lab : ∀ x, x ≠ O → f x = val lam (lab M x) := by
    intro x hx
    rcases pt_cases x with rfl | ⟨s, rfl | rfl⟩
    · exact absurd rfl hx
    · exact hf_gpt s
    · rw [hf_neg, hf_gpt, lab_neg M (gpt_ne_O s), val_flip]
  have hf_O : f O = 0 := by simp [hf]
  -- labels with the origin
  let κ : Pt → Option (Fin m × Bool) := fun x => if x = O then none else some (lab M x)
  have hκf : ∀ x y, κ x = κ y → f x = f y := by
    intro x y h
    by_cases hx : x = O <;> by_cases hy : y = O <;> simp [κ, hx, hy] at h
    · rw [hx, hy]
    · rw [hf_lab x hx, hf_lab y hy, h]
  have hfκ : ∀ x y, f x = f y → κ x = κ y := by
    intro x y h
    by_cases hx : x = O <;> by_cases hy : y = O
    · simp [κ, hx, hy]
    · rw [hx, hf_O, hf_lab y hy] at h
      exact absurd h.symm (val_ne_zero lam hne _)
    · rw [hy, hf_O, hf_lab x hx] at h
      exact absurd h (val_ne_zero lam hne _)
    · rw [hf_lab x hx, hf_lab y hy] at h
      simp [κ, hx, hy, val_inj lam hne hd h]
  have hκsurj : Function.Surjective κ := by
    intro o
    rcases o with _ | ⟨j, b⟩
    · exact ⟨O, by simp [κ]⟩
    · obtain ⟨s, hs⟩ := hsurj j
      rcases hl : lab M (gpt s) with ⟨j', b'⟩
      have hj' : j' = j := by simp only [hl] at hs; exact hs
      subst hj'
      by_cases hb : b' = b
      · subst hb; exact ⟨gpt s, by simp [κ, gpt_ne_O, hl]⟩
      · refine ⟨neg (gpt s), ?_⟩
        have hn : neg (gpt s) ≠ O := fun e => gpt_ne_O s (neg_eq_O.1 e)
        simp only [κ, hn, ↓reduceIte, lab_neg M (gpt_ne_O s), hl, flip, Option.some.injEq,
          Prod.mk.injEq, true_and]
        cases b <;> cases b' <;> simp_all
  have hcardIm : (univ.image κ).card = 27 := by
    rw [Finset.image_univ_of_surjective hκsurj, Finset.card_univ]
    simp [hm]
  -- two points with the same value
  obtain ⟨x, y, hxy, hκxy⟩ := Fintype.exists_ne_map_eq_of_card_lt κ (by simp [hm])
  have hfxy := hκf x y hκxy
  set d1 := c1 x - c1 y with hd1
  set d2 := c2 x - c2 y with hd2
  have hdnz : d1 ≠ 0 ∨ d2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hxy (pt_eq_of_c (by omega) (by omega))
  have hlin : (d1 : ℝ) * c 0 + (d2 : ℝ) * c 1 = 0 := by
    simp only [hf] at hfxy
    simp only [hd1, hd2]; push_cast; linarith

  -- walking back along the difference covers all values from outside `Eset`
  have hcover : univ.image κ ⊆ (univ \ Eset d1 d2).image κ := by
    intro o ho
    obtain ⟨q, -, rfl⟩ := mem_image.1 ho
    have hq := inbox_pt q
    have hex : ∃ n : ℕ, ¬ inbox (c1 q - (n + 1) * d1) (c2 q - (n + 1) * d2) := by
      refine ⟨12, ?_⟩
      intro h
      have := data_bounds _ _ h
      have := ranges q
      push_cast at *
      omega
    classical
    let n0 := Nat.find hex
    have hspec : ¬ inbox (c1 q - (n0 + 1) * d1) (c2 q - (n0 + 1) * d2) := Nat.find_spec hex
    have hin : inbox (c1 q - n0 * d1) (c2 q - n0 * d2) := by
      rcases Nat.eq_zero_or_pos n0 with h0 | hpos
      · rw [h0]; simpa using hq
      · have := Nat.find_min hex (show n0 - 1 < n0 by omega)
        rw [not_not] at this
        have e : ((n0 - 1 : ℕ) : ℤ) + 1 = (n0 : ℤ) := by omega
        rw [e] at this
        exact this
    refine mem_image.2 ⟨mkPt _ _ hin, ?_, ?_⟩
    · simp only [mem_sdiff, mem_univ, true_and, Eset, mem_filter, c1_mkPt, c2_mkPt]
      intro h
      apply hspec
      have e1 : c1 q - (n0 : ℤ) * d1 - d1 = c1 q - ((n0 : ℤ) + 1) * d1 := by ring
      have e2 : c2 q - (n0 : ℤ) * d2 - d2 = c2 q - ((n0 : ℤ) + 1) * d2 := by ring
      rw [e1, e2] at h
      exact h
    · apply hfκ
      simp only [hf, c1_mkPt, c2_mkPt]
      push_cast
      have : ((n0 : ℤ) : ℝ) * ((d1 : ℝ) * c 0 + (d2 : ℝ) * c 1) = 0 := by rw [hlin, mul_zero]
      push_cast at this
      linarith
  have hE : (Eset d1 d2).card ≤ 2 := by
    have h1 := card_le_card hcover
    have h2 := Finset.card_image_le (s := univ \ Eset d1 d2) (f := κ)
    have h3 := Finset.card_sdiff_of_subset (Finset.subset_univ (Eset d1 d2))
    have h4 : (univ : Finset Pt).card = 29 := by simp
    rw [hcardIm] at h1
    omega
  have hbx := ranges x
  have hby := ranges y
  have hp : 1 ≤ (Eset d1 d2).card := by
    apply Finset.card_pos.mpr
    refine ⟨x, ?_⟩
    simp only [Eset, mem_filter, mem_univ, true_and, hd1,hd2,sub_sub_cancel]
    exact inbox_pt y
  have check := diff_check ⟨(d1 + 6).toNat, by omega⟩ ⟨(d2 + 6).toNat, by omega⟩
  have e1 : (((d1 + 6).toNat : ℕ) : ℤ) - 6 = d1 := by omega
  have e2 : (((d2 + 6).toNat : ℕ) : ℤ) - 6 = d2 := by omega
  simp only [e1,e2] at check
  obtain ⟨x0, hx0, hpar⟩ := check hdnz hp hE
  have hparR : (d1 : ℝ) * c2 x0 = (d2 : ℝ) * c1 x0 := by exact_mod_cast hpar
  have hfx0 : f x0 = 0 := by
    rcases hdnz with h | h
    · have hne : (d1 : ℝ) ≠ 0 := by exact_mod_cast h
      apply (mul_eq_zero.mp (show (d1 : ℝ) * f x0 = 0 from ?_)).resolve_left hne
      rw [hf]
      linarith only [congrArg (fun t : ℝ => t * c 1) hparR,
        congrArg (fun t : ℝ => t * (c1 x0 : ℝ)) hlin]
    · have hne : (d2 : ℝ) ≠ 0 := by exact_mod_cast h
      apply (mul_eq_zero.mp (show (d2 : ℝ) * f x0 = 0 from ?_)).resolve_left hne
      rw [hf]
      linarith only [congrArg (fun t : ℝ => t * c 0) hparR,
        congrArg (fun t : ℝ => t * (c2 x0 : ℝ)) hlin]
  rw [hf_lab x0 hx0] at hfx0
  exact val_ne_zero lam hne _ hfx0

/-- **Main theorem (classification).** Let `w` be any finite list of nonzero vectors of
the lattice `ℤ^12` that spans `ℝ^12` and is cosimple. If a translate of the lattice
zonotope `Z[w]` is contained in `Z[U]`, then `w` is `U` up to signs and order. -/
theorem contained_cosimple_eq_up_to_signs (hw0 : ∀ j, w j ≠ 0) (hspan : Spanning w)
    (hcos : Cosimple w) (hcont : ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U) :
    ∃ e : Fin m ≃ Fin 14, ∃ ε : Fin m → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ j, w j = ε j • U (e j) := by
  have h13 := card_ge_13 w hspan hcos
  have : NeZero m := ⟨by omega⟩
  set M := model w hspan hcos hcont with hM
  have h1 : ∀ i j, w j i = ∑ s, uv (lab M (gpt s)) j * U s i :=
    eq_one w M (fun g j => rfl)
  set τ : Fin 14 → Fin m := fun s => (lab M (gpt s)).1 with hτ
  have hsurj : Function.Surjective τ := by
    intro j
    by_contra h
    push Not at h
    apply hw0 j
    funext i
    rw [h1 i j]
    apply Finset.sum_eq_zero
    intro s _
    have hs : (lab M (gpt s)).1 ≠ j := h s
    have : uv (lab M (gpt s)) j = 0 := by simp [uv, hs]
    simp [this]
  have hle : m ≤ 14 := by simpa using Fintype.card_le_of_surjective τ hsurj
  obtain ⟨lam, hsum, hne, hd⟩ := hcos
  rcases (by omega : m = 13 ∨ m = 14) with hm | hm
  · exact (no_13 w M hm lam hsum hne hd h1 hsurj).elim
  · have hbij : Function.Bijective τ :=
      (Fintype.bijective_iff_surjective_and_card τ).2 ⟨hsurj, by simp [hm]⟩
    let e := Equiv.ofBijective τ hbij
    refine ⟨e.symm, fun j => if (lab M (gpt (e.symm j))).2 then 1 else -1, ?_, ?_⟩
    · intro j; dsimp only; split_ifs <;> simp
    · intro j
      funext i
      rw [h1 i j, Finset.sum_eq_single (e.symm j)]
      · have hj : (lab M (gpt (e.symm j))).1 = j := by
          show τ (e.symm j) = j
          exact e.apply_symm_apply j
        simp only [uv, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      · intro s _ hs
        have : (lab M (gpt s)).1 ≠ j := by
          intro h
          apply hs
          rw [Equiv.eq_symm_apply]
          exact h
        simp [uv, this]
      · simp

end Main

/-! ### The example is a cosimple lattice zonotope of dimension 12 -/

theorem U_ne_zero : ∀ s, U s ≠ 0 := by decide

theorem U_spanning : Spanning U := by
  rw [Spanning, eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨k.succ.succ, ?_⟩
  funext i
  simp [toR]

theorem lamU_ne : ∀ s : Fin 14, c1 (gpt s) + 7 * c2 (gpt s) ≠ 0 := by decide +kernel

theorem lamU_abs : ∀ s s' : Fin 14, s ≠ s' →
    |c1 (gpt s) + 7 * c2 (gpt s)| ≠ |c1 (gpt s') + 7 * c2 (gpt s')| := by decide +kernel

/-- The linear form `x₁ + 7x₂` gives a cosimple dependence of `U`. -/
theorem U_cosimple : Cosimple U := by
  refine ⟨fun s => ((c1 (gpt s) + 7 * c2 (gpt s) : ℤ) : ℝ), ?_, ?_, ?_⟩
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply]
    rw [sum14]
    simp only [U_zero, U_one, U_ss, gpt_zero, gpt_one, gpt_ss, c1_b1, c2_b1, c1_b2, c2_b2,
      Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  · intro s
    show ((c1 (gpt s) + 7 * c2 (gpt s) : ℤ) : ℝ) ≠ 0
    exact_mod_cast lamU_ne s
  · intro s s' h
    have := lamU_abs s s' h
    rw [← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast this

/-- Indices of a nonvanishing 2 by 2 minor for a pair of generators. -/
def wit (s s' : Fin 14) : Fin 12 × Fin 12 :=
  let a : Fin 12 := ⟨(s.val - 2) % 12, Nat.mod_lt _ (by decide)⟩
  let b : Fin 12 := ⟨(s'.val - 2) % 12, Nat.mod_lt _ (by decide)⟩
  if 2 ≤ s.val ∧ 2 ≤ s'.val then (a, b)
  else if 2 ≤ s'.val then (if b = 0 then 1 else 0, b)
  else if 2 ≤ s.val then (a, if a = 0 then 1 else 0)
  else (0, 1)

/-- Distinct generators of `U` have a nonvanishing 2 by 2 minor. -/
theorem U_minor_check : ∀ s s' : Fin 14, s ≠ s' →
    U s (wit s s').1 * U s' (wit s s').2 ≠ U s (wit s s').2 * U s' (wit s s').1 := by
  decide +kernel

/-- The list `U` is reduced: no two distinct generators are parallel, so `Z[U]` has
reduced generating list `U`. -/
theorem U_reduced : ∀ s s' : Fin 14, s ≠ s' → ¬ ∃ r : ℝ, toR (U s) = r • toR (U s') := by
  intro s s' h ⟨r, hr⟩
  have hne := U_minor_check s s' h
  apply hne
  have h1 := congrFun hr (wit s s').1
  have h2 := congrFun hr (wit s s').2
  simp only [toR, Pi.smul_apply, smul_eq_mul] at h1 h2
  have : ((U s (wit s s').1 * U s' (wit s s').2 : ℤ) : ℝ) =
      ((U s (wit s s').2 * U s' (wit s s').1 : ℤ) : ℝ) := by
    push_cast; rw [h1, h2]; ring
  exact_mod_cast this

/-- The dependences of `U` are exactly the values of linear forms on the rows of the
Gale matrix `A`: `U` realizes `ℤ^S / Aℤ²`. -/
theorem U_dependence_iff (c : Fin 14 → ℝ) :
    ∑ s, c s • toR (U s) = 0 ↔
      ∃ t₁ t₂ : ℝ, ∀ s, c s = (c1 (gpt s) : ℝ) * t₁ + (c2 (gpt s) : ℝ) * t₂ := by
  constructor
  · intro h
    refine ⟨c 0, c 1, fun s => ?_⟩
    refine Fin.cases ?_ (fun s' => Fin.cases ?_ (fun k => ?_) s') s
    · simp
    · simp
    · have := congrFun h k
      simp only [Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply] at this
      rw [sum14] at this
      simp only [U_zero, U_one, U_ss, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
      simp only [gpt_ss]
      linarith
  · rintro ⟨t₁, t₂, ht⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply]
    rw [sum14]
    simp only [U_zero, U_one, U_ss, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ht,
      gpt_zero, gpt_one, gpt_ss, c1_b1, c2_b1, c1_b2, c2_b2]
    ring

/-! ### Strong lonely runner zonotopes -/

/-- The maximal minor of a list of 13 vectors in `ℤ^12` obtained by deleting the
`k`-th vector. -/
def minor (w : Fin 13 → Fin 12 → ℤ) (k : Fin 13) : ℤ :=
  Matrix.det (Matrix.of fun a b : Fin 12 => w (k.succAbove a) b)

/-- A strong lonely runner list: `d + 1 = 13` vectors whose maximal minors are nonzero
and have pairwise distinct absolute values. -/
def StrongLonelyRunner (w : Fin 13 → Fin 12 → ℤ) : Prop :=
  (∀ k, minor w k ≠ 0) ∧ ∀ k l, k ≠ l → |minor w k| ≠ |minor w l|

/-- The signed cofactor dependence `∑ₖ (-1)^k det(w without k) wₖ = 0`. -/
theorem cofactor_dependence (w : Fin 13 → Fin 12 → ℤ) (b : Fin 12) :
    ∑ k : Fin 13, (-1 : ℤ) ^ k.val * minor w k * w k b = 0 := by
  let N : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun k c => Fin.cases (w k b) (fun c' => w k c') c
  have h0 : N.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := 0) (j := b.succ) (Fin.succ_ne_zero b).symm
    intro k; simp [N]
  rw [Matrix.det_succ_column_zero] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro k _
  simp only [N, minor, Matrix.of_apply, Fin.cases_zero]
  have : (Matrix.of fun k c => Fin.cases (w k b) (fun c' => w k c') c : Matrix (Fin 13) (Fin 13) ℤ).submatrix
      k.succAbove Fin.succ = Matrix.of fun a c : Fin 12 => w (k.succAbove a) c := by
    ext a c; simp
  rw [this]
  ring

theorem strongLonelyRunner_cosimple (w : Fin 13 → Fin 12 → ℤ) (h : StrongLonelyRunner w) :
    Cosimple w := by
  obtain ⟨hne, hd⟩ := h
  refine ⟨fun k => (((-1 : ℤ) ^ k.val * minor w k : ℤ) : ℝ), ?_, ?_, ?_⟩
  · funext b
    have := cofactor_dependence w b
    simp only [Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast this
  · intro k
    have := hne k
    have h1 : ((-1 : ℤ) ^ k.val * minor w k) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) this
    show (((-1 : ℤ) ^ k.val * minor w k : ℤ) : ℝ) ≠ 0
    exact_mod_cast h1
  · intro k l hkl
    have := hd k l hkl
    rw [← Int.cast_abs, ← Int.cast_abs]
    intro e
    apply this
    have e' := (Int.cast_inj (α := ℝ)).1 e
    simpa [abs_mul, abs_pow] using e'

theorem strongLonelyRunner_spanning (w : Fin 13 → Fin 12 → ℤ) (h : StrongLonelyRunner w) :
    Spanning w := by
  have h0 := h.1 0
  have hR : (Matrix.of fun a b : Fin 12 => ((w (Fin.succAbove 0 a) b : ℤ) : ℝ)).det ≠ 0 := by
    have : (Matrix.of fun a b : Fin 12 => ((w (Fin.succAbove 0 a) b : ℤ) : ℝ)) =
        (Matrix.of fun a b : Fin 12 => w (Fin.succAbove 0 a) b).map (Int.castRingHom ℝ) := by
      ext a b; simp
    rw [this]
    have hm := RingHom.map_det (Int.castRingHom ℝ) (Matrix.of fun a b : Fin 12 => w (Fin.succAbove 0 a) b)
    rw [RingHom.mapMatrix_apply] at hm
    rw [← hm]
    simpa [minor] using h0
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hR
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp)
  rw [Spanning, eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨Fin.succAbove 0 a, by funext b; simp [toR]⟩

theorem strongLonelyRunner_ne_zero (w : Fin 13 → Fin 12 → ℤ) (h : StrongLonelyRunner w) :
    ∀ k, w k ≠ 0 := by
  intro k hk
  obtain ⟨l, hl⟩ : ∃ l : Fin 13, l ≠ k := by
    by_cases hk0 : k = 0
    · exact ⟨1, by rw [hk0]; decide⟩
    · exact ⟨0, fun e => hk0 e.symm⟩
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hl.symm
  apply h.1 l
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro b
  simp [ha, hk]

/-- **Answer to Question 1.17.** Any spanning cosimple list of 13 nonzero lattice vectors
(in particular, by `strongLonelyRunner_cosimple`, the generators of a strong lonely runner
zonotope of dimension 12) has no translate of its zonotope inside `Z[U]`. -/
theorem no_13_generator_cosimple_inside (w : Fin 13 → Fin 12 → ℤ) (hw0 : ∀ j, w j ≠ 0)
    (hspan : Spanning w) (hcos : Cosimple w) :
    ¬ ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U := by
  intro hcont
  obtain ⟨e, -, -, -⟩ := contained_cosimple_eq_up_to_signs w hw0 hspan hcos hcont
  have := Fintype.card_congr e
  simp at this

/-- **Negative answer to Blanco–Criado–Santos, Question 1.17.** The lattice zonotope
`Z[U] ⊆ ℝ^12` is cosimple and full-dimensional, and it contains no translate of a strong
lonely runner zonotope of dimension 12 with lattice generators. -/
theorem question_1_17_negative :
    Spanning U ∧ Cosimple U ∧ (∀ s, U s ≠ 0) ∧
      (∀ s s', s ≠ s' → ¬ ∃ r : ℝ, toR (U s) = r • toR (U s')) ∧
      ∀ w : Fin 13 → Fin 12 → ℤ, StrongLonelyRunner w →
        ¬ ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U :=
  ⟨U_spanning, U_cosimple, U_ne_zero, U_reduced, fun w hw =>
    no_13_generator_cosimple_inside w (strongLonelyRunner_ne_zero w hw)
      (strongLonelyRunner_spanning w hw) (strongLonelyRunner_cosimple w hw)⟩

end CosimplePunctured

#print axioms CosimplePunctured.question_1_17_negative
#print axioms CosimplePunctured.contained_cosimple_eq_up_to_signs
#print axioms CosimplePunctured.sunflower
#print axioms CosimplePunctured.diagram
