import CosimpleZonotope5D.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Deletion and signed grouping lemmas

For `U : Fin (n + 1) → Fin 5 → ℤ`:
* `deleteCol U i`: drops column `i`
* `groupCol U i j s` (`i ≠ j`, `s = ±1`): drops column `i` and replaces column `j` by `u_j - s • u_i`

We prove that both operations preserve:
1. Centered zonotope containment: `K[U'] ⊆ K[U]` (and hence `ρ K[U'] ⊆ ρ K[U]` for `ρ ≥ 0`)
2. Sublattice containment: `Λ' = U' ℤ^n ≤ U ℤ^{n+1} = Λ` (`inLatSpan U' U`)
3. Non-increasing normalized volume: `Spanning U' → normVol U' ≤ normVol U`
   (in particular `normVol U ≤ 511 → normVol U' ≤ 511` and `normVol U ≤ 7775 → normVol U' ≤ 7775`)
-/

open Finset

namespace CosimpleZonotope5D

/-- Delete column `i` from `U : Fin (n + 1) → Fin 5 → ℤ`. -/
def deleteCol {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i : Fin (n + 1)) : Fin n → Fin 5 → ℤ :=
  fun k => U (i.succAbove k)

/-- Signed grouping: delete column `i` and replace column `j` by `u_j - s • u_i`. -/
def groupCol {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i j : Fin (n + 1)) (s : ℤ) :
    Fin n → Fin 5 → ℤ :=
  fun k => if i.succAbove k = j then U j - s • U i else U (i.succAbove k)

/-! ### Helper: `|det|` of any 5 distinct rows equals `|minor5|` of their index set -/

theorem det_natAbs_eq_minor5 {n : ℕ} (U : Fin n → Fin 5 → ℤ) (f : Fin 5 → Fin n)
    (hf : Function.Injective f) :
    (Matrix.of fun a b : Fin 5 => U (f a) b).det.natAbs =
      (minor5 U (Finset.univ.image f)).natAbs := by
  let s : Finset (Fin n) := Finset.univ.image f
  have hscard : s.card = 5 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  change (Matrix.of fun a b : Fin 5 => U (f a) b).det.natAbs = (minor5 U s).natAbs
  simp only [minor5, hscard, ↓reduceDIte]
  let g : Fin 5 → Fin n := s.orderEmbOfFin hscard
  have hmem : ∀ a : Fin 5, ∃ b : Fin 5, g b = f a := by
    intro a
    have hfa : f a ∈ s := Finset.mem_image_of_mem f (Finset.mem_univ a)
    have hrange : f a ∈ Set.range (s.orderEmbOfFin hscard) := by
      rw [Finset.range_orderEmbOfFin]; exact hfa
    exact hrange
  choose σ hσ using hmem
  have hσ_inj : Function.Injective σ := by
    intro a₁ a₂ h
    apply hf
    rw [← hσ a₁, ← hσ a₂, h]
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective σ hσ_bij
  have he : ∀ a, g (e a) = f a := hσ
  have hmat : (Matrix.of fun a b : Fin 5 => U (f a) b) =
      (Matrix.of fun a b : Fin 5 => U (g a) b).submatrix e id := by
    ext a b
    simp [Matrix.submatrix_apply, he a]
  rw [hmat, Matrix.det_permute]
  rw [Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h, g]

/-- The image of a 5-subset `t ⊆ Fin n` under `i.succAbove` is a 5-subset of `Fin (n + 1)`
with the exact same `minor5` (for `deleteCol`). -/
theorem minor5_deleteCol {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i : Fin (n + 1))
    {t : Finset (Fin n)} (ht : t ∈ sets5 n) :
    (minor5 (deleteCol U i) t).natAbs = (minor5 U (t.image i.succAbove)).natAbs := by
  have htcard : t.card = 5 := (Finset.mem_powersetCard.mp ht).2
  simp only [minor5, htcard, ↓reduceDIte]
  let f : Fin 5 → Fin (n + 1) := fun a => i.succAbove (t.orderEmbOfFin htcard a)
  have hf_inj : Function.Injective f :=
    (Fin.succAbove_right_injective).comp (t.orderEmbOfFin htcard).injective
  have himg : Finset.univ.image f = t.image i.succAbove := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨t.orderEmbOfFin htcard a, Finset.orderEmbOfFin_mem t htcard a, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hrange : y ∈ Set.range (t.orderEmbOfFin htcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨a, ha⟩ := hrange
      exact ⟨a, by rw [ha]⟩
  have h := det_natAbs_eq_minor5 U f hf_inj
  rw [himg] at h
  exact h

/-! ### Part 1: Deletion preserves zonotope, lattice, and normalized volume -/

theorem deleteCol_inLatSpan {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i : Fin (n + 1)) :
    inLatSpan (deleteCol U i) U :=
  fun k => AddSubgroup.subset_closure ⟨i.succAbove k, rfl⟩

theorem deleteCol_centered_subset {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i : Fin (n + 1)) :
    centeredZonotope (deleteCol U i) ⊆ centeredZonotope U := by
  rintro p ⟨c, hc, rfl⟩
  refine ⟨i.insertNth 0 c, ?_, ?_⟩
  · intro l
    refine Fin.succAboveCases (i := i) ?_ ?_ l
    · simp
    · intro k; simp [hc k]
  · rw [Fin.sum_univ_succAbove _ i]
    simp [deleteCol]

theorem deleteCol_minorAbsSum_le {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i : Fin (n + 1)) :
    minorAbsSum (deleteCol U i) ≤ minorAbsSum U := by
  unfold minorAbsSum
  let emb : Finset (Fin n) → Finset (Fin (n + 1)) := fun t => t.image i.succAbove
  have hemb_inj : Set.InjOn emb (sets5 n) := by
    intro t₁ _ t₂ _ h
    exact Finset.image_injective Fin.succAbove_right_injective h
  have hemb_sub : (sets5 n).image emb ⊆ sets5 (n + 1) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    rw [sets5, Finset.mem_powersetCard] at ht ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, ht.2]
  calc ∑ t ∈ sets5 n, (minor5 (deleteCol U i) t).natAbs
      = ∑ t ∈ sets5 n, (minor5 U (emb t)).natAbs :=
        Finset.sum_congr rfl fun t ht => minor5_deleteCol U i ht
    _ = ∑ u ∈ (sets5 n).image emb, (minor5 U u).natAbs :=
        (Finset.sum_image (f := fun u => (minor5 U u).natAbs) hemb_inj).symm
    _ ≤ ∑ u ∈ sets5 (n + 1), (minor5 U u).natAbs :=
        Finset.sum_le_sum_of_subset hemb_sub

theorem deleteCol_minorGcd_dvd {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i : Fin (n + 1)) :
    minorGcd U ∣ minorGcd (deleteCol U i) := by
  apply Finset.dvd_gcd
  intro t ht
  rw [minor5_deleteCol U i ht]
  apply minorGcd_dvd_minor U
  rw [sets5, Finset.mem_powersetCard] at ht ⊢
  exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, ht.2]⟩

/-- Deletion preserves or decreases the normalized volume `S(U)`. -/
theorem deleteCol_normVol_le {n : ℕ} {U : Fin (n + 1) → Fin 5 → ℤ} {i : Fin (n + 1)}
    (hspan' : Spanning (deleteCol U i)) :
    normVol (deleteCol U i) ≤ normVol U := by
  have hgcd_pos' : 0 < minorGcd (deleteCol U i) := minorGcd_pos_of_spanning hspan'
  have hgcd_dvd : minorGcd U ∣ minorGcd (deleteCol U i) := deleteCol_minorGcd_dvd U i
  have hgcd_ne : minorGcd U ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hgcd_dvd; omega
  have hgcd_le : minorGcd U ≤ minorGcd (deleteCol U i) := Nat.le_of_dvd hgcd_pos' hgcd_dvd
  have hsum_le : minorAbsSum (deleteCol U i) ≤ minorAbsSum U :=
    deleteCol_minorAbsSum_le U i
  exact Nat.div_le_div hsum_le hgcd_le hgcd_ne

/-! ### Part 2: Signed grouping preserves zonotope, lattice, and normalized volume -/

theorem groupCol_inLatSpan {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) (i j : Fin (n + 1)) (s : ℤ) :
    inLatSpan (groupCol U i j s) U := by
  intro k
  unfold groupCol
  split_ifs
  · exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨j, rfl⟩)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) s)
  · exact AddSubgroup.subset_closure ⟨i.succAbove k, rfl⟩

theorem groupCol_centered_subset {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ)
    {i j : Fin (n + 1)} (hij : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    centeredZonotope (groupCol U i j s) ⊆ centeredZonotope U := by
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hij.symm
  rintro p ⟨c, hc, rfl⟩
  refine ⟨i.insertNth (-(s : ℝ) * c k₀) c, ?_, ?_⟩
  · intro l
    refine Fin.succAboveCases (i := i) ?_ ?_ l
    · simp only [Fin.insertNth_apply_same, abs_mul, abs_neg]
      have habs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
      rw [habs, one_mul]
      exact hc k₀
    · intro k
      simp [hc k]
  · rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hrest : ∑ k ∈ Finset.univ.erase k₀, c k • toR (groupCol U i j s k) =
        ∑ k ∈ Finset.univ.erase k₀, c k • toR (U (i.succAbove k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hne : i.succAbove k ≠ j := by
        intro h
        apply (Finset.mem_erase.mp hk).1
        exact Fin.succAbove_right_injective (h.trans hk₀.symm)
      simp [groupCol, hne]
    rw [hrest]
    simp only [groupCol, hk₀, ↓reduceIte, toR_sub, toR_zsmul, smul_sub, smul_smul, neg_mul, neg_smul]
    rw [mul_comm (s : ℝ) (c k₀)]
    abel

/-- Auxiliary determinant bound for signed grouping on a 5-subset `t ∈ sets5 n`. -/
theorem minor5_groupCol_bounds {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ)
    {i j : Fin (n + 1)} (hij : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {t : Finset (Fin n)} (ht : t ∈ sets5 n) :
    (if j ∈ t.image i.succAbove then
      (minor5 (groupCol U i j s) t).natAbs ≤
        (minor5 U (t.image i.succAbove)).natAbs +
          (minor5 U (insert i ((t.image i.succAbove).erase j))).natAbs
    else
      (minor5 (groupCol U i j s) t).natAbs = (minor5 U (t.image i.succAbove)).natAbs) ∧
    minorGcd U ∣ (minor5 (groupCol U i j s) t).natAbs := by
  have htcard : t.card = 5 := (Finset.mem_powersetCard.mp ht).2
  let f : Fin 5 → Fin (n + 1) := fun a => i.succAbove (t.orderEmbOfFin htcard a)
  have hf_inj : Function.Injective f :=
    (Fin.succAbove_right_injective).comp (t.orderEmbOfFin htcard).injective
  have himg_f : Finset.univ.image f = t.image i.succAbove := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨t.orderEmbOfFin htcard a, Finset.orderEmbOfFin_mem t htcard a, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hrange : y ∈ Set.range (t.orderEmbOfFin htcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨a, ha⟩ := hrange
      exact ⟨a, by rw [ha]⟩
  have hu_mem : t.image i.succAbove ∈ sets5 (n + 1) := by
    rw [sets5, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, htcard]⟩
  by_cases hj : j ∈ t.image i.succAbove
  · simp only [hj, ↓reduceIte]
    -- Find the unique row index `a₀ : Fin 5` with `f a₀ = j`
    have hj' : j ∈ Finset.univ.image f := himg_f.symm ▸ hj
    obtain ⟨a₀, -, ha₀⟩ := Finset.mem_image.mp hj'
    let M₁ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun a b => U (f a) b
    let f₂ : Fin 5 → Fin (n + 1) := Function.update f a₀ i
    let M₂ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun a b => U (f₂ a) b
    have hf₂_inj : Function.Injective f₂ := by
      intro a b hab
      by_cases ha : a = a₀ <;> by_cases hb : b = a₀
      · rw [ha, hb]
      · exfalso
        dsimp only [f₂] at hab
        rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact Fin.succAbove_ne i _ hab.symm
      · exfalso
        dsimp only [f₂] at hab
        rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact Fin.succAbove_ne i _ hab
      · dsimp only [f₂] at hab
        rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hf_inj hab
    have himg_f₂ : Finset.univ.image f₂ = insert i ((t.image i.succAbove).erase j) := by
      rw [← himg_f]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, f₂]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases ha : a = a₀
        · left; simp [ha]
        · right
          simp only [Function.update_of_ne ha]
          refine ⟨fun h => ha (hf_inj (h.trans ha₀.symm)), a, rfl⟩
      · rintro (rfl | ⟨hxj, a, rfl⟩)
        · exact ⟨a₀, by simp⟩
        · have ha : a ≠ a₀ := fun h => hxj (by rw [h, ha₀])
          exact ⟨a, by simp [Function.update_of_ne ha]⟩
    have hu₂_mem : insert i ((t.image i.succAbove).erase j) ∈ sets5 (n + 1) := by
      rw [← himg_f₂, sets5, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf₂_inj, Finset.card_univ, Fintype.card_fin]⟩
    -- Express the grouped matrix as `M₁.updateRow a₀ (U j - s • U i)`
    have hmat_eq : (Matrix.of fun a b : Fin 5 => groupCol U i j s (t.orderEmbOfFin htcard a) b) =
        M₁.updateRow a₀ (M₁ a₀ + (-s) • U i) := by
      ext a b
      by_cases ha : a = a₀
      · subst ha
        simp [M₁, Matrix.updateRow_self, groupCol, f, ha₀, sub_eq_add_neg]
      · have hne : f a ≠ j := fun h => ha (hf_inj (h.trans ha₀.symm))
        simp [M₁, Matrix.updateRow_ne ha, groupCol, f, hne]
    have hM₂_eq : M₂ = M₁.updateRow a₀ (U i) := by
      ext a b
      by_cases ha : a = a₀
      · subst ha; simp [M₂, M₁, f₂]
      · simp [M₂, M₁, f₂, Matrix.updateRow_ne ha, Function.update_of_ne ha]
    have hdet_eq : minor5 (groupCol U i j s) t = M₁.det - s * M₂.det := by
      simp only [minor5, htcard, ↓reduceDIte]
      rw [hmat_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.updateRow_eq_self, hM₂_eq]
      ring
    have h1 : M₁.det.natAbs = (minor5 U (t.image i.succAbove)).natAbs := by
      rw [← himg_f]; exact det_natAbs_eq_minor5 U f hf_inj
    have h2 : M₂.det.natAbs = (minor5 U (insert i ((t.image i.succAbove).erase j))).natAbs := by
      rw [← himg_f₂]; exact det_natAbs_eq_minor5 U f₂ hf₂_inj
    have hs_abs : s.natAbs = 1 := by rcases hs with rfl | rfl <;> rfl
    constructor
    · rw [hdet_eq]
      calc (M₁.det - s * M₂.det).natAbs
          ≤ M₁.det.natAbs + (s * M₂.det).natAbs := Int.natAbs_sub_le _ _
        _ = M₁.det.natAbs + s.natAbs * M₂.det.natAbs := by rw [Int.natAbs_mul]
        _ = (minor5 U (t.image i.succAbove)).natAbs +
            (minor5 U (insert i ((t.image i.succAbove).erase j))).natAbs := by
          rw [hs_abs, one_mul, h1, h2]
    · rw [hdet_eq]
      have hd1 : (minorGcd U : ℤ) ∣ M₁.det := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, h1]
        exact minorGcd_dvd_minor U hu_mem
      have hd2 : (minorGcd U : ℤ) ∣ M₂.det := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, h2]
        exact minorGcd_dvd_minor U hu₂_mem
      have hd : (minorGcd U : ℤ) ∣ M₁.det - s * M₂.det :=
        dvd_sub hd1 (dvd_mul_of_dvd_right hd2 s)
      rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
  · simp only [hj, ↓reduceIte]
    have hmat_eq : (Matrix.of fun a b : Fin 5 => groupCol U i j s (t.orderEmbOfFin htcard a) b) =
        Matrix.of fun a b : Fin 5 => U (f a) b := by
      ext a b
      have hne : f a ≠ j := fun h => hj (himg_f ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
      simp [groupCol, f, hne]
    have heq : (minor5 (groupCol U i j s) t).natAbs = (minor5 U (t.image i.succAbove)).natAbs := by
      simp only [minor5, htcard, ↓reduceDIte]
      rw [hmat_eq, ← himg_f]
      exact det_natAbs_eq_minor5 U f hf_inj
    exact ⟨heq, heq ▸ minorGcd_dvd_minor U hu_mem⟩

theorem groupCol_minorAbsSum_le {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ)
    {i j : Fin (n + 1)} (hij : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    minorAbsSum (groupCol U i j s) ≤ minorAbsSum U := by
  unfold minorAbsSum
  let emb₁ : Finset (Fin n) → Finset (Fin (n + 1)) := fun t => t.image i.succAbove
  let emb₂ : Finset (Fin n) → Finset (Fin (n + 1)) := fun t => insert i ((t.image i.succAbove).erase j)
  let S_j : Finset (Finset (Fin n)) := (sets5 n).filter (fun t => j ∈ emb₁ t)
  -- Step 1: bound each term by `|minor U (emb₁ t)| + (if j ∈ emb₁ t then |minor U (emb₂ t)| else 0)`
  have hterm : ∀ t ∈ sets5 n, (minor5 (groupCol U i j s) t).natAbs ≤
      (minor5 U (emb₁ t)).natAbs + if j ∈ emb₁ t then (minor5 U (emb₂ t)).natAbs else 0 := by
    intro t ht
    have hb := (minor5_groupCol_bounds U hij hs ht).1
    by_cases hj : j ∈ emb₁ t
    · simp only [emb₁, emb₂] at hj ⊢; simp only [hj, ↓reduceIte] at hb ⊢; exact hb
    · simp only [emb₁] at hj ⊢; simp only [hj, ↓reduceIte, add_zero] at hb ⊢; exact le_of_eq hb
  have hsum1 : ∑ t ∈ sets5 n, (minor5 (groupCol U i j s) t).natAbs ≤
      (∑ t ∈ sets5 n, (minor5 U (emb₁ t)).natAbs) +
      (∑ t ∈ S_j, (minor5 U (emb₂ t)).natAbs) := by
    calc ∑ t ∈ sets5 n, (minor5 (groupCol U i j s) t).natAbs
        ≤ ∑ t ∈ sets5 n, ((minor5 U (emb₁ t)).natAbs +
            if j ∈ emb₁ t then (minor5 U (emb₂ t)).natAbs else 0) :=
          Finset.sum_le_sum hterm
      _ = (∑ t ∈ sets5 n, (minor5 U (emb₁ t)).natAbs) +
          (∑ t ∈ sets5 n, if j ∈ emb₁ t then (minor5 U (emb₂ t)).natAbs else 0) :=
          Finset.sum_add_distrib
      _ = (∑ t ∈ sets5 n, (minor5 U (emb₁ t)).natAbs) +
          (∑ t ∈ S_j, (minor5 U (emb₂ t)).natAbs) := by
          rw [Finset.sum_filter]
  -- Step 2: `emb₁` is injective on `sets5 n`, `emb₂` is injective on `S_j`, and their images are disjoint subsets of `sets5 (n + 1)`
  have hemb₁_inj : Set.InjOn emb₁ (sets5 n) := fun _ _ _ _ h =>
    Finset.image_injective Fin.succAbove_right_injective h
  have hemb₂_inj : Set.InjOn emb₂ S_j := by
    intro t₁ ht₁ t₂ ht₂ h
    have hj₁ : j ∈ emb₁ t₁ := (Finset.mem_filter.mp ht₁).2
    have hj₂ : j ∈ emb₁ t₂ := (Finset.mem_filter.mp ht₂).2
    have hi₁ : i ∉ (emb₁ t₁).erase j := by
      intro hm
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hm)
      exact Fin.succAbove_ne i k hk
    have hi₂ : i ∉ (emb₁ t₂).erase j := by
      intro hm
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hm)
      exact Fin.succAbove_ne i k hk
    have herase : (emb₁ t₁).erase j = (emb₁ t₂).erase j := by
      have h' := congrArg (fun u => u.erase i) h
      simpa [emb₂, Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h'
    have himg : emb₁ t₁ = emb₁ t₂ := by
      rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, herase]
    exact Finset.image_injective Fin.succAbove_right_injective himg
  have hdisj : Disjoint ((sets5 n).image emb₁) (S_j.image emb₂) := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨t₂, _, h2⟩ := Finset.mem_image.mp hu₂
    have hi_in : i ∈ emb₁ t₁ := by rw [← h2]; exact Finset.mem_insert_self i _
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi_in
    exact Fin.succAbove_ne i k hk
  have hsub₁ : (sets5 n).image emb₁ ⊆ sets5 (n + 1) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    rw [sets5, Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, ht.2]⟩
  have hsub₂ : S_j.image emb₂ ⊆ sets5 (n + 1) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ht5, hj⟩ := Finset.mem_filter.mp ht
    have htcard : t.card = 5 := (Finset.mem_powersetCard.mp ht5).2
    have hi_not : i ∉ (emb₁ t).erase j := by
      intro hm
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hm)
      exact Fin.succAbove_ne i k hk
    rw [sets5, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hj,
      Finset.card_image_of_injective _ Fin.succAbove_right_injective, htcard]
  calc ∑ t ∈ sets5 n, (minor5 (groupCol U i j s) t).natAbs
      ≤ (∑ t ∈ sets5 n, (minor5 U (emb₁ t)).natAbs) +
        (∑ t ∈ S_j, (minor5 U (emb₂ t)).natAbs) := hsum1
    _ = (∑ u ∈ (sets5 n).image emb₁, (minor5 U u).natAbs) +
        (∑ u ∈ S_j.image emb₂, (minor5 U u).natAbs) := by
        rw [Finset.sum_image hemb₁_inj, Finset.sum_image hemb₂_inj]
    _ = ∑ u ∈ (sets5 n).image emb₁ ∪ S_j.image emb₂, (minor5 U u).natAbs :=
        (Finset.sum_union hdisj).symm
    _ ≤ ∑ u ∈ sets5 (n + 1), (minor5 U u).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.union_subset hsub₁ hsub₂)

theorem groupCol_minorGcd_dvd {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ)
    {i j : Fin (n + 1)} (hij : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    minorGcd U ∣ minorGcd (groupCol U i j s) := by
  apply Finset.dvd_gcd
  intro t ht
  exact (minor5_groupCol_bounds U hij hs ht).2

/-- Signed grouping preserves or decreases the normalized volume `S(U)`. -/
theorem groupCol_normVol_le {n : ℕ} {U : Fin (n + 1) → Fin 5 → ℤ}
    {i j : Fin (n + 1)} (hij : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hspan' : Spanning (groupCol U i j s)) :
    normVol (groupCol U i j s) ≤ normVol U := by
  have hgcd_pos' : 0 < minorGcd (groupCol U i j s) := minorGcd_pos_of_spanning hspan'
  have hgcd_dvd : minorGcd U ∣ minorGcd (groupCol U i j s) := groupCol_minorGcd_dvd U hij hs
  have hgcd_ne : minorGcd U ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hgcd_dvd; omega
  have hgcd_le : minorGcd U ≤ minorGcd (groupCol U i j s) := Nat.le_of_dvd hgcd_pos' hgcd_dvd
  have hsum_le : minorAbsSum (groupCol U i j s) ≤ minorAbsSum U :=
    groupCol_minorAbsSum_le U hij hs
  exact Nat.div_le_div hsum_le hgcd_le hgcd_ne

/-! ### Part 3: Bundled single-step reduction structure -/

/-- A valid single-column reduction `U → U'` in dimension 5 (either deletion or signed grouping)
that preserves `Spanning`, `Cosimple`, centered zonotope containment, sublattice, and `normVol`. -/
structure ValidReduction {n : ℕ} (U : Fin (n + 1) → Fin 5 → ℤ) where
  U' : Fin n → Fin 5 → ℤ
  spanning : Spanning U'
  cosimple : Cosimple U'
  inLat : inLatSpan U' U
  centered_sub : centeredZonotope U' ⊆ centeredZonotope U
  normVol_le : normVol U' ≤ normVol U

/-- Build a `ValidReduction` from a deletion `deleteCol U i` that preserves `Spanning` and `Cosimple`. -/
def ValidReduction.ofDelete {n : ℕ} {U : Fin (n + 1) → Fin 5 → ℤ} (i : Fin (n + 1))
    (hspan' : Spanning (deleteCol U i)) (hcos' : Cosimple (deleteCol U i)) :
    ValidReduction U where
  U' := deleteCol U i
  spanning := hspan'
  cosimple := hcos'
  inLat := deleteCol_inLatSpan U i
  centered_sub := deleteCol_centered_subset U i
  normVol_le := deleteCol_normVol_le hspan'

/-- Build a `ValidReduction` from a signed grouping `groupCol U i j s` (`i ≠ j`, `s = ±1`)
that preserves `Spanning` and `Cosimple`. -/
def ValidReduction.ofGroup {n : ℕ} {U : Fin (n + 1) → Fin 5 → ℤ} {i j : Fin (n + 1)}
    (hij : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hspan' : Spanning (groupCol U i j s)) (hcos' : Cosimple (groupCol U i j s)) :
    ValidReduction U where
  U' := groupCol U i j s
  spanning := hspan'
  cosimple := hcos'
  inLat := groupCol_inLatSpan U i j s
  centered_sub := groupCol_centered_subset U hij hs
  normVol_le := groupCol_normVol_le hij hs hspan'

end CosimpleZonotope5D
