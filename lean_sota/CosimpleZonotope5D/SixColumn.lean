import CosimpleZonotope5D.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Six-column strong-list lemma in dimension 5

In dimension 5, a spanning cosimple list `W : Fin 6 → Fin 5 → ℤ` of 6 columns has
1-dimensional kernel spanned by the signed `5 × 5` cofactor vector. Hence its
`5 × 5` maximal minors are automatically nonzero and pairwise distinct in absolute value,
so `W` is already a strong list (`StrongList5 W`) fitting in `1 • K[W]`.
-/

open Finset

namespace CosimpleZonotope5D

/-- The signed cofactor dependence `∑_k (-1)^k det(W without k) W_k = 0` in dimension 5. -/
theorem cofactor_dependence5 (W : Fin 6 → Fin 5 → ℤ) (b : Fin 5) :
    ∑ k : Fin 6, (-1 : ℤ) ^ k.val * minor6 W k * W k b = 0 := by
  let N : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of fun k c => Fin.cases (W k b) (fun c' => W k c') c
  have h0 : N.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := 0) (j := b.succ) (Fin.succ_ne_zero b).symm
    intro k; simp [N]
  rw [Matrix.det_succ_column_zero] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro k _
  simp only [N, minor6, Matrix.of_apply, Fin.cases_zero]
  have hsub : (Matrix.of fun k c => Fin.cases (W k b) (fun c' => W k c') c : Matrix (Fin 6) (Fin 6) ℤ).submatrix
      k.succAbove Fin.succ = Matrix.of fun a c : Fin 5 => W (k.succAbove a) c := by
    ext a c; simp
  rw [hsub]
  ring

/-- The linear map `c ↦ ∑ k, c k • toR (U k)` from `ℝ^n` to `ℝ^d`. -/
def evalMap {d n : ℕ} (U : Fin n → Fin d → ℤ) : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun c := ∑ k, c k • toR (U k)
  map_add' c₁ c₂ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [Pi.add_apply, add_smul]
  map_smul' r c := by
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro k _; rw [Pi.smul_apply, smul_eq_mul, smul_smul]

theorem evalMap_range_eq_top_of_spanning {d n : ℕ} {U : Fin n → Fin d → ℤ}
    (hspan : Spanning U) : LinearMap.range (evalMap U) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  refine ⟨Pi.single k (1 : ℝ), ?_⟩
  simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem finrank_ker_evalMap {d n : ℕ} {U : Fin n → Fin d → ℤ}
    (hspan : Spanning U) : Module.finrank ℝ (LinearMap.ker (evalMap U)) + d = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (evalMap U)
  rw [evalMap_range_eq_top_of_spanning hspan, finrank_top,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  omega

/-- Every 5-element subset of `Fin 6` is the image of `k.succAbove` for some `k : Fin 6`. -/
theorem exists_minor6_ne_zero_of_spanning {W : Fin 6 → Fin 5 → ℤ}
    (hspan : Spanning W) : ∃ k : Fin 6, minor6 W k ≠ 0 := by
  obtain ⟨s, hs, hne⟩ := exists_minor5_ne_zero_of_spanning hspan
  have hscard : s.card = 5 := (Finset.mem_powersetCard.mp hs).2
  have hcompl_card : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hscard]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl_card
  have hseq : s = Finset.univ.erase k := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have : x ∈ Finset.univ \ s ↔ x = k := by rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
    tauto
  have hemb : ∀ a : Fin 5, s.orderEmbOfFin hscard a = k.succAbove a := by
    have h1 : (s.orderEmbOfFin hscard : Fin 5 ↪o Fin 6) = Fin.succAboveOrderEmb k := by
      apply RelEmbedding.ext
      intro a
      -- Two order embeddings `Fin 5 ↪o Fin 6` with the same range are equal
      have hrange : Set.range (s.orderEmbOfFin hscard) = Set.range (Fin.succAboveOrderEmb k) := by
        rw [Finset.range_orderEmbOfFin, hseq]
        ext x
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and, Set.mem_range, Fin.succAboveOrderEmb_apply]
        exact ⟨fun hx => Fin.exists_succAbove_eq hx, fun ⟨a', ha'⟩ => ha' ▸ Fin.succAbove_ne k a'⟩
      have huniq := OrderEmbedding.eq_of_range_eq hrange
      exact congrFun (congrArg DFunLike.coe huniq) a
    intro a
    exact congrFun (congrArg DFunLike.coe h1) a
  refine ⟨k, ?_⟩
  simp only [minor5, hscard, ↓reduceDIte] at hne
  have hm : minor6 W k = (Matrix.of fun a b : Fin 5 => W (s.orderEmbOfFin hscard a) b).det := by
    unfold minor6
    congr 1
    ext a b
    simp [hemb a]
  rw [hm]
  exact hne

/-- **Six-column strong-list lemma (`m = 6` in `dim 5`).**
Every spanning cosimple list of 6 integer vectors in `ℤ^5` is automatically a strong list. -/
theorem six_column_strong (W : Fin 6 → Fin 5 → ℤ)
    (hspan : Spanning W) (hcos : Cosimple W) : StrongList5 W := by
  obtain ⟨lam, hlam_sum, hlam_ne, hlam_abs⟩ := hcos
  let m : Fin 6 → ℝ := fun k => (((-1 : ℤ) ^ k.val * minor6 W k : ℤ) : ℝ)
  have hm_ker : m ∈ LinearMap.ker (evalMap W) := by
    rw [LinearMap.mem_ker]
    funext b
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, toR_apply, smul_eq_mul, Pi.zero_apply, m]
    have hc := cofactor_dependence5 W b
    exact_mod_cast hc
  have hlam_ker : lam ∈ LinearMap.ker (evalMap W) := by
    rw [LinearMap.mem_ker]
    exact hlam_sum
  have hm_ne : m ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_minor6_ne_zero_of_spanning hspan
    intro hm0
    have hmk := congrFun hm0 k
    simp only [m, Pi.zero_apply] at hmk
    have hint : (-1 : ℤ) ^ k.val * minor6 W k = 0 := by exact_mod_cast hmk
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hk hint
  have hdim : Module.finrank ℝ (LinearMap.ker (evalMap W)) = 1 := by
    have h := finrank_ker_evalMap hspan
    omega
  -- In a 1-dimensional space, `m` spans `ker (evalMap W)`, so `lam = r • m`
  have hm_sub_ne : (⟨m, hm_ker⟩ : LinearMap.ker (evalMap W)) ≠ 0 := by
    intro h; exact hm_ne (congrArg Subtype.val h)
  have hspan_m : Submodule.span ℝ ({(⟨m, hm_ker⟩ : LinearMap.ker (evalMap W))} :
      Set (LinearMap.ker (evalMap W))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hm_sub_ne, hdim]
  have hmem : (⟨lam, hlam_ker⟩ : LinearMap.ker (evalMap W)) ∈
      Submodule.span ℝ ({(⟨m, hm_ker⟩ : LinearMap.ker (evalMap W))} :
        Set (LinearMap.ker (evalMap W))) := by
    rw [hspan_m]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hlam_eq : ∀ k, lam k = r * m k := fun k => by
    have := congrFun (congrArg Subtype.val hr) k
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hr_ne : r ≠ 0 := by
    intro hr0
    have := hlam_eq 0
    rw [hr0, zero_mul] at this
    exact hlam_ne 0 this
  have hminor_abs : ∀ k, |lam k| = |r| * |(minor6 W k : ℝ)| := by
    intro k
    rw [hlam_eq k, abs_mul]
    congr 1
    simp only [m, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
  constructor
  · intro k hk
    have := hlam_eq k
    simp only [m, hk, mul_zero, Int.cast_zero] at this
    exact hlam_ne k this
  · intro k l hkl habs
    apply hlam_abs k l hkl
    rw [hminor_abs k, hminor_abs l]
    have habsR : |(minor6 W k : ℝ)| = |(minor6 W l : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast habs
    rw [habsR]

/-- A spanning cosimple 6-column list in `ℤ^5` immediately gives unit containment. -/
theorem six_column_unit_containment (W : Fin 6 → Fin 5 → ℤ)
    (hspan : Spanning W) (hcos : Cosimple W) :
    StrongList5 W ∧ inLatSpan W W ∧ centeredZonotope W ⊆ centeredZonotope W :=
  ⟨six_column_strong W hspan hcos, inLatSpan_refl W, Set.Subset.rfl⟩

end CosimpleZonotope5D
