import CosimpleZonotope5D.Grouping
import CosimpleZonotope5D.SixColumn
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Gale rows, cleanliness, events, and the singleton reduction theorem

For a spanning list `U : Fin (5 + k) → Fin 5 → ℤ`, a Gale representation
`P : Fin (5 + k) → Fin k → ℝ` has columns forming a basis of `ker (evalMap U)`.

We prove:
* `exists_galeRows`: every spanning `U : Fin (5 + k) → Fin 5 → ℤ` has a Gale representation `P`
  whose rows span `ℝ^k`.
* `clean_of_cosimple`: if `U` is cosimple, its Gale rows `P` are `Clean` (nonzero and
  pairwise distinct up to sign).
* `exists_orth_avoiding`: given `H ≠ 0` in `ℝ^k` and a finite set of vectors not parallel to `H`,
  there exists `x ∈ H^⊥` not orthogonal to any vector in the set.
* `validReduction_of_singleton`: any singleton event (unary `P i` or signed pair `P i ± P j`)
  of `P` yields a `ValidReduction U` (deletion or signed grouping preserving `Spanning`,
  `Cosimple`, `inLatSpan`, `centeredZonotope`, and `normVol`).
-/

open Finset

namespace CosimpleZonotope5D

/-- Euclidean dot product on `ℝ^k`. -/
def dotR {k : ℕ} (u v : Fin k → ℝ) : ℝ := ∑ a, u a * v a

theorem dotR_self_pos {k : ℕ} {u : Fin k → ℝ} (hu : u ≠ 0) : 0 < dotR u u := by
  have hex : ∃ a, u a ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨a₀, ha₀⟩ := hex
  have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin k)), 0 ≤ u a * u a :=
    fun a _ => mul_self_nonneg (u a)
  have hpos : 0 < u a₀ * u a₀ := mul_self_pos.mpr ha₀
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ a₀))

theorem dotR_add_right {k : ℕ} (u v w : Fin k → ℝ) :
    dotR u (v + w) = dotR u v + dotR u w := by
  simp only [dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotR_add_left {k : ℕ} (u v w : Fin k → ℝ) :
    dotR (u + v) w = dotR u w + dotR v w := by
  simp only [dotR, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotR_sub_left {k : ℕ} (u v w : Fin k → ℝ) :
    dotR (u - v) w = dotR u w - dotR v w := by
  simp only [dotR, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dotR_smul_right {k : ℕ} (r : ℝ) (u v : Fin k → ℝ) :
    dotR u (r • v) = r * dotR u v := by
  simp only [dotR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _; ring

theorem dotR_smul_left {k : ℕ} (r : ℝ) (u v : Fin k → ℝ) :
    dotR (r • u) v = r * dotR u v := by
  simp only [dotR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _; ring

theorem dotR_comm {k : ℕ} (u v : Fin k → ℝ) : dotR u v = dotR v u := by
  simp only [dotR]
  apply Finset.sum_congr rfl; intro a _; ring

/-- Two vectors in `ℝ^k` are parallel if one is a nonzero scalar multiple of the other
(equivalently `∃ r : ℝ, r ≠ 0 ∧ u = r • v`). -/
def Parallel {k : ℕ} (u v : Fin k → ℝ) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ u = r • v

theorem parallel_refl {k : ℕ} (u : Fin k → ℝ) : Parallel u u :=
  ⟨1, one_ne_zero, by simp⟩

theorem parallel_symm {k : ℕ} {u v : Fin k → ℝ} (h : Parallel u v) : Parallel v u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r⁻¹, inv_ne_zero hr, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

theorem parallel_trans {k : ℕ} {u v w : Fin k → ℝ} (h1 : Parallel u v) (h2 : Parallel v w) :
    Parallel u w := by
  obtain ⟨r₁, hr₁, rfl⟩ := h1
  obtain ⟨r₂, hr₂, rfl⟩ := h2
  exact ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, by rw [smul_smul]⟩

/-- Finite hyperplane avoidance inside `H^⊥`: given `H ≠ 0` in `ℝ^k` and a finite set `S`
of vectors not scalar multiples of `H`, there exists `x ∈ H^⊥` with `dotR v x ≠ 0` for all `v ∈ S`. -/
theorem exists_orth_avoiding {k : ℕ} (H : Fin k → ℝ) (hH : H ≠ 0)
    (S : Finset (Fin k → ℝ)) (hS : ∀ v ∈ S, ∀ r : ℝ, v ≠ r • H) :
    ∃ x : Fin k → ℝ, dotR H x = 0 ∧ ∀ v ∈ S, dotR v x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [dotR], by simp⟩
  | @insert w S hw ih =>
    have hS' : ∀ v ∈ S, ∀ r : ℝ, v ≠ r • H := fun v hv => hS v (Finset.mem_insert_of_mem hv)
    obtain ⟨x, hxH, hxS⟩ := ih hS'
    -- Project `w` orthogonally onto `H^⊥`
    let c : ℝ := dotR w H / dotR H H
    let y : Fin k → ℝ := w - c • H
    have hHH : 0 < dotR H H := dotR_self_pos hH
    have hyH : dotR H y = 0 := by
      simp only [y, dotR_comm H (w - c • H), dotR_sub_left, dotR_smul_left, c]
      rw [div_mul_cancel₀ _ hHH.ne', sub_self]
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hS w (Finset.mem_insert_self w S) c
      exact sub_eq_zero.mp hy0
    have hwy : 0 < dotR w y := by
      have h1 : dotR y y = dotR w y := by
        calc dotR y y = dotR (w - c • H) y := rfl
          _ = dotR w y - c * dotR H y := by rw [dotR_sub_left, dotR_smul_left]
          _ = dotR w y := by rw [hyH, mul_zero, sub_zero]
      rw [← h1]
      exact dotR_self_pos hy_ne
    -- Avoid the finitely many bad values of `t` where `dotR v (x + t • y) = 0`
    let bad : Finset ℝ := insert (-dotR w x / dotR w y) (S.image fun v => -dotR v x / dotR v y)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨x + t • y, ?_, ?_⟩
    · rw [dotR_add_right, dotR_smul_right, hxH, hyH, mul_zero, add_zero]
    · intro v hv
      rw [dotR_add_right, dotR_smul_right]
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · intro h0
        apply ht
        have ht_eq : t = -dotR v x / dotR v y := by
          field_simp [hwy.ne']
          linarith
        rw [ht_eq]
        exact Finset.mem_insert_self _ _
      · -- Wait: `ht` says `t ∉ bad`, so `t ≠ -dotR w x / dotR w y` and `∀ v ∈ S, t ≠ -dotR v x / dotR v y`
        by_cases hvy : dotR v y = 0
        · rw [hvy, mul_zero, add_zero]; exact hxS v hvS
        · intro h0
          apply ht
          apply Finset.mem_insert_of_mem
          refine Finset.mem_image.mpr ⟨v, hvS, ?_⟩
          field_simp [hvy]
          linarith

/-! ### Gale rows and cleanliness -/

/-- `GaleRows U P` says the `k` columns of `P : Fin n → Fin k → ℝ` form a basis of
`ker (evalMap U)`. -/
structure GaleRows {d n k : ℕ} (U : Fin n → Fin d → ℤ) (P : Fin n → Fin k → ℝ) : Prop where
  ker_iff : ∀ c : Fin n → ℝ, ∑ i, c i • toR (U i) = 0 ↔ ∃ x : Fin k → ℝ, ∀ i, c i = dotR (P i) x
  full_rank : ∀ x : Fin k → ℝ, (∀ i, dotR (P i) x = 0) → x = 0

/-- The rows of a Gale representation span `ℝ^k`. -/
theorem GaleRows.rows_span {d n k : ℕ} {U : Fin n → Fin d → ℤ} {P : Fin n → Fin k → ℝ}
    (hG : GaleRows U P) : Submodule.span ℝ (Set.range P) = ⊤ := by
  by_contra hne
  have hlt : Submodule.span ℝ (Set.range P) < ⊤ := lt_top_iff_ne_top.mpr hne
  -- Find a nonzero linear functional vanishing on `span (range P)`
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let x : Fin k → ℝ := fun a => φ (Pi.single a 1)
  have hφ_eq : ∀ v : Fin k → ℝ, φ v = dotR v x := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotR, x]
    apply Finset.sum_congr rfl; intro a _
    congr 2; ext j; simp [Pi.single_apply, eq_comm]
  have hx0 : x = 0 := by
    apply hG.full_rank
    intro i
    rw [← hφ_eq (P i)]
    exact hφ_ker (Submodule.subset_span ⟨i, rfl⟩)
  apply hφ_ne
  apply LinearMap.ext; intro v
  rw [hφ_eq v, hx0]
  simp [dotR]

/-- Every spanning list `U : Fin (5 + k) → Fin 5 → ℤ` admits a Gale representation `P`. -/
theorem exists_galeRows {k : ℕ} {U : Fin (5 + k) → Fin 5 → ℤ} (hspan : Spanning U) :
    ∃ P : Fin (5 + k) → Fin k → ℝ, GaleRows U P := by
  have hdim : Module.finrank ℝ (LinearMap.ker (evalMap U)) = k := by
    have h := finrank_ker_evalMap hspan
    omega
  let b : Module.Basis (Fin k) ℝ (LinearMap.ker (evalMap U)) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker (evalMap U)) hdim
  let P : Fin (5 + k) → Fin k → ℝ := fun i a => (b a : Fin (5 + k) → ℝ) i
  refine ⟨P, ?_, ?_⟩
  · intro c
    constructor
    · intro hc
      have hmem : c ∈ LinearMap.ker (evalMap U) := hc
      refine ⟨fun a => b.repr ⟨c, hmem⟩ a, fun i => ?_⟩
      have hsum := b.sum_repr ⟨c, hmem⟩
      have hi := congrFun (congrArg Subtype.val hsum) i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hi
      rw [← hi]
      simp only [dotR, P]
      apply Finset.sum_congr rfl; intro a _; ring
    · rintro ⟨x, hx⟩
      have hc : c = (∑ a : Fin k, x a • (b a : Fin (5 + k) → ℝ)) := by
        funext i
        rw [hx i]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotR, P]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hc]
      have hmem : (∑ a : Fin k, x a • b a : LinearMap.ker (evalMap U)).1 ∈
          LinearMap.ker (evalMap U) := (∑ a : Fin k, x a • b a).2
      have hval : (∑ a : Fin k, x a • b a : LinearMap.ker (evalMap U)).1 =
          ∑ a : Fin k, x a • (b a : Fin (5 + k) → ℝ) := by
        rw [Submodule.coe_sum]
        apply Finset.sum_congr rfl; intro a _; rfl
      rw [← hval]
      exact hmem
  · intro x hx
    have hsum0 : (∑ a : Fin k, x a • b a) = 0 := by
      apply Subtype.ext
      funext i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      have := hx i
      simp only [dotR, P] at this
      rw [← this]
      apply Finset.sum_congr rfl; intro a _; ring
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent x hsum0
    exact funext hli

/-- Clean Gale rows: every row is nonzero and no two distinct rows are equal or opposite. -/
def Clean {n k : ℕ} (P : Fin n → Fin k → ℝ) : Prop :=
  (∀ i, P i ≠ 0) ∧ ∀ i j, i ≠ j → P i ≠ P j ∧ P i ≠ -P j

theorem clean_of_cosimple {d n k : ℕ} {U : Fin n → Fin d → ℤ} {P : Fin n → Fin k → ℝ}
    (hG : GaleRows U P) (hcos : Cosimple U) : Clean P := by
  obtain ⟨lam, hsum, hne, habs⟩ := hcos
  obtain ⟨x, hx⟩ := (hG.ker_iff lam).mp hsum
  constructor
  · intro i hi
    apply hne i
    rw [hx i, hi]
    simp [dotR]
  · intro i j hij
    constructor
    · intro hEq
      apply habs i j hij
      rw [hx i, hx j, hEq]
    · intro hNeg
      apply habs i j hij
      rw [hx i, hx j, hNeg]
      have h1 : dotR (-P j) x = -dotR (P j) x := by
        simp only [dotR, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [h1, abs_neg]

/-! ### Labelled events and singletons -/

/-- A labelled event on `n` rows: either a unary row `i`, or a signed pair `i, j` (`i < j`, `s ∈ {1, -1}`). -/
inductive Event (n : ℕ) where
  | unary (i : Fin n) : Event n
  | pair (i j : Fin n) (hlt : i < j) (s : Bool) : Event n
  deriving DecidableEq

/-- Sign `±1` associated to a boolean (`true ↦ 1`, `false ↦ -1`). -/
def signOfBool (b : Bool) : ℤ := if b then 1 else -1

theorem signOfBool_eq (b : Bool) : signOfBool b = 1 ∨ signOfBool b = -1 := by
  cases b <;> simp [signOfBool]

/-- Vector of an event for Gale rows `P`. -/
def eventVec {n k : ℕ} (P : Fin n → Fin k → ℝ) : Event n → (Fin k → ℝ)
  | .unary i => P i
  | .pair i j _ b => P i + (signOfBool b : ℝ) • P j

theorem eventVec_ne_zero {n k : ℕ} {P : Fin n → Fin k → ℝ} (hclean : Clean P)
    (e : Event n) : eventVec P e ≠ 0 := by
  cases e with
  | unary i => exact hclean.1 i
  | pair i j hlt b =>
    cases b
    · simp only [eventVec, signOfBool, Bool.false_eq_true, ↓reduceIte, Int.cast_neg,
        Int.cast_one, neg_smul, one_smul]
      intro h0
      exact (hclean.2 i j hlt.ne).1 (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0))
    · simp only [eventVec, signOfBool, ↓reduceIte, Int.cast_one, one_smul]
      intro h0
      exact (hclean.2 i j hlt.ne).2 (eq_neg_of_add_eq_zero_left h0)

/-- An event `e` is a singleton if no other labelled event has a parallel vector. -/
def IsSingleton {n k : ℕ} (P : Fin n → Fin k → ℝ) (e : Event n) : Prop :=
  ∀ e' : Event n, Parallel (eventVec P e') (eventVec P e) → e' = e

/-! ### Singleton Reduction Theorem -/

/-- Helper: if `e` is a singleton of `P` and `e'` is a different event, then `eventVec P e'` is
not any scalar multiple of `eventVec P e`. -/
theorem eventVec_ne_smul_of_singleton {n k : ℕ} {P : Fin n → Fin k → ℝ}
    (hclean : Clean P) {e e' : Event n} (hsing : IsSingleton P e) (hne : e' ≠ e) (r : ℝ) :
    eventVec P e' ≠ r • eventVec P e := by
  intro h
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [zero_smul] at h
    exact eventVec_ne_zero hclean e' h
  · exact hne (hsing e' ⟨r, hr, h⟩)

/-- **Singleton Reduction Theorem**: a singleton event of the Gale rows `P` of a spanning
cosimple list `U : Fin (n + 1) → Fin 5 → ℤ` produces a `ValidReduction U` (either deletion
or signed grouping) preserving `Spanning`, `Cosimple`, `inLatSpan`, `centeredZonotope`,
and `normVol`. -/
theorem validReduction_of_singleton {n k : ℕ} {U : Fin (n + 1) → Fin 5 → ℤ}
    {P : Fin (n + 1) → Fin k → ℝ} (hG : GaleRows U P)
    (hspan : Spanning U) (hclean : Clean P) {e : Event (n + 1)} (hsing : IsSingleton P e) :
    Nonempty (ValidReduction U) := by
  classical
  cases e with
  | unary i =>
    -- Case 1: unary singleton `P i` -> delete column `i`
    have hH : P i ≠ 0 := hclean.1 i
    -- Spanning of `deleteCol U i`
    have hspan' : Spanning (deleteCol U i) := by
      have hdep : ∑ l, dotR (P l) (P i) • toR (U l) = 0 :=
        (hG.ker_iff _).mpr ⟨P i, fun _ => rfl⟩
      have hci : dotR (P i) (P i) ≠ 0 := (dotR_self_pos hH).ne'
      rw [Spanning, eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      refine Fin.succAboveCases (i := i) ?_ ?_ l
      · -- Express `toR (U i)` as a linear combination of `deleteCol U i`
        rw [Fin.sum_univ_succAbove _ i] at hdep
        have hUi : toR (U i) =
            ∑ m : Fin n, (-(dotR (P (i.succAbove m)) (P i) / dotR (P i) (P i))) •
              toR (deleteCol U i m) := by
          have h1 : dotR (P i) (P i) • toR (U i) =
              - ∑ m : Fin n, dotR (P (i.succAbove m)) (P i) • toR (U (i.succAbove m)) :=
            eq_neg_of_add_eq_zero_left hdep
          have h2 : toR (U i) = (dotR (P i) (P i))⁻¹ • (dotR (P i) (P i) • toR (U i)) := by
            rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
          rw [h2, h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro m _
          rw [smul_smul, ← neg_smul]
          congr 1
          simp [div_eq_mul_inv, mul_comm]
        dsimp only
        rw [hUi]
        exact Submodule.sum_mem _ fun m _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      · intro m
        exact Submodule.subset_span ⟨m, rfl⟩
    -- Cosimple of `deleteCol U i` via `exists_orth_avoiding`
    let S_unary : Finset (Fin k → ℝ) := Finset.univ.image (fun m : Fin n => P (i.succAbove m))
    let S_add : Finset (Fin k → ℝ) :=
      (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
        |>.image (fun p => P (i.succAbove p.1) + P (i.succAbove p.2))
    let S_sub : Finset (Fin k → ℝ) :=
      (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
        |>.image (fun p => P (i.succAbove p.1) - P (i.succAbove p.2))
    let S : Finset (Fin k → ℝ) := S_unary ∪ (S_add ∪ S_sub)
    have hS : ∀ v ∈ S, ∀ r : ℝ, v ≠ r • P i := by
      intro v hv r
      rcases Finset.mem_union.mp hv with h1 | h23
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1
        have hne : Event.unary (i.succAbove m) ≠ Event.unary i := by
          intro h; exact Fin.succAbove_ne i m (Event.unary.inj h)
        exact eventVec_ne_smul_of_singleton hclean hsing hne r
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · obtain ⟨⟨m₁, m₂⟩, hm, rfl⟩ := Finset.mem_image.mp h2
          have hlt : i.succAbove m₁ < i.succAbove m₂ :=
            (Fin.succAboveOrderEmb i).strictMono (Finset.mem_filter.mp hm).2
          have hne : Event.pair (i.succAbove m₁) (i.succAbove m₂) hlt true ≠ Event.unary i := by
            intro h; cases h
          have hev := eventVec_ne_smul_of_singleton hclean hsing hne r
          simpa [eventVec, signOfBool] using hev
        · obtain ⟨⟨m₁, m₂⟩, hm, rfl⟩ := Finset.mem_image.mp h3
          have hlt : i.succAbove m₁ < i.succAbove m₂ :=
            (Fin.succAboveOrderEmb i).strictMono (Finset.mem_filter.mp hm).2
          have hne : Event.pair (i.succAbove m₁) (i.succAbove m₂) hlt false ≠ Event.unary i := by
            intro h; cases h
          have hev := eventVec_ne_smul_of_singleton hclean hsing hne r
          simpa [eventVec, signOfBool, sub_eq_add_neg] using hev
    obtain ⟨x, hxH, hxS⟩ := exists_orth_avoiding (P i) hH S hS
    have hcos' : Cosimple (deleteCol U i) := by
      refine ⟨fun m => dotR (P (i.succAbove m)) x, ?_, ?_, ?_⟩
      · have hdep : ∑ l, dotR (P l) x • toR (U l) = 0 :=
          (hG.ker_iff _).mpr ⟨x, fun _ => rfl⟩
        rw [Fin.sum_univ_succAbove _ i, hxH, zero_smul, zero_add] at hdep
        exact hdep
      · intro m
        exact hxS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
      · intro m₁ m₂ hm
        -- WLOG `m₁ < m₂`
        have hpair : ∀ a b : Fin n, a < b →
            |dotR (P (i.succAbove a)) x| ≠ |dotR (P (i.succAbove b)) x| := by
          intro a b hab heq
          rcases abs_eq_abs.mp heq with hEq | hNeg
          · have hmem : P (i.succAbove a) - P (i.succAbove b) ∈ S := by
              apply Finset.mem_union_right
              apply Finset.mem_union_right
              refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
              simp [hab]
            exact hxS _ hmem (by rw [dotR_sub_left, hEq, sub_self])
          · have hmem : P (i.succAbove a) + P (i.succAbove b) ∈ S := by
              apply Finset.mem_union_right
              apply Finset.mem_union_left
              refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
              simp [hab]
            exact hxS _ hmem (by rw [dotR_add_left, hNeg, neg_add_cancel])
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · exact hpair m₁ m₂ hlt
        · exact (hpair m₂ m₁ hgt).symm
    exact ⟨ValidReduction.ofDelete i hspan' hcos'⟩
  | pair i j hlt b =>
    -- Case 2: signed pair singleton `P i + s • P j` -> `groupCol U i j s`
    let s : ℤ := signOfBool b
    have hs : s = 1 ∨ s = -1 := signOfBool_eq b
    have hij : i ≠ j := hlt.ne
    let H : Fin k → ℝ := P i + (s : ℝ) • P j
    have hH : H ≠ 0 := eventVec_ne_zero hclean (Event.pair i j hlt b)
    obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hij.symm
    -- Helper identity relating `∑ l, c l • U l` to `groupCol U i j s`
    have hrew : ∀ c : Fin (n + 1) → ℝ,
        ∑ l, c l • toR (U l) =
          (c i + (s : ℝ) * c j) • toR (U i) +
            ∑ m : Fin n, c (i.succAbove m) • toR (groupCol U i j s m) := by
      intro c
      rw [Fin.sum_univ_succAbove _ i, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have hrest : ∑ m ∈ Finset.univ.erase k₀, c (i.succAbove m) • toR (groupCol U i j s m) =
          ∑ m ∈ Finset.univ.erase k₀, c (i.succAbove m) • toR (U (i.succAbove m)) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hne : i.succAbove m ≠ j := by
          intro h
          exact (Finset.mem_erase.mp hm).1 (Fin.succAbove_right_injective (h.trans hk₀.symm))
        simp [groupCol, hne]
      rw [hrest]
      simp only [groupCol, hk₀, ↓reduceIte, toR_sub, toR_zsmul, smul_sub, smul_smul, add_smul]
      rw [mul_comm (c j) (s : ℝ)]
      abel
    -- Spanning of `groupCol U i j s`
    have hspan' : Spanning (groupCol U i j s) := by
      have hdep : ∑ l, dotR (P l) H • toR (U l) = 0 :=
        (hG.ker_iff _).mpr ⟨H, fun _ => rfl⟩
      rw [hrew] at hdep
      have hcoef : dotR (P i) H + (s : ℝ) * dotR (P j) H = dotR H H := by
        simp only [H, dotR_add_left, dotR_smul_left]
      rw [hcoef] at hdep
      have hHH : dotR H H ≠ 0 := (dotR_self_pos hH).ne'
      have hUi_mem : toR (U i) ∈ Submodule.span ℝ (Set.range fun m => toR (groupCol U i j s m)) := by
        have h1 : dotR H H • toR (U i) =
            - ∑ m : Fin n, dotR (P (i.succAbove m)) H • toR (groupCol U i j s m) :=
          eq_neg_of_add_eq_zero_left hdep
        have h2 : toR (U i) = (dotR H H)⁻¹ • (dotR H H • toR (U i)) := by
          rw [smul_smul, inv_mul_cancel₀ hHH, one_smul]
        rw [h2, h1, smul_neg]
        let M := Submodule.span ℝ (Set.range fun m => toR (groupCol U i j s m))
        exact Submodule.neg_mem M (Submodule.smul_mem M _ (Submodule.sum_mem M fun m _ =>
          Submodule.smul_mem M _ (Submodule.subset_span ⟨m, rfl⟩)))
      rw [Spanning, eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      refine Fin.succAboveCases (i := i) ?_ ?_ l
      · exact hUi_mem
      · intro m
        dsimp only
        by_cases hm : i.succAbove m = j
        · have hUj : toR (U j) = toR (groupCol U i j s m) + (s : ℝ) • toR (U i) := by
            simp only [groupCol, hm, ↓reduceIte, toR_sub, toR_zsmul]
            abel
          rw [hm, hUj]
          exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self m))
            (Submodule.smul_mem _ _ hUi_mem)
        · have hEq : U (i.succAbove m) = groupCol U i j s m := by simp [groupCol, hm]
          rw [hEq]
          exact Submodule.subset_span (Set.mem_range_self m)
    -- Cosimple of `groupCol U i j s` via `exists_orth_avoiding`
    let S_unary : Finset (Fin k → ℝ) := Finset.univ.image (fun m : Fin n => P (i.succAbove m))
    let S_add : Finset (Fin k → ℝ) :=
      (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
        |>.image (fun p => P (i.succAbove p.1) + P (i.succAbove p.2))
    let S_sub : Finset (Fin k → ℝ) :=
      (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
        |>.image (fun p => P (i.succAbove p.1) - P (i.succAbove p.2))
    let S : Finset (Fin k → ℝ) := S_unary ∪ (S_add ∪ S_sub)
    have hS : ∀ v ∈ S, ∀ r : ℝ, v ≠ r • H := by
      intro v hv r
      rcases Finset.mem_union.mp hv with h1 | h23
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1
        have hne : Event.unary (i.succAbove m) ≠ Event.pair i j hlt b := by intro h; cases h
        exact eventVec_ne_smul_of_singleton hclean hsing hne r
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · obtain ⟨⟨m₁, m₂⟩, hm, rfl⟩ := Finset.mem_image.mp h2
          have hlt' : i.succAbove m₁ < i.succAbove m₂ :=
            (Fin.succAboveOrderEmb i).strictMono (Finset.mem_filter.mp hm).2
          have hne : Event.pair (i.succAbove m₁) (i.succAbove m₂) hlt' true ≠
              Event.pair i j hlt b := by
            intro h
            have hi := congrArg (fun ev => match ev with | .unary a => a | .pair a _ _ _ => a) h
            exact Fin.succAbove_ne i m₁ hi
          have hev := eventVec_ne_smul_of_singleton hclean hsing hne r
          simpa [eventVec, signOfBool, H, s] using hev
        · obtain ⟨⟨m₁, m₂⟩, hm, rfl⟩ := Finset.mem_image.mp h3
          have hlt' : i.succAbove m₁ < i.succAbove m₂ :=
            (Fin.succAboveOrderEmb i).strictMono (Finset.mem_filter.mp hm).2
          have hne : Event.pair (i.succAbove m₁) (i.succAbove m₂) hlt' false ≠
              Event.pair i j hlt b := by
            intro h
            have hi := congrArg (fun ev => match ev with | .unary a => a | .pair a _ _ _ => a) h
            exact Fin.succAbove_ne i m₁ hi
          have hev := eventVec_ne_smul_of_singleton hclean hsing hne r
          simpa [eventVec, signOfBool, sub_eq_add_neg, H, s] using hev
    obtain ⟨x, hxH, hxS⟩ := exists_orth_avoiding H hH S hS
    have hcos' : Cosimple (groupCol U i j s) := by
      refine ⟨fun m => dotR (P (i.succAbove m)) x, ?_, ?_, ?_⟩
      · have hdep : ∑ l, dotR (P l) x • toR (U l) = 0 :=
          (hG.ker_iff _).mpr ⟨x, fun _ => rfl⟩
        rw [hrew] at hdep
        have hcoef : dotR (P i) x + (s : ℝ) * dotR (P j) x = 0 := by
          simpa [H, dotR_add_left, dotR_smul_left] using hxH
        rw [hcoef, zero_smul, zero_add] at hdep
        exact hdep
      · intro m
        exact hxS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
      · intro m₁ m₂ hm
        have hpair : ∀ a b' : Fin n, a < b' →
            |dotR (P (i.succAbove a)) x| ≠ |dotR (P (i.succAbove b')) x| := by
          intro a b' hab heq
          rcases abs_eq_abs.mp heq with hEq | hNeg
          · have hmem : P (i.succAbove a) - P (i.succAbove b') ∈ S := by
              apply Finset.mem_union_right
              apply Finset.mem_union_right
              refine Finset.mem_image.mpr ⟨(a, b'), ?_, rfl⟩
              simp [hab]
            exact hxS _ hmem (by rw [dotR_sub_left, hEq, sub_self])
          · have hmem : P (i.succAbove a) + P (i.succAbove b') ∈ S := by
              apply Finset.mem_union_right
              apply Finset.mem_union_left
              refine Finset.mem_image.mpr ⟨(a, b'), ?_, rfl⟩
              simp [hab]
            exact hxS _ hmem (by rw [dotR_add_left, hNeg, neg_add_cancel])
        rcases lt_or_gt_of_ne hm with hlt' | hgt'
        · exact hpair m₁ m₂ hlt'
        · exact (hpair m₂ m₁ hgt').symm
    exact ⟨ValidReduction.ofGroup hij hs hspan' hcos'⟩

end CosimpleZonotope5D
