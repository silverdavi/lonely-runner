import CosimpleZonotope5D.Gale
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Elementary counting reduction for `k > d` (and `n ≥ 11` in dimension 5)

Proves `exists_singleton_of_gt_dim`: every spanning clean list of `d + k` rows in `ℝ^k`
with `k > d` admits a singleton event (unary or signed pair).

In dimension 5 (`d = 5`), this gives `validReduction_of_ge_11`: every spanning cosimple
list `U : Fin (n + 1) → Fin 5 → ℤ` with `n ≥ 10` (i.e. at least 11 columns) unconditionally
admits a `ValidReduction U` preserving `Spanning`, `Cosimple`, `inLatSpan`, `centeredZonotope`,
and `normVol`.
-/

open Finset

namespace CosimpleZonotope5D

/-! ### Support of a vector in `ℝ^k` -/

noncomputable def supp {k : ℕ} (v : Fin k → ℝ) : Finset (Fin k) :=
  by classical exact Finset.univ.filter (fun a => v a ≠ 0)

theorem mem_supp {k : ℕ} {v : Fin k → ℝ} {a : Fin k} : a ∈ supp v ↔ v a ≠ 0 := by
  classical simp [supp]

theorem supp_eq_of_parallel {k : ℕ} {u v : Fin k → ℝ} (h : Parallel u v) : supp u = supp v := by
  obtain ⟨r, hr, rfl⟩ := h
  ext a
  simp [mem_supp, hr]

theorem supp_nonempty_of_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) : (supp v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hv
  funext a
  by_contra ha
  have : a ∈ supp v := mem_supp.mpr ha
  rw [h] at this
  exact Finset.notMem_empty a this

/-! ### The `k^2` basic directions in `ℝ^k` -/

/-- The `k^2` basic directions: `k` axes `e_a` and `2 * C(k, 2)` diagonals `e_a ± e_b` (`a < b`). -/
inductive BasicDir (k : ℕ) where
  | axis (a : Fin k) : BasicDir k
  | diag (a b : Fin k) (hlt : a < b) (s : Bool) : BasicDir k
  deriving DecidableEq

/-- The standard vector in `ℝ^k` representing a basic direction. -/
def basicVec {k : ℕ} : BasicDir k → (Fin k → ℝ)
  | .axis a => Pi.single a (1 : ℝ)
  | .diag a b _ s => Pi.single a (1 : ℝ) + (signOfBool s : ℝ) • Pi.single b (1 : ℝ)

theorem basicVec_axis_apply {k : ℕ} (a x : Fin k) :
    basicVec (BasicDir.axis a) x = if x = a then 1 else 0 := by
  simp [basicVec, Pi.single_apply]

theorem basicVec_diag_apply {k : ℕ} (a b : Fin k) (hlt : a < b) (s : Bool) (x : Fin k) :
    basicVec (BasicDir.diag a b hlt s) x =
      (if x = a then 1 else 0) + (signOfBool s : ℝ) * (if x = b then 1 else 0) := by
  simp [basicVec, Pi.single_apply]

theorem supp_basicVec_axis {k : ℕ} (a : Fin k) :
    supp (basicVec (BasicDir.axis a)) = {a} := by
  ext x
  simp only [mem_supp, basicVec_axis_apply, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

theorem supp_basicVec_diag {k : ℕ} (a b : Fin k) (hlt : a < b) (s : Bool) :
    supp (basicVec (BasicDir.diag a b hlt s)) = {a, b} := by
  ext x
  simp only [mem_supp, basicVec_diag_apply, Finset.mem_insert, Finset.mem_singleton]
  have hab : a ≠ b := hlt.ne
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb
      rcases signOfBool_eq s with hs | hs <;> simp [hxa, hs]
    · simp [hxa, hxb]

theorem card_supp_basicVec_le_two {k : ℕ} (bd : BasicDir k) : (supp (basicVec bd)).card ≤ 2 := by
  cases bd with
  | axis a => rw [supp_basicVec_axis]; norm_num
  | diag a b hlt s =>
    rw [supp_basicVec_diag, Finset.card_pair hlt.ne]

/-- Distinct basic directions are never parallel. -/
theorem basicVec_eq_of_parallel {k : ℕ} {d₁ d₂ : BasicDir k}
    (h : Parallel (basicVec d₁) (basicVec d₂)) : d₁ = d₂ := by
  have hsupp := supp_eq_of_parallel h
  obtain ⟨r, hr, hEq⟩ := h
  cases d₁ with
  | axis a₁ =>
    cases d₂ with
    | axis a₂ =>
      rw [supp_basicVec_axis, supp_basicVec_axis, Finset.singleton_inj] at hsupp
      rw [hsupp]
    | diag a₂ b₂ hlt₂ s₂ =>
      rw [supp_basicVec_axis, supp_basicVec_diag] at hsupp
      have hcard := congrArg Finset.card hsupp
      rw [Finset.card_singleton, Finset.card_pair hlt₂.ne] at hcard
      omega
  | diag a₁ b₁ hlt₁ s₁ =>
    cases d₂ with
    | axis a₂ =>
      rw [supp_basicVec_diag, supp_basicVec_axis] at hsupp
      have hcard := congrArg Finset.card hsupp
      rw [Finset.card_singleton, Finset.card_pair hlt₁.ne] at hcard
      omega
    | diag a₂ b₂ hlt₂ s₂ =>
      rw [supp_basicVec_diag, supp_basicVec_diag] at hsupp
      have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin k)) := hsupp ▸ Finset.mem_insert_self a₁ {b₁}
      have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin k)) :=
        hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
      have ha : a₁ = a₂ := by
        rcases ha₁ with rfl | rfl
        · rfl
        · rcases hb₁ with rfl | rfl
          · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
          · exact absurd hlt₁ (lt_irrefl _)
      have hb : b₁ = b₂ := by
        subst ha
        rcases hb₁ with h1 | rfl
        · exact absurd h1 hlt₁.ne'
        · rfl
      subst ha; subst hb
      have h1 := congrFun hEq a₁
      have h2 := congrFun hEq b₁
      simp only [basicVec_diag_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, hlt₁.ne, hlt₁.ne',
        mul_zero, add_zero, mul_one, zero_add] at h1 h2
      have hr1 : r = 1 := by linarith
      rw [hr1, one_mul] at h2
      have hs : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> simp [signOfBool] at h2 ⊢
        all_goals linarith
      rw [hs]

/-- At most one basic direction can be parallel to any given vector `w`. -/
theorem parallel_basicVec_unique {k : ℕ} {w : Fin k → ℝ} {d₁ d₂ : BasicDir k}
    (h1 : Parallel w (basicVec d₁)) (h2 : Parallel w (basicVec d₂)) : d₁ = d₂ :=
  basicVec_eq_of_parallel (parallel_trans (parallel_symm h1) h2)

/-- Explicit finite list of all `k^2` basic directions. -/
def allBasicDirs (k : ℕ) : Finset (BasicDir k) :=
  (Finset.univ.image BasicDir.axis) ∪
    (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2))
      |>.biUnion fun p =>
        if h : p.1 < p.2 then {BasicDir.diag p.1 p.2 h true, BasicDir.diag p.1 p.2 h false}
        else ∅)

theorem mem_allBasicDirs {k : ℕ} (bd : BasicDir k) : bd ∈ allBasicDirs k := by
  cases bd with
  | axis a =>
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  | diag a b hlt s =>
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), by simp [hlt], ?_⟩
    simp only [hlt, ↓reduceDIte]
    cases s <;> simp

theorem card_allBasicDirs (k : ℕ) : (allBasicDirs k).card = k * k := by
  unfold allBasicDirs
  have hdisj : Disjoint (Finset.univ.image (BasicDir.axis (k := k)))
      (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2))
        |>.biUnion fun p =>
          if h : p.1 < p.2 then {BasicDir.diag p.1 p.2 h true, BasicDir.diag p.1 p.2 h false}
          else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    rw [Finset.mem_biUnion] at hx2
    obtain ⟨⟨p1, p2⟩, _, hp⟩ := hx2
    split_ifs at hp with h
    · simp at hp
    · simp at hp
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : (Finset.univ.image (BasicDir.axis (k := k))).card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => BasicDir.axis.inj h),
      Finset.card_univ, Fintype.card_fin]
  have hpair_disj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)) : Set (Fin k × Fin k))
      (fun p => if h : p.1 < p.2 then {BasicDir.diag p.1 p.2 h true, BasicDir.diag p.1 p.2 h false} else (∅ : Finset (BasicDir k))) := by
    intro p hp q hq hpq
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    simp only [Function.onFun, hp', hq', ↓reduceDIte, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_singleton]
    rintro x (rfl | rfl) (h | h) <;>
      exact hpq (Prod.ext (by injection h) (by injection h))
  rw [h1, Finset.card_biUnion hpair_disj]
  -- Count ordered pairs `p.1 < p.2` in `Fin k × Fin k`: `2 * #{a < b} + k = k * k`
  have hlt_card : 2 * ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card + k = k * k := by
    let P_lt := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
    let P_gt := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.2 < p.1)
    let P_eq := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2)
    have hgt_eq : P_gt.card = P_lt.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; refine ⟨(p.2, p.1), ?_, by simp⟩
        simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    have heq_card : P_eq.card = k := by
      have hbi : P_eq = Finset.univ.image (fun a : Fin k => (a, a)) := by
        ext ⟨a, b⟩; simp [P_eq, eq_comm]
      rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hpart : P_lt ∪ (P_gt ∪ P_eq) = Finset.univ := by
      ext ⟨a, b⟩
      simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (lt_trichotomy a b).imp_right Or.symm
    have hd1 : Disjoint P_lt (P_gt ∪ P_eq) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with h2 | rfl
      · exact lt_asymm h1 h2
      · exact lt_irrefl _ h1
    have hd2 : Disjoint P_gt P_eq := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [P_gt, P_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      subst h2; exact lt_irrefl _ h1
    have htot := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hgt_eq, heq_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    dsimp only [P_lt] at htot
    omega
  rw [show ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
      (if h : p.1 < p.2 then ({BasicDir.diag p.1 p.2 h true, BasicDir.diag p.1 p.2 h false} : Finset (BasicDir k)) else ∅).card =
      2 * ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card by
    have : ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
        (if h : p.1 < p.2 then ({BasicDir.diag p.1 p.2 h true, BasicDir.diag p.1 p.2 h false} : Finset (BasicDir k)) else ∅).card =
        ∑ _p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp only [hp', ↓reduceDIte]
      rw [Finset.card_pair]; intro h; cases h
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]]
  omega

/-! ### Single extra row hits at most 3 basic directions -/

/-- A basic direction `bd` is hit by an extra row `v` (together with basis vectors `e_a`) if
`bd` is parallel to `v` or to `v ± e_a` for some `a : Fin k`. -/
def HitBySingle {k : ℕ} (v : Fin k → ℝ) (bd : BasicDir k) : Prop :=
  Parallel v (basicVec bd) ∨
    ∃ a : Fin k, Parallel (v + Pi.single a (1 : ℝ)) (basicVec bd) ∨
      Parallel (v - Pi.single a (1 : ℝ)) (basicVec bd)

/-- Every nonzero vector `v ≠ ± e_a` hits at most 3 basic directions via `v` and `v ± e_a`. -/
theorem card_hitBySingle_le_three {k : ℕ} (v : Fin k → ℝ)
    (hv0 : v ≠ 0) (hvclean : ∀ a : Fin k, v ≠ Pi.single a (1 : ℝ) ∧ v ≠ -Pi.single a (1 : ℝ)) :
    (by classical exact ((allBasicDirs k).filter (HitBySingle v)).card) ≤ 3 := by
  classical
  set H := (allBasicDirs k).filter (HitBySingle v)
  have hsupp_pos : 1 ≤ (supp v).card := Finset.card_pos.mpr (supp_nonempty_of_ne_zero hv0)
  -- Helper: adding `± e_a` cannot shrink support by more than 1
  have hsub_add : ∀ (a : Fin k) (σ : ℝ), (supp v).erase a ⊆ supp (v + σ • Pi.single a (1 : ℝ)) := by
    intro a σ x hx
    rw [Finset.mem_erase, mem_supp] at hx
    rw [mem_supp]
    simp [Pi.single_eq_of_ne hx.1, hx.2]
  have hcard_add : ∀ (a : Fin k) (σ : ℝ),
      (supp v).card ≤ (supp (v + σ • Pi.single a (1 : ℝ))).card + 1 := by
    intro a σ
    have h1 := Finset.card_le_card (hsub_add a σ)
    have h2 : (supp v).card - 1 ≤ ((supp v).erase a).card := Finset.pred_card_le_card_erase
    omega
  -- Helper: normalize `v - e_a` to `v + (-1) • e_a`
  have hsub_eq : ∀ a : Fin k, v - Pi.single a (1 : ℝ) = v + (-1 : ℝ) • Pi.single a (1 : ℝ) := by
    intro a; funext x; simp [sub_eq_add_neg]
  by_cases h4 : 4 ≤ (supp v).card
  · -- Case `|supp v| ≥ 4`: H is empty!
    have hH : H = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro bd hbd
      have hhit : HitBySingle v bd := (Finset.mem_filter.mp hbd).2
      have hbd2 := card_supp_basicVec_le_two bd
      rcases hhit with hpar | ⟨a, hpar | hpar⟩
      · rw [← supp_eq_of_parallel hpar] at hbd2; omega
      · have h1 := hcard_add a 1
        simp only [one_smul] at h1
        rw [supp_eq_of_parallel hpar] at h1; omega
      · have h1 := hcard_add a (-1)
        rw [← hsub_eq a, supp_eq_of_parallel hpar] at h1; omega
    rw [hH, Finset.card_empty]; norm_num
  by_cases h3 : (supp v).card = 3
  · -- Case `|supp v| = 3`: each `bd ∈ H` must cancel some `a ∈ supp v`, uniquely determining `v ± e_a`
    have hmap : ∀ bd ∈ H, ∃ a ∈ supp v,
        (v a = -1 ∧ Parallel (v + Pi.single a 1) (basicVec bd)) ∨
        (v a = 1 ∧ Parallel (v - Pi.single a 1) (basicVec bd)) := by
      intro bd hbd
      have hhit : HitBySingle v bd := (Finset.mem_filter.mp hbd).2
      have hbd2 := card_supp_basicVec_le_two bd
      rcases hhit with hpar | ⟨a, hpar | hpar⟩
      · rw [← supp_eq_of_parallel hpar] at hbd2; omega
      · have ha : a ∈ supp v := by
          by_contra ha
          have hsub : supp v ⊆ supp (v + Pi.single a (1 : ℝ)) := by
            intro x hx
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            rw [mem_supp] at hx ⊢
            simp [Pi.single_eq_of_ne hxa, hx]
          have := Finset.card_le_card hsub
          rw [supp_eq_of_parallel hpar] at this; omega
        have hzero : v a + 1 = 0 := by
          by_contra hnz
          have hsub : supp v ⊆ supp (v + Pi.single a (1 : ℝ)) := by
            intro x hx
            by_cases hxa : x = a
            · subst hxa; rw [mem_supp]; simp [hnz]
            · rw [mem_supp] at hx ⊢; simp [Pi.single_eq_of_ne hxa, hx]
          have := Finset.card_le_card hsub
          rw [supp_eq_of_parallel hpar] at this; omega
        exact ⟨a, ha, Or.inl ⟨by linarith, hpar⟩⟩
      · have ha : a ∈ supp v := by
          by_contra ha
          have hsub : supp v ⊆ supp (v - Pi.single a (1 : ℝ)) := by
            intro x hx
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            rw [mem_supp] at hx ⊢
            simp [Pi.single_eq_of_ne hxa, hx]
          have := Finset.card_le_card hsub
          rw [supp_eq_of_parallel hpar] at this; omega
        have hzero : v a - 1 = 0 := by
          by_contra hnz
          have hsub : supp v ⊆ supp (v - Pi.single a (1 : ℝ)) := by
            intro x hx
            by_cases hxa : x = a
            · subst hxa; rw [mem_supp]; simp [hnz]
            · rw [mem_supp] at hx ⊢; simp [Pi.single_eq_of_ne hxa, hx]
          have := Finset.card_le_card hsub
          rw [supp_eq_of_parallel hpar] at this; omega
        exact ⟨a, ha, Or.inr ⟨by linarith, hpar⟩⟩
    -- Inject `H` into `supp v` (which has card 3)
    have hle : H.card ≤ (supp v).card := by
      have hmap' : ∀ bd : BasicDir k, bd ∈ H → ∃ a ∈ supp v,
          (v a = -1 ∧ Parallel (v + Pi.single a 1) (basicVec bd)) ∨
          (v a = 1 ∧ Parallel (v - Pi.single a 1) (basicVec bd)) := hmap
      have hkpos : 0 < k := by
        have := Finset.card_le_univ (supp v)
        rw [Fintype.card_fin] at this; omega
      let f : BasicDir k → Fin k := fun bd =>
        if hbd : bd ∈ H then (hmap' bd hbd).choose else ⟨0, hkpos⟩
      have hf_mem : ∀ bd ∈ H, f bd ∈ supp v := fun bd hbd => by
        simp only [f, hbd, ↓reduceDIte]
        exact (hmap' bd hbd).choose_spec.1
      have hf_prop : ∀ bd ∈ H,
          (v (f bd) = -1 ∧ Parallel (v + Pi.single (f bd) 1) (basicVec bd)) ∨
          (v (f bd) = 1 ∧ Parallel (v - Pi.single (f bd) 1) (basicVec bd)) := fun bd hbd => by
        simp only [f, hbd, ↓reduceDIte]
        exact (hmap' bd hbd).choose_spec.2
      have hf_inj : Set.InjOn f H := by
        intro bd₁ hbd₁ bd₂ hbd₂ heq
        have h₁ := hf_prop bd₁ hbd₁
        have h₂ := hf_prop bd₂ hbd₂
        rw [heq] at h₁
        rcases h₁ with ⟨hv1, hp1⟩ | ⟨hv1, hp1⟩ <;> rcases h₂ with ⟨hv2, hp2⟩ | ⟨hv2, hp2⟩
        · exact parallel_basicVec_unique hp1 hp2
        · linarith
        · linarith
        · exact parallel_basicVec_unique hp1 hp2
      exact Finset.card_le_card_of_injOn f hf_mem hf_inj
    omega
  by_cases h2 : (supp v).card = 2
  · -- Case `|supp v| = 2`: `supp v = {a, b}` with `a < b`; `H` is a proper subset of the 4 basic dirs on `{a, b}`
    obtain ⟨x, y, hxy, hsupp_eq⟩ := Finset.card_eq_two.mp h2
    -- Order `a < b`
    have hex_ab : ∃ a b : Fin k, a < b ∧ supp v = {a, b} := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, y, hlt, hsupp_eq⟩
      · exact ⟨y, x, hgt, by rw [hsupp_eq, Finset.pair_comm]⟩
    obtain ⟨a, b, hlt, hsupp_ab⟩ := hex_ab
    let Q : Finset (BasicDir k) :=
      {BasicDir.axis a, BasicDir.axis b, BasicDir.diag a b hlt true, BasicDir.diag a b hlt false}
    have hH_sub_Q : H ⊆ Q := by
      intro bd hbd
      have hhit : HitBySingle v bd := (Finset.mem_filter.mp hbd).2
      -- First show `supp (basicVec bd) ⊆ {a, b}`
      have hsupp_sub : supp (basicVec bd) ⊆ {a, b} := by
        rcases hhit with hpar | ⟨c, hpar | hpar⟩
        · rw [← supp_eq_of_parallel hpar, hsupp_ab]
        · by_cases hc : c ∈ ({a, b} : Finset (Fin k))
          · rw [← supp_eq_of_parallel hpar]
            intro z hz
            rw [mem_supp] at hz
            by_contra hz_not
            have hvz : v z = 0 := by
              by_contra hnz; exact hz_not (hsupp_ab ▸ mem_supp.mpr hnz)
            have hzc : z ≠ c := fun h => hz_not (h ▸ hc)
            simp [Pi.single_eq_of_ne hzc, hvz] at hz
          · exfalso
            have hsub3 : insert c {a, b} ⊆ supp (v + Pi.single c (1 : ℝ)) := by
              intro z hz
              rw [mem_supp]
              rcases Finset.mem_insert.mp hz with rfl | hzab
              · have hvc : v z = 0 := by
                  by_contra hnz; exact hc (hsupp_ab ▸ mem_supp.mpr hnz)
                simp [hvc]
              · have hzc : z ≠ c := fun h => hc (h ▸ hzab)
                have hvz : v z ≠ 0 := mem_supp.mp (hsupp_ab.symm ▸ hzab)
                simp [Pi.single_eq_of_ne hzc, hvz]
            have hcard3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem hc, Finset.card_pair hlt.ne,
              supp_eq_of_parallel hpar] at hcard3
            have := card_supp_basicVec_le_two bd
            omega
        · by_cases hc : c ∈ ({a, b} : Finset (Fin k))
          · rw [← supp_eq_of_parallel hpar]
            intro z hz
            rw [mem_supp] at hz
            by_contra hz_not
            have hvz : v z = 0 := by
              by_contra hnz; exact hz_not (hsupp_ab ▸ mem_supp.mpr hnz)
            have hzc : z ≠ c := fun h => hz_not (h ▸ hc)
            simp [Pi.single_eq_of_ne hzc, hvz] at hz
          · exfalso
            have hsub3 : insert c {a, b} ⊆ supp (v - Pi.single c (1 : ℝ)) := by
              intro z hz
              rw [mem_supp]
              rcases Finset.mem_insert.mp hz with rfl | hzab
              · have hvc : v z = 0 := by
                  by_contra hnz; exact hc (hsupp_ab ▸ mem_supp.mpr hnz)
                simp [hvc]
              · have hzc : z ≠ c := fun h => hc (h ▸ hzab)
                have hvz : v z ≠ 0 := mem_supp.mp (hsupp_ab.symm ▸ hzab)
                simp [Pi.single_eq_of_ne hzc, hvz]
            have hcard3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem hc, Finset.card_pair hlt.ne,
              supp_eq_of_parallel hpar] at hcard3
            have := card_supp_basicVec_le_two bd
            omega
      -- Every `bd` with `supp (basicVec bd) ⊆ {a, b}` lies in `Q`
      cases bd with
      | axis x =>
        rw [supp_basicVec_axis, Finset.singleton_subset_iff] at hsupp_sub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsupp_sub
        rcases hsupp_sub with rfl | rfl <;> simp [Q]
      | diag x y hxy' s =>
        rw [supp_basicVec_diag] at hsupp_sub
        have hx : x ∈ ({a, b} : Finset (Fin k)) := hsupp_sub (Finset.mem_insert_self x {y})
        have hy : y ∈ ({a, b} : Finset (Fin k)) := hsupp_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hxa : x = a := by
          rcases hx with rfl | rfl
          · rfl
          · rcases hy with rfl | rfl
            · exact absurd (lt_trans hxy' hlt) (lt_irrefl _)
            · exact absurd hxy' (lt_irrefl _)
        have hyb : y = b := by
          subst hxa
          rcases hy with h1 | rfl
          · exact absurd h1 hxy'.ne'
          · rfl
        subst hxa; subst hyb
        cases s <;> simp [Q]
    -- Show `H ≠ Q` (cannot hit all 4 directions in `Q`)
    have hnot_all : ¬ (BasicDir.axis a ∈ H ∧ BasicDir.axis b ∈ H ∧
        BasicDir.diag a b hlt true ∈ H ∧ BasicDir.diag a b hlt false ∈ H) := by
      rintro ⟨haH, hbH, hpH, hmH⟩
      have hva_nz : v a ≠ 0 := mem_supp.mp (hsupp_ab.symm ▸ Finset.mem_insert_self a {b})
      have hvb_nz : v b ≠ 0 := mem_supp.mp (hsupp_ab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      -- From `axis a ∈ H`, `v b = 1 ∨ v b = -1`
      have hvb1 : v b = 1 ∨ v b = -1 := by
        rcases (Finset.mem_filter.mp haH).2 with ⟨r, hr, hEq⟩ | ⟨c, ⟨r, hr, hEq⟩ | ⟨r, hr, hEq⟩⟩
        · have hb0 := congrFun hEq b
          simp [basicVec_axis_apply, hlt.ne'] at hb0
          exact absurd hb0 hvb_nz
        · have hb0 := congrFun hEq b
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basicVec_axis_apply, hlt.ne',
            ↓reduceIte, mul_zero] at hb0
          by_cases hcb : c = b
          · subst hcb; simp at hb0; right; linarith
          · simp [Pi.single_eq_of_ne (Ne.symm hcb)] at hb0; exact absurd hb0 hvb_nz
        · have hb0 := congrFun hEq b
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basicVec_axis_apply, hlt.ne',
            ↓reduceIte, mul_zero] at hb0
          by_cases hcb : c = b
          · subst hcb; simp at hb0; left; linarith
          · simp [Pi.single_eq_of_ne (Ne.symm hcb)] at hb0; exact absurd hb0 hvb_nz
      -- From `axis b ∈ H`, `v a = 1 ∨ v a = -1`
      have hva1 : v a = 1 ∨ v a = -1 := by
        rcases (Finset.mem_filter.mp hbH).2 with ⟨r, hr, hEq⟩ | ⟨c, ⟨r, hr, hEq⟩ | ⟨r, hr, hEq⟩⟩
        · have ha0 := congrFun hEq a
          simp [basicVec_axis_apply, hlt.ne] at ha0
          exact absurd ha0 hva_nz
        · have ha0 := congrFun hEq a
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basicVec_axis_apply, hlt.ne,
            ↓reduceIte, mul_zero] at ha0
          by_cases hca : c = a
          · subst hca; simp at ha0; right; linarith
          · simp [Pi.single_eq_of_ne (Ne.symm hca)] at ha0; exact absurd ha0 hva_nz
        · have ha0 := congrFun hEq a
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basicVec_axis_apply, hlt.ne,
            ↓reduceIte, mul_zero] at ha0
          by_cases hca : c = a
          · subst hca; simp at ha0; left; linarith
          · simp [Pi.single_eq_of_ne (Ne.symm hca)] at ha0; exact absurd ha0 hva_nz
      -- Helper: if `w` is parallel to `diag a b hlt s`, then `w b = signOfBool s * w a` and `w a ≠ 0`
      have hdiag_cond : ∀ (s : Bool), BasicDir.diag a b hlt s ∈ H →
          v b = (signOfBool s : ℝ) * v a := by
        intro s hsH
        rcases (Finset.mem_filter.mp hsH).2 with ⟨r, hr, hEq⟩ | ⟨c, ⟨r, hr, hEq⟩ | ⟨r, hr, hEq⟩⟩
        · have h1 := congrFun hEq a; have h2 := congrFun hEq b
          simp [basicVec_diag_apply, hlt.ne, hlt.ne'] at h1 h2
          rw [h1, h2]; ring
        · have h1 := congrFun hEq a; have h2 := congrFun hEq b
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basicVec_diag_apply, hlt.ne,
            hlt.ne', ↓reduceIte, mul_zero, add_zero, mul_one, zero_add] at h1 h2
          by_cases hca : c = a
          · subst hca
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hlt.ne'] at h1 h2
            rcases hva1 with h | h <;> rcases hvb1 with h' | h' <;> rcases signOfBool_eq s with h'' | h'' <;>
              simp [h, h', h''] at h1 h2 <;> linarith
          · by_cases hcb : c = b
            · subst hcb
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hlt.ne] at h1 h2
              rcases hva1 with h | h <;> rcases hvb1 with h' | h' <;> rcases signOfBool_eq s with h'' | h'' <;>
                simp [h, h', h''] at h1 h2 <;> linarith
            · exfalso
              have h3 := congrFun hEq c
              have hvc : v c = 0 := by
                by_contra hnz
                have : c ∈ ({a, b} : Finset (Fin k)) := hsupp_ab ▸ mem_supp.mpr hnz
                simp [hca, hcb] at this
              simp [Pi.single_eq_same, basicVec_diag_apply, hca, hcb, hvc] at h3
        · have h1 := congrFun hEq a; have h2 := congrFun hEq b
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basicVec_diag_apply, hlt.ne,
            hlt.ne', ↓reduceIte, mul_zero, add_zero, mul_one, zero_add] at h1 h2
          by_cases hca : c = a
          · subst hca
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hlt.ne'] at h1 h2
            rcases hva1 with h | h <;> rcases hvb1 with h' | h' <;> rcases signOfBool_eq s with h'' | h'' <;>
              simp [h, h', h''] at h1 h2 <;> linarith
          · by_cases hcb : c = b
            · subst hcb
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hlt.ne] at h1 h2
              rcases hva1 with h | h <;> rcases hvb1 with h' | h' <;> rcases signOfBool_eq s with h'' | h'' <;>
                simp [h, h', h''] at h1 h2 <;> linarith
            · exfalso
              have h3 := congrFun hEq c
              have hvc : v c = 0 := by
                by_contra hnz
                have : c ∈ ({a, b} : Finset (Fin k)) := hsupp_ab ▸ mem_supp.mpr hnz
                simp [hca, hcb] at this
              simp [Pi.single_eq_same, basicVec_diag_apply, hca, hcb, hvc] at h3
      have hpos := hdiag_cond true hpH
      have hneg := hdiag_cond false hmH
      simp [signOfBool] at hpos hneg
      exact hva_nz (by linarith)
    have hlt_card : H.card < Q.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hH_sub_Q, fun hEq => hnot_all ?_⟩
      rw [hEq]
      simp [Q]
    have hQ_card : Q.card ≤ 4 := by
      have h1 := Finset.card_insert_le (BasicDir.axis a)
        {BasicDir.axis b, BasicDir.diag a b hlt true, BasicDir.diag a b hlt false}
      have h2 := Finset.card_insert_le (BasicDir.axis b)
        {BasicDir.diag a b hlt true, BasicDir.diag a b hlt false}
      have h3 := Finset.card_insert_le (BasicDir.diag a b hlt true)
        {BasicDir.diag a b hlt false}
      rw [Finset.card_singleton] at h3
      change ({BasicDir.axis a, BasicDir.axis b, BasicDir.diag a b hlt true,
        BasicDir.diag a b hlt false} : Finset _).card ≤ 4
      omega
    omega
  · -- Case `|supp v| = 1`: `supp v = {a}`, `v a ∉ {0, 1, -1}`, so `H ⊆ {axis a}`
    have h1 : (supp v).card = 1 := by omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    have hva_nz : v a ≠ 0 := mem_supp.mp (ha_eq.symm ▸ Finset.mem_singleton_self a)
    have hv_other : ∀ x, x ≠ a → v x = 0 := by
      intro x hxa
      by_contra hnz
      have : x ∈ ({a} : Finset (Fin k)) := ha_eq ▸ mem_supp.mpr hnz
      exact hxa (Finset.mem_singleton.mp this)
    have hva_ne1 : v a ≠ 1 := by
      intro h
      apply (hvclean a).1
      funext x
      by_cases hxa : x = a
      · subst hxa; simp [h]
      · simp [Pi.single_eq_of_ne hxa, hv_other x hxa]
    have hva_nem1 : v a ≠ -1 := by
      intro h
      apply (hvclean a).2
      funext x
      by_cases hxa : x = a
      · subst hxa; simp [h]
      · simp [Pi.single_eq_of_ne hxa, hv_other x hxa]
    have hH_sub : H ⊆ {BasicDir.axis a} := by
      intro bd hbd
      rw [Finset.mem_singleton]
      have hhit : HitBySingle v bd := (Finset.mem_filter.mp hbd).2
      rcases hhit with ⟨r, hr, hEq⟩ | ⟨c, ⟨r, hr, hEq⟩ | ⟨r, hr, hEq⟩⟩
      · have hpar : Parallel (basicVec (BasicDir.axis a)) (basicVec bd) := by
          refine ⟨(v a)⁻¹ * r, mul_ne_zero (inv_ne_zero hva_nz) hr, ?_⟩
          funext x
          have hx := congrFun hEq x
          by_cases hxa : x = a
          · subst hxa
            simp only [basicVec_axis_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hx ⊢
            rw [mul_assoc, ← hx, inv_mul_cancel₀ hva_nz]
          · simp only [basicVec_axis_apply, hxa, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
              hv_other x hxa] at hx ⊢
            rw [mul_assoc, ← hx, mul_zero]
        exact (basicVec_eq_of_parallel hpar).symm
      · by_cases hca : c = a
        · subst c
          have hnz : v a + 1 ≠ 0 := by intro h; exact hva_nem1 (by linarith)
          have hpar : Parallel (basicVec (BasicDir.axis a)) (basicVec bd) := by
            refine ⟨(v a + 1)⁻¹ * r, mul_ne_zero (inv_ne_zero hnz) hr, ?_⟩
            funext x
            have hx := congrFun hEq x
            by_cases hxa : x = a
            · subst hxa
              simp only [basicVec_axis_apply, Pi.add_apply, Pi.single_eq_same, ↓reduceIte,
                Pi.smul_apply, smul_eq_mul] at hx ⊢
              rw [mul_assoc, ← hx, inv_mul_cancel₀ hnz]
            · simp only [basicVec_axis_apply, Pi.add_apply, Pi.single_eq_of_ne hxa, hxa,
                ↓reduceIte, Pi.smul_apply, smul_eq_mul, hv_other x hxa, add_zero] at hx ⊢
              rw [mul_assoc, ← hx, mul_zero]
          exact (basicVec_eq_of_parallel hpar).symm
        · -- `v + e_c` has entries `v a` at `a` and `1` at `c`; since `|v a| ≠ 1`, cannot be parallel to any `BasicDir`
          exfalso
          have hha := congrFun hEq a
          have hhc := congrFun hEq c
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hca),
            hv_other c hca, add_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hha hhc
          cases bd with
          | axis x =>
            simp only [basicVec_axis_apply] at hha hhc
            by_cases hxa : a = x
            · subst hxa; simp [hca] at hhc
            · simp [hxa] at hha; exact hva_nz hha
          | diag x y hxy' s =>
            have hsupp_eq := supp_eq_of_parallel ⟨r, hr, hEq⟩
            rw [supp_basicVec_diag] at hsupp_eq
            have ha_in : a ∈ ({x, y} : Finset (Fin k)) := by
              rw [← hsupp_eq, mem_supp]; simp [Pi.single_eq_of_ne (Ne.symm hca), hva_nz]
            have hc_in : c ∈ ({x, y} : Finset (Fin k)) := by
              rw [← hsupp_eq, mem_supp]; simp [hv_other c hca]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hc_in
            simp only [basicVec_diag_apply] at hha hhc
            rcases ha_in with rfl | rfl <;> rcases hc_in with rfl | rfl
            · exact hca rfl
            · simp [hxy'.ne, hxy'.ne'] at hha hhc
              rcases signOfBool_eq s with hs | hs <;> simp [hs] at hhc
              · exact hva_ne1 (by linarith)
              · exact hva_nem1 (by linarith)
            · simp [hxy'.ne, hxy'.ne'] at hha hhc
              rcases signOfBool_eq s with hs | hs <;> simp [hs] at hha
              · exact hva_ne1 (by linarith)
              · exact hva_nem1 (by linarith)
            · exact hca rfl
      · by_cases hca : c = a
        · subst c
          have hnz : v a - 1 ≠ 0 := by intro h; exact hva_ne1 (by linarith)
          have hpar : Parallel (basicVec (BasicDir.axis a)) (basicVec bd) := by
            refine ⟨(v a - 1)⁻¹ * r, mul_ne_zero (inv_ne_zero hnz) hr, ?_⟩
            funext x
            have hx := congrFun hEq x
            by_cases hxa : x = a
            · subst hxa
              simp only [basicVec_axis_apply, Pi.sub_apply, Pi.single_eq_same, ↓reduceIte,
                Pi.smul_apply, smul_eq_mul] at hx ⊢
              rw [mul_assoc, ← hx, inv_mul_cancel₀ hnz]
            · simp only [basicVec_axis_apply, Pi.sub_apply, Pi.single_eq_of_ne hxa, hxa,
                ↓reduceIte, Pi.smul_apply, smul_eq_mul, hv_other x hxa, sub_zero] at hx ⊢
              rw [mul_assoc, ← hx, mul_zero]
          exact (basicVec_eq_of_parallel hpar).symm
        · exfalso
          have hha := congrFun hEq a
          have hhc := congrFun hEq c
          simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hca),
            hv_other c hca, sub_zero, zero_sub, Pi.smul_apply, smul_eq_mul] at hha hhc
          cases bd with
          | axis x =>
            simp only [basicVec_axis_apply] at hha hhc
            by_cases hxa : a = x
            · subst hxa; simp [hca] at hhc
            · simp [hxa] at hha; exact hva_nz hha
          | diag x y hxy' s =>
            have hsupp_eq := supp_eq_of_parallel ⟨r, hr, hEq⟩
            rw [supp_basicVec_diag] at hsupp_eq
            have ha_in : a ∈ ({x, y} : Finset (Fin k)) := by
              rw [← hsupp_eq, mem_supp]; simp [Pi.single_eq_of_ne (Ne.symm hca), hva_nz]
            have hc_in : c ∈ ({x, y} : Finset (Fin k)) := by
              rw [← hsupp_eq, mem_supp]; simp [hv_other c hca]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hc_in
            simp only [basicVec_diag_apply] at hha hhc
            rcases ha_in with rfl | rfl <;> rcases hc_in with rfl | rfl
            · exact hca rfl
            · simp [hxy'.ne, hxy'.ne'] at hha hhc
              rcases signOfBool_eq s with hs | hs <;> simp [hs] at hhc
              · exact hva_nem1 (by linarith)
              · exact hva_ne1 (by linarith)
            · simp [hxy'.ne, hxy'.ne'] at hha hhc
              rcases signOfBool_eq s with hs | hs <;> simp [hs] at hha
              · exact hva_nem1 (by linarith)
              · exact hva_ne1 (by linarith)
            · exact hca rfl
    have := Finset.card_le_card hH_sub
    rw [Finset.card_singleton] at this
    omega

/-! ### Main Counting Theorem for `k > d` -/

/-- **Elementary counting theorem for `k > d`**: every spanning clean list of `d + k` rows
in `ℝ^k` with `d < k` has a singleton event. -/
theorem exists_singleton_of_gt_dim {d k : ℕ} (hdk : d < k)
    (P : Fin (d + k) → Fin k → ℝ)
    (hspan : Submodule.span ℝ (Set.range P) = ⊤) (hclean : Clean P) :
    ∃ e : Event (d + k), IsSingleton P e := by
  classical
  -- Step 1: extract a `k`-element linearly independent subset of rows of `P`
  obtain ⟨I, hIsub, hIsp, hIli⟩ := exists_linearIndependent ℝ (Set.range P)
  rw [hspan] at hIsp
  have : Finite I := Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range P) hIsub)
  let : Fintype I := Fintype.ofFinite I
  have hcardI : Fintype.card I = k := by
    have h1 := finrank_span_eq_card (R := ℝ) hIli
    rw [Subtype.range_coe, hIsp, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  choose idx hidx using fun (v : I) => hIsub v.2
  have hidx_inj : Function.Injective idx := by
    intro v w hvw; apply Subtype.ext; rw [← hidx v, ← hidx w, hvw]
  let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let β : Fin k → Fin (d + k) := fun a => idx (eI a)
  have hβ_inj : Function.Injective β := hidx_inj.comp eI.injective
  have hPβ_li : LinearIndependent ℝ (fun a : Fin k => P (β a)) := by
    have heq : (fun a : Fin k => P (β a)) = (fun v : I => (v : Fin k → ℝ)) ∘ eI := by
      funext a; simp [β, hidx]
    rw [heq]
    exact hIli.comp eI eI.injective
  -- Step 2: construct the linear equivalence `T` sending `P (β a) ↦ Pi.single a 1`
  let B : Module.Basis (Fin k) ℝ (Fin k → ℝ) :=
    Module.Basis.mk hPβ_li (by
      rw [show Set.range (fun a : Fin k => P (β a)) = I by
        ext x; constructor
        · rintro ⟨a, rfl⟩; simp [β, hidx]
        · intro hx; exact ⟨eI.symm ⟨x, hx⟩, by simp [β, hidx]⟩, hIsp])
  let T : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := B.equivFun
  have hT_β : ∀ a : Fin k, T (P (β a)) = Pi.single a (1 : ℝ) := by
    intro a
    have hBa : B a = P (β a) := by simp [B]
    rw [← hBa]
    ext x
    simp [T, Pi.single_apply, eq_comm]
  -- Define normalized rows `Q i = T (P i)`
  let Q : Fin (d + k) → Fin k → ℝ := fun i => T (P i)
  have hQ_clean : Clean Q := by
    constructor
    · intro i h0; exact hclean.1 i (T.injective (h0.trans (map_zero T).symm))
    · intro i j hij
      exact ⟨fun h => (hclean.2 i j hij).1 (T.injective h),
             fun h => (hclean.2 i j hij).2 (T.injective (h.trans (map_neg T (P j)).symm))⟩
  have hpar_iff : ∀ e₁ e₂ : Event (d + k),
      Parallel (eventVec P e₁) (eventVec P e₂) ↔ Parallel (eventVec Q e₁) (eventVec Q e₂) := by
    have hevQ : ∀ e : Event (d + k), eventVec Q e = T (eventVec P e) := by
      intro e; cases e with
      | unary i => rfl
      | pair i j hlt s => simp [eventVec, Q, map_add, map_smul]
    intro e₁ e₂
    rw [hevQ e₁, hevQ e₂]
    constructor
    · rintro ⟨r, hr, h⟩; exact ⟨r, hr, by rw [h, map_smul]⟩
    · rintro ⟨r, hr, h⟩; exact ⟨r, hr, T.injective (by rw [h, map_smul])⟩
  -- It suffices to find a singleton of `Q`
  suffices hQ : ∃ e : Event (d + k), IsSingleton Q e by
    obtain ⟨e, he⟩ := hQ
    exact ⟨e, fun e' h => he e' ((hpar_iff e' e).mp h)⟩
  -- Step 3: map each `BasicDir k` to a basic event on `range β`
  let basicEv : BasicDir k → Event (d + k)
    | .axis a => Event.unary (β a)
    | .diag a b hlt s =>
      if h : β a < β b then Event.pair (β a) (β b) h s
      else Event.pair (β b) (β a) (lt_of_le_of_ne (not_lt.mp h) (fun heq => hlt.ne (hβ_inj heq.symm))) s
  have hbasicEv_par : ∀ bd : BasicDir k, Parallel (eventVec Q (basicEv bd)) (basicVec bd) := by
    intro bd
    cases bd with
    | axis a =>
      simp only [basicEv, eventVec, Q, hT_β, basicVec]
      exact parallel_refl _
    | diag a b hlt s =>
      simp only [basicEv]
      split_ifs with h
      · simp only [eventVec, Q, hT_β, basicVec]
        exact parallel_refl _
      · simp only [eventVec, Q, hT_β, basicVec]
        rcases signOfBool_eq s with hs | hs
        · refine ⟨1, one_ne_zero, ?_⟩; simp [hs, add_comm]
        · refine ⟨-1, by norm_num, ?_⟩
          funext x; simp [hs]
  -- Step 4: assume for contradiction that NO `basicEv bd` is a singleton of `Q`
  by_contra hno
  push Not at hno
  -- Identify the `d` extra indices `E = univ \ image β univ`
  let Bset : Finset (Fin (d + k)) := Finset.univ.image β
  let E : Finset (Fin (d + k)) := Finset.univ \ Bset
  have hE_card : E.card = d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bset),
      Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hβ_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  -- For every `bd : BasicDir k`, there is an event `e' ≠ basicEv bd` parallel to `basicEv bd`.
  -- `e'` CANNOT be another basic event (since distinct basic directions are non-parallel and `β` is injective),
  -- so `e'` must involve at least one index in `E`!
  let coverSingle : Finset (BasicDir k) :=
    E.biUnion fun i => (allBasicDirs k).filter (HitBySingle (Q i))
  let Epairs : Finset (Fin (d + k) × Fin (d + k)) :=
    (E ×ˢ E).filter (fun p => p.1 < p.2)
  let coverPairs : Finset (BasicDir k) :=
    Epairs.biUnion fun p =>
      (allBasicDirs k).filter (fun bd =>
        Parallel (Q p.1 + Q p.2) (basicVec bd) ∨ Parallel (Q p.1 - Q p.2) (basicVec bd))
  have hcover : allBasicDirs k ⊆ coverSingle ∪ coverPairs := by
    intro bd _
    obtain ⟨e', hpar', hne'⟩ := by
      have h := hno (basicEv bd)
      unfold IsSingleton at h
      push Not at h
      exact h
    have hpar_bd : Parallel (eventVec Q e') (basicVec bd) :=
      parallel_trans hpar' (hbasicEv_par bd)
    -- Analyze `e'`
    cases e' with
    | unary i =>
      by_cases hi : i ∈ Bset
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        have hbd_eq : bd = BasicDir.axis a := by
          apply basicVec_eq_of_parallel
          exact parallel_trans (parallel_symm hpar_bd) (by simp [eventVec, Q, hT_β, basicVec]; exact parallel_refl _)
        subst hbd_eq
        exact absurd rfl hne'
      · have hiE : i ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨i, hiE, Finset.mem_filter.mpr ⟨mem_allBasicDirs bd, Or.inl hpar_bd⟩⟩
    | pair i j hlt_ij s =>
      by_cases hi : i ∈ Bset <;> by_cases hj : j ∈ Bset
      · -- Both in `Bset`: `e'` is a basic event, contradiction with `hne'`!
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
        have hab : a ≠ b := fun h => hlt_ij.ne (by rw [h])
        rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
        · have hbd_eq : bd = BasicDir.diag a b hlt_ab s := by
            apply basicVec_eq_of_parallel
            refine parallel_trans (parallel_symm hpar_bd) ?_
            simp only [eventVec, Q, hT_β, basicVec]
            exact parallel_refl _
          subst hbd_eq
          simp only [basicEv, hlt_ij, ↓reduceDIte] at hne'
          exact absurd rfl hne'
        · have hbd_eq : bd = BasicDir.diag b a hgt_ab s := by
            apply basicVec_eq_of_parallel
            refine parallel_trans (parallel_symm hpar_bd) ?_
            simp only [eventVec, Q, hT_β, basicVec]
            rcases signOfBool_eq s with hs | hs
            · refine ⟨1, one_ne_zero, ?_⟩; simp [hs, add_comm]
            · refine ⟨-1, by norm_num, ?_⟩; funext x; simp [hs]
          subst hbd_eq
          have hnot : ¬ β b < β a := not_lt.mpr hlt_ij.le
          simp only [basicEv, hnot, ↓reduceDIte] at hne'
          exact absurd rfl hne'
      · -- `i ∈ Bset`, `j ∈ E`
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        have hjE : j ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        refine ⟨j, hjE, Finset.mem_filter.mpr ⟨mem_allBasicDirs bd, Or.inr ⟨a, ?_⟩⟩⟩
        simp only [eventVec, Q, hT_β] at hpar_bd
        rcases signOfBool_eq s with hs | hs
        · left
          simpa [hs, add_comm] using hpar_bd
        · right
          -- `e_a - Q j = -(Q j - e_a)`
          obtain ⟨r, hr, hEq⟩ := hpar_bd
          refine ⟨-r, neg_ne_zero.mpr hr, ?_⟩
          funext x
          have hx := congrFun hEq x
          simp only [hs, Int.cast_neg, Int.cast_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.sub_apply, neg_mul] at hx ⊢
          linarith
      · -- `i ∈ E`, `j ∈ Bset`
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        have hiE : i ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        refine ⟨i, hiE, Finset.mem_filter.mpr ⟨mem_allBasicDirs bd, Or.inr ⟨a, ?_⟩⟩⟩
        simp only [eventVec, Q, hT_β] at hpar_bd
        rcases signOfBool_eq s with hs | hs
        · left; simpa [hs] using hpar_bd
        · right; simpa [hs, sub_eq_add_neg] using hpar_bd
      · -- Both `i, j ∈ E`
        have hiE : i ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have hjE : j ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiE, hjE⟩, hlt_ij⟩,
          Finset.mem_filter.mpr ⟨mem_allBasicDirs bd, ?_⟩⟩
        simp only [eventVec] at hpar_bd
        rcases signOfBool_eq s with hs | hs
        · left; simpa [hs] using hpar_bd
        · right; simpa [hs, sub_eq_add_neg] using hpar_bd
  -- Step 5: bound `coverSingle.card ≤ 3 * d` and `coverPairs.card ≤ d * (d - 1)`
  have hsingle_le : coverSingle.card ≤ 3 * d := by
    calc coverSingle.card
        ≤ ∑ i ∈ E, ((allBasicDirs k).filter (HitBySingle (Q i))).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ E, 3 := by
          apply Finset.sum_le_sum
          intro i hiE
          apply card_hitBySingle_le_three (Q i) (hQ_clean.1 i)
          intro a
          have hne : i ≠ β a := by
            intro h; subst h
            exact (Finset.mem_sdiff.mp hiE).2 (Finset.mem_image_of_mem β (Finset.mem_univ a))
          have hcl := hQ_clean.2 i (β a) hne
          simpa [Q, hT_β] using hcl
      _ = 3 * d := by rw [Finset.sum_const, smul_eq_mul, hE_card, mul_comm]
  have hpairs_le : coverPairs.card ≤ 2 * Epairs.card := by
    calc coverPairs.card
        ≤ ∑ p ∈ Epairs, ((allBasicDirs k).filter (fun bd =>
            Parallel (Q p.1 + Q p.2) (basicVec bd) ∨ Parallel (Q p.1 - Q p.2) (basicVec bd))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Epairs, 2 := by
          apply Finset.sum_le_sum
          intro p _
          have hsub : (allBasicDirs k).filter (fun bd =>
              Parallel (Q p.1 + Q p.2) (basicVec bd) ∨ Parallel (Q p.1 - Q p.2) (basicVec bd)) ⊆
              ((allBasicDirs k).filter (fun bd => Parallel (Q p.1 + Q p.2) (basicVec bd))) ∪
              ((allBasicDirs k).filter (fun bd => Parallel (Q p.1 - Q p.2) (basicVec bd))) := by
            intro bd hbd
            rw [Finset.mem_filter] at hbd
            rcases hbd.2 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbd.1, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbd.1, h2⟩)
          have hc1 : ((allBasicDirs k).filter (fun bd => Parallel (Q p.1 + Q p.2) (basicVec bd))).card ≤ 1 :=
            Finset.card_le_one.mpr fun d₁ h₁ d₂ h₂ =>
              parallel_basicVec_unique (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
          have hc2 : ((allBasicDirs k).filter (fun bd => Parallel (Q p.1 - Q p.2) (basicVec bd))).card ≤ 1 :=
            Finset.card_le_one.mpr fun d₁ h₁ d₂ h₂ =>
              parallel_basicVec_unique (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
          have hle := Finset.card_le_card hsub
          have hun := Finset.card_union_le
            ((allBasicDirs k).filter (fun bd => Parallel (Q p.1 + Q p.2) (basicVec bd)))
            ((allBasicDirs k).filter (fun bd => Parallel (Q p.1 - Q p.2) (basicVec bd)))
          omega
      _ = 2 * Epairs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hEpairs : 2 * Epairs.card + d = d * d := by
    let P_gt := (E ×ˢ E).filter (fun p => p.2 < p.1)
    let P_eq := (E ×ˢ E).filter (fun p => p.1 = p.2)
    have hgt_eq : P_gt.card = Epairs.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [P_gt, Epairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; refine ⟨(p.2, p.1), ?_, by simp⟩
        simp only [P_gt, Epairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    have heq_card : P_eq.card = d := by
      have hbi : P_eq = E.image (fun a => (a, a)) := by
        ext ⟨a, b⟩
        simp only [P_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hE_card]
    have hpart : Epairs ∪ (P_gt ∪ P_eq) = E ×ˢ E := by
      ext ⟨a, b⟩
      simp only [Epairs, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy a b with h1 | h2 | h3
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr (Or.inr ⟨h, h2⟩)
        · exact Or.inr (Or.inl ⟨h, h3⟩)
    have hd1 : Disjoint Epairs (P_gt ∪ P_eq) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Epairs, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at h1 h2
      rcases h2 with ⟨_, h2⟩ | ⟨_, rfl⟩
      · exact lt_asymm h1.2 h2
      · exact lt_irrefl _ h1.2
    have hd2 : Disjoint P_gt P_eq := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [P_gt, P_eq, Finset.mem_filter, Finset.mem_product] at h1 h2
      have := h2.2; subst this; exact lt_irrefl _ h1.2
    have htot := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hgt_eq, heq_card, Finset.card_product, hE_card] at htot
    omega
  -- Final contradiction: `k * k ≤ 3 * d + (d * d - d) = d * d + 2 * d < (d + 1) * (d + 1) ≤ k * k`
  have hbound : k * k ≤ coverSingle.card + coverPairs.card := by
    calc k * k = (allBasicDirs k).card := (card_allBasicDirs k).symm
      _ ≤ (coverSingle ∪ coverPairs).card := Finset.card_le_card hcover
      _ ≤ coverSingle.card + coverPairs.card := Finset.card_union_le _ _
  have hkk : (d + 1) * (d + 1) ≤ k * k := Nat.mul_le_mul hdk hdk
  nlinarith

/-- **Unconditional reduction for `n ≥ 11` columns in dimension 5**:
every spanning cosimple list `U : Fin (n + 1) → Fin 5 → ℤ` with `n ≥ 10` admits a
`ValidReduction U` (100% Lean FULL, zero external hypotheses). -/
theorem validReduction_of_ge_11 {n : ℕ} (hn : 10 ≤ n) {U : Fin (n + 1) → Fin 5 → ℤ}
    (hspan : Spanning U) (hcos : Cosimple U) : Nonempty (ValidReduction U) := by
  have hk : n + 1 = 5 + (n - 4) := by omega
  -- Transport `U` along `Fin (n + 1) ≃ Fin (5 + (n - 4))`
  let U' : Fin (5 + (n - 4)) → Fin 5 → ℤ := fun i => U (Fin.cast hk.symm i)
  have hspan' : Spanning U' := by
    rw [Spanning, ← hspan]; congr 1
    ext v; constructor
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hk.symm i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hk i, by simp [U']⟩
  have hcos' : Cosimple U' := by
    obtain ⟨lam, hsum, hne, habs⟩ := hcos
    refine ⟨fun i => lam (Fin.cast hk.symm i), ?_, fun i => hne _, fun i j hij =>
      habs _ _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))⟩
    rw [← hsum]
    exact Finset.sum_equiv (finCongr hk.symm) (by simp) (by simp [U'])
  obtain ⟨P', hG'⟩ := exists_galeRows hspan'
  have hclean' : Clean P' := clean_of_cosimple hG' hcos'
  have h5lt : 5 < n - 4 := by omega
  obtain ⟨e', he'⟩ := exists_singleton_of_gt_dim h5lt P' hG'.rows_span hclean'
  -- Transport back to `P : Fin (n + 1) → Fin (n - 4) → ℝ`
  let P : Fin (n + 1) → Fin (n - 4) → ℝ := fun i => P' (Fin.cast hk i)
  have hG : GaleRows U P := by
    constructor
    · intro c
      have h1 := hG'.ker_iff (fun i => c (Fin.cast hk.symm i))
      have hsum_eq : (∑ i : Fin (5 + (n - 4)), c (Fin.cast hk.symm i) • toR (U' i)) =
          ∑ i : Fin (n + 1), c i • toR (U i) :=
        Finset.sum_equiv (finCongr hk.symm) (by simp) (by simp [U'])
      rw [hsum_eq] at h1
      rw [h1]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨x, fun i => by simpa [P] using hx (Fin.cast hk i)⟩
      · rintro ⟨x, hx⟩; exact ⟨x, fun i => by simpa [P] using hx (Fin.cast hk.symm i)⟩
    · intro x hx
      exact hG'.full_rank x (fun i => by simpa [P] using hx (Fin.cast hk.symm i))
  have hclean : Clean P := clean_of_cosimple hG hcos
  -- Transport the singleton event `e'` along `finCongr hk.symm`
  let castEv : Event (5 + (n - 4)) → Event (n + 1)
    | .unary i => Event.unary (Fin.cast hk.symm i)
    | .pair i j hlt s => Event.pair (Fin.cast hk.symm i) (Fin.cast hk.symm j) hlt s
  let uncastEv : Event (n + 1) → Event (5 + (n - 4))
    | .unary i => Event.unary (Fin.cast hk i)
    | .pair i j hlt s => Event.pair (Fin.cast hk i) (Fin.cast hk j) hlt s
  have hev_eq : ∀ e : Event (n + 1), eventVec P e = eventVec P' (uncastEv e) := by
    intro e; cases e <;> rfl
  have hev_eq' : ∀ e : Event (5 + (n - 4)), eventVec P (castEv e) = eventVec P' e := by
    intro e; cases e <;> simp [castEv, eventVec, P]
  have hsing : IsSingleton P (castEv e') := by
    intro e hpar
    rw [hev_eq, hev_eq'] at hpar
    have heq := he' (uncastEv e) hpar
    cases e <;> cases e' <;> simp [uncastEv, castEv] at heq ⊢
    · exact Fin.ext (by simpa using congrArg Fin.val heq)
    · obtain ⟨h1, h2, rfl⟩ := heq
      exact ⟨Fin.ext (by simpa using congrArg Fin.val h1),
        Fin.ext (by simpa using congrArg Fin.val h2), rfl⟩
  exact validReduction_of_singleton hG hspan hclean hsing

end CosimpleZonotope5D
