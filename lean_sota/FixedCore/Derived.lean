import Wave
open Set Module
noncomputable section
namespace FixedCore

/-- Accumulation of distinct values. -/
def D (s : Set ℝ) : Set ℝ := {y | ∀ l u : ℝ, l < y → y < u →
  ∃ z ∈ s, z ≠ y ∧ l < z ∧ z < u}

def deriv (s : Set ℝ) : ℕ → Set ℝ
  | 0 => s
  | j+1 => D (deriv s j)

theorem D_mono {s t : Set ℝ} (h : s ⊆ t) : D s ⊆ D t := by
  intro y hy a b ha hb
  obtain ⟨z,hz,rest⟩ := hy a b ha hb
  exact ⟨z,h hz,rest⟩

theorem D_union {s t : Set ℝ} {y : ℝ} (h : y ∈ D (s ∪ t)) : y ∈ D s ∨ y ∈ D t := by
  by_contra! hn
  have h1 := hn.1
  have h2 := hn.2
  simp only [D,Set.mem_ofPred_eq] at h1 h2
  push Not at h1 h2
  obtain ⟨a,b,ha,hb,hs⟩ := h1
  obtain ⟨c,d,hc,hd,ht⟩ := h2
  obtain ⟨z,hz,hne,hlo,hhi⟩ := h (max a c) (min b d) (max_lt ha hc) (lt_min hb hd)
  rcases hz with h|h
  · exact (hs z h hne (max_lt_iff.mp hlo).1).not_gt (lt_min_iff.mp hhi).1
  · exact (ht z h hne (max_lt_iff.mp hlo).2).not_gt (lt_min_iff.mp hhi).2

theorem deriv_union {s t : Set ℝ} (j : ℕ) : deriv (s ∪ t) j ⊆ deriv s j ∪ deriv t j := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact fun _ hy => D_union (D_mono ih hy)

theorem deriv_cut {s t : Set ℝ} {b : ℝ} (h : ∀ z ∈ s, z < b → z ∈ t) (j : ℕ)
    {y : ℝ} (hy : y ∈ deriv s j) (hb : y < b) : y ∈ deriv t j := by
  induction j generalizing y with
  | zero => exact h y hy hb
  | succ j ih =>
    intro l u hl hu
    obtain ⟨z,hz,hne,hlo,hhi⟩ := hy l (min u b) hl (lt_min hu hb)
    exact ⟨z,ih hz (lt_min_iff.mp hhi).2,hne,hlo,(lt_min_iff.mp hhi).1⟩

theorem deriv_bound {s : Set ℝ} {b : ℝ} (h : ∀ z ∈ s, z ≤ b)
    (j : ℕ) {y : ℝ} (hy : y ∈ deriv s j) : y ≤ b := by
  induction j generalizing y with
  | zero => exact h y hy
  | succ j ih =>
    by_contra! hn
    obtain ⟨z,hz,_,hl,_⟩ := hy b (y+1) hn (by linarith)
    exact (ih hz).not_gt hl

theorem deriv_fin {α : Type} (s : Finset α) (g : α → Set ℝ) (j : ℕ) {y : ℝ}
    (hy : y ∈ deriv (⋃ i ∈ s, g i) j) : ∃ i ∈ s, y ∈ deriv (g i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : y ≤ y-1 := deriv_bound (by simp) j hy
    linarith
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at hy
    rcases deriv_union j hy with h|h
    · exact ⟨a,Finset.mem_insert_self _ _,h⟩
    · obtain ⟨i,hi,hi'⟩ := ih h
      exact ⟨i,Finset.mem_insert_of_mem hi,hi'⟩

abbrev Space (r : ℕ) := Option (Fin r) → ℝ
abbrev Sub (r : ℕ) := Submodule ℝ (Space r)
variable {r : ℕ}

def vec (v : Fin r → ℕ) : Space r
  | none => 1
  | some i => v i

def Good (C : Core) (x : Space r) (y : ℝ) :=
  y ≤ f C (x none) ∧ ∀ i, y ≤ d (x (some i))

def Valid (C : Core) (v : Fin r → ℕ) := Function.Injective v ∧ ∀ i, fresh C (v i)

def S (C : Core) (V : Sub r) : Set ℝ := {y | ∃ v : Fin r → ℕ,
  Valid C v ∧ vec v ∈ V ∧ (∃ t : ℝ, Good C (t • vec v) y) ∧
    ∀ t z : ℝ, Good C (t • vec v) z → z ≤ y}

def spectrum (C : Core) (r : ℕ) : Set ℝ := S C (⊤ : Sub r)

theorem Good.mono {C : Core} {x : Space r} {y z : ℝ} (h : Good C x y) (hz : z ≤ y) :
    Good C x z := ⟨hz.trans h.1,fun i => hz.trans (h.2 i)⟩

theorem score_open (C : Core) {x : Space r} {y z : ℝ} (h : Good C x z) (hy : y < z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x' : Space r, dist (mod1 x) (mod1 x') < δ → Good C x' y := by
  let M := C.speeds.max' C.ne
  have hm : 0 < M := C.pos _ (Finset.max'_mem _ _)
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  let δ := (z-y)/(M:ℝ)
  have hd : 0 < δ := by unfold δ; exact div_pos (by linarith) (by positivity)
  have he : δ*M = z-y := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hd,fun x' hx => ?_⟩
  have hv (i) : d (x i - x' i) < δ := by
    have hpi := (dist_le_pi_dist (mod1 x) (mod1 x') i).trans_lt hx
    simpa [dist_eq_norm,mod1,d] using hpi
  constructor
  · apply (Finset.le_inf'_iff _ _).mpr
    intro c hc
    have hcm : (c:ℝ) ≤ M := by exact_mod_cast Finset.le_max' _ _ hc
    have ht : d (c*x none - c*x' none) ≤ (c:ℝ) * d (x none-x' none) := by
      rw [← mul_sub]
      unfold d
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
      exact norm_nsmul_le
    have hl := mul_le_mul hcm (hv none).le (d_nonneg _) (by positivity)
    have hu := h.1.trans (f_le C (x none) hc)
    have hl' (a b : ℝ) : d a ≤ d (a-b) + d b := by
      simpa [d] using norm_add_le ((a : UnitAddCircle) - (b : UnitAddCircle)) (b : UnitAddCircle)
    linarith [hl' (c*x none) (c*x' none)]
  · intro i
    have hb (a b : ℝ) : d a ≤ d (a-b) + d b := by
      simpa [d] using norm_add_le ((a : UnitAddCircle) - (b : UnitAddCircle)) (b : UnitAddCircle)
    linarith [hb (x (some i)) (x' (some i)), hv (some i), h.2 i,
      mul_le_mul_of_nonneg_left hm' hd.le]

theorem slice (C : Core) (V : Sub r) {j : ℕ} {y : ℝ} (hy : y ∈ deriv (S C V) j)
    {x : Space r} (_hx : x ∈ V) {z : ℝ} (hz : Good C x z) (h : y < z) :
    ∃ m : Option (Fin r) → ℤ, row m x ≠ 0 ∧
      y ∈ deriv (S C (V ⊓ LinearMap.ker (row m))) j := by
  classical
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨δ,hd,hδ⟩ := score_open C hz hb'
  obtain ⟨s,hs⟩ := separation (ι := Option (Fin r)) (div_pos hd (by norm_num : (0:ℝ) < 4))
  let M := s.filter (fun m => row m x ≠ 0)
  let F := fun m => S C (V ⊓ LinearMap.ker (row m))
  have hh : ∀ w ∈ S C V, w < b → w ∈ ⋃ m ∈ M, F m := by
    rintro w ⟨v,hv,hV,ha,hu⟩ hw
    obtain ⟨m,hm,hmv,hmx⟩ := hs x (vec v) (by
      intro t
      by_contra! hlt
      exact hw.not_ge (hu t b (hδ _ (by linarith))))
    exact mem_iUnion₂.mpr ⟨m,Finset.mem_filter.mpr ⟨hm,hmx⟩,v,hv,⟨hV,hmv⟩,ha,hu⟩
  obtain ⟨m,hm,hmy⟩ := deriv_fin M F j (deriv_cut hh j hy hb)
  exact ⟨m,(Finset.mem_filter.mp hm).2,hmy⟩

theorem dimension (C : Core) (V : Sub r) {j : ℕ} {y : ℝ}
    (hy : y ∈ deriv (S C V) j) : j < finrank ℝ V := by
  induction j generalizing V y with
  | zero =>
    obtain ⟨v,_,hv,_⟩ := hy
    by_contra! e
    have hb := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero e)
    rw [hb,Submodule.mem_bot] at hv
    simpa [vec] using congrFun hv none
  | succ j ih =>
    obtain ⟨a,ha,hne,_,_⟩ := hy (y-1) (y+1) (by linarith) (by linarith)
    have pair : ∃ u ∈ deriv (S C V) j, ∃ w ∈ deriv (S C V) j, u < w := by
      rcases hne.lt_or_gt with lt|gt
      · obtain ⟨b,hb,_,hlo,_⟩ := hy a (y+1) lt (by linarith)
        exact ⟨a,ha,b,hb,hlo⟩
      · obtain ⟨b,hb,_,_,hhi⟩ := hy (y-1) a (by linarith) gt
        exact ⟨b,hb,a,ha,hhi⟩
    obtain ⟨u,hu,w,hw,huw⟩ := pair
    have ex : ∃ z ∈ S C V, u < z := by
      by_contra! hn
      exact huw.not_ge (deriv_bound hn j hw)
    obtain ⟨z,⟨v,_,hv,⟨t,ht⟩,_⟩,hz⟩ := ex
    obtain ⟨m,hm,hmy⟩ := slice C V hu (V.smul_mem t hv) ht hz
    have low : V ⊓ LinearMap.ker (row m) < V :=
      lt_of_le_not_ge inf_le_left (fun h => hm (h (V.smul_mem t hv)).2)
    exact Nat.lt_of_le_of_lt (ih _ hmy) (Submodule.finrank_lt_finrank_of_lt low)

theorem saturated (C : Core) (V : Sub r) {j : ℕ} {y : ℝ}
    (hy : y ∈ deriv (S C V) j) (dim : finrank ℝ V ≤ j+1)
    {x : Space r} (hx : x ∈ V) {z : ℝ} (hz : Good C x z) : z ≤ y := by
  by_contra! h
  obtain ⟨m,hm,hmy⟩ := slice C V hy hx hz h
  have low : V ⊓ LinearMap.ker (row m) < V :=
    lt_of_le_not_ge inf_le_left (fun hh => hm (hh hx).2)
  have := dimension C _ hmy
  have := Submodule.finrank_lt_finrank_of_lt low
  omega

#print axioms saturated
end FixedCore
