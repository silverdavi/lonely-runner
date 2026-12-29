import Earlier

/- An alternative proof of the bound on a fixed core. -/
open Module Set
noncomputable section
namespace FixedCore.Exposure
open Window
variable {r : ℕ} {C : Core} {y : ℝ}

def Clears (C : Core) (y : ℝ) (v : Fin r → ℕ) (s : Finset (Fin r)) : Prop :=
  ∃ t : ℝ, Clean C y s (t • vec v)

def Cap (C : Core) (y : ℝ) (V : Sub r) (B : ℕ) : Prop :=
  ∀ v : Fin r → ℕ, Valid C v → vec v ∈ V →
    Clears C y v (Finset.univ.filter fun i => v i ≤ B) → Clears C y v Finset.univ

/-- A slice with a strictly clear point has a finite cap if every proper subslice does. -/
theorem reduce (V : Sub r) (ih : ∀ W : Sub r, W < V → ∃ B, Cap C y W B)
    {x : Space r} (hx : x ∈ V) {z : ℝ} (hg : Good C x z) (h : y < z) :
    ∃ B, Cap C y V B := by
  classical
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨δ,hd,hδ⟩ := score_open C hg hb'
  obtain ⟨s,hs⟩ := separation (ι := Option (Fin r)) (div_pos hd (by norm_num : (0:ℝ) < 4))
  let M := s.filter (fun m => row m x ≠ 0)
  have caps (m) (hm : m ∈ M) : ∃ B, Cap C y (V ⊓ LinearMap.ker (row m)) B :=
    ih _ (lt_of_le_not_ge inf_le_left (fun e => (Finset.mem_filter.mp hm).2 (e hx).2))
  choose! B hB using caps
  refine ⟨M.sup B, fun v hv hV ha => ?_⟩
  by_contra hno
  obtain ⟨m,hm,hmv,hmx⟩ := hs x (vec v) (by
    intro t
    by_contra! hlt
    have g := hδ _ (by linarith : dist (mod1 x) (mod1 (t • vec v)) < δ)
    exact hno ⟨t,hb.trans_le g.1,fun i _ => hb.trans_le (g.2 i)⟩)
  have hmem : m ∈ M := Finset.mem_filter.mpr ⟨hm,hmx⟩
  apply hno
  apply hB m hmem v hv ⟨hV,hmv⟩
  obtain ⟨t,ht,hi⟩ := ha
  exact ⟨t,ht,fun i e => hi i (Finset.mem_filter.mpr
    ⟨Finset.mem_univ i,(Finset.mem_filter.mp e).2.trans (Finset.le_sup hmem)⟩)⟩

/-- A blocked slice has one finite pattern common to all its valid lists. -/
theorem blocked_cap (V : Sub r) (hr : 0 < r) (hy : 2*y*r ≤ 1) (hy' : 2*y < 1)
    (blockedV : ∀ x ∈ V, ∀ z : ℝ, Good C x z → z ≤ y) :
    ∃ B, Cap C y V B := by
  classical
  by_cases he : ∃ v : Fin r → ℕ, Valid C v ∧ vec v ∈ V
  · obtain ⟨w,hw,hwV⟩ := he
    obtain ⟨T,hT,hs⟩ := obstruction hr hy hy' hw hwV blockedV
    refine ⟨Finset.univ.sup w,fun v _ hv ⟨t,hf,hv'⟩ => ?_⟩
    exfalso
    apply hT
    refine ⟨_,V.smul_mem t hv,hf,fun i hi => hv' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩)⟩
    have eq : v i = w i := by
      by_contra ne
      have hne : (vec v - vec w) (some i) ≠ 0 := by
        simp [vec,sub_eq_zero,ne]
      have hlt := hs _ (V.sub_mem hv hwV) (by simp [vec]) ⟨i,hi,hne⟩
      have bound := (Finset.card_filter_le T (fun j => (vec v - vec w) (some j) ≠ 0)).trans (Finset.card_le_univ T)
      rw [Fintype.card_fin] at bound
      exact hlt.not_ge bound
    rw [eq]
    exact Finset.le_sup (Finset.mem_univ i)
  · exact ⟨0,fun v hv hV => (he ⟨v,hv,hV⟩).elim⟩

theorem cap (C : Core) (hr : 0 < r) (hy : 2*y*r ≤ 1) (hy' : 2*y < 1) :
    ∃ B, Cap C y (⊤ : Sub r) B := by
  classical
  by_contra hn
  let P := fun n => ∃ V : Sub r, (¬∃ B, Cap C y V B) ∧ finrank ℝ V = n
  have hex : ∃ n, P n := ⟨_,⊤,hn,rfl⟩
  obtain ⟨V,hv,he⟩ := Nat.find_spec hex
  apply hv
  apply blocked_cap V hr hy hy'
  intro x hx z hz
  by_contra! h
  refine hv (reduce V ?_ hx hz h)
  intro W hw
  by_contra hn'
  have hlt := Submodule.finrank_lt_finrank_of_lt hw
  rw [he] at hlt
  exact Nat.find_min hex hlt ⟨_,hn',rfl⟩

#print axioms cap
end FixedCore.Exposure

namespace FixedCore.Exposure
open Window
variable {r : ℕ} {C : Core} {y : ℝ}

theorem partial_clear {v : Fin r → ℕ} (hv : Valid C v) {s : Finset (Fin r)}
    (hs : s.card < r) (prev : ∀ a ∈ spectrum C (r-1), y < a) :
    Clears C y v s := by
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let w := fun i : Fin s.card => v (e i).val
  have hw : Valid C w := ⟨hv.1.comp (Subtype.val_injective.comp e.injective),fun i => hv.2 _⟩
  let U := combine C w hw
  obtain ⟨a,ha,⟨t,ht⟩⟩ := exists_opt (f_cont U) (f_period U)
  have hg := (combined C w hw t a).mpr ht
  have low := prev a (spectrum_mono C (show s.card ≤ r-1 by omega)
    ⟨w,hw,Submodule.mem_top,⟨t,hg⟩,fun b z h => ((combined C w hw b z).mp h).trans (ha b)⟩)
  refine ⟨t,low.trans_le hg.1,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  simpa only [Pi.smul_apply,vec,w,hj] using low.trans_le (hg.2 j)

/-- Actual lists, including equality. The preceding-size hypothesis need only hold on this core. -/
theorem bounded_rosters (C : Core) (hr : 0 < r) (ha : r ≤ C.speeds.card+1)
    (prev : ∀ a ∈ spectrum C (r-1), 1/((C.speeds.card:ℝ)+r) ≤ a) :
    ∃ B : ℕ, ∀ v : Fin r → ℕ, Valid C v → (∃ i, B < v i) →
      Clears C (1/((C.speeds.card:ℝ)+r+1)) v Finset.univ := by
  let b := 1/((C.speeds.card:ℝ)+r+1)
  have ht : 0 < (r : ℝ) := by exact_mod_cast hr
  have hm : 0 < (C.speeds.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr C.ne
  have hp : (r:ℝ) ≤ (C.speeds.card:ℝ)+1 := by exact_mod_cast ha
  have hy : 2*b*r ≤ 1 := by
    unfold b
    field_simp
    linarith
  have hy' : 2*b < 1 := by
    have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
    unfold b
    field_simp
    linarith
  have hl : b < 1/((C.speeds.card:ℝ)+r) := by
    unfold b
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨B,hB⟩ := cap C hr hy hy'
  refine ⟨B,fun v hv ⟨i,hi⟩ => hB v hv Submodule.mem_top ?_⟩
  apply partial_clear hv _ (fun a h => hl.trans_le (prev a h))
  have hlt := Finset.card_lt_card (show (Finset.univ.filter fun j => v j ≤ B) ⊂ Finset.univ from
    ⟨Finset.filter_subset _ _,fun he => hi.not_ge (Finset.mem_filter.mp (he (Finset.mem_univ i))).2⟩)
  simpa only [Finset.card_univ,Fintype.card_fin] using hlt

#print axioms bounded_rosters
end FixedCore.Exposure
