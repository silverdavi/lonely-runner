import Five
open Module Set Filter Topology
noncomputable section
namespace FixedCore.Third

variable {r : ℕ} {V : Sub r} {F A : Finset (Fin r)} {y : ℝ} {C : Core}
def Clear (C : Core) (V : Sub r) (y : ℝ) (F : Finset (Fin r)) :=
  ∃ x ∈ V, y < f C (x none) ∧ ∀ i ∈ F, y < d (x (some i))

structure Obstruction (C : Core) (V : Sub r) (y : ℝ) (F : Finset (Fin r)) : Prop where
  no : ¬Clear C V y F
  smaller : ∀ A, A ⊂ F → Clear C V y A

theorem obstruct (h : ∀ x ∈ V, ∀ z : ℝ, Good C x z → z ≤ y) :
    ∃ F, Obstruction C V y F := by
  classical
  have no : ¬Clear C V y Finset.univ := by
    rintro ⟨x,hx,hf,hd⟩
    have hg : ∀ᶠ z in 𝓝[>] y, Good C x z := by
      have hs : ∀ᶠ z in 𝓝[>] y, ∀ i : Fin r, z < d (x (some i)) := by
        exact Filter.eventually_all.mpr fun i =>
          (eventually_lt_nhds (hd i (Finset.mem_univ _))).filter_mono nhdsWithin_le_nhds
      filter_upwards [hs,(eventually_lt_nhds hf).filter_mono nhdsWithin_le_nhds] with z hz hy'
      exact ⟨hy'.le,fun i => (hz i).le⟩
    obtain ⟨z,hz,hy⟩ := (hg.and self_mem_nhdsWithin).exists
    exact (h x hx z hz).not_gt hy
  let P (n : ℕ) := ∃ F : Finset (Fin r), ¬Clear C V y F ∧ F.card=n
  have ex : ∃ n, P n := ⟨_,_,no,rfl⟩
  obtain ⟨F,hf,eq⟩ := Nat.find_spec ex
  refine ⟨F,hf,fun A ha => ?_⟩
  by_contra hn
  exact Nat.find_min ex ((Finset.card_lt_card ha).trans_eq eq) ⟨A,hn,rfl⟩

def extend (x : Phase r) : Space r
  | none => 0
  | some i => x i

def restricted (V : Sub r) (F A : Finset (Fin r)) : Directions r where
  carrier := {v | extend v ∈ V ∧ ∀ i ∈ F, i ∉ A → v i=0}
  zero_mem' := by
    have h : extend (0:Phase r) = 0 := by ext i;cases i <;> rfl
    exact ⟨by rw [h];apply V.zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    have e : extend (x+y) = extend x+extend y := by ext i;cases i <;> simp [extend]
    exact ⟨by rw [e];exact V.add_mem hx hy,fun i hi hn =>
      by simp only [Pi.add_apply,hx' i hi hn,hy' i hi hn,add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    have e : extend (c • x) = c • extend x := by ext i;cases i <;> simp [extend]
    exact ⟨by rw [e];exact V.smul_mem c hx,fun i hi hn =>
      by simp only [Pi.smul_apply,hx' i hi hn,smul_zero]⟩

theorem restrict_mem {v : Space r} (hv : v ∈ V) (ht : v none=0)
    (h : ∀ i ∈ F, i ∉ A → v (some i)=0) :
    (fun i => v (some i)) ∈ restricted V F A := by
  have e : extend (fun i => v (some i)) = v := by ext i;cases i <;> simp [extend,ht]
  exact ⟨by rw [e];exact hv,h⟩

theorem row_free {W : Directions r} {v : Phase r} {i : Fin r} (hv : v ∈ W)
    (hne : v i ≠ 0) : FreeRow W i := by
  intro a
  exact ⟨(a/v i) • v,W.smul_mem _ hv,div_mul_cancel₀ _ hne⟩

theorem Obstruction.blocked (h : Obstruction C V y F) (ha : A ⊆ F) (ne : A.Nonempty)
    (can : ∀ x : Phase r, ∃ v ∈ restricted V F A, ∀ i ∈ A, y < d ((x+v) i)) : False := by
  obtain ⟨j,hj⟩ := ne
  have s : F \ A ⊂ F := by
    refine ⟨Finset.sdiff_subset,fun hh => ?_⟩
    exact (Finset.mem_sdiff.mp (hh (ha hj))).2 hj
  obtain ⟨x,hx,hf,hs⟩ := h.smaller _ s
  obtain ⟨v,⟨hv,he⟩,hg⟩ := can (fun i => x (some i))
  apply h.no
  refine ⟨x+extend v,V.add_mem hx hv,by simpa [extend] using hf,?_⟩
  intro i hi
  by_cases b : i ∈ A
  · exact hg i b
  · simpa [extend,he i hi b] using hs i (Finset.mem_sdiff.mpr ⟨hi,b⟩)

theorem Obstruction.support (h : Obstruction C V y F) (hy : y < 1/8+1/1000000)
    {v : Space r} (hv : v ∈ V) (ht : v none=0) (hne : ∃ i ∈ F, v (some i) ≠ 0) :
    4 ≤ (F.filter (fun i => v (some i) ≠ 0)).card := by
  let A := F.filter (fun i => v (some i) ≠ 0)
  by_contra! hn
  have m : A.card ≤ 3 := by unfold A;omega
  obtain ⟨i,hi,hn'⟩ := hne
  have e : (fun i => v (some i)) ∈ restricted V F A := by
    apply restrict_mem hv ht
    exact fun j hj hh => Classical.byContradiction fun p => hh (Finset.mem_filter.mpr ⟨hj,p⟩)
  exact h.blocked (Finset.filter_subset _ _) ⟨i,Finset.mem_filter.mpr ⟨hi,hn'⟩⟩
    (few_rows m hy fun j hj => row_free e (Finset.mem_filter.mp hj).2)

end FixedCore.Third
