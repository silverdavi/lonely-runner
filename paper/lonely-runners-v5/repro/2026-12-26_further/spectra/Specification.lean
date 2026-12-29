import Resolution
import Mathlib.Topology.DerivedSet
import Mathlib.Data.Fintype.EquivFin

/- Independent statement. Times live in one half-open period, speeds are
   unordered sets, and separation is tested against every integer. -/
open Set Filter Topology
noncomputable section
namespace Audit

def levels (U : Finset ℕ) : Set ℝ :=
  {z | ∃ t ∈ Ico (0 : ℝ) 1, ∀ w ∈ U, ∀ m : ℤ, z ≤ |(w:ℝ)*t - m|}

def scores (B : Finset ℕ) (r : ℕ) : Set ℝ :=
  {y | ∃ V : Finset ℕ, V.card = r ∧ 0 ∉ V ∧ Disjoint V B ∧
      IsGreatest (levels (B ∪ V)) y}

open FixedCore

variable {r : ℕ}
theorem pointwise (C : Core) (v : Fin r → ℕ) (t z : ℝ) :
    Good C (t • vec v) z ↔
    ∀ w ∈ C.speeds ∪ Finset.univ.image v, ∀ m : ℤ, z ≤ |(w:ℝ)*t - m| := by
  simp only [Good, Pi.smul_apply, smul_eq_mul, vec, one_mul, mul_comm t]
  constructor
  · rintro ⟨hc,hv⟩ w hw m
    have small : z ≤ d (w*t) := by
      rcases Finset.mem_union.mp hw with hw|hw
      · exact hc.trans (f_le C t hw)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
        exact hv i
    exact small.trans ((d_eq _).trans_le (round_le _ m))
  · intro h
    have test (w : ℕ) (hw : w ∈ C.speeds ∪ Finset.univ.image v) : z ≤ d (w*t) := by
      rw [d_eq]
      exact h w hw _
    exact ⟨(Finset.le_inf'_iff _ _).mpr fun w hw => test w (Finset.mem_union_left _ hw),
      fun i => test (v i) (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))⟩

theorem onePeriod (C : Core) (v : Fin r → ℕ) (z : ℝ) :
    z ∈ levels (C.speeds ∪ Finset.univ.image v) ↔ ∃ t : ℝ, Good C (t • vec v) z := by
  constructor
  · rintro ⟨t,_,h⟩
    exact ⟨t,(pointwise C v t z).mpr h⟩
  · rintro ⟨t,h⟩
    refine ⟨Int.fract t,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    intro w hw m
    have q := (pointwise C v t z).mp h w hw (m + w*⌊t⌋)
    convert q using 2
    push_cast
    rw [Int.fract]
    ring

theorem greatest (C : Core) (v : Fin r → ℕ) (y : ℝ) :
    IsGreatest (levels (C.speeds ∪ Finset.univ.image v)) y ↔
    (∃ t : ℝ, Good C (t • vec v) y) ∧ (∀ t z : ℝ, Good C (t • vec v) z → z ≤ y) := by
  constructor
  · rintro ⟨h,m⟩
    exact ⟨(onePeriod C v y).mp h,fun t z g => m ((onePeriod C v z).mpr ⟨t,g⟩)⟩
  · rintro ⟨h,m⟩
    refine ⟨(onePeriod C v y).mpr h,?_⟩
    intro z hz
    obtain ⟨t,g⟩ := (onePeriod C v z).mp hz
    exact m t z g

theorem extend (C : Core) (r : ℕ) : spectrum C r = scores C.speeds r := by
  ext y
  constructor
  · rintro ⟨v,⟨inj,fresh'⟩,_,a,b⟩
    refine ⟨Finset.univ.image v, by rw [Finset.card_image_of_injective _ inj]; simp,
      ?_,Finset.disjoint_left.mpr ?_,(greatest C v y).mpr ⟨a,b⟩⟩
    · intro h
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
      exact (fresh' i).1.ne' he
    · intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact (fresh' i).2
  · rintro ⟨V,hc,h0,disj,m⟩
    let e := (Finset.equivFinOfCardEq hc).symm
    let v : Fin r → ℕ := fun i => e i
    have valid : Valid C v := by
      refine ⟨fun i j eq => e.injective (Subtype.ext eq),fun i => ⟨?_,?_⟩⟩
      · exact Nat.pos_of_ne_zero fun eq => h0 (eq ▸ (show v i ∈ V from (e i).property))
      · exact Finset.disjoint_left.mp disj (e i).property
    have eq : Finset.univ.image v = V := by
      ext w
      constructor
      · intro hw
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
        exact (e i).property
      · intro hw
        obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
    rw [← eq] at m
    exact ⟨v,valid,Submodule.mem_top,(greatest C v y).mp m⟩

theorem accum (S : Set ℝ) : D S = derivedSet S := by
  ext y
  change y ∈ D S ↔ AccPt y (𝓟 S)
  rw [accPt_iff_nhds]
  constructor
  · intro h U hu
    obtain ⟨a,b,⟨ha,hb⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨z,hz,ne,lo,hi⟩ := h a b ha hb
    exact ⟨z,⟨inc ⟨lo,hi⟩,hz⟩,ne⟩
  · intro h a b ha hb
    obtain ⟨z,⟨⟨lo,hi⟩,hz⟩,ne⟩ := h (Ioo a b) (Ioo_mem_nhds ha hb)
    exact ⟨z,hz,ne,lo,hi⟩

theorem limit (S : Set ℝ) (j : ℕ) : deriv S j = derivedSet^[j] S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change D (FixedCore.deriv S j) = _
    rw [ih,accum,Function.iterate_succ_apply']

-- TARGET
theorem exclude : Third.Family.Exclude := Third.Family.exclude_profiles

theorem uniform (r : ℕ) (hr : r ≥ 4) (z : ℝ) :
    (∀ B : Finset ℕ, B.Nonempty → 0 ∉ B →
      ∀ y : ℝ, y ≤ z → (y ∈ derivedSet^[r-3] (scores B r) ↔ y ∈ scores B 3)) ↔
    z ≤ 1/8 := by
  rw [← Third.Family.cutoff r hr]
  constructor
  · intro h C
    rw [limit,extend,extend]
    have hp : 0 ∉ C.speeds := fun bad => (C.pos _ bad).false
    ext y
    simp only [mem_inter_iff,mem_Iic]
    exact ⟨fun a => ⟨(h C.speeds C.ne hp y a.2).mp a.1,a.2⟩,
           fun a => ⟨(h C.speeds C.ne hp y a.2).mpr a.1,a.2⟩⟩
  · intro h B ne pos y hy
    let C : Core := ⟨B,ne,fun v hv => Nat.pos_of_ne_zero fun hv0 => pos (hv0 ▸ hv)⟩
    have hh := h C
    rw [limit,extend,extend] at hh
    simpa only [C,mem_inter_iff,mem_Iic,hy,and_true] using Set.ext_iff.mp hh y

theorem witness (z : ℝ) (hz : 1/8 < z) :
    ∃ (B : Finset ℕ) (y : ℝ), B.Nonempty ∧ 0 ∉ B ∧ 1/8 < y ∧ y < z ∧ y ∉ scores B 3 ∧
      ∀ r : ℕ, 4 ≤ r → y ∈ derivedSet^[r-3] (scores B r) := by
  obtain ⟨C,y,lo,hi,miss,all⟩ := Third.Family.sharp hz
  refine ⟨C.speeds,y,C.ne,fun bad => (C.pos _ bad).false,lo,hi,?_,?_⟩
  · rwa [← extend]
  · intro r hr
    rw [← extend,← limit]
    exact all r hr

#print axioms pointwise
#print axioms extend
#print axioms limit
#print axioms exclude
#print axioms uniform
#print axioms witness
end Audit
