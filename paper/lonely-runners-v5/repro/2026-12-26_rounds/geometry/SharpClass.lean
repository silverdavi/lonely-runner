import Cosimple
import SharpTen

namespace Gale
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem example_kernel : Kernel Ten.U S := by
  intro x
  constructor
  · intro dep
    refine ⟨(x 2 - x 1, 2*x 1 - 3*x 2),?_⟩
    have h0 := dep 0
    have h1 := dep 1
    have h2 := dep 2
    have h3 := dep 3
    have h4 := dep 4
    have h5 := dep 5
    have h6 := dep 6
    have h7 := dep 7
    have h8 := dep 8
    have h9 := dep 9
    norm_num [sum12,Ten.U] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    intro i
    fin_cases i <;> norm_num [det,S] <;> omega
  rintro ⟨h,hh⟩ j
  rw [sum12]
  fin_cases j <;> norm_num [hh,Ten.U,det,S] <;> ring

def UniformFactor (ρ : ℝ) := 0 < ρ ∧ ∀ (d D : ℕ) (s : Fin (d+2) → Pt)
    (U : Fin (d+2) → Vec d), d ≤ 10 → 0 < D → D ≤ 12 →
    Admissible s D → Kernel U s → Admits U ρ

/-- The least positive factor valid over the entire bounded class is 4/3. -/
theorem optimal_factor_rows : IsLeast {ρ : ℝ | UniformFactor ρ} (4/3) := by
  refine ⟨⟨by norm_num,fun _ _ _ _ => uniform⟩,?_⟩
  rintro ρ ⟨hr,h⟩
  obtain ⟨W,hw,fit⟩ := h 10 8 S Ten.U (by decide) (by decide) (by decide) S_ad example_kernel
  exact Ten.lower_bound (w := W) hw hr fit

/-- The first failing dimension is exactly ten in the determinant-19 class. -/
theorem least_dimension_rows :
    IsLeast {d : ℕ | ∃ (D : ℕ) (s : Fin (d+2) → Pt) (U : Fin (d+2) → Vec d),
      0 < D ∧ D ≤ 19 ∧ Admissible s D ∧ Kernel U s ∧ ¬Admits U 1} 10 := by
  constructor
  · refine ⟨8,S,Ten.U,by decide,by decide,S_ad,example_kernel,?_⟩
    rintro ⟨W,hw,fit⟩
    have := Ten.lower_bound (w := W) hw (by norm_num : (0:ℝ)<1) fit
    norm_num at this
  rintro d ⟨D,s,U,hd,hi,ad,ker,h⟩
  by_contra! bad
  exact h (minimality (by omega) hd hi ad ker)

theorem example_bounded {B : ℕ} (hi : 8 ≤ B) : BoundedGale Ten.U B := by
  refine ⟨S,example_kernel,fun i j => ?_⟩
  exact (S_ad.2.2.1 _ (mem_rows S i) _ (mem_rows S j)).trans hi

/-- The least factor valid for all cosimple lists in the bounded class. -/
theorem optimal_factor :
    IsLeast {ρ : ℝ | 0 < ρ ∧ ∀ d, d ≤ 10 → ∀ U : Fin (d+2) → Vec d,
      Cosimple U → BoundedGale U 12 → Admits U ρ} (4/3) := by
  refine ⟨⟨by norm_num,fun _ dim _ => uniform_bound dim⟩,?_⟩
  rintro ρ ⟨hr,h⟩
  obtain ⟨W,hw,fit⟩ := h 10 (by decide) Ten.U Ten.U_cosimple (example_bounded (by decide))
  exact Ten.lower_bound (w := W) hw hr fit

/-- The first failing dimension, for lists of exactly d+2 generators. -/
theorem least_dimension :
    IsLeast {d : ℕ | ∃ U : Fin (d+2) → Vec d, Cosimple U ∧
      BoundedGale U 19 ∧ ¬Admits U 1} 10 := by
  constructor
  · refine ⟨Ten.U,Ten.U_cosimple,example_bounded (by decide),?_⟩
    rintro ⟨W,hw,fit⟩
    have := Ten.lower_bound (w := W) hw (by norm_num : (0:ℝ)<1) fit
    norm_num at this
  rintro d ⟨U,co,bg,h⟩
  by_contra! bad
  exact h (small_dimension (by omega) co bg)

#print axioms optimal_factor_rows
#print axioms least_dimension_rows
#print axioms optimal_factor
#print axioms least_dimension
end Gale
