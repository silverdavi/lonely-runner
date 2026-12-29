import Derived
open Set Module
noncomputable section
namespace FixedCore
variable {r : ℕ}

def size1 (a : Fin r → ℤ) : ℤ := ∑ i, |a i|
def onPlane (a : Fin r → ℤ) (K : ℤ) (x : Space r) :=
  ∑ i, (a i:ℝ) * x (some i) = K * x none

def zlin (a : Fin r → ℤ) : (Fin r → ℤ) →ₗ[ℤ] ℤ where
  toFun v := ∑ i, a i * v i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum, mul_left_comm]

theorem normalize {m : Option (Fin r) → ℤ} {x : Space r}
    (hx : row m x ≠ 0) {v : Fin r → ℕ} (hv : row m (vec v) = 0) :
    ∃ (a : Fin r → ℤ) (K : ℤ), 0 < size1 a ∧
      (∃ p : Fin r → ℤ, ∑ i, a i * p i = 1) ∧
      ∀ u, row m u = 0 ↔ onPlane a K u := by
  let b := fun i => m (some i)
  let I : Ideal ℤ := LinearMap.range (zlin b)
  let g := Submodule.IsPrincipal.generator I
  have repr (w : ℤ) (hw : w ∈ I) : ∃ z : ℤ, w = z*g :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hw
  have hb (i) : ∃ z : ℤ, b i = z*g := by
    apply repr
    exact ⟨fun j => if i=j then 1 else 0, by simp [zlin, mul_ite]⟩
  choose a ha using hb
  have hv' : m none + ∑ i, b i * (v i:ℤ) = 0 := by
    have hh : (m none:ℝ) + ∑ i, (b i:ℝ)*(v i:ℝ) = 0 := by
      simpa [row,Fintype.sum_option,vec,b] using hv
    exact_mod_cast hh
  obtain ⟨K,hK⟩ := repr (-m none) (by
    refine ⟨fun i => (v i:ℤ),?_⟩
    change ∑ i, b i * (v i:ℤ) = -m none
    linarith)
  have factor (u : Space r) : row m u =
      ((∑ i, (a i:ℝ)*u (some i)) - K*u none)*(g:ℝ) := by
    have h0 : (m none:ℝ) = -(K:ℝ)*g := by exact_mod_cast (show m none = -K*g by linarith)
    have hi (i) : (m (some i):ℝ) = (a i:ℝ)*g := by exact_mod_cast ha i
    simp only [row,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,h0,hi]
    rw [sub_mul, Finset.sum_mul]
    simp only [mul_right_comm (a := (_:ℝ)) (b := (g:ℝ))]
    ring
  have hg : (g:ℝ) ≠ 0 := fun h => hx (by rw [factor,h,mul_zero])
  obtain ⟨p,hp⟩ := (show g ∈ LinearMap.range (zlin b) from Submodule.IsPrincipal.generator_mem I)
  have hp' : ∑ i, a i * p i = 1 := by
    apply mul_right_cancel₀ (show g ≠ 0 by exact_mod_cast hg)
    rw [one_mul,Finset.sum_mul,← hp]
    change _ = ∑ i, b i * p i
    apply Finset.sum_congr rfl
    intro i _
    rw [ha i,hp]; ring
  have he : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp [h] at hp'
  obtain ⟨i,hi⟩ := he
  refine ⟨a,K, Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i,Finset.mem_univ _, abs_pos.mpr hi⟩,
    ⟨p,hp'⟩,fun u => ?_⟩
  rw [factor, mul_eq_zero, or_iff_left hg, sub_eq_zero]
  rfl

def orient (a : ℤ) (u : ℝ) := if 0 ≤ a then u else -u
theorem d_orient (a : ℤ) (u : ℝ) : d (orient a u) = d u := by
  unfold orient; split <;> simp [d_neg]
theorem orient_mul (a : ℤ) (u : ℝ) : (a:ℝ)*orient a u = |(a:ℝ)| * u := by
  unfold orient
  split
  next h => rw [abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ a)]
  next h => rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h : (a:ℝ) < 0)]; ring

theorem fibre_lower (C : Core) {a : Fin r → ℤ} (ha : 0 < size1 a)
    {p : Fin r → ℤ} (hp : ∑ i, a i * p i = 1) (K : ℤ) (t : ℝ) :
    ∃ x : Space r, onPlane a K x ∧ Good C x (min (f C t) (psi K (size1 a) t)) := by
  let A : ℝ := size1 a
  let u := K*t-A/2
  let j := round u
  let b := 1/2 + err u / A
  have hA : 0 < A := by unfold A; exact_mod_cast ha
  let x : Space r := fun i => match i with
    | none => t
    | some n => orient (a n) b + ((p n * j : ℤ) : ℝ)
  refine ⟨x,?_,min_le_left _ _,fun i => (min_le_right _ _).trans ?_⟩
  · have hh : ∑ i, |(a i:ℝ)| = A := by simp [A,size1]
    have hp' : ∑ i, (a i:ℝ) * (p i:ℝ) = 1 := by exact_mod_cast hp
    simp only [onPlane,x,Int.cast_mul,mul_add,orient_mul,Finset.sum_add_distrib,
      ← mul_assoc,← Finset.sum_mul,hh,hp']
    unfold b err j u
    field_simp
    ring
  · change psi K (size1 a) t ≤ d (orient (a i) b + ((p i * j : ℤ) : ℝ))
    rw [d_shift,d_orient]
    unfold b
    rw [d_flip]
    have hl := d_le_abs (err u / A)
    rw [abs_div,err_abs,abs_of_pos hA] at hl
    exact sub_le_sub_left hl _

theorem fibre_upper {C : Core} {a : Fin r → ℤ} (ha : 0 < size1 a)
    {K : ℤ} {x : Space r} (hx : onPlane a K x) {y : ℝ} (hy : Good C x y) :
    y ≤ min (f C (x none)) (psi K (size1 a) (x none)) := by
  let A : ℝ := size1 a
  have hA : 0 < A := by unfold A; exact_mod_cast ha
  have hsum : ∑ i, |(a i:ℝ)| = A := by simp [A,size1]
  let u := fun i => orient (a i) (x (some i))
  let j := fun i => round (u i - 1/2)
  let J : ℤ := ∑ i, |a i| * j i
  let Z := fun i => |(a i:ℝ)| * err (u i-1/2)
  have key : K*x none - A/2 = (∑ i, Z i) + J := by
    have he (i) : Z i + ((|a i| * j i : ℤ) : ℝ) =
        (a i:ℝ) * x (some i) - |(a i:ℝ)| / 2 := by
      have eq : |(a i:ℝ)| * u i = (a i:ℝ) * x (some i) := by
        rw [← orient_mul]
        by_cases h : 0 ≤ a i <;> simp [u,orient,h]
      unfold Z err j
      push_cast
      linarith
    have h := Finset.sum_congr (s₂ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,hsum,hx] at h
    unfold J
    rw [Int.cast_sum]
    exact h.symm
  have bd : |∑ i, Z i| ≤ (1/2-y)*A := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [mul_comm, ← hsum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [show Z i = _ from rfl,abs_mul,abs_abs,err_mid]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show u i = _ from rfl,d_orient]
    linarith [hy.2 i]
  have hb : d (K*x none - A/2)/A ≤ 1/2-y := by
    rw [key, d_shift, div_le_iff₀ hA]
    exact (d_le_abs _).trans bd
  apply le_min hy.1
  change y ≤ 1/2 - d (K*x none-A/2)/A
  linarith

theorem envelope_opt (C : Core) (K A : ℤ) :
    ∃ y, IsOpt (fun t => min (f C t) (psi K A t)) y := by
  apply exists_opt
  · apply (f_cont C).min
    unfold psi
    exact continuous_const.sub ((d_cont.comp ((continuous_const.mul continuous_id).sub
      continuous_const)).div_const _)
  · intro t
    dsimp
    rw [f_period C t]
    unfold psi
    rw [show K*(t+1) - (A:ℝ)/2 = (K*t - A/2)+(K:ℝ) by ring, d_shift]
#print axioms fibre_lower
#print axioms fibre_upper
end FixedCore
