import Endpoint
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Algebra.Rat
namespace Gale
open Finset
open scoped nonZeroDivisors
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {d n B : ℕ} {U : Fin n → Vec d} {s : Fin n → Pt}

/-- Real dependence definition, as in the dimension-ten proof. -/
def Cosimple (U : Fin n → Vec d) :=
  ∃ c : Fin n → ℝ, ∑ i, c i • toR (U i) = 0 ∧ (∀ i, c i ≠ 0) ∧
    ∀ i j, i ≠ j → |c i| ≠ |c j|

/-- Some integral Gale basis has all absolute two-row minors at most B. -/
def BoundedGale (U : Fin n → Vec d) (B : ℕ) :=
  ∃ s : Fin n → Pt, Kernel U s ∧ ∀ i j, proj (s i) (s j) ≤ B

/-- Apply a rational linear functional to a real dependence and clear
    denominators. The resulting integral dependence belongs to the Gale lattice. -/
theorem project_dep (ker : Kernel U s) {c : Fin n → ℝ}
    (hc : ∑ i, c i • toR (U i) = 0) (f : ℝ →ₗ[ℚ] ℚ) :
    ∃ (b : ℚ) (h : Pt), b ≠ 0 ∧ ∀ i, b*f (c i) = det h (s i) := by
  obtain ⟨m,hm⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ (fun i => f (c i))
  have h (i) : ∃ a : ℤ, (a : ℚ) = (m.val : ℚ) * f (c i) := by
    obtain ⟨a,ha⟩ := hm i
    exact ⟨a, by simpa [zsmul_eq_mul] using ha⟩
  choose x hx using h
  have dep : Dep U x := by
    intro j
    have sub := congrFun hc j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,toR,Pi.zero_apply] at sub
    have g (i) : c i * (U i j : ℝ) = U i j • c i := by rw [zsmul_eq_mul,mul_comm]
    simp only [g] at sub
    have z := congrArg f sub
    simp only [map_sum,map_zsmul,map_zero] at z
    simp only [zsmul_eq_mul] at z
    have z' : ∑ i, (x i : ℚ) * U i j = 0 := by
      calc
        _ = (m.val : ℚ) * (∑ i, (U i j : ℚ) * f (c i)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [hx]; ring
        _ = 0 := by rw [z,mul_zero]
    exact_mod_cast z'
  obtain ⟨v,hv⟩ := (ker _).mp dep
  refine ⟨m.val,v,?_,fun i => ?_⟩
  · exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp m.property)
  rw [←hx,hv]

theorem cosimple_rows (ker : Kernel U s) (co : Cosimple U) :
    Function.Injective s ∧ Clean (rows s) := by
  obtain ⟨c,hc,cn,cd⟩ := co
  constructor
  · intro i j e
    by_contra ne
    have distinct : c i - c j ≠ 0 :=
      sub_ne_zero.mpr (fun h => cd _ _ ne (congrArg abs h))
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ distinct
    obtain ⟨b,v,bn,g⟩ := project_dep ker hc f
    apply hf
    apply mul_left_cancel₀ bn
    rw [map_sub,mul_sub,g,g,e,sub_self,mul_zero]
  · intro p hp hneg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,he⟩ := mem_image.mp hneg
    have neq : c j + c i ≠ 0 := by
      intro z
      by_cases eq : i=j
      · subst j; exact cn i (by linarith)
      apply cd j i (Ne.symm eq)
      rw [eq_neg_of_add_eq_zero_left z,abs_neg]
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ neq
    obtain ⟨b,v,bn,g⟩ := project_dep ker hc f
    apply hf
    apply mul_left_cancel₀ bn
    rw [map_add,mul_add,g,g,he,show det v (-s i) = -det v (s i) by simp [det]; ring]
    simp

theorem more_vectors (W : Fin (d+1) → Vec d) : ∃ x, Dep W x ∧ x ≠ 0 := by
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
    Matrix.of fun i j => Fin.cases 0 (W i) j
  have eq : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 (by intro i; simp [M])
  obtain ⟨x,nx,h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr eq
  refine ⟨x,?_,nx⟩
  intro j
  simpa [Matrix.vecMul_apply,dotProduct,Matrix.col,M] using congrFun h j.succ

/-- Any s satisfying the integer-kernel description has an independent pair
    when one row is nonzero. Delete that row and lift a new dependence. -/
theorem rank_two {U : Fin (d+2) → Vec d} {s : Fin (d+2) → Pt}
    (ker : Kernel U s) (cs : Clean (rows s)) : ∃ i, det (s 0) (s i) ≠ 0 := by
  by_contra! bad
  let k : Fin (d+2) := 0
  obtain ⟨x,dep,nz⟩ := more_vectors (group U k 0 0)
  obtain ⟨v,hv⟩ := (ker _).mp (group_dep dep)
  have h0 : det v (s 0) = 0 := by simpa [k] using (hv k).symm
  apply nz
  funext i
  have zero := parallel_zero (clean_nonzero cs (mem_rows s 0)) h0 (bad (k.succAbove i))
  simpa [zero] using hv (k.succAbove i)

theorem adm_of_cosimple {U : Fin (d+2) → Vec d}
    (co : Cosimple U) (bg : BoundedGale U B) :
    ∃ D, 0 < D ∧ D ≤ B ∧ ∃ s, Admissible s D ∧ Kernel U s := by
  obtain ⟨s,ker,bnd⟩ := bg
  obtain ⟨inj,cs⟩ := cosimple_rows ker co
  obtain ⟨i,hi⟩ := rank_two ker cs
  have ne : (rows s ×ˢ rows s).Nonempty :=
    ⟨(s 0,s i),mem_product.mpr ⟨mem_rows s _,mem_rows s _⟩⟩
  obtain ⟨⟨p,q⟩,hpq,top⟩ :=
    exists_max_image _ (fun z : Pt × Pt => proj z.1 z.2) ne
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have b : Bounded (rows s) (proj p q) :=
    fun x hx y hy => top (x,y) (mem_product.mpr ⟨hx,hy⟩)
  have lo : 0 < proj (s 0) (s i) := by unfold proj; omega
  have hi' : proj p q ≤ B := by
    obtain ⟨l,_,el⟩ := mem_image.mp hp
    obtain ⟨r,_,er⟩ := mem_image.mp hq
    change s l = p at el
    change s r = q at er
    rw [←el,←er]
    exact bnd _ _
  refine ⟨_,lo.trans_le (b _ (mem_rows s 0) _ (mem_rows s i)),hi',s,
    ⟨inj,cs,b,?_⟩,ker⟩
  rcases Int.natAbs_eq (det p q) with h|h
  · exact ⟨p,hp,q,hq,h⟩
  · refine ⟨q,hq,p,hp,?_⟩
    rw [show det q p = -det p q by unfold det; ring]
    unfold proj; omega

theorem small_dimension {U : Fin (d+2) → Vec d} (dim : d ≤ 9)
    (co : Cosimple U) (bg : BoundedGale U 19) : Admits U 1 := by
  obtain ⟨_,lo,hi,_,ad,ker⟩ := adm_of_cosimple co bg
  exact minimality dim lo hi ad ker

theorem uniform_bound {U : Fin (d+2) → Vec d} (dim : d ≤ 10)
    (co : Cosimple U) (bg : BoundedGale U 12) : Admits U (4/3) := by
  obtain ⟨_,lo,hi,_,ad,ker⟩ := adm_of_cosimple co bg
  exact uniform dim lo hi ad ker

#print axioms small_dimension
#print axioms uniform_bound
end Gale
