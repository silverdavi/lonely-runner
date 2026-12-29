import Main
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.NatInt

/-!
The zonotope, maximal minors, strong-list definition and cofactor identity
generalize their counterparts in the dimension-ten proof SharpTen.lean.
Adapted under MIT from Cinna Davis and OpenAI Codex,
https://github.com/1337isnot1337/solved-conjectures/blob/018a0c0abe4f9dc2893a243a117bd18b4736949a/lean/Conjectures/CosimpleZonotopeContainment.lean
Copyright (c) 2026 Repository contributors. See LICENSE-Davis.txt.
-/
namespace Gale
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {d n : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℤ

def Dep (U : Fin n → Vec d) (x : Fin n → ℤ) :=
  ∀ j, ∑ i, x i * U i j = 0

/-- The two columns of s parametrize the full integer kernel of U.
    Since (x,y) ↦ (-y,x) is unimodular, using determinants here is
    equivalent to taking arbitrary integer linear forms on the rows. -/
def Kernel (U : Fin n → Vec d) (s : Fin n → Pt) :=
  ∀ x : Fin n → ℤ, Dep U x ↔ ∃ h : Pt, ∀ i, x i = det h (s i)

def toR (v : Vec d) : Fin d → ℝ := fun i => (v i : ℝ)

def zonotope (U : Fin n → Vec d) : Set (Fin d → ℝ) :=
  {p | ∃ c : Fin n → ℝ, (∀ k, 0 ≤ c k ∧ c k ≤ 1) ∧ p = ∑ k, c k • toR (U k)}

def Fits (U : Fin n → Vec d) (W : Fin (d+1) → Vec d) (ρ : ℝ) :=
  ∃ t : Fin d → ℝ, ∀ p ∈ zonotope W, ∃ q ∈ zonotope U, t+p = ρ • q

def minor (w : Fin (d+1) → Vec d) (k : Fin (d+1)) : ℤ :=
  Matrix.det (Matrix.of fun a b : Fin d => w (k.succAbove a) b)

def Strong (w : Fin (d+1) → Vec d) : Prop :=
  (∀ k, minor w k ≠ 0) ∧ ∀ k l, k ≠ l → |minor w k| ≠ |minor w l|

def Admits (U : Fin n → Vec d) (ρ : ℝ) :=
  ∃ W : Fin (d+1) → Vec d, Strong W ∧ Fits U W ρ

/-- The signed cofactor dependence `∑ₖ (-1)^k det(w without k) wₖ = 0`. -/
theorem cofactor_dependence (w : Fin (d+1) → Fin d → ℤ) (b : Fin d) :
    ∑ k : Fin (d+1), (-1 : ℤ) ^ k.val * minor w k * w k b = 0 := by
  let N : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := Matrix.of fun k c => Fin.cases (w k b) (fun c' => w k c') c
  have h0 : N.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := 0) (j := b.succ) (Fin.succ_ne_zero b).symm
    intro k; simp [N]
  rw [Matrix.det_succ_column_zero] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro k _
  simp only [N, minor, Matrix.of_apply, Fin.cases_zero]
  have : (Matrix.of fun k c => Fin.cases (w k b) (fun c' => w k c') c : Matrix (Fin (d+1)) (Fin (d+1)) ℤ).submatrix
      k.succAbove Fin.succ = Matrix.of fun a c : Fin d => w (k.succAbove a) c := by
    ext a c; simp
  rw [this]
  ring

theorem strong_of_dep {W : Fin (d+1) → Vec d}
    (good : ∀ x, Dep W x → x ≠ 0 →
      (∀ i, x i ≠ 0) ∧ (∀ i j, i ≠ j → |x i| ≠ |x j|)) : Strong W := by
  have ne : ∀ k, minor W k ≠ 0 := by
    intro k h
    obtain ⟨y,hy,zero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    let x : Fin (d+1) → ℤ := k.insertNth 0 y
    have dep : Dep W x := by
      intro j
      rw [Fin.sum_univ_succAbove _ k]
      have z := congrFun zero j
      simpa [x,Matrix.vecMul_apply,dotProduct,Matrix.col] using z
    have nx : x ≠ 0 := by
      intro h0
      apply hy
      funext i
      simpa [x] using congrFun h0 (k.succAbove i)
    exact (good _ dep nx).1 k (by simp [x])
  let x := fun k : Fin (d+1) => (-1 : ℤ)^k.val * minor W k
  have absx : ∀ k, |x k| = |minor W k| := by intro k; simp [x,abs_mul,abs_pow]
  have nx : x ≠ 0 := by
    intro h
    exact ne 0 (by simpa [h] using (absx 0).symm)
  refine ⟨ne,?_⟩
  intro k l nkl
  rw [←absx,←absx]
  exact (good x (cofactor_dependence W) nx).2 k l nkl

def rows (s : Fin n → Pt) := univ.image s

theorem mem_rows (s : Fin n → Pt) (i : Fin n) : s i ∈ rows s :=
  mem_image_of_mem _ (mem_univ i)

def Admissible (s : Fin n → Pt) (D : ℕ) :=
  Function.Injective s ∧ Clean (rows s) ∧ MaxDet (rows s) D

theorem rows_card {s : Fin n → Pt} (inj : Function.Injective s) :
    (rows s).card = n := by
  simp [rows,card_image_of_injective _ inj]

theorem admits_mono {U : Fin n → Vec d} {ρ : ℝ} (hr : 1 ≤ ρ)
    (h : Admits U 1) : Admits U ρ := by
  obtain ⟨W,hW,t,ht⟩ := h
  refine ⟨W,hW,t,?_⟩
  intro p hp
  obtain ⟨q,⟨c,hc,rfl⟩,eq⟩ := ht p hp
  refine ⟨_,⟨fun i => c i / ρ,?_,rfl⟩,?_⟩
  · intro i
    have pos : 0 < ρ := by linarith
    exact ⟨div_nonneg (hc i).1 pos.le,(div_le_one pos).mpr ((hc i).2.trans hr)⟩
  · rw [eq,one_smul,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_smul,mul_div_cancel₀ _ (show ρ ≠ 0 by linarith)]

end Gale
