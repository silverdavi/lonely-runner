import Align
import Grouping
import Mathlib.Tactic.FinCases

namespace Gale
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem sum12 {M : Type} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
  rfl

theorem sum11 {M : Type} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
  rfl

/-- The extra generator v = -∑_{i=5}^{11} Vᵢ. Its integrality holds for
    every embedding, whether or not the ambient lattice is generated. -/
def endpoint (V : Fin 12 → Vec 10) : Fin 11 → Vec 10 :=
  ![V 0 + V 1,V 2,V 3,V 4,V 5 - V 6,V 7,V 8,V 9,V 10,V 11,
    -(V 5 + V 6 + V 7 + V 8 + V 9 + V 10 + V 11)]

def liftW (x : Fin 11 → ℤ) : Fin 12 → ℤ :=
  ![x 0,x 0,x 1,x 2,x 3,x 4 - x 10,-x 4 - x 10,x 5 - x 10,
    x 6 - x 10,x 7 - x 10,x 8 - x 10,x 9 - x 10]

def ratio : Fin 11 → ℤ := ![-4,-6,-12,-14,1,-3,-5,-7,-11,-13,15]

theorem ratio_ok : (∀ i, ratio i ≠ 0) ∧
    ∀ i j, i ≠ j → |ratio i| ≠ |ratio j| := by decide +kernel

theorem liftW_dep {V : Fin 12 → Vec 10} {x : Fin 11 → ℤ}
    (dep : Dep (endpoint V) x) : Dep V (liftW x) := by
  intro j
  have he := dep j
  rw [sum11] at he
  rw [sum12]
  simp [liftW,endpoint] at he ⊢
  linear_combination he

theorem ratio_eq {x : Fin 11 → ℤ} {h : Pt} (eq : ∀ i, liftW x i = det h (S i)) :
    ∀ j, x j = ratio j * x 4 := by
  have g : ∀ i, liftW x i = det h (S i) := eq
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [liftW,S,det] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  intro j
  fin_cases j <;> norm_num [ratio] <;> omega

theorem endpoint_strong {V : Fin 12 → Vec 10} (k : Kernel V S) :
    Strong (endpoint V) := by
  apply strong_of_dep
  intro x dep nx
  obtain ⟨_,eq⟩ := (k _).mp (liftW_dep dep)
  have er := ratio_eq eq
  have ne : x 4 ≠ 0 := by
    intro e
    apply nx
    funext i
    rw [er i,e,mul_zero]; rfl
  constructor
  · intro i
    rw [er i]
    exact mul_ne_zero (ratio_ok.1 i) ne
  intro i j nij h
  conv_lhs at h => rw [er i,abs_mul]
  conv_rhs at h => rw [er j,abs_mul]
  exact ratio_ok.2 i j nij (mul_right_cancel₀ (abs_ne_zero.mpr ne) h)

/-- Coefficients in [0,4/3] for the translated endpoint zonotope. -/
noncomputable def coeff (c : Fin 11 → ℝ) : Fin 12 → ℝ :=
  ![c 0,c 0 + c 10/3,c 1 + c 10/3,c 2 + c 10/3,c 3 + c 10/3,
    c 4 + (1-c 10)/3,1-c 4 + (1-c 10)/3,c 5 + (1-c 10)/3,
    c 6 + (1-c 10)/3,c 7 + (1-c 10)/3,c 8,c 9]

theorem coeff_bound {c : Fin 11 → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (i : Fin 12) : 0 ≤ coeff c i ∧ coeff c i ≤ 4/3 := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have h6 := hc 6
  have h7 := hc 7
  have h8 := hc 8
  have h9 := hc 9
  have h10 := hc 10
  fin_cases i <;> norm_num [coeff] <;> constructor <;> linarith

theorem V_column {V : Fin 12 → Vec 10} (ker : Kernel V S) (i : Fin 10) :
    (V 1 i : ℝ) + V 2 i + V 3 i + V 4 i + 2*V 5 i + 2*V 6 i + 2*V 7 i +
      2*V 8 i + 2*V 9 i + 3*V 10 i + 3*V 11 i = 0 := by
  have dep : Dep V (fun j => (S j).1) := (ker _).mpr ⟨(0,-1), by intro j; simp [det]⟩
  have eq := dep i
  rw [sum12] at eq
  norm_num [S] at eq
  exact_mod_cast eq

theorem endpoint_fits {V : Fin 12 → Vec 10} (ker : Kernel V S) :
    Fits V (endpoint V) (4/3) := by
  let t := toR (V 6) + (1/3 : ℝ) • (toR (V 5) + toR (V 6) + toR (V 7) + toR (V 8) + toR (V 9))
  refine ⟨t,?_⟩
  rintro p ⟨c,hc,rfl⟩
  refine ⟨_,⟨fun i => 3/4 * coeff c i,?_,rfl⟩,?_⟩
  · intro i
    have := coeff_bound hc i
    constructor <;> linarith
  rw [sum11,sum12]
  funext j
  simp [endpoint,coeff,t,toR]
  linear_combination -c 10 / 3 * V_column ker j

theorem uniform {d D : ℕ} {s : Fin (d+2) → Pt} {U : Fin (d+2) → Vec d}
    (dim : d ≤ 10) (hd : 0<D) (hi : D≤12)
    (ad : Admissible s D) (ker : Kernel U s) : Admits U (4/3) := by
  obtain ⟨inj,cs,mx⟩ := ad
  by_cases h : Single (rows s)
  · exact admits_mono (by norm_num) (single_admits inj cs ker h)
  obtain ⟨_,hc,he⟩ := (twelve hd hi (by rw [rows_card inj]; omega) cs mx).mp h
  rw [rows_card inj] at hc
  obtain rfl : d = 10 := by omega
  obtain ⟨x,y,e,σ,h1,hs,h2⟩ := S_orbit he
  have k := signed_kernel ker h1 hs h2
  exact ⟨_,endpoint_strong k,signed_fits hs (endpoint_fits k)⟩

#print axioms uniform
end Gale
