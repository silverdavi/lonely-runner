import Transfer
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Prod

/-!
# Charts from an attained maximum determinant

The adjugate of a maximizing pair maps the rows into a bounded box.
Orient every point towards the right half-plane and transport any unique
projection collision back to the original rows.
-/

namespace Gale
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def raw (u v p : Pt) : Pt := (det p v,det u p)
def pull (u v h : Pt) : Pt :=
  (h.1*u.1+h.2*v.1,h.1*u.2+h.2*v.2)
def fixSign (p : Pt) := if right p then p else -p
def chart (u v p : Pt) := fixSign (raw u v p)

def Clean (s : Finset Pt) := ∀ p ∈ s, -p ∉ s
def Bounded (s : Finset Pt) (D : ℕ) := ∀ p ∈ s, ∀ q ∈ s, proj p q ≤ D

theorem pull_raw (u v p : Pt) :
    pull u v (raw u v p) = (det u v * p.1,det u v * p.2) := by
  ext <;> simp only [pull,raw,det] <;> ring

theorem raw_pull (u v p : Pt) :
    raw u v (pull u v p) = (det u v * p.1,det u v * p.2) := by
  ext <;> simp only [pull,raw,det] <;> ring

theorem raw_neg (u v p : Pt) : raw u v (-p) = -raw u v p := by
  ext <;> simp [raw,det] <;> ring

theorem raw_inj {u v : Pt} (h : det u v ≠ 0) : Function.Injective (raw u v) := by
  intro p q e
  have eq := congrArg (pull u v) e
  rw [pull_raw,pull_raw,Prod.mk.injEq] at eq
  exact Prod.ext (mul_left_cancel₀ h eq.1) (mul_left_cancel₀ h eq.2)

theorem pull_ne {u v : Pt} (h : det u v ≠ 0) {p : Pt} (ne : p ≠ (0,0)) :
    pull u v p ≠ (0,0) := by
  intro e
  apply ne
  have eq := raw_pull u v p
  rw [e, show raw u v (0,0) = (0,0) by simp [raw,det],Prod.mk.injEq] at eq
  exact Prod.ext ((mul_eq_zero.mp eq.1.symm).resolve_left h)
    ((mul_eq_zero.mp eq.2.symm).resolve_left h)

theorem fixSign_alt (p : Pt) : fixSign p = p ∨ fixSign p = -p := by
  unfold fixSign; split <;> simp

theorem fixSign_eq {x y : Pt} (e : fixSign x = fixSign y) : x = y ∨ x = -y := by
  rcases fixSign_alt x with hx|hx <;> rcases fixSign_alt y with hy|hy <;> rw [hx,hy] at e
  · exact .inl e
  · exact .inr e
  · exact .inr (neg_eq_iff_eq_neg.mp e)
  · exact .inl (neg_injective e)

theorem clean_nonzero {s : Finset Pt} (cs : Clean s) {p : Pt} (hp : p ∈ s) : p ≠ (0,0) := by
  rintro rfl
  exact cs _ hp (by simpa using hp)

theorem chart_right {u v p : Pt} (hn : det u v ≠ 0) (hp : p ≠ (0,0)) :
    right (chart u v p) := by
  have nz : raw u v p ≠ (0,0) := by
    intro e
    apply hp
    apply raw_inj hn
    simpa [raw,det] using e
  unfold chart fixSign
  split
  · assumption
  · rename_i h
    generalize raw u v p = x at *
    obtain ⟨a,b⟩ := x
    simp [right,Prod.mk.injEq] at *
    omega

theorem chart_inj {s : Finset Pt} {u v : Pt} (hn : det u v ≠ 0) (cs : Clean s) :
    Set.InjOn (chart u v) (s : Set Pt) := by
  intro x hx y hy e
  rcases fixSign_eq e with eq|eq
  · exact raw_inj hn eq
  rw [← raw_neg] at eq
  exact (cs y hy ((raw_inj hn eq) ▸ hx)).elim

theorem proj_chart (u v h p : Pt) :
    proj h (chart u v p) = proj (pull u v h) p := by
  have e : det h (raw u v p) = det (pull u v h) p := by
    simp only [det,raw,pull]; ring
  have n : det h (-raw u v p) = -det h (raw u v p) := by simp [det]; ring
  unfold proj chart
  rcases fixSign_alt (raw u v p) with he|he <;> rw [he] <;> simp only [n,e,Int.natAbs_neg]

theorem chart_event {s : Finset Pt} {u v p q : Pt} (hn : det u v ≠ 0) (cs : Clean s)
    (hp : p ∈ s) (hq : q ∈ s) (h : Pt) :
    Event h (chart u v p) (chart u v q) ↔ Event (pull u v h) p q := by
  have inj : chart u v p = chart u v q ↔ p=q :=
    ⟨fun e => chart_inj hn cs hp hq e, congrArg (chart u v)⟩
  simp only [Event,proj_chart,inj]

theorem transport {s : Finset Pt} {u v : Pt} (hn : det u v ≠ 0) (cs : Clean s)
    (good : Single (s.image (chart u v))) : Single s := by
  obtain ⟨h,nz,x,hx,y,hy,hit,uniq⟩ := good
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  refine ⟨pull u v h,pull_ne hn nz,p,hp,q,hq,(chart_event hn cs hp hq h).mp hit,?_⟩
  intro i hi j hj hhit
  have hh := uniq _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)
    ((chart_event hn cs hi hj h).mpr hhit)
  rcases hh with ⟨e,f⟩|⟨e,f⟩
  · exact .inl ⟨chart_inj hn cs hp hi e,chart_inj hn cs hq hj f⟩
  · exact .inr ⟨chart_inj hn cs hp hj e,chart_inj hn cs hq hi f⟩

theorem proj_fix (x y : Pt) : proj (fixSign x) (fixSign y) = proj x y := by
  rcases fixSign_alt x with hx|hx <;> rcases fixSign_alt y with hy|hy <;> rw [hx,hy]
  · rw [proj,show det x (-y) = -det x y by simp [det]; ring,Int.natAbs_neg]
    rfl
  · rw [proj,show det (-x) y = -det x y by simp [det]; ring,Int.natAbs_neg]
    rfl
  · simp [proj,det]

theorem chart_bounded {s : Finset Pt} {D : ℕ} {u v : Pt} (hdet : det u v = (D : ℤ))
    (bnd : Bounded s D) : Bounded (s.image (chart u v)) (D*D) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have eq : det (raw u v x) (raw u v y) = det u v * det x y := by
    simp [det,raw]; ring
  rw [chart,chart,proj_fix,proj,eq,hdet,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (bnd x hx y hy)

theorem chart_anchors {u v : Pt} {D : ℕ} (hd : 0 < D) (hdet : det u v = (D : ℤ)) :
    chart u v u = (↑D,0) ∧ chart u v v = (0,↑D) := by
  have e : ∀ p : Pt, det p p = 0 := by intro p; unfold det; ring
  simp [chart,raw,fixSign,e,hdet,right,hd]

end Gale
