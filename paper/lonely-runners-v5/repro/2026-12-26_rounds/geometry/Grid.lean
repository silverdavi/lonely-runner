import Normalize
/-!
# Completeness of the triangular lattice enumeration

A Bézout identity for the first anchor constructs the triangular basis
inside Lean. The finite ranges for lattice coordinates are derived from
the determinant bound, including points on the coordinate axes.
-/

namespace Gale
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The row lies in the sublattice with triangular basis (a,0),(b,c). -/
def InLattice (a b c : ℕ) (p : Pt) :=
  ∃ m k : ℤ, p.2 = c*m ∧ p.1 = b*m + a*k

theorem lattice_neg {a b c p} (h : InLattice a b c p) : InLattice a b c (-p) := by
  obtain ⟨m,k,h1,h2⟩ := h
  refine ⟨-m,-k,?_,?_⟩
  · change -p.2 = _
    rw [h1,mul_neg]
  · change -p.1 = _
    rw [h2]; ring

theorem lattice_cell {a b c D : ℕ} {p : Pt}
    (ha : 0 < a) (hc : 0 < c) (eq : a*c=D) (l : InLattice a b c p)
    (box : InBox D p) (lo : p.2.natAbs ≤ D) :
    ∃ t : Fin (2*a+1), ∃ k : Fin (c+1), p = cell a b c t k := by
  obtain ⟨m,k,h1,h2⟩ := l
  have ha' : (0:ℤ) < a := by omega
  have hc' : (0:ℤ) < c := by omega
  have eq' : (c : ℤ) * a = D := by rw [mul_comm,← eq]; simp
  have mm : - (a : ℤ) ≤ m ∧ m ≤ a := by
    constructor
    · apply (Int.mul_le_mul_left hc').mp
      rw [mul_neg,eq',← h1]
      omega
    · apply (Int.mul_le_mul_left hc').mp
      rw [eq',← h1]
      omega
  obtain ⟨xle,xpos⟩ := box
  have xlo : 0 ≤ p.1 := by unfold right at xpos; omega
  have nonneg : 0 ≤ p.1 / a := Int.ediv_nonneg xlo ha'.le
  have le : p.1 / a ≤ (c : ℤ) := by
    apply (Int.mul_le_mul_left ha').mp
    have := Int.emod_nonneg p.1 ha'.ne'
    have := Int.emod_add_mul_ediv p.1 a
    rw [mul_comm (a : ℤ) (c : ℤ),eq']
    omega
  let t : Fin (2*a+1) := ⟨(m+a).toNat,by omega⟩
  let u : Fin (c+1) := ⟨(p.1/a).toNat,by omega⟩
  have et : (t.val : ℤ) - a = m := by dsimp [t]; omega
  have eu : (u.val : ℤ) = p.1 / a := by dsimp [u]; omega
  have rem : p.1 % a = (b*m) % a := by rw [h2,Int.add_mul_emod_self_left]
  refine ⟨t,u,?_⟩
  unfold cell
  dsimp only
  rw [et,eu,← rem,Int.emod_add_mul_ediv,← h1]

theorem vertical_dvd (u p : Pt) : (u.1.gcd u.2 : ℤ) ∣ det u p := by
  apply Int.dvd_sub
  · exact dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _
  · exact dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _

theorem lattice_exists {u v : Pt} {D : ℕ} (hd : 0 < D) (hdet : det u v = D) :
    ∃ a b c : ℕ, a*c=D ∧ b<a ∧ 0<c ∧ ∀ p, InLattice a b c (raw u v p) := by
  let c := u.1.gcd u.2
  have dc : (c : ℤ) ∣ D := hdet ▸ vertical_dvd u v
  have dn : c ∣ D := Int.ofNat_dvd.mp dc
  let a := D / c
  have hac : a*c = D := Nat.div_mul_cancel dn
  have hc : 0 < c := Nat.pos_of_dvd_of_pos dn hd
  have hp : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro e; rw [e,zero_mul] at hac; omega
  let w : Pt := (-u.1.gcdB u.2,u.1.gcdA u.2)
  have uw : det u w = c := by
    simp [det,w,c,Int.gcd_eq_gcd_ab]
  let b := (det w v % a).toNat
  have hp' : (0 : ℤ) < a := by omega
  have nz := Int.emod_nonneg (det w v) hp'.ne'
  have eqb : (b : ℤ) = det w v % a := Int.toNat_of_nonneg nz
  have lt := Int.emod_lt_of_pos (det w v) hp'
  refine ⟨a,b,c,hac,by omega,hc,?_⟩
  intro p
  obtain ⟨m,hm⟩ := (show (c : ℤ) ∣ det u p from vertical_dvd u p)
  refine ⟨m,det p w + (det w v / a) * m,hm,?_⟩
  have cross : det u w * det p v =
      det u v * det p w + det u p * det w v := by
    unfold det; ring
  have fac : (D : ℤ) = a * (c : ℤ) := by rw [← hac]; simp
  rw [uw,hdet,fac,hm] at cross
  have e : (b : ℤ) + a * (det w v / a) = det w v := by
    rw [eqb,Int.emod_add_mul_ediv]
  change det p v = _
  apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by omega)
  rw [cross]
  linear_combination -(c : ℤ) * m * e

theorem grid_exists {D : ℕ} {s : Finset Pt} {u v : Pt}
    (hd : 0<D) (hdet : det u v = D) (cs : Clean s)
    (hu : u ∈ s) (hv : v ∈ s) (bounds : Bounded s D) :
    ∃ a b c, a*c=D ∧ b<a ∧ OnGrid D a b c (s.image (chart u v)) := by
  obtain ⟨a,b,c,hac,hb,hc,hL⟩ := lattice_exists hd hdet
  have hn : det u v ≠ 0 := by omega
  refine ⟨a,b,c,hac,hb,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have r := chart_right hn (clean_nonzero cs hq)
  have xx : (chart u v q).1 ≤ D ∧ (chart u v q).2.natAbs ≤ D := by
    have h1 : (raw u v q).1.natAbs ≤ D := bounds q hq v hv
    have h2 : (raw u v q).2.natAbs ≤ D := bounds u hu q hq
    unfold chart
    rcases fixSign_alt (raw u v q) with e|e <;> rw [e] <;>
      (try simp only [Prod.fst_neg,Prod.snd_neg]) <;> omega
  have hx : InBox D (chart u v q) := ⟨xx.1,r⟩
  refine ⟨hx,lattice_cell (by omega) hc hac ?_ hx xx.2⟩
  unfold chart
  rcases fixSign_alt (raw u v q) with e|e
  · exact e.symm ▸ hL q
  · rw [e]; exact lattice_neg (hL q)
end Gale
