import FibreBands
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


theorem Fail.edge (g : Fail D y a b m t) (v w : ℝ) (e : d (v+a*t)=d w)
    (vl : y ≤ v) (vu : v ≤ 1-y) (wl : y ≤ w) (wu : w ≤ 1-y)
    (touch : v=y ∨ v=1-y ∨ w=y ∨ w=1-y) : d (m*v+b*t) < y := by
  by_contra! h
  obtain ⟨h1,h2⟩ := g.no_end (u:=v) ⟨g.tight.ge,d_lower vl vu,(d_lower wl wu).trans e.ge,h⟩
  rw [e] at h2
  have p := g.pos
  rcases touch with h'|h'|h'|h'
  · exact h1.not_ge (mod_close 0 (by norm_num;linarith) (by norm_num;linarith))
  · exact h1.not_ge (mod_close 1 (by norm_num;linarith) (by norm_num;linarith))
  · exact h2.not_ge (mod_close 0 (by norm_num;linarith) (by norm_num;linarith))
  · exact h2.not_ge (mod_close 1 (by norm_num;linarith) (by norm_num;linarith))

theorem Fail.trapped (g : Fail D y a b m t) :
    1-y < d (center a b m t)+m*(delta y+gap a t)/2 := by
  obtain ⟨u,hu⟩ := g.feas
  let v := Int.fract u
  have h : Feasible D a b m y t v := by
    rw [feasible_iff]
    have h' := feasible_iff.mp hu
    rw [← coords_shift D a b m t v 0 ⌊u⌋]
    simpa only [v,Int.fract,sub_add_cancel,Int.cast_zero,add_zero] using h'
  have hv := hu.2.1
  rw [d_fract,le_min_iff] at hv
  change y ≤ v ∧ y ≤ 1-v at hv
  have o : Oriented a t := g.orient
  have hd := d_le (a*t)
  have hp := d_nonneg (a*t)
  have hy := g.high
  have mp : (0:ℝ) < m := by linarith [g.mp]
  have h3 := h.2.2.2
  by_cases hmain : v+d (a*t) ≤ 1-y
  · let L := m*(delta y+gap a t)/2
    have zl : center a b m t-L = m*y+b*t := by unfold center L delta gap;ring
    have zr : center a b m t+L = m*(1-d (a*t)-y)+b*t := by unfold center L delta gap;ring
    apply Quarter.trapped (w:=m*v+b*t) _ _ _ _ h3
    · rw [zl];linarith [mul_le_mul_of_nonneg_left hv.1 mp.le]
    · rw [zr];linarith [mul_le_mul_of_nonneg_left (show v ≤ 1-d (a*t)-y by linarith) mp.le]
    · rw [zl]
      exact g.edge _ _ (o.row _) le_rfl (by linarith) (by linarith) (by linarith) (.inl rfl)
    · rw [zr]
      exact g.edge _ _ (o.row _) (by linarith) (by linarith) (by linarith) (by linarith)
        (.inr (.inr (.inr (by ring))))
  have hsec : 1+y ≤ v+d (a*t) := by
    by_contra! h'
    have h2 := h.2.2.1
    rw [o.secondary] at h2
    exact (abs_lt.mpr (by constructor <;> linarith) : |v+d (a*t)-1| < y).not_ge (h2.trans (d_le_abs _))
  let L := m*(delta y-gap a t)/2
  let z := center a b m t+m/2
  have zl : z-L=m*(1-d (a*t)+y)+b*t := by unfold z L center delta gap;ring
  have zr : z+L=m*(1-y)+b*t := by unfold z L center delta gap;ring
  have tt : 1-y < d z+L := by
    apply Quarter.trapped (w:=m*v+b*t) _ _ _ _ h3
    · rw [zl];linarith [mul_le_mul_of_nonneg_left (show 1-d (a*t)+y ≤ v by linarith) mp.le]
    · rw [zr];linarith [mul_le_mul_of_nonneg_left (show v ≤ 1-y by linarith) mp.le]
    · rw [zl]
      exact g.edge _ _ (o.secondary _) (by linarith) (by linarith) (by linarith) (by linarith)
        (.inr (.inr (.inl (by ring))))
    · rw [zr]
      exact g.edge _ _ (o.secondary _) (by linarith) le_rfl (by linarith) (by linarith)
        (.inr (.inl rfl))
  have mg := mul_nonneg mp.le (gap_nonneg a t)
  unfold z L at tt
  rcases (show m%2=0 ∨ m%2=1 by omega) with even|odd
  · rw [even_center even] at tt;linarith
  obtain ⟨s,hs,os⟩ := g.open_point
  linarith [(g.odd_gap odd hs os).2,d_le (center a b m t+m/2)]

theorem Fail.length (g : Fail D y a b m t) :
    1/2-y < m*(delta y+gap a t)/2 := by linarith [g.trapped,d_le (center a b m t)]

theorem Fail.mt (g : Fail D y a b m t) : 2 ≤ m := by
  by_contra! h
  have : m=1 := by have := g.triple.mp;omega
  have hh := g.length
  rw [this,Int.cast_one,one_mul] at hh
  unfold delta at hh
  linarith [gap_le a t]

theorem Fail.delta_pos (g : Fail D y a b m t) : 0 < delta y := by
  unfold delta;linarith [g.high]

theorem Fail.load (g : Fail D y a b m t) {s : ℝ} (good : y < f D s) (o : Oriented a s) :
    m*(delta y+gap a s)/2 ≤ y := by
  linarith [g.triple.main_bound g.high good o,d_nonneg (center a b m s)]

theorem Fail.first (g : Fail D y a b m t) : gap a t < y-delta y := by
  have hh := g.test_high a (fun s good o => by
    have h := g.load good o
    have l := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ m by exact_mod_cast g.mt)
      (add_nonneg g.delta_pos.le (gap_nonneg a s))
    unfold delta gap at h l
    linarith)
  unfold delta gap;linarith

#print axioms Fail.trapped
end FixedCore.Quarter
