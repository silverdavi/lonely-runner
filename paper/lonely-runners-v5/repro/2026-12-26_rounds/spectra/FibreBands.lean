import Failure
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


theorem open_bad {z L : ℝ} (hy : y < 1/4) (hL : 0 < L)
    (h : ∀ w : ℝ, z-L < w → w < z+L → d w ≤ y) :
    d z+L ≤ y := by
  have hz := h z (by linarith) (by linarith)
  let j := round z
  have eq : d z=|z-j| := d_eq z
  have h1 : z+L ≤ j+y := by
    by_contra! hi
    obtain ⟨w,hl,hu⟩ := exists_between (lt_min hi (show (j:ℝ)+y < j+1-y by linarith))
    rw [lt_min_iff] at hu
    have lo : z-L < w := by linarith [le_abs_self (z-j)]
    have hc : y < d w := by
      rw [show w=w-j+(j:ℝ) by ring,d_shift]
      exact d_strict (by linarith) (by linarith)
    exact hc.not_ge (h _ lo hu.1)
  have h2 : j-y ≤ z-L := by
    by_contra! hi
    obtain ⟨w,hl,hu⟩ := exists_between (max_lt hi (show (j:ℝ)-1+y < j-y by linarith))
    rw [max_lt_iff] at hl
    have lo : w < z+L := by linarith [neg_le_abs (z-j)]
    have hc : y < d w := by
      rw [show w= -(j-w)+(j:ℝ) by ring,d_shift,d_neg]
      exact d_strict (by linarith) (by linarith)
    exact hc.not_ge (h _ hl.1 lo)
  rw [eq,← le_sub_iff_add_le,abs_le];constructor <;> linarith

theorem trapped {z L w : ℝ} (lo : z-L ≤ w) (hi : w ≤ z+L)
    (hl : d (z-L) < y) (hr : d (z+L) < y) (hw : y ≤ d w) : 1-y < d z+L := by
  by_contra! h
  let j := round z
  have eq : d z=|z-j| := d_eq z
  have hu : z+L < j+y := by
    by_contra! hf
    apply hr.not_ge
    rw [show z+L=(z+L-j)+(j:ℝ) by ring,d_shift]
    exact d_lower (by linarith) (by linarith [le_abs_self (z-j)])
  have hd : j-y < z-L := by
    by_contra! hf
    apply hl.not_ge
    rw [show z-L= -(j-(z-L))+(j:ℝ) by ring,d_shift,d_neg]
    exact d_lower (by linarith) (by linarith [neg_le_abs (z-j)])
  rw [show w=w-j+(j:ℝ) by ring,d_shift] at hw
  exact ((abs_lt.mpr (by constructor <;> linarith) : |w-j| < y)).not_ge (hw.trans (d_le_abs _))

def delta (y : ℝ) := 1/2-2*y
def gap (a : ℤ) (t : ℝ) := 1/2-d (a*t)
def center (a b m : ℤ) (t : ℝ) := b*t+m*(1-d (a*t))/2
def Oriented (a : ℤ) (t : ℝ) := ∃ j : ℤ, a*t=d (a*t)+j

theorem gap_nonneg (a : ℤ) (t : ℝ) : 0 ≤ gap a t := sub_nonneg.mpr (d_le _)
theorem gap_le (a : ℤ) (t : ℝ) : gap a t ≤ 1/2 := sub_le_self _ (d_nonneg _)
theorem Oriented.row (h : Oriented a t) (u : ℝ) : d (u+a*t) = d (u+d (a*t)) := by
  obtain ⟨j,h⟩ := h
  exact d_congr (k:=j) (by linarith)

theorem Oriented.secondary (h : Oriented a t) (u : ℝ) :
    d (u+a*t) = d (u+d (a*t)-1) := by
  rw [h.row]
  exact d_congr (k:=1) (by norm_num)

theorem affine_bad {l r z c L : ℝ} (hy : y < 1/4) (hm : (0:ℝ) < m) (lr : l < r)
    (zl : z-L=m*l+c) (zr : z+L=m*r+c) (h : ∀ u : ℝ, l < u → u < r → d (m*u+c) ≤ y) :
    d z+L ≤ y := by
  apply open_bad hy (by linarith [mul_lt_mul_of_pos_left lr hm])
  intro w lo hi
  let u := (w-c)/m
  have eq : m*u+c=w := by unfold u;rw [mul_div_cancel₀ _ hm.ne'];ring
  rw [← eq]
  apply h
  · apply lt_of_mul_lt_mul_left _ hm.le;linarith
  · apply lt_of_mul_lt_mul_left _ hm.le;linarith


theorem Triple.main_bound (g : Triple D y a b m) (hy : y < 1/4)
    (good : y < f D t) (o : Oriented a t) :
    d (center a b m t) + m*(delta y+gap a t)/2 ≤ y := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := g.mp;omega)
  have ha := d_le (a*t)
  refine affine_bad (l:=y) (r:=1-d (a*t)-y) (c:=b*t) hy hp (by linarith)
    (by unfold center delta gap;ring) (by unfold center delta gap;ring) ?_
  intro u lo hi
  apply g.closed t u good
  · exact d_strict lo (by linarith [d_nonneg (a*t)])
  rw [o.row]
  exact d_strict (by linarith [d_nonneg (a*t)]) (by linarith)

theorem Triple.secondary_bound (g : Triple D y a b m) (hy : y < 1/4)
    (good : y < f D t) (o : Oriented a t) (small : gap a t < delta y) :
    d (center a b m t+m/2) + m*(delta y-gap a t)/2 ≤ y := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := g.mp;omega)
  have ha := d_le (a*t)
  unfold gap delta at small
  refine affine_bad (l:=1-d (a*t)+y) (r:=1-y) (c:=b*t) hy hp (by linarith)
    (by unfold center delta gap;ring) (by unfold center delta gap;ring) ?_
  intro u lo hi
  apply g.closed t u good
  · exact d_strict (by linarith) hi
  rw [o.secondary]
  exact d_strict (by linarith) (by linarith)

theorem even_center (h : m%2=0) (z : ℝ) : d (z+m/2)=d z := by
  exact d_congr (k:=m/2) (by
    have : (m:ℝ)=2*((m/2:ℤ):ℝ) := by exact_mod_cast (show m=2*(m/2) by omega)
    linarith)

theorem odd_center (h : m%2=1) (z : ℝ) : d (z+m/2)=1/2-d z := by
  rw [← d_flip]
  exact d_congr (k:=m/2) (by
    have : (m:ℝ)=2*((m/2:ℤ):ℝ)+1 := by exact_mod_cast (show m=2*(m/2)+1 by omega)
    linarith)

theorem Fail.odd_gap (g : Fail D y a b m t) (ho : m%2=1)
    {s : ℝ} (good : y < f D s) (o : Oriented a s) :
    delta y ≤ gap a s ∧ m*delta y ≤ y := by
  have z := g.triple.main_bound g.high good o
  have hp : (0:ℝ) < m := by linarith [g.mp]
  have hl : delta y ≤ gap a s := by
    by_contra! h
    have f' := g.triple.secondary_bound g.high good o h
    rw [odd_center ho] at f'
    have hd : 0 < delta y := by unfold delta;linarith [g.high]
    linarith [mul_pos hp hd,g.high]
  exact ⟨hl,by linarith [mul_le_mul_of_nonneg_left hl hp.le,d_nonneg (center a b m s)]⟩

end FixedCore.Quarter
