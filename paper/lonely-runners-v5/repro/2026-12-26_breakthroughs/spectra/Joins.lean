import Rates
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

variable {x p : Phase 4} {y g : ℝ} {i j k : Fin 4}

theorem half_diff (X Y : ℝ) : d (X-Y) ≤ 1-d X-d Y := by
  have h : d ((1/2+X)-(1/2+Y)) ≤ d (1/2+X)+d (1/2+Y) := by
    simpa [d] using norm_sub_le ((1/2+X : ℝ) : UnitAddCircle) ((1/2+Y : ℝ) : UnitAddCircle)
  rw [add_sub_add_left_eq_sub,d_flip,d_flip] at h
  linarith

theorem d_times_three (z : ℝ) : d (3*z) ≤ 3*d z := by
  apply (d_lift_bound _ (3*round z)).trans
  push_cast
  rw [← mul_sub,abs_mul,d_eq]
  norm_num

variable (h : Blocks x p y) (hy : y < 1/8+1/1000000) (hp : 1/8 ≤ y)
include h hy hp

theorem Blocks.equal_gap (ne : i ≠ j) (e : p i=p j) : 2498/10000 < d (x i-x j) := by
  have a := (h.invariant hy hp ne (a:=1) (b:=1) (u:=1) (v:=0) (g:=p i)
    (by simp) (by simpa using e.symm) (by decide) (by decide) (by decide)).2
  norm_num at a
  linarith

theorem Blocks.twice (ne : i ≠ j) (e : p i=2*p j) :
    3747/10000 < d (x i-2*x j) := by
  have a := (h.invariant hy hp ne (a:=2) (b:=1) (u:=0) (v:=1) (g:=p j)
    (by simpa using e) (by simp) (by decide) (by decide) (by decide)).2
  norm_num at a
  linarith

theorem Blocks.thrice (ne : i ≠ j) (e : p i=3*p j) :
    4996/10000 < d (x i-3*x j) := by
  have a := (h.invariant hy hp ne (a:=3) (b:=1) (u:=0) (v:=1) (g:=p j)
    (by simpa using e) (by simp) (by decide) (by decide) (by decide)).2
  norm_num at a
  linarith

theorem Blocks.no_thirds (ne : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : p i=p j) (a : p k=3*p i) (nine : Blocks ((9 : ℝ) • x) p y) : False := by
  have l := h.thrice hy hp ik.symm a
  have r := h.thrice hy hp jk.symm (a.trans (by rw [e]))
  have s := half_diff (x k-3*x j) (x k-3*x i)
  rw [show x k-3*x j-(x k-3*x i)=3*(x i-x j) by ring] at s
  have b := nine.equal_gap hy hp ne e
  change 2498/10000 < d (((9:ℕ):ℝ)*x i-((9:ℕ):ℝ)*x j) at b
  rw [show ((9:ℕ):ℝ)*x i-((9:ℕ):ℝ)*x j=3*(3*(x i-x j)) by push_cast;ring] at b
  linarith only [l,r,s,b,d_times_three (3*(x i-x j))]

theorem Blocks.no_two_triples (ne : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : p i=p j) (a : p i=3*p k) : False := by
  have l := h.thrice hy hp ik a
  have r := h.thrice hy hp jk (e.symm.trans a)
  have s := half_diff (x i-3*x k) (x j-3*x k)
  rw [sub_sub_sub_cancel_right] at s
  linarith only [l,r,s,h.equal_gap hy hp ne e]

theorem Blocks.no_unit_meeting (ik : i ≠ k) (jk : j ≠ k)
    (e : p i=p j) (a : p k=2*p i) {r : ℤ} (meet : x i-x j=2*y+r) : False := by
  have l := h.twice hy hp ik.symm a
  have b := h.twice hy hp jk.symm (a.trans (by rw [e]))
  have s := half_diff (x k-2*x j) (x k-2*x i)
  rw [show x k-2*x j-(x k-2*x i)=4*y+((2*r:ℤ):ℝ) by push_cast;linarith only [meet],
    d_shift] at s
  have m : 2/5 ≤ d (4*y) := d_lower (by linarith) (by linarith)
  linarith only [l,b,s,m]

theorem Blocks.no_odd_double (ne : i ≠ j) (e : p i=2*p j)
    {x' : Phase 4} (paired : Blocks x' p y)
    {r : ℤ} (odd : x' i-2*x' j=1/2+(x i-2*x j)+r) : False := by
  have p := paired.twice hy hp ne e
  rw [odd,d_shift,d_flip] at p
  linarith only [p,h.twice hy hp ne e]

#print axioms Blocks.no_odd_double
#print axioms Blocks.no_unit_meeting
#print axioms Blocks.no_thirds
#print axioms Blocks.no_two_triples
end FixedCore.Third
