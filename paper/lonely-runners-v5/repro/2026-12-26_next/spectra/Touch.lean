import Universal
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1000000
variable {x p : Phase 4} {Y η : ℝ} {i j k : Fin 4} {r s : ℤ}

structure Contact (x : Phase 4) (Y η : ℝ) (i j : Fin 4) (r s : ℤ) : Prop where
  ne : i ≠ j
  low : Y-η ≤ x i-r
  high : x i-r ≤ Y+4*η
  low' : -Y-4*η ≤ x j-s
  high' : x j-s ≤ -Y+η

def Two (p : Phase 4) := ∀ i, p i=1 ∨ p i=2

theorem Two.bound (p2 : Two p) (i : Fin 4) : 1 ≤ p i ∧ p i ≤ 2 := by
  rcases p2 i with l|l <;> constructor <;> linarith

theorem contact (h : Blocks x p Y) (p2 : Two p) (_lo : 1/8 ≤ Y) (hu : Y < 1/8+1/1000000)
    (ep : 0 < η) (eu : η < 1/1000000) (weak : ∀ i, Y-η ≤ d (x i)) :
    ∃ i j r s, Contact x Y η i j r s := by
  obtain ⟨i,hi⟩ := h.cover (-2*η)
  obtain ⟨j,hj⟩ := h.cover (2*η)
  rw [d_eq,abs_le] at hi hj
  let r := round (x i+ -2*η*p i)
  let s := round (x j+2*η*p j)
  have l : -Y+η < x i-r ∧ x i-r ≤ Y+4*η := by
    unfold r;constructor <;> linarith only [hi,ep,mul_le_mul_of_nonneg_left (p2.bound i).1 ep.le,
      mul_le_mul_of_nonneg_left (p2.bound i).2 ep.le]
  have u : -Y-4*η ≤ x j-s ∧ x j-s < Y-η := by
    unfold s;constructor <;> linarith only [hj,ep,mul_le_mul_of_nonneg_left (p2.bound j).1 ep.le,
      mul_le_mul_of_nonneg_left (p2.bound j).2 ep.le]
  have a : Y-η ≤ x i-r := by
    have e := (weak i).trans (d_lift_bound _ r)
    rcases le_total 0 (x i-r) with z|z
    · rwa [abs_of_nonneg z] at e
    · rw [abs_of_nonpos z] at e;linarith
  have b : x j-s ≤ -Y+η := by
    have e := (weak j).trans (d_lift_bound _ s)
    rcases le_total 0 (x j-s) with z|z
    · rw [abs_of_nonneg z] at e;linarith
    · rw [abs_of_nonpos z] at e;linarith
  refine ⟨i,j,r,s,?_,a,l.2,u.1,b⟩
  intro ij
  subst j
  have lower : (0:ℝ) < s-r := by linarith
  have upper : (s:ℝ)-r < 1 := by linarith
  have le : 0 < s-r := by exact_mod_cast lower
  have he : s-r < 1 := by exact_mod_cast upper
  omega

theorem far_same (h : Blocks x p Y) (p2 : Two p) (lo : 1/8 ≤ Y)
    (hi : Y < 1/8+1/1000000) (ne : i ≠ j) {a b : ℤ}
    (ri : 12/100 ≤ x i-a ∧ x i-a ≤ 13/100)
    (rj : 12/100 ≤ x j-b ∧ x j-b ≤ 13/100) : False := by
  have f (e : p i=p j) : False := by
    have u := (h.equal_gap hi lo ne e).trans_le (d_lift_bound _ (a-b))
    push_cast at u;exact (not_lt.mpr (le_of_lt (abs_lt.mpr
      (by constructor <;> linarith : -(2498/10000) < x i-x j-(a-b) ∧
      x i-x j-(a-b) < 2498/10000)))) u
  have g {i j : Fin 4} {a b : ℤ} (ne : i ≠ j) (e : p i=2*p j)
      (ri : 12/100 ≤ x i-a ∧ x i-a ≤ 13/100)
      (rj : 12/100 ≤ x j-b ∧ x j-b ≤ 13/100) : False := by
    have u := (h.twice hi lo ne e).trans_le (d_lift_bound _ (a-2*b))
    push_cast at u
    exact (not_lt.mpr (le_of_lt (abs_lt.mpr (by constructor <;> linarith only [ri,rj])))) u
  rcases p2 i with i1|i2 <;> rcases p2 j with j1|j2
  · exact f (by linarith)
  · exact g ne.symm (by linarith) rj ri
  · exact g ne (by linarith) ri rj
  · exact f (by linarith)

theorem BlocksFlip (h : Blocks x p Y) : Blocks (-x) p Y := by
  refine ⟨h.regular,fun t => ?_⟩
  obtain ⟨i,hi⟩ := h.cover (-t)
  refine ⟨i,?_⟩
  rw [Pi.neg_apply,show -x i+t*p i= -(x i+ -t*p i) by ring,d_neg];exact hi

theorem Contact.others (c : Contact x Y η i j r s) (h : Blocks x p Y) (p2 : Two p)
    (lo : 1/8 ≤ Y) (hi : Y < 1/8+1/1000000) (eu : η < 1/1000000)
    (weak : ∀ i, Y-η ≤ d (x i)) (ni : k ≠ i) (nj : k ≠ j) :
    13/100 < d (x k) := by
  by_contra! hn
  have l := weak k
  rw [d_eq] at hn l
  rcases le_total 0 (x k-round (x k)) with a|a
  · rw [abs_of_nonneg a] at hn l
    exact far_same h p2 lo hi ni (a:=round (x k)) (b:=r) (by constructor <;> linarith)
      (by constructor <;> linarith [c.low,c.high])
  · rw [abs_of_nonpos a] at hn l
    exact far_same (BlocksFlip h) p2 lo hi nj (a:= -round (x k)) (b:= -s)
      (by simp only [Pi.neg_apply,Int.cast_neg];constructor <;> linarith)
      (by simp only [Pi.neg_apply,Int.cast_neg];constructor <;> linarith [c.low',c.high'])

theorem shift_bound {w : ℝ} (e : |w| ≤ 10*η) (p2 : Two p) (i : Fin 4) :
    |w*p i| ≤ 20*η := by
  rw [abs_mul]
  have l := p2.bound i
  rw [abs_of_nonneg (by linarith : 0 ≤ p i)]
  linarith [mul_le_mul_of_nonneg_left l.2 (abs_nonneg w)]

theorem Contact.closed (c : Contact x Y η i j r s) (h : Blocks x p Y) (p2 : Two p)
    (lo : 1/8 ≤ Y) (hi : Y < 1/8+1/1000000) (ep : 0 < η) (eu : η < 1/1000000)
    (weak : ∀ i, Y-η ≤ d (x i)) :
    p j*(x i-r)-p i*(x j-s) ≤ (p i+p j)*Y := by
  by_contra! hn
  let u := -((x i-r)+(x j-s))/(p i+p j)
  have a := p2.bound i
  have b := p2.bound j
  have pos : 0 < p i+p j := by linarith
  have ub : |u| ≤ 10*η := by
    unfold u;rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
    constructor <;> linarith [c.low,c.low',c.high,c.high',
      mul_le_mul_of_nonneg_right (show 2 ≤ p i+p j by linarith) ep.le]
  have ui : (p i+p j)*u= -((x i-r)+(x j-s)) := mul_div_cancel₀ _ pos.ne'
  have cl : Y < (x i-r)+u*p i := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [hn,congrArg (fun z : ℝ => z*p i) ui]
  have cr : (x j-s)+u*p j < -Y := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [hn,congrArg (fun z : ℝ => z*p j) ui]
  obtain ⟨k,bad⟩ := h.cover u
  have q := shift_bound ub p2 k
  by_cases ki : k=i
  · subst k
    rw [d_lift (x:=x i+u*p i) (z:=x i-r+u*p i) (j:=r) (by ring)] at bad
    exact bad.not_gt (d_more cl (by linarith [c.high,le_abs_self (u*p i)]))
  by_cases kj : k=j
  · subst k
    rw [d_lift (x:=x j+u*p j) (z:=x j-s+u*p j) (j:=s) (by ring),←d_neg] at bad
    exact bad.not_gt (d_more (by linarith) (by linarith [c.low',neg_le_abs (u*p j)]))
  have far := c.others h p2 lo hi eu weak ki kj
  linarith only [far,bad,hi,eu,q,drift (A:=x k) (B:=u*p k)]

end FixedCore.Third.Family
