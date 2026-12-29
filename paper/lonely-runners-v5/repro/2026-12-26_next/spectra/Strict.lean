import Catalogue
import Joins
import Amplify
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1000000

def y (n : ℕ) : ℝ := 1/8+delta n
variable {n : ℕ}

theorem scales (hn : 100000 ≤ n) :
    0 < delta n ∧ delta n < 1/1000000 ∧
    (48*n-1)*delta n < 1/8 ∧
    100 ≤ period n*delta n ∧ 0 < (period n:ℝ) ∧
    -1/100 < offset n ∧ offset n < 0 ∧ (8*coarse n+2)*offset n=delta n-1/8 := by
  have s := parameters hn (a:=1) le_rfl
  obtain ⟨a,b,c,d,e,f⟩ := s.coarse
  obtain ⟨g,h,_⟩ := s.growth
  refine ⟨e,f,?_,by linarith,by linarith,a,b,s.boundary⟩
  have eq := s.phase
  rw [s.m] at eq
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2*coarse n by positivity)
  linarith only [eq,a]

theorem strict_of_phase (hn : 100000 ≤ n) {t r b : ℝ} {i j : ℤ}
    (h : -2*t=1/4-2*r+i) (a : period n*t=1/8+b+j)
    (r1 : -delta n ≤ r) (r2 : r ≤ 11*delta n/10)
    (b1 : offset n < b) (b2 : b ≤ 0) (seven : y n < d (7*t)) :
    y n < f (fixed hn) t := by
  obtain ⟨dp,du,s,_,_,ob,_,eq⟩ := scales hn
  have nn : (100000:ℝ) ≤ n := by exact_mod_cast hn
  have pp : (0:ℝ) ≤ coarse n := by positivity
  have ba : -1/100 < 2*b := by
    have jj : (1000000:ℝ) ≤ coarse n := (parameters hn (a:=1) le_rfl).growth.1
    by_contra! bad
    linarith only [bad,b1,eq,dp,jj,mul_le_mul_of_nonneg_left bad (show (0:ℝ) ≤ coarse n by positivity),
      mul_lt_mul_of_pos_left b1 (show (0:ℝ) < coarse n by linarith)]
  let u := min (1/7:ℝ) (min (d (7*t)) (min (1/4-(40*n+2)*r)
      (min (1/4+(48*n-2)*r) (1/4+(8*coarse n+2)*b))))
  have bu : y n < u := by
    unfold u
    refine lt_min ?_ (lt_min seven (lt_min ?_ (lt_min ?_ ?_))) <;> unfold y
    · linarith
    · have u' := mul_le_mul_of_nonneg_left r2 (show (0:ℝ) ≤ 40*n+2 by positivity)
      linarith only [u',s,mul_le_mul_of_nonneg_right nn dp.le,dp]
    · linarith only [s,mul_le_mul_of_nonneg_left r1 (show (0:ℝ) ≤ 48*n-2 by linarith)]
    · linarith only [eq,mul_lt_mul_of_pos_left b1 (show (0:ℝ) < 8*coarse n+2 by positivity)]
  have lim : u ≤ 1/7 ∧ u ≤ d (7*t) ∧ u ≤ 1/4-(40*n+2)*r ∧ u ≤ 1/4+(48*n-2)*r ∧
      u ≤ 1/4+(8*coarse n+2)*b := by
    simpa only [le_min_iff] using (show u ≤ min (1/7:ℝ) (min (d (7*t)) (min (1/4-(40*n+2)*r)
      (min (1/4+(48*n-2)*r) (1/4+(8*coarse n+2)*b)))) from le_rfl)
  apply bu.trans_le
  unfold fixed
  rw [sample_iff]
  refine ⟨?_,?_,?_,?_,?_,lim.2.1,by simpa using lim.2.1,by simp [Pass]⟩
  · apply P.make (e:= -2*r) (j:=i) (by linarith) (by linarith) (by linarith) (by linarith)
    all_goals push_cast
    all_goals linarith only [lim,du,s,r1,r2,mul_le_mul_of_nonneg_left r1 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left r2 (Nat.cast_nonneg n)]
  · apply P.make (e:=2*b) (j:=2*j) (by linarith) (by push_cast;linarith) ba (by linarith)
    all_goals linarith only [lim,ba,b2,mul_nonpos_of_nonneg_of_nonpos pp b2]
  · rw [d_lift (z:=3/8+3*b) (j:=3*j) (x:=3*(period n*t)) (by push_cast;linarith only [a])]
    apply d_lower <;> linarith only [lim,ba,b2]
  · rw [d_lift (z:=3/8+b-2*r) (j:=j+i) (x:=period n*t+ -2*t) (by push_cast;linarith only [a,h])]
    apply d_lower <;> linarith only [lim,r1,r2,du,ba,b2]
  · rw [d_lift (z:=3/8+b+6*r) (j:=j-3*i-1) (x:=period n*t-3*(-2*t)) (by push_cast;linarith only [a,h])]
    apply d_lower <;> linarith only [lim,r1,r2,du,ba,b2]

theorem strict_right (hn : 100000 ≤ n) {t : ℝ} (l : time n < t)
    (b : period n*(t-time n) ≤ -offset n) : y n < f (fixed hn) t := by
  obtain ⟨dp,du,_,big,mp,ob,_,_⟩ := scales hn
  have u : t-time n ≤ delta n := le_of_mul_le_mul_left (by linarith) mp
  have dt : time n=3/8-delta n := by unfold delta;ring
  apply strict_of_phase hn (r:=t-3/8) (b:=offset n+period n*(t-time n)) (i:= -1) (j:=base n)
    (by push_cast;ring) (by unfold offset;ring) (by linarith) (by linarith)
    (by linarith [mul_pos mp (sub_pos.mpr l)]) (by linarith)
  rw [d_lift (z:=7*t-2) (j:=2) (x:=7*t) (by push_cast;ring)]
  unfold y
  exact d_more (by linarith) (by linarith)

theorem grid (hn : 100000 ≤ n) {r : ℝ} {j : ℤ} (l : 0 < r) (u : r ≤ 11*delta n/10)
    (ph : period n*r=1/8+j) :
    y n < f (fixed hn) (3/8+r) ∧ (delta n/3 < r → y n < f (fixed hn) (3/8+r+1/2)) := by
  obtain ⟨dp,du,_,_,_,_,neg,_⟩ := scales hn
  have a : ∃ z : ℤ, (period n : ℝ)=8*z := by
    refine ⟨250000*((48*n-1:ℕ):ℤ)*n,?_⟩
    unfold period coarse
    push_cast; ring
  obtain ⟨z,hz⟩ := a
  constructor
  · apply strict_of_phase hn (r:=r) (b:=0) (i:= -1) (j:=3*z+j)
      (by push_cast;ring) (by push_cast;linarith only [hz,ph]) (by linarith) u neg le_rfl
    rw [d_lift (z:=7*(3/8+r)-2) (j:=2) (x:=7*(3/8+r)) (by push_cast;ring)]
    unfold y
    exact d_more (by linarith) (by linarith)
  · intro r3
    apply strict_of_phase hn (r:=r) (b:=0) (i:= -2) (j:=7*z+j)
      (by push_cast;ring) (by push_cast;linarith only [hz,ph]) (by linarith) u neg le_rfl
    rw [d_lift (z:=7*(3/8+r+1/2)-6) (j:=6) (x:=7*(3/8+r+1/2)) (by push_cast;ring)]
    unfold y
    exact d_more (by linarith) (by linarith)
end FixedCore.Third.Family
