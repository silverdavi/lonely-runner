import Meeting
import GPoints
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1300000
variable {n N a : ℕ} {t : ℝ} {p w : Rows} {hn : 100000 ≤ n}
    {l i j : Fin 4} {r s : ℤ}

theorem twice_gap {z : ℝ} (lo : 2498/10000 < d z) (hi : d z < 2502/10000) :
    4996/10000 < d (2*z) := by
  have a := d_reduce z 2
  push_cast at a
  rw [a];exact d_more (by linarith) (by linarith)

theorem between {z Y : ℝ} (yl : 12499/100000 < Y) (yu : Y < 12501/100000)
    (l : 3747/10000 < d (Y-2*z)) (r : 3747/10000 < d (-Y-2*z)) :
    2498/10000 < d z ∧ d z < 2502/10000 := by
  have a := abs_le.mp (abs_sub_round z)
  rw [d_eq]
  rcases le_total 0 (z-round z) with b|b
  · rw [abs_of_nonneg b]
    constructor
    · by_contra! bad
      have q := l.trans_le (d_lift_bound _ (-2*round z))
      push_cast at q
      exact q.not_ge (abs_le.mpr (by constructor <;> linarith))
    · by_contra! bad
      have q := r.trans_le (d_lift_bound _ (-2*round z-1))
      push_cast at q
      exact q.not_ge (abs_le.mpr (by constructor <;> linarith))
  · rw [abs_of_nonpos b]
    constructor
    · by_contra! bad
      have q := r.trans_le (d_lift_bound _ (-2*round z))
      push_cast at q
      exact q.not_ge (abs_le.mpr (by constructor <;> linarith))
    · by_contra! bad
      have q := l.trans_le (d_lift_bound _ (-2*round z+1))
      push_cast at q
      exact q.not_ge (abs_le.mpr (by constructor <;> linarith))

def AllBlocks (hn : 100000 ≤ n) (w p : Rows) :=
  ∀ u, y n < f (fixed hn) u → Blocks (atPhase w u) (ratesR p) (y n)

def Highlight (z : ℤ) (t : ℝ) :=
  ((∃ q : ℤ, z=2*q+1) ∧ d (z*t) < 126/1000) ∨
  (1259/10000 < d (z*t) ∧ (d (z*t) < 246/1000 ∨ 254/1000 < d (z*t)))

theorem distinct_rate {k q : Fin 4} (a : p k=2) (b : p q=1) :
    k ≠ q ∧ ratesR p k=2*ratesR p q := by
  constructor
  · intro e;subst q;omega
  · simp [ratesR,a,b]

theorem homogeneous (g : Live hn a N t) (meet : Meet n a p w t i j r s)
    (bi : Bi p) (unit : ∃ k, p k=1)
    (h : Blocks (atPhase w t) (ratesR p) (y n)) (allB : AllBlocks hn w p)
    (key : Highlight (w l) t) : ∀ k, p k=1 := by
  obtain ⟨lo,hi⟩ := y_bounds hn
  let Y := y n-eta n a
  have yl : 12499/100000 < Y := by unfold Y;linarith [g.tiny]
  have yu : Y < 12501/100000 := by unfold Y;linarith [g.ep]
  let x := atPhase w t
  have e1 : x i=Y+r := by unfold x atPhase Y; linarith only [meet.pos]
  have e2 : x j= -Y+s := by unfold x atPhase Y; linarith only [meet.neg]
  have same := meet.same
  rcases bi i with z|z
  · intro k
    rcases bi k with a|a
    · exact a
    obtain ⟨ik,pi⟩ := distinct_rate a z
    obtain ⟨jk,pj⟩ := distinct_rate a (same.symm.trans z)
    have w1 := h.twice hi lo ik pi
    have w2 := h.twice hi lo jk pj
    have q := half_diff (x k-2*x j) (x k-2*x i)
    rw [show x k-2*x j-(x k-2*x i)=4*Y+((2*(r-s):ℤ):ℝ) by push_cast;linarith only [e1,e2],
      d_shift] at q
    have dd : 2/5 ≤ d (4*Y) := d_lower (by linarith) (by linarith)
    unfold x at q;linarith only [dd,w1,w2,q]
  exfalso
  have band (k) (u : p k=1) : 2498/10000 < d (x k) ∧ d (x k) < 2502/10000 := by
    obtain ⟨ik,pi⟩ := distinct_rate z u
    obtain ⟨jk,pj⟩ := distinct_rate (same.symm.trans z) u
    have w1 : 3747/10000 < d (x i-2*x k) := h.twice hi lo ik pi
    have w2 : 3747/10000 < d (x j-2*x k) := h.twice hi lo jk pj
    rw [e1,add_sub_right_comm,d_shift] at w1
    rw [e2,add_sub_right_comm,d_shift] at w2
    exact between yl yu w1 w2
  rcases bi l with u|u
  · have q := band l u
    unfold x atPhase at q
    rcases key with key|⟨_,m|m⟩ <;> linarith
  obtain ⟨k,uk⟩ := unit
  obtain ⟨lk,pl⟩ := distinct_rate u uk
  rcases key with ⟨⟨q,eq⟩,_⟩|⟨er,_⟩
  · obtain ⟨v,h1,h2,_⟩ := strict_pair hn
    refine (allB v h1).no_odd_double hi lo lk pl (allB _ h2) (r:=q-w k) ?_
    unfold atPhase;rw [eq];push_cast;ring
  · have q := half_diff (x l) (x l-2*x k)
    rw [sub_sub_cancel] at q
    have a1 := twice_gap (band k uk).1 (band k uk).2
    have a2 : 3747/10000 < d (x l-2*x k) := h.twice hi lo lk pl
    change 1259/10000 < d (x l) at er
    linarith only [q,a1,a2,er]
end FixedCore.Third.Family
