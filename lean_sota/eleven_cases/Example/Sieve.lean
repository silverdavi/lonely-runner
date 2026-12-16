import Eleven.Basic

/-!
A small rational interval propagation procedure. In this file Z is
100581283 times the scaled time. The modulus D is 8 * 100581283.
The only direction required for an upper certificate is that no feasible
Z can be discarded. -/
namespace Eleven.Sieve

def D : ℤ := 804650264

structure Interval where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ

structure Strip where
  v : ℤ
  a : ℤ
  b : ℤ

def Inside (i : Interval) (z : ℝ) : Prop :=
  0 < i.q ∧ 0 < i.s ∧ (i.p:ℝ) ≤ i.q*z ∧ (i.s:ℝ)*z ≤ i.r

def Meets (c : Strip) (z : ℝ) : Prop :=
  0 < c.v ∧ ∃ k : ℤ, (D:ℝ)*k+c.a ≤ c.v*z ∧ (c.v:ℝ)*z ≤ D*k+c.b

def first (i : Interval) (c : Strip) : ℤ :=
  -((c.b*i.q-c.v*i.p)/(D*i.q))

def last (i : Interval) (c : Strip) : ℤ :=
  (c.v*i.r-c.a*i.s)/(D*i.s)

def clip (i : Interval) (c : Strip) (k : ℤ) : Interval :=
  let a := D*k+c.a
  let b := D*k+c.b
  let l := if i.p*c.v < a*i.q then (a,c.v) else (i.p,i.q)
  let r := if b*i.s < i.r*c.v then (b,c.v) else (i.r,i.s)
  ⟨l.1,l.2,r.1,r.2⟩

def splitStrip (c : Strip) (i : Interval) : List Interval :=
  (List.range (last i c - first i c + 1).toNat).map
    (fun n : ℕ => clip i c (first i c + n))

theorem step {i : Interval} {c : Strip} {z : ℝ} (h : Inside i z) (ok : Meets c z) :
    ∃ j ∈ splitStrip c i, Inside j z := by
  obtain ⟨qp,sp,pz,zr⟩ := h
  obtain ⟨vp,k,lo,hi⟩ := ok
  have qp' : (0:ℝ) < i.q := by exact_mod_cast qp
  have sp' : (0:ℝ) < i.s := by exact_mod_cast sp
  have vp' : (0:ℝ) < c.v := by exact_mod_cast vp
  have low : first i c ≤ k := by
    unfold first
    rw [neg_le,Int.le_ediv_iff_mul_le (mul_pos (by decide : 0<D) qp)]
    have r : -(k:ℝ)*(D*i.q) ≤ (c.b:ℝ)*i.q - (c.v:ℝ)*i.p := by
      linarith only [mul_le_mul_of_nonneg_left hi qp'.le,
        mul_le_mul_of_nonneg_left pz vp'.le]
    exact_mod_cast r
  have high : k ≤ last i c := by
    unfold last
    rw [Int.le_ediv_iff_mul_le (mul_pos (by decide : 0<D) sp)]
    have r : (k:ℝ)*(D*i.s) ≤ (c.v:ℝ)*i.r-(c.a:ℝ)*i.s := by
      linarith only [mul_le_mul_of_nonneg_left lo sp'.le,
        mul_le_mul_of_nonneg_left zr vp'.le]
    exact_mod_cast r
  refine ⟨clip i c k,?_,?_⟩
  · unfold splitStrip
    apply List.mem_map.mpr
    refine ⟨(k-first i c).toNat,?_,?_⟩
    · rw [List.mem_range]; omega
    rw [show first i c+↑(k-first i c).toNat=k by omega]
  · unfold Inside clip
    dsimp
    split <;> split <;> push_cast <;> exact ⟨by assumption,by assumption,by assumption,by assumption⟩

def run : List Strip → List Interval → List Interval
  | [], pool => pool
  | c::cs, pool => run cs (pool.flatMap (splitStrip c))

theorem run_sound (cs : List Strip) (pool : List Interval) {z : ℝ}
    (start : ∃ i ∈ pool, Inside i z) (meets : ∀ c ∈ cs, Meets c z) :
    ∃ i ∈ run cs pool, Inside i z := by
  induction cs generalizing pool with
  | nil => exact start
  | cons c cs ih =>
    obtain ⟨i,hi,h⟩ := start
    obtain ⟨j,hj,h'⟩ := step h (meets c (by simp))
    exact ih _ ⟨j,List.mem_flatMap.mpr ⟨i,hi,hj⟩,h'⟩ (fun v hv => meets v (by simp [hv]))

def point (i : Interval) (k : ℤ) : Bool := decide (i.p=i.q*k ∧ i.r=i.s*k)

theorem point_sound {i : Interval} {k : ℤ} {z : ℝ} (h : Inside i z)
    (test : point i k = true) : z=k := by
  obtain ⟨q,s,l,r⟩ := h
  simp only [point,decide_eq_true_eq] at test
  rw [test.1] at l
  rw [test.2] at r
  push_cast at l r
  exact le_antisymm ((mul_le_mul_iff_right₀ (by exact_mod_cast s : (0:ℝ)<i.s)).mp r)
    ((mul_le_mul_iff_right₀ (by exact_mod_cast q : (0:ℝ)<i.q)).mp l)

def diff (v : ℤ) : Strip := ⟨v,-44875176,44875176⟩
def slow (v : ℤ) : Strip := ⟨v,100581283,704068981⟩
def active (v : ℤ) : Strip := ⟨v,379887544,424762720⟩

def filters : List Strip :=
  [diff 32,diff 192,diff 1161,diff 6975,diff 42010,diff 252156,diff 1512968,
   diff 4535933,slow 2000000,slow 20002001,slow 26002001,slow 44004002,
   slow 46004002,slow 48004002,active 48056028,active 52525255]

def initial : List Interval := [⟨0,1,D,1⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem collapse : (run filters initial).all
    (fun i => point i 176042368 || point i 628607896) = true := by
  decide +kernel

theorem only_points {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ D)
    (cs : ∀ c ∈ filters, Meets c z) :
    z=176042368 ∨ z=628607896 := by
  have st : ∃ i ∈ initial, Inside i z :=
    ⟨⟨0,1,D,1⟩,by simp [initial],by simpa [Inside] using And.intro lo hi⟩
  obtain ⟨i,mem,h⟩ := run_sound filters initial st cs
  have r := List.all_eq_true.mp collapse i mem
  simp only [Bool.or_eq_true] at r
  rcases r with e|e
  · left; simpa using point_sound h e
  · right; simpa using point_sound h e

end Eleven.Sieve
