import Scalars
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
namespace Family
set_option maxHeartbeats 1000000

def coarse (n : ℕ) := 1000000*n
def period (n : ℕ) := 2*(48*n-1)*coarse n
def edge (n : ℕ) := (8*coarse n+2)*period n
def base (n : ℕ) : ℤ := (36*(n:ℤ)-1)*coarse n
def a0 (n : ℕ) : ℤ := (8*(coarse n:ℤ)+2)*base n+coarse n
def time (n : ℕ) : ℝ := ((a0 n:ℝ)+1/2)/((edge n:ℝ)+1)
def delta (n : ℕ) := (3/8:ℝ)-time n
def offset (n : ℕ) := period n*time n-(1/8+(base n:ℝ))
def fast (n a : ℕ) := edge n+5+2*(edge n+1)*a
def eta (n a : ℕ) := (1/8+5*delta n)/((fast n a:ℝ)+1)
def band (n a : ℕ) := delta n-eta n a
def mark (n a : ℕ) : ℤ := a0 n+2+a*(2*a0 n+1)
def tau (n a : ℕ) := 3/8-band n a
def level (n a : ℕ) := 1/8+band n a

variable {n a : ℕ}

theorem eqM (hn : 100000 ≤ n) :
    (period n:ℝ)=2*(48*(n:ℝ)-1)*coarse n := by
  unfold period
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 48*n)]
  push_cast;rfl

theorem eqL (n : ℕ) : (edge n:ℝ)=(8*(coarse n:ℝ)+2)*period n := by unfold edge;push_cast;rfl

theorem eqQ (n a : ℕ) :
    (fast n a:ℝ)=(edge n:ℝ)+5+2*((edge n:ℝ)+1)*a := by unfold fast;push_cast;rfl

theorem eqT (n : ℕ) : ((edge n:ℝ)+1)*time n = a0 n+1/2 := by
  unfold time;exact mul_div_cancel₀ _ (by positivity)

theorem eqEta (n a : ℕ) : ((fast n a:ℝ)+1)*eta n a = 1/8+5*delta n := by
  unfold eta;exact mul_div_cancel₀ _ (by positivity)

theorem parameters (hn : 100000 ≤ n) (ha : 1 ≤ a) :
    Scalars n (coarse n) (period n) (edge n) (fast n a) (delta n) (offset n) (eta n a) := by
  refine ⟨by exact_mod_cast hn,?_,eqM hn,eqL n,?_,?_,?_,eqEta n a⟩
  · unfold coarse;push_cast;rfl
  · rw [eqQ]
    have h : (1:ℝ) ≤ a := by exact_mod_cast ha
    linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ edge n by positivity)]
  · unfold delta offset base
    rw [eqM hn]
    push_cast;ring
  · have t := eqT n
    rw [eqL] at t
    unfold a0 at t
    push_cast at t
    unfold offset delta
    linarith only [t]

theorem fast_phase (n a : ℕ) :
    fast n a*(3/8-band n a)=1/8+band n a+mark n a := by
  have t := eqT n
  have e := eqEta n a
  unfold band mark
  unfold delta at e ⊢
  push_cast
  rw [eqQ] at e ⊢
  linarith only [e,t,congrArg (fun x : ℝ => x*a) t]

theorem geometry (hn : 100000 ≤ n) (ha : 1 ≤ a) :
    Geometry (6*n) (5*n) (coarse n) (period n) (fast n a)
        (band n a) (offset n+period n*eta n a) (base n) (mark n a) := by
  have s := parameters hn ha
  obtain ⟨_,hm,_⟩ := s.growth
  obtain ⟨gp,gu,pl,ph,pg,nb⟩ := s.bounds
  refine ⟨by omega,by omega,by omega,by unfold coarse;omega,?_,by unfold fast;omega,
    gp,gu,?_,?_,?_,nb,s.fine.2.2.2.1,s.gap.1,s.gap.2,?_,fast_phase n a⟩
  · have h : 1000000 ≤ period n := by exact_mod_cast hm
    omega
  · unfold band;push_cast;linarith only [pl]
  · unfold band;push_cast;linarith only [ph]
  · unfold band;push_cast;linarith only [pg]
  · unfold band delta offset;ring

def model (hn : 100000 ≤ n) (ha : 1 ≤ a) (U : Finset ℕ) (hp : ∀ v ∈ U, 0 < v) : Core :=
  sample (6*n) (5*n) (coarse n) (period n) (fast n a) U
    (geometry hn ha).mp (geometry hn ha).qp hp

theorem enters (hn : 100000 ≤ n) (ha : 1 ≤ a)
    (U : Finset ℕ) (hp : ∀ v ∈ U, 0 < v) (hu : Pass U (tau n a) (level n a))
    (r : ℕ) (hr : 4 ≤ r) :
    level n a ∈ deriv (spectrum (model hn ha U hp) r) (r-3) :=
  (geometry hn ha).derivative hp hu r hr

theorem close {z : ℝ} (high : 1/8 < z) :
    ∃ n : ℕ, 100000 ≤ n ∧ ∀ a : ℕ, 1 ≤ a → 1/8 < level n a ∧ level n a < z := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1/(z-1/8))
  let n := b+100000
  have hn : 100000 ≤ n := by unfold n;omega
  refine ⟨n,hn,fun a ha => ?_⟩
  have hl : 1 < (z-1/8)*n := by
    have h : (b:ℝ) ≤ n := by exact_mod_cast (show b ≤ n by unfold n;omega)
    rw [mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < z-1/8)).mp (hb.trans_le h)
  have s := parameters hn ha
  unfold level band
  constructor
  · linarith [s.bounds.1]
  · apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ n by positivity)
    linarith only [s.small,hl]

theorem exists_moving {z : ℝ} (high : 1/8 < z) :
    ∃ (C : Core) (y : ℝ), 1/8 < y ∧ y < z ∧ ∀ r : ℕ, 4 ≤ r →
      y ∈ deriv (spectrum C r) (r-3) := by
  obtain ⟨n,hn,hq⟩ := close high
  obtain ⟨l,u⟩ := hq 1 le_rfl
  have hp : ∀ v ∈ (∅ : Finset ℕ), 0 < v := by simp
  exact ⟨model hn (a:=1) le_rfl ∅ hp,_,l,u,enters hn le_rfl ∅ hp (by simp [Pass])⟩

end Family
#print axioms Family.enters
#print axioms Family.exists_moving
end FixedCore.Third
