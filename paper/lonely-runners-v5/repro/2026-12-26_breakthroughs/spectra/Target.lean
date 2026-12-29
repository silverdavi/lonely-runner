import Endpoint
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

variable {m k J M Q : ℕ} {g h : ℝ} {w z : ℤ} {U : Finset ℕ}

variable (G : Geometry m k J M Q g h w z)
include G

theorem Geometry.target (u : Pass U (3/8-g) (1/8+g)) :
    Tests m k J M Q U (3/8-g) (1/8+g) := by
  have gp := G.pos
  have gu := G.tiny
  have hh := G.h_bound
  have hn := G.hneg
  refine ⟨?_,?_,?_,?_,?_,?_,?_,u⟩
  · have km : (k:ℝ) ≤ m := by exact_mod_cast G.km
    have mm : (2:ℝ) ≤ m := by exact_mod_cast G.mm
    have kp : (0:ℝ) ≤ k := by positivity
    apply P.make (e:=2*g) (j:= -1) (by linarith) (by push_cast;ring) (by linarith) (by linarith)
    all_goals linarith [G.p_low,mul_le_mul_of_nonneg_right km gp.le,mul_nonneg kp gp.le]
  · have jp : (0:ℝ) ≤ J := by positivity
    apply P.make (e:=2*h) (j:=2*w) (by linarith) (by push_cast;linarith [G.meq])
      (by linarith) (by linarith)
    all_goals linarith [G.h_low,mul_nonpos_of_nonneg_of_nonpos jp hn]
  · rw [G.meq,d_lift (j:=3*w) (z:=3/8+3*h) (x:=3*(1/8+h+w)) (by push_cast;ring)]
    apply d_lower <;> linarith
  · rw [G.meq,d_lift (j:=w-1) (z:=3/8+h+2*g) (x:=1/8+h+w+ -2*(3/8-g)) (by push_cast;ring)]
    apply d_lower <;> linarith
  · rw [G.meq,d_lift (j:=w+2) (z:=3/8+h-6*g) (x:=1/8+h+w-3*(-2*(3/8-g))) (by push_cast;ring)]
    apply d_lower <;> linarith
  · rw [d_lift (j:=2) (z:=5/8-7*g) (x:=7*(3/8-g)) (by push_cast;ring)]
    apply d_lower <;> linarith
  · rw [G.qeq,d_shift]
    apply d_lower <;> linarith

theorem Geometry.shape (hp : ∀ v ∈ U, 0 < v) (u : Pass U (3/8-g) (1/8+g)) :
    Shape (sample m k J M Q U G.mp G.qp hp) M (1/8+g) (3/8-g) := by
  have gp := G.pos
  have gu := G.tiny
  have hh := G.h_bound
  have hn := G.hneg
  refine ⟨by have := G.mp;omega,by linarith,?_,sample_iff.mpr (G.target u),?_,
    fun _ a => G.cover (sample_iff.mp a)⟩
  · exact ⟨2*(Q+1),by omega,2*z+1,by push_cast;linarith only [G.qeq]⟩
  let x := (3/8+3*h+(1/8+g))/2
  have hx : 2*x=3/8+3*h+(1/8+g) := by unfold x;ring
  refine ⟨x,?_,?_,?_,?_⟩
  · apply d_lower <;> linarith
  · rw [d_lift (j:=4*w) (z:=x+1/2+4*h) (x:=x+4*M*(3/8-g)) (by push_cast;linarith only [G.meq])]
    apply d_lower <;> linarith
  · rw [d_lift (j:= -3*w) (z:=1/8+g) (x:=2*x-3*M*(3/8-g)) (by push_cast;linarith only [G.meq,hx])]
    apply d_lower <;> linarith
  · rw [d_lift (j:= -3*w+1) (z:= -(1/8+g)) (x:=2*x-(3*M-2)*(3/8-g))
        (by push_cast;linarith only [G.meq,hx]),d_neg]
    apply d_lower <;> linarith

theorem Geometry.derivative (hp : ∀ v ∈ U, 0 < v) (u : Pass U (3/8-g) (1/8+g))
    (r : ℕ) (hr : 4 ≤ r) :
    1/8+g ∈ deriv (spectrum (sample m k J M Q U G.mp G.qp hp) r) (r-3) :=
  moving (G.shape hp u) r hr
end FixedCore.Third
