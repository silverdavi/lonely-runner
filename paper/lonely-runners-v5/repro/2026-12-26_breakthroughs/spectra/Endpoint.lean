import Localization
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

variable {m k J M Q : ℕ} {g h t s e : ℝ} {w z i j : ℤ} {U : Finset ℕ}
variable (G : Geometry m k J M Q g h w z)

theorem Geometry.h_bound (G : Geometry m k J M Q g h w z) : -g/100 ≤ h := by
  by_contra! hn
  have := mul_lt_mul_of_pos_left hn (show (0:ℝ) < 8*J+2 by positivity)
  linarith [G.narrow,G.h_low,G.pos]

include G

theorem Geometry.before (a : Tests m k J M Q U t (1/8+g)) (p : -2*t=1/4+2*s+i)
    (su : (8*m-2)*s ≤ 1/8-g) (gs : g ≤ s) : ∃ l : ℤ, t=3/8-s+l := by
  obtain ⟨b,hb|hb⟩ := split_parity (t:= -t) (e:=s) (i:=i) (by linarith)
  · have hp := a.seven.trans (d_lift_bound _ (-7*b-1))
    push_cast at hp
    have ss : s ≤ 1/100 := by
      have hm : (2:ℝ) ≤ m := by exact_mod_cast G.mm
      by_contra! hn
      linarith [G.pos,mul_lt_mul_of_pos_left hn (show (0:ℝ) < 8*m-2 by linarith)]
    exfalso; exact (not_lt.mpr hp) (abs_lt.mpr (by constructor <;> linarith [G.pos]))
  · exact ⟨-b-1,by push_cast;linarith⟩

theorem Geometry.low_control (a : Tests m k J M Q U t (1/8+g))
    (su : (8*m-2)*s ≤ 1/8-g) (gs : g ≤ s) (l : ℤ) (ht : t=3/8-s+l)
    (hb : -g/100 ≤ e ∧ e ≤ g/100) (he : M*t=1/8+e+j) :
    Q*(s-g) ≤ 1/6 := by
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M from lt_trans (by decide) G.mp)
  have mm : (2:ℝ) ≤ m := by exact_mod_cast G.mm
  have upper : M*(s-g) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*m-2 by linarith)
    linarith only [G.p_gap,mul_le_mul_of_nonneg_left su mp.le]
  have lower : 0 ≤ M*(s-g) := mul_nonneg mp.le (sub_nonneg.mpr gs)
  have eq : e+j=h+w+(M:ℝ)*l-M*(s-g) := by
    rw [ht] at he
    linarith only [he,G.meq]
  have jj : j=w+M*l := by
    have h1 : (j:ℝ)-((w+M*l:ℤ):ℝ) < 1 := by
      push_cast;linarith only [G.tiny,G.hneg,lower,eq,hb.1]
    have h2 : ((w+M*l:ℤ):ℝ)-(j:ℝ) < 1 := by
      push_cast;linarith only [G.tiny,G.h_bound,upper,eq,hb.2]
    have h3 : (j-(w+M*l):ℤ) < 1 := by exact_mod_cast h1
    have h4 : (w+M*l-j:ℤ) < 1 := by exact_mod_cast h2
    omega
  rw [jj] at eq
  push_cast at eq
  have gap : e=h-M*(s-g) := by linarith only [eq]
  have pc := a.h.bounds (by linarith [G.pos]) (by linarith [G.tiny]) G.jj
    (e:=2*e) (j:=2*j) (by push_cast;linarith only [he])
    (by linarith [G.tiny]) (by linarith [G.tiny])
  have q : (0:ℝ) ≤ Q := by positivity
  rw [gap] at pc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (8*J+2)*M by positivity)
  linarith only [mul_le_mul_of_nonneg_left pc.1 q,G.h_gap]

theorem Geometry.last_point (a : Tests m k J M Q U t (1/8+g)) (p : -2*t=1/4+2*s+i)
    (su : (8*m-2)*s ≤ 1/8-g) (hb : -g/100 ≤ e ∧ e ≤ g/100)
    (he : M*t=1/8+e+j) : s ≤ g ∧ (s=g → ∃ l : ℤ, t=3/8-g+l) := by
  refine ⟨?_,fun eq => eq ▸ G.before a p su eq.ge⟩
  by_contra! hn
  obtain ⟨l,ht⟩ := G.before a p su hn.le
  have u := G.low_control a su hn.le l ht hb he
  have v := mul_pos (show (0:ℝ) < Q by exact_mod_cast G.qp) (sub_pos.mpr hn)
  have off := a.fast.trans (d_lift_bound _ (z+Q*l))
  push_cast at off
  rw [ht] at off
  exact (not_lt.mpr off) (abs_lt.mpr (by constructor <;> linarith only [u,v,G.qeq,G.pos]))

theorem Geometry.cover (a : Tests m k J M Q U t (1/8+g)) :
    ∃ x : ℝ, (x=t ∨ x= -t) ∧
    ∃ (r X Z : ℝ) (i j k : ℤ), 4*M*x=1/2+r+i ∧ 3*M*x=X+j ∧ (3*M-2)*x=Z+k ∧
    X < 3*(1/8+g)-r - |r| ∧ 1-3*(1/8+g)-r + |r| < Z ∧ Z-X ≤ 2*(1/8+g) ∧
    (Z-X=2*(1/8+g) → ∃ l : ℤ, x=(3/8-g)+l) := by
  obtain ⟨x,s,i,hx,b,p,sl,su⟩ := G.window a
  obtain ⟨e,j,hb,he⟩ := G.one_eighth b p sl su
  obtain ⟨sg,eq⟩ := G.last_point b p su hb he
  have gp := G.pos
  have ab : |4*e| ≤ g/25 := abs_le.mpr (by constructor <;> linarith)
  refine ⟨x,hx,4*e,3/8+3*e,3/8+3*e+1/4+2*s,4*j,3*j,3*j+i,?_,?_,?_,?_,?_,?_,?_⟩
  · push_cast;linarith
  · push_cast;linarith
  · push_cast;linarith
  · linarith
  · linarith
  · linarith
  · intro h;exact eq (by linarith)

end FixedCore.Third
