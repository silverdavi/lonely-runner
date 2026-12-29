import Pool
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

-- h is the offset of M T from an eighth turn at T = 3/8 - g.
structure Geometry (m k J M Q : ℕ) (g h : ℝ) (w z : ℤ) : Prop where
  mm : 2 ≤ m
  kk : 2 ≤ k
  km : k ≤ m
  jj : 2 ≤ J
  mp : 2 < M
  qp : 0 < Q
  pos : 0 < g
  tiny : g < 1/1000000
  p_low : (8*m-2)*g ≤ 1/8-g
  p_high : 1/8-g ≤ (8*k+2)*(123*g/100)
  p_gap : M*(1/8-g-(8*m-2)*g) ≤ (8*m-2)/4
  narrow : 1/8-g ≤ (8*J-2)*(g/100)
  hneg : h ≤ 0
  h_low : 0 ≤ (1/8-g)+(8*J+2)*h
  h_gap : Q*((1/8-g)+(8*J+2)*h) ≤ (8*J+2)*M/6
  meq : M*(3/8-g) = 1/8+h+w
  qeq : Q*(3/8-g) = 1/8+g+z

variable {m k J M Q : ℕ} {g h t s e : ℝ} {w z i j : ℤ} {U : Finset ℕ}

theorem split_parity (a : 2*t=1/4+2*e+i) :
    ∃ j : ℤ, t=1/8+e+j ∨ t=5/8+e+j := by
  rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with p|p
  · have h : (i:ℝ) = 2*((i/2:ℤ):ℝ) := by exact_mod_cast p
    exact ⟨i/2,Or.inl (by linarith)⟩
  · have h : (i:ℝ) = 2*((i/2:ℤ):ℝ)+1 := by exact_mod_cast p
    exact ⟨i/2,Or.inr (by linarith)⟩

theorem narrow_band (pj : 2 ≤ J) (a : P J J (2*t) (1/8+g))
    (b : 1/8+g ≤ d (3*t))
    (ng : 1/8-g ≤ (8*J-2)*(g/100)) (gp : 0 < g) (gu : g < 1/1000000) :
    ∃ (e : ℝ) (j : ℤ), (-g/100 ≤ e ∧ e ≤ g/100) ∧
      (t=1/8+e+j ∨ t= -(1/8+e+j)) := by
  obtain ⟨u,r,i,hor,hi,rm,rp⟩ := a.orient (by linarith) pj pj
  obtain ⟨x,hx,he⟩ : ∃ x, (x=t ∨ x= -t) ∧ u=2*x := by
    rcases hor with p|p
    · exact ⟨t,Or.inl rfl,p⟩
    · exact ⟨-t,Or.inr rfl,by linarith⟩
  have pp : P J J u (1/8+g) := hor.elim (fun p => p.symm ▸ a) (fun p => p.symm ▸ a.neg)
  have b' : 1/8+g ≤ d (3*x) := by
    rcases hx with eq|eq
    · rw [eq];exact b
    · rw [eq,mul_neg,d_neg];exact b
  obtain ⟨p,q⟩ := pp.bounds (by linarith) (by linarith) pj hi rm rp
  have lj : (2:ℝ) ≤ J := by exact_mod_cast pj
  have bl : -g/100 ≤ r/2 := by
    by_contra! hn
    have := mul_lt_mul_of_pos_left hn (show (0:ℝ) < 8*J+2 by linarith)
    linarith
  have bu : r/2 ≤ g/100 := by
    by_contra! hn
    have := mul_lt_mul_of_pos_left hn (show (0:ℝ) < 8*J-2 by linarith)
    linarith
  obtain ⟨j,hj|hj⟩ := split_parity (t:=x) (e:=r/2) (i:=i) (by linarith)
  · refine ⟨r/2,j,⟨bl,bu⟩,?_⟩
    rcases hx with e|e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have hbad := b'.trans (d_lift_bound _ (3*j+2))
    push_cast at hbad
    exfalso;exact (not_lt.mpr hbad) (abs_lt.mpr (by constructor <;> linarith))

variable (G : Geometry m k J M Q g h w z)
include G

theorem Geometry.window (a : Tests m k J M Q U t (1/8+g)) :
    ∃ (x r : ℝ) (i : ℤ), (x=t ∨ x= -t) ∧ Tests m k J M Q U x (1/8+g) ∧
      -2*x=1/4+2*r+i ∧ -(123*g/100) ≤ r ∧ (8*m-2)*r ≤ 1/8-g := by
  have gp := G.pos
  have gu := G.tiny
  obtain ⟨u,b,i,hu,hi,bl,bh⟩ := a.p.orient (by linarith) G.mm G.kk
  obtain ⟨x,hx,he⟩ : ∃ x, (x=t ∨ x= -t) ∧ u= -2*x := by
    rcases hu with p|p
    · exact ⟨t,Or.inl rfl,p⟩
    · exact ⟨-t,Or.inr rfl,by linarith⟩
  have pp : Tests m k J M Q U x (1/8+g) := hx.elim (fun p => p.symm ▸ a) (fun p => p.symm ▸ a.neg)
  rw [he] at hi
  obtain ⟨p,q⟩ := pp.p.bounds (by linarith) (by linarith) G.mm hi bl bh
  refine ⟨x,b/2,i,hx,pp,by linarith,?_,by linarith⟩
  by_contra! hn
  have := mul_lt_mul_of_pos_left hn (show (0:ℝ) < 8*k+2 by positivity)
  linarith [G.p_high]

theorem Geometry.one_eighth (a : Tests m k J M Q U t (1/8+g))
    (p : -2*t=1/4+2*s+i) (sl : -(123*g/100) ≤ s) (su : (8*m-2)*s ≤ 1/8-g) :
    ∃ (e : ℝ) (j : ℤ), (-g/100 ≤ e ∧ e ≤ g/100) ∧ M*t=1/8+e+j := by
  obtain ⟨r,j,hb,hj|hj⟩ := narrow_band G.jj a.h a.h3 G.narrow G.pos G.tiny
  · exact ⟨r,j,hb,hj⟩
  exfalso
  have hp := a.hm.trans (d_lift_bound _ (i-j))
  have hq := a.hp.trans (d_lift_bound _ (-j-3*i-1))
  push_cast at hp hq
  have gp := G.pos
  have gu := G.tiny
  have ss : s ≤ 1/100 := by
    have hm : (2:ℝ) ≤ m := by exact_mod_cast G.mm
    by_contra! hn
    linarith [mul_lt_mul_of_pos_left hn (show (0:ℝ) < 8*m-2 by linarith)]
  rcases le_total 0 s with h0|h0
  · exact (not_lt.mpr hq) (abs_lt.mpr (by constructor <;> linarith))
  · exact (not_lt.mpr hp) (abs_lt.mpr (by constructor <;> linarith))
end FixedCore.Third
