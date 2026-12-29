import Moving
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

theorem d_lift {x z : ℝ} {j : ℤ} (e : x=z+j) : d x=d z := by rw [e,d_shift]

theorem d_lin {x z : ℝ} {j : ℤ} (e : x=z+j) (v : ℕ) : d (v*x)=d (v*z) :=
  d_lift (j:=v*j) (by rw [e];push_cast;ring)

theorem d_lift_bound (x : ℝ) (j : ℤ) : d x ≤ |x-j| := by
  rw [← d_lift (x:=x-j) (j:= -j) (z:=x) (by push_cast;ring)]
  exact d_le_abs _

theorem off {x : ℝ} (h : 1/8 < d x) (j : ℤ) :
    x < j-1/8 ∨ j+1/8 < x := by
  by_contra! hn
  exact h.not_ge ((d_lift_bound x j).trans (abs_le.mpr (by constructor <;> linarith)))

theorem first_arc {x : ℝ} (h : 1/8 < x) (hh : x ≤ 1/2)
    (h2 : 1/8 < d (2*x)) (h3 : 1/8 < d (3*x)) (h5 : 1/8 < d (5*x))
    (h6 : 1/8 < d (6*x)) (h7 : 1/8 < d (7*x)) :
    3/16 < x ∧ x < 5/16 := by
  constructor
  · rcases off h7 1 with a|a
    · norm_num at a;linarith
    norm_num at a
    rcases off h6 1 with b|b <;> norm_num at b <;> linarith
  · rcases off h2 1 with a|a <;> norm_num at a
    · rcases off h7 3 with b|b <;> norm_num at b
      · rcases off h5 2 with c|c <;> norm_num at c
        · rcases off h3 1 with e|e <;> norm_num at e <;> linarith
        · linarith
      · linarith
    · linarith

structure P (m k : ℕ) (z y : ℝ) : Prop where
  two : y ≤ d (2*z)
  six : y ≤ d (6*z)
  right : ∀ i : ℕ, i ≤ k → y ≤ d ((4*i+1)*z)
  left : ∀ i : ℕ, i < m → y ≤ d ((4*i+3)*z)

theorem P.neg {m k : ℕ} {z y : ℝ} (h : P m k z y) : P m k (-z) y := by
  exact ⟨by simpa [d_neg] using h.two, by simpa [d_neg] using h.six,
    fun i h' => by simpa [d_neg] using h.right i h',
    fun i h' => by simpa [d_neg] using h.left i h'⟩

theorem P.orient {m k : ℕ} {z y : ℝ} (h : P m k z y) (hy : 1/8 < y)
    (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ∃ (x e : ℝ) (j : ℤ), (x=z ∨ x= -z) ∧ x=1/4+e+j ∧ -1/16 < e ∧ e < 1/16 := by
  let r := round z
  let w := d z
  obtain ⟨x,j,hx,hj⟩ : ∃ (x : ℝ) (j : ℤ), (x=z ∨ x= -z) ∧ x=w+j := by
    unfold w
    rw [d_eq]
    rcases le_total 0 (z-round z) with h0|h0
    · exact ⟨z,round z, Or.inl rfl,by rw [abs_of_nonneg h0];ring⟩
    · exact ⟨-z,-round z,Or.inr rfl,by rw [abs_of_nonpos h0];push_cast;ring⟩
  have p : P m k x y := hx.elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ h.neg)
  have tr (v : ℕ) (q : y ≤ d (v*x)) : 1/8 < d (v*w) := by
    rw [← d_lin hj v];exact hy.trans_le q
  have u0 := h.right 0 (by omega)
  norm_num at u0
  have u := first_arc (hy.trans_le u0) (d_le z)
    (by simpa using tr 2 (by simpa using p.two))
    (by simpa using tr 3 (by simpa using p.left 0 (by omega)))
    (by simpa using tr 5 (by have a := p.right 1 (by omega); norm_num at a ⊢; exact a))
    (by simpa using tr 6 (by simpa using p.six))
    (by simpa using tr 7 (by have a := p.left 1 (by omega); norm_num at a ⊢; exact a))
  exact ⟨x,w-1/4,j,hx,by linarith,by unfold w;linarith,by unfold w;linarith⟩

theorem same_lift {y a b : ℝ} (hy : 1/8 < y) (ha : y ≤ a ∧ a ≤ 1-y)
    (ds : -1/4 < b-a ∧ b-a < 1/4) (hb : y ≤ d b) : y ≤ b ∧ b ≤ 1-y := by
  have b0 := hb.trans (d_le_abs b)
  have b1 := hb.trans (d_lift_bound b 1)
  norm_num at b1
  constructor
  · rcases le_total 0 b with p|p
    · rwa [abs_of_nonneg p] at b0
    rw [abs_of_nonpos p] at b0
    linarith
  · rcases le_total (b-1) 0 with p|p
    · rw [abs_of_nonpos p] at b1;linarith
    rw [abs_of_nonneg p] at b1
    linarith

theorem R_phase {z e : ℝ} {j : ℤ} (h : z=1/4+e+j) (i : ℕ) :
    d ((4*i+1)*z)=d (1/4+(4*i+1)*e) :=
  d_lift (j:=(4*i+1)*j+i) (by rw [h];push_cast;ring)

theorem L_phase {z e : ℝ} {j : ℤ} (h : z=1/4+e+j) (i : ℕ) :
    d ((4*i+3)*z)=d (1/4-(4*i+3)*e) := by
  rw [← d_neg]
  exact d_lift (j:= -((4*i+3)*j+i+1)) (by rw [h];push_cast;ring)

theorem P.bounds {m k : ℕ} {z y e : ℝ} {j : ℤ}
    (p : P m k z y) (hy : 1/8 < y) (hu : y < 1/4) (hm : 2 ≤ m)
    (hz : z=1/4+e+j) (em : -1/16 < e) (ep : e < 1/16) :
    y ≤ 1/4+(4*k+1)*e ∧ y ≤ 1/4-(4*m-1)*e := by
  have r : ∀ i : ℕ, i ≤ k → y ≤ 1/4+(4*i+1)*e ∧ 1/4+(4*i+1)*e ≤ 1-y := by
    intro i
    induction i with
    | zero =>
      intro hi
      have g := p.right 0 hi
      rw [R_phase hz] at g
      norm_num at g ⊢
      have g' := g.trans (d_le_abs _)
      rw [abs_of_nonneg (by linarith)] at g'
      constructor <;> linarith
    | succ i ih =>
      intro hi
      have g := p.right _ hi
      rw [R_phase hz] at g
      apply same_lift hy (ih (by omega)) _ g
      push_cast;constructor <;> linarith
  have l : ∀ i : ℕ, i < m → y ≤ 1/4-(4*i+3)*e ∧ 1/4-(4*i+3)*e ≤ 1-y := by
    intro i
    induction i with
    | zero =>
      intro hi
      have g := p.left 0 hi
      rw [L_phase hz] at g
      apply same_lift hy (r 0 (by omega)) _ g
      norm_num;constructor <;> linarith
    | succ i ih =>
      intro hi
      have g := p.left _ hi
      rw [L_phase hz] at g
      apply same_lift hy (ih (by omega)) _ g
      push_cast;constructor <;> linarith
  have h := (l (m-1) (by omega)).1
  rw [Nat.cast_sub (by omega : 1 ≤ m)] at h
  push_cast at h
  exact ⟨(r k le_rfl).1,by linarith⟩

theorem P.make {m k : ℕ} {z e y : ℝ} {j : ℤ}
    (hy : y < 1/4) (hz : z=1/4+e+j) (em : -1/100 < e) (ep : e < 1/100)
    (lr : y ≤ 1/4+(4*k+1)*e) (ur : 1/4+(4*k+1)*e ≤ 1-y)
    (ll : y ≤ 1/4-(4*m-1)*e) (ul : 1/4-(4*m-1)*e ≤ 1-y) : P m k z y := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [d_lift (j:=2*j) (z:=1/2+2*e) (x:=2*z) (by push_cast;linarith)]
    exact d_lower (by linarith) (by linarith)
  · rw [d_lift (j:=6*j+1) (z:=1/2+6*e) (x:=6*z) (by push_cast;linarith)]
    exact d_lower (by linarith) (by linarith)
  · intro i hi
    rw [R_phase hz]
    have h : (i:ℝ) ≤ k := by exact_mod_cast hi
    have hi' : (0:ℝ) ≤ i := by positivity
    rcases le_total 0 e with h0|h0
    · apply d_lower <;> linarith [mul_le_mul_of_nonneg_right h h0,mul_nonneg hi' h0]
    · apply d_lower <;> linarith [mul_le_mul_of_nonpos_right h h0,mul_nonpos_of_nonneg_of_nonpos hi' h0]
  · intro i hi
    rw [L_phase hz]
    have h : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have hi' : (0:ℝ) ≤ i := by positivity
    rcases le_total 0 e with h0|h0
    · apply d_lower <;> linarith [mul_le_mul_of_nonneg_right h h0,mul_nonneg hi' h0]
    · apply d_lower <;> linarith [mul_le_mul_of_nonpos_right h h0,mul_nonpos_of_nonneg_of_nonpos hi' h0]

theorem d_more {a x : ℝ} (l : a < x) (u : x < 1-a) : a < d x := by
  let b := min x (1-x)
  have h : a < b := lt_min l (by linarith)
  exact h.trans_le (d_lower (min_le_left _ _) (by linarith [show b ≤ 1-x from min_le_right _ _]))

end FixedCore.Third
