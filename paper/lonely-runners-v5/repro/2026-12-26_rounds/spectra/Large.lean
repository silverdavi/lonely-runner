import Divisors
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

variable {n : ℕ} {v w k J : ℤ} {x : ℝ}

theorem prices (p : Candidate n v w) (hw : 4 ≤ A n w)
    (hk : (k=1 ∧ v%4=0 ∧ A n v < 1.1) ∨ (k=2 ∧ v%4=1 ∧ A n v < 1.4))
    (hv : v=k*B n+J) (xl : 1/3 ≤ x) (xu : x ≤ H n)
    (hx : Y n ≤ d ((v-A n v*x)/4))
    (i : 1/3 < x → x < H n →
      ∃ r : ℤ, v-A n v*x = 4*(r:ℝ)+(1+E n) ∨ v-A n v*x = 4*(r:ℝ)-(1+E n)) :
    (x = H n ∨ A n v*x = k+E n) ∧ Cases k J ∧ 0 < Den k J ∧
    A n v < 0.83 ∧ ∃ M : ℝ, 1.3 < M ∧ 0.85*(Den k J:ℝ) < 4*M ∧
      (A n v+A n w)*E n*M < 0.85*A n v := by
  have hi : (v-k)%4=3 := by omega
  have hk' : 1 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2 := by
    exact_mod_cast (show 1 ≤ k ∧ k ≤ 2 by omega)
  have ha : A n v < 1.4 := by rcases hk with h|h <;> linarith
  have hp := ap n p.hv
  have he := ep n
  have hs := es p.hn
  have hH := hbounds p.hn
  have hval : k+E n ≤ A n v*x := by
    obtain ⟨j,hj⟩ := idx_of v k hi
    have d1 : 0 < A n v*x := mul_pos hp (by linarith)
    have d2 := mul_lt_mul_of_pos_left (xu.trans_lt hH.2) hp
    unfold Y at hx
    have hh := band hx (k:=j) (by linarith) (by linarith)
    linarith
  have hgt : A n v*H n < k+2-E n := by
    by_contra! h
    exact no_full p (idx_of v k hi) (by linarith) h (by linarith)
  let l := (k+E n)/A n v
  have ll : 1/3 < l := (lt_div_iff₀ hp).mpr (by linarith)
  have lx : l ≤ x := (div_le_iff₀ hp).mpr (by linarith)
  have eq : A n v*l = k+E n := mul_div_cancel₀ _ hp.ne'
  have ee : x = H n ∨ A n v*x = k+E n := by
    rcases xu.eq_or_lt with h|h
    · exact .inl h
    right
    by_contra! hh
    obtain ⟨r,hr⟩ := i (ll.trans_le lx) h
    obtain ⟨j,hj⟩ := idx_of v k hi
    have hr' : Y n < d ((v-A n v*x)/4) := strict_band (j:=j)
      (by linarith [mul_lt_mul_of_pos_left h hp]) (by linarith [hval.lt_of_ne (Ne.symm hh)])
    rcases hr with h'|h'
    · rw [show (v-A n v*x)/4=Y n+r by unfold Y;linarith,d_shift] at hr'
      exact hr'.not_ge ((d_le_abs _).trans (abs_of_nonneg (by unfold Y;linarith)).le)
    · rw [show (v-A n v*x)/4= -Y n+r by unfold Y;linarith,d_shift,d_neg] at hr'
      exact hr'.not_ge ((d_le_abs _).trans (abs_of_nonneg (by unfold Y;linarith)).le)
  let M := A n v * (H n-l)*B n
  have hB := bpos n
  have va : A n v = k*((B n:ℝ)*E n)+J*E n := by rw [hv];unfold A;push_cast;ring
  have mb : M = J*(1-E n)-(k+1)*((B n:ℝ)*E n) := by
    have av := congrArg (fun a : ℝ => a*((Q n:ℝ)-1)) va
    have e1 : A n v*H n*B n = A n v*((Q n:ℝ)-1) := by rw [mul_assoc,mul_comm (H n),heq]
    have e2 : k*((B n:ℝ)*E n)*Q n = k*(B n:ℝ) := by
      rw [mul_assoc,mul_assoc,mul_comm (E n),qe,mul_one]
    have e3 : (J:ℝ)*E n*Q n = J := by rw [mul_assoc,mul_comm (E n),qe,mul_one]
    unfold M
    linarith only [e1,e2,e3,av,congrArg (fun a : ℝ => a*B n) eq]
  have mp : 0 ≤ M := mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (lx.trans xu))) hB.le
  have hk'' : (k=1 ∧ v%4=0) ∨ (k=2 ∧ v%4=1) := by omega
  obtain ⟨hc,hm,hden,hdi⟩ := jbounds p.hn hk'' hv (mb ▸ mp)
  rw [← mb] at hm hdi
  have lt : l < H n := by
    apply (lx.trans xu).lt_of_ne
    intro hh
    unfold M at hm;rw [hh,sub_self,mul_zero,zero_mul] at hm;norm_num at hm
  have wid := width p (idx_of v k hi) ll.le le_rfl lt eq.ge hgt.le
  have lhi : 2.44 < l := by linarith [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr lt.le)]
  have hi' : 2.44*A n v < k+E n := by linarith [mul_lt_mul_of_pos_left lhi hp]
  have heB : (B n:ℝ)*E n = (1+5*E n)/3 := by
    linarith [congrArg (fun a : ℝ => a*E n) (qb n),qe n]
  have hj : (J:ℝ)*E n < 0.16 := by
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/3 ≤ B n*E n by linarith) (show 0 ≤ (k:ℝ) by linarith)]
  have me : M*E n < 0.16 := by
    have jp : 0 ≤ (J:ℝ) := by exact_mod_cast (show 0 ≤ J by unfold Cases at hc;omega)
    have mJ : M ≤ (J:ℝ) := by
      linarith [mul_nonneg jp he.le,mul_pos (show 0 < (k:ℝ)+1 by linarith) (mul_pos hB he)]
    exact (mul_le_mul_of_nonneg_right mJ he.le).trans_lt hj
  refine ⟨ee,hc,hden,by linarith,M,hm,hdi,?_⟩
  have widthM : A n w*M ≤ (2+2*E n)*(A n v*B n) := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_right wid (mul_pos hp hB).le]
  have e' : (2+2*E n)*((B n:ℝ)*E n) < 0.69 := by
    apply lt_trans (mul_lt_mul_of_pos_right (show 2+2*E n < 2.006 by linarith) (mul_pos hB he))
    linarith
  linarith only [mul_le_mul_of_nonneg_right widthM he.le,mul_lt_mul_of_pos_left me hp,
    mul_lt_mul_of_pos_left e' hp]

theorem exclude_large (p : Candidate n v w) (h : Large n v w) : False := by
  obtain ⟨x,u,j,xl,xu,up,xj,hx,bd,ct⟩ := p.hit
  obtain ⟨hw,hk⟩ := h
  obtain ⟨k,hk⟩ : ∃ k : ℤ, (k=1 ∧ v%4=0 ∧ A n v < 1.1) ∨ (k=2 ∧ v%4=1 ∧ A n v < 1.4) :=
    hk.elim (fun h => ⟨1,.inl ⟨rfl,h⟩⟩) (fun h => ⟨2,.inr ⟨rfl,h⟩⟩)
  let J := v-k*B n
  have hv : v=k*B n+J := by unfold J;ring
  obtain ⟨te,hc,hd,ha,M,hm,hdi,me⟩ := prices p hw hk hv xl xu hx (fun l r => (ct l r).2)
  have hb : (B n:ℤ) ≤ v := by
    rcases hc with ⟨rfl,h'⟩|⟨rfl,h'⟩ <;> omega
  have ub : 2*(u:ℝ) ≤ A n v+A n w := by
    have hw' := p.hw
    have e : 2*(Q n:ℝ)*u ≤ v+w := by exact_mod_cast (show 2*(Q n:ℤ)*u ≤ v+w by omega)
    apply le_of_mul_le_mul_left _ (qpos n)
    linarith [aq n v,aq n w]
  have hp : 0 < M := by linarith
  have hu : 2*(u:ℝ)*E n*M < 0.85*A n v := by
    linarith only [me,mul_le_mul_of_nonneg_right ub (mul_pos (ep n) hp).le]
  rcases te with rfl|h
  · have uh : (B n:ℝ) ≤ u := by exact_mod_cast (at_high up xj)
    have heB : (B n:ℝ)*E n = (1+5*E n)/3 := by
      linarith [congrArg (fun a : ℝ => a*E n) (qb n),qe n]
    have lu : 1/3 < u*E n := by linarith [mul_le_mul_of_nonneg_right uh (ep n).le,ep n]
    linarith [mul_lt_mul_of_pos_right lu hp]
  · have hl : 2*(v:ℝ) ≤ Den k J*(u:ℝ) := by exact_mod_cast (at_low p.hv up hc hv xj h)
    have hu' := mul_lt_mul_of_pos_left hu (show (0:ℝ) < Den k J by exact_mod_cast hd)
    have hf : 2*A n v ≤ Den k J*u*E n := by
      unfold A;linarith only [mul_le_mul_of_nonneg_right hl (ep n).le]
    linarith only [hu',mul_le_mul_of_nonneg_right hf hp.le,mul_lt_mul_of_pos_left hdi (ap n p.hv)]

end FixedCore.Quarter
