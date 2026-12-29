import Trio
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000


def A (n : ℕ) (v : ℤ) : ℝ := v*E n

variable {n : ℕ} {v w : ℤ}

theorem aq (n : ℕ) (v : ℤ) : (Q n:ℝ)*A n v = v := by
  unfold A;rw [mul_left_comm,qe,mul_one]

theorem ap (n : ℕ) {v : ℤ} (hv : 0 < v) : 0 < A n v := mul_pos (by exact_mod_cast hv) (ep n)

structure Candidate (n : ℕ) (v w : ℤ) : Prop where
  hn : 0 < n
  hv : 0 < v
  hv3 : v ≠ 3
  hw : v < w
  cap : ∀ x : ℝ, 1/3 < x → x < H n →
    Y n < d ((v-A n v*x)/4) → d ((w-A n w*x)/4) ≤ Y n
  hit : ∃ (x : ℝ) (u j : ℤ), 1/3 ≤ x ∧ x ≤ H n ∧ 0 < u ∧ u*x = ((u*Q n - 2*j:ℤ):ℝ) ∧
    Y n ≤ d ((v-A n v*x)/4) ∧
    (2*(Q n:ℤ)*u = v+w ∨ 2*(Q n:ℤ)*u ≤ w+B n ∨ 2*(Q n:ℤ)*u ≤ 2*B n) ∧
    (1/3 < x → x < H n → 2*(Q n:ℤ)*u = v+w ∧
      ∃ r : ℤ, v-A n v*x = 4*(r:ℝ)+(1+E n) ∨ v-A n v*x = 4*(r:ℝ)-(1+E n))

theorem sum_multiple (n : ℕ) {t : ℝ} (a b : ℕ) (r s : ℤ)
    (ha : a*t+Y n = r) (hb : b*(-t)+Y n = s) :
    ∃ u : ℤ, 2*(Q n:ℤ)*u = a+b := by
  have h : ((a:ℝ)+b)*Y n = b*r+a*s := by
    linarith [congrArg (fun x : ℝ => b*x) ha,congrArg (fun x : ℝ => a*x) hb]
  have h' : ((a:ℝ)+b)*((Q n:ℝ)+1) = 4*Q n*(b*r+a*s) := by
    unfold Y at h
    linarith [congrArg (fun x : ℝ => 4*Q n*x) h,congrArg (fun x : ℝ => (a+b)*x) (qe n)]
  have eq : ((a:ℤ)+b)*((Q n:ℤ)+1) = 4*Q n*(b*r+a*s) := by exact_mod_cast h'
  let k := 4*((b:ℤ)*r+a*s) - (a+b)
  have hq : (0:ℤ) < Q n := by unfold Q;omega
  have hk : (Q n:ℤ)*k = a+b := by unfold k;linarith
  have hk' : k*((Q n:ℤ)+1) = 4*(b*r+a*s) := by
    apply mul_left_cancel₀ hq.ne'
    rw [← mul_assoc,hk];linarith
  have hq' : (Q n:ℤ)=360*n+1 := by unfold Q;push_cast;rfl
  rw [hq'] at hk'
  have hz : k*(360*(n:ℤ)+1+1) = 360*(n*k)+2*k := by ring
  rw [hz] at hk'
  refine ⟨k/2,?_⟩
  have eq2 : 2*(k/2) = k := by omega
  rw [mul_comm 2,mul_assoc,eq2,hk]

theorem build (hn : 0 < n) (v w : ℕ) (hv : fresh (C n) v) (hw : v < w) (D : Core)
    (hd : ∀ a, a ∈ D.speeds ↔ a ∈ (C n).speeds ∨ a = v ∨ a = w)
    (opt : IsOpt (f D) (Y n)) : Candidate n v w := by
  obtain ⟨hu,z,hz⟩ := opt
  obtain ⟨t,ht,ht',he⟩ := reduce D z
  have h := hz.trans he.le
  have good (a : ℕ) (ha : a ∈ D.speeds) := h.trans (f_le _ _ ha)
  have hC : Y n ≤ f (C n) t :=
    Finset.le_inf' _ _ (fun a ha => good a ((hd a).mpr (.inl ha)))
  obtain ⟨x,xl,xu,xt⟩ := xbounds hn ht ht' hC
  have ve (a : ℕ) (x : ℝ) : ((a:ℤ)-A n a*x)/4 = a*((1-E n*x)/4) := by
    unfold A;push_cast;ring
  refine ⟨hn,by exact_mod_cast hv.1,?_,by exact_mod_cast hw,?_,?_⟩
  · intro e
    exact hv.2 (memC.mpr (.inl (by exact_mod_cast e)))
  · intro q ql qu hv'
    rw [ve] at hv' ⊢
    by_contra! hw'
    apply (not_lt_of_ge (hu ((1-E n*q)/4)))
    apply (Finset.lt_inf'_iff _).mpr
    intro a ha
    rcases (hd a).mp ha with h'|rfl|rfl
    · exact (strict_x hn ql qu).trans_le (f_le _ _ h')
    · exact hv'
    · exact hw'
  obtain ⟨a,ha,r,hr⟩ := peak_side D hu h
  obtain ⟨b,hb,s,hs⟩ := peak_side D hu (show Y n ≤ f D (-t) by rwa [f_neg])
  obtain ⟨u,us⟩ := sum_multiple n a b r s hr hs
  have us' : 2*(Q n:ℝ)*u = a+b := by exact_mod_cast us
  have hpos : 0 < u := by
    by_contra! h'
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(Q n:ℤ) by omega) h'
    have := D.pos _ ha; omega
  have htq : (1-E n*x)/4 = t := by linarith
  have ab : a ≠ b := by
    intro e
    subst b
    have sum : 2*Y n = (r:ℝ)+s := by linarith
    have lt : (0:ℝ) < r+s ∧ (r:ℝ)+s < 1 := by
      unfold Y at sum
      constructor <;> linarith [ep n,es hn]
    have h' : (0:ℤ) < r+s ∧ r+s < 1 := by exact_mod_cast lt
    omega
  refine ⟨x,u,r-s,xl,xu,hpos,?_,?_,?_,?_⟩
  · push_cast
    have he' : (Q n:ℝ)*u*(1-E n*x) = 2*((r:ℝ)-s) := by
      rw [← xt]
      linarith [congrArg (fun a : ℝ => a*t) us']
    linarith [congrArg (fun a : ℝ => a*u*x) (qe n)]
  · rw [ve,htq]
    exact good _ ((hd v).mpr (.inr (.inl rfl)))
  · have ca : a ≤ B n ∨ a=v ∨ a=w := ((hd a).mp ha).imp_left (cle hn)
    have cb : b ≤ B n ∨ b=v ∨ b=w := ((hd b).mp hb).imp_left (cle hn)
    omega
  · intro xl' xu'
    have st : Y n < f (C n) t := htq ▸ strict_x hn xl' xu'
    have a' : a=v ∨ a=w := ((hd a).mp ha).resolve_left (by
      intro hh
      have h' := st.trans_le (f_le _ _ hh)
      rw [show (a:ℝ)*t = -(Y n)+r by linarith,d_shift,d_neg] at h'
      exact h'.not_ge ((d_le_abs _).trans (abs_of_nonneg (by unfold Y;linarith [ep n])).le))
    have b' : b=v ∨ b=w := ((hd b).mp hb).resolve_left (by
      intro hh
      have h' := st.trans_le (f_le _ _ hh)
      rw [show (b:ℝ)*t = Y n+((-s:ℤ):ℝ) by push_cast;linarith,d_shift] at h'
      exact h'.not_ge ((d_le_abs _).trans (abs_of_nonneg (by unfold Y;linarith [ep n])).le))
    refine ⟨by omega,?_⟩
    have v' := ve v x
    rw [htq] at v'
    rcases a' with e|e
    · subst a;refine ⟨r,.inr ?_⟩;unfold Y at hr;linarith
    · have : b=v := by omega
      subst b;refine ⟨-s,.inl ?_⟩;push_cast at *;unfold Y at hs;linarith

theorem candidate_of (hn : 0 < n) (h : Y n ∈ spectrum (C n) 2) : ∃ v w, Candidate n v w := by
  obtain ⟨v,hv,_,⟨t,ht⟩,hu⟩ := h
  let D := combine (C n) _ hv
  have opt : IsOpt (f D) (Y n) :=
    ⟨fun s => hu s _ ((combined _ _ hv _ _).mpr le_rfl),t,(combined _ _ hv _ _).mp ht⟩
  have hd (a : ℕ) : a ∈ D.speeds ↔ a ∈ (C n).speeds ∨ a=v 0 ∨ a=v 1 := by
    simp [D,combine,Fin.exists_fin_two,eq_comm]
  rcases lt_or_gt_of_ne (hv.1.ne (show (0:Fin 2) ≠ 1 by decide)) with h'|h'
  · exact ⟨_,_,build hn _ _ (hv.2 0) h' D hd opt⟩
  · exact ⟨_,_,build hn _ _ (hv.2 1) h' D (fun a => by rw [hd];tauto) opt⟩

end FixedCore.Quarter
