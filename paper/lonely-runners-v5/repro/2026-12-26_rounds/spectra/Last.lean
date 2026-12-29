import Optimum
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


theorem pair_step {x z : ℝ} (hy : 0 < y) (hy' : y < 1/4) (hx : y ≤ d x) (hz : y ≤ d z)
    (A B U W : ℝ) (hU : U ≠ 0) :
    ∃ s r : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ),
      (y < d (x+e*(A*s+U*r)) ∧ y < d (z+e*(B*s+W*r))) ∨
      (0 < s ∧ y ≤ d (x+e*(A*s+U*r)) ∧ y ≤ d (z+e*(B*s+W*r))) := by
  by_cases h : A*W-B*U=0
  · refine ⟨1,-A/U,Eventually.of_forall (fun e => .inr ?_)⟩
    rw [show A*1+U*(-A/U)=0 by field_simp;ring,show B*1+W*(-A/U)=0 by field_simp;linarith]
    simpa using And.intro (show (0:ℝ) < 1 by norm_num) (And.intro hx hz)
  obtain ⟨u,hu⟩ := upward hy hy' hx
  obtain ⟨v,hv⟩ := upward hy hy' hz
  have inv : A*W-B*U ≠ 0 := h
  let s := (W*u-U*v)/(A*W-B*U)
  let r := (A*v-B*u)/(A*W-B*U)
  refine ⟨s,r,(hu.and hv).mono (fun e he => .inl ?_)⟩
  rw [show A*s+U*r=u by unfold s r;rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff inv];ring,show B*s+W*r=v by unfold s r;rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff inv];ring]
  exact he

theorem slack_attack {x z w : ℝ} (hy : 0 < y) (hy' : y < 1/4) (ht : t < 1) (hf : y < f D t)
    (hx : y ≤ d x) (hz : y ≤ d z) (hw : y < d w)
    (A B C U W L : ℝ) (hU : U ≠ 0) :
    ∃ s r : ℝ, y < f D (t+s) ∧ t+s < 1 ∧ y < d (w+(C*s+L*r)) ∧
      ((y < d (x+(A*s+U*r)) ∧ y < d (z+(B*s+W*r))) ∨
      (0 < s ∧ y ≤ d (x+(A*s+U*r)) ∧ y ≤ d (z+(B*s+W*r)))) := by
  obtain ⟨s,r,he⟩ := pair_step hy hy' hx hz A B U W hU
  have c : Continuous fun e : ℝ => t+e*s := by fun_prop
  have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), y < f D (t+e*s) ∧ t+e*s < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (((f_cont D).comp c).continuousAt.tendsto.eventually
      (eventually_gt_nhds (by simpa using hf))).and
        (c.continuousAt.tendsto.eventually (eventually_lt_nhds (by simpa using ht)))
  obtain ⟨e,hh,hg,⟨hc,ht'⟩,ep⟩ := (he.and ((strict_near hw (C*s+L*r)).and (ev.and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)))).exists
  refine ⟨e*s,e*r,hc,ht',?_,?_⟩
  · rw [show C*(e*s)+L*(e*r)=e*(C*s+L*r) by ring];exact hg
  rw [show A*(e*s)+U*(e*r)=e*(A*s+U*r) by ring,show B*(e*s)+W*(e*r)=e*(B*s+W*r) by ring]
  exact hh.imp_right (fun h => ⟨mul_pos ep h.1,h.2⟩)

theorem Triple.core_tight (g : Triple D y a b m) (hy : 0 < y) (hy' : y < 1/4)
    (ht : t < 1) (feas : Feasible D a b m y t u)
    (last : ∀ s v : ℝ, s ≤ 1 → Feasible D a b m y s v → s ≤ t) : f D t = y := by
  apply le_antisymm _ feas.1
  by_contra! hf
  have bad (s r : ℝ) (hs : y < f D (t+s)) (ht' : t+s < 1)
      (h1 : y ≤ d (u+r)) (h2 : y ≤ d ((u+a*t)+(a*s+1*r)))
      (h3 : y ≤ d ((m*u+b*t)+(b*s+m*r)))
      (imp : 0 < s ∨ (y < d (u+r) ∧ y < d ((u+a*t)+(a*s+1*r)) ∧
        y < d ((m*u+b*t)+(b*s+m*r)))) : False := by
    rw [show (u+a*t)+(a*s+1*r)=u+r+a*(t+s) by ring,
      show (m*u+b*t)+(b*s+m*r)=m*(u+r)+b*(t+s) by ring] at imp
    rw [show (u+a*t)+(a*s+1*r)=u+r+a*(t+s) by ring] at h2
    rw [show (m*u+b*t)+(b*s+m*r)=m*(u+r)+b*(t+s) by ring] at h3
    rcases imp with h|⟨q1,q2,q3⟩
    · have := last _ _ ht'.le ⟨hs.le,h1,h2,h3⟩;linarith
    exact q3.not_ge (g.closed _ _ hs q1 q2)
  obtain ⟨_,h1,h2,h3⟩ := feas
  rcases h3.eq_or_lt with e3|g3
  case inr =>
    obtain ⟨s,r,q,z,h3',hh⟩ := slack_attack hy hy' ht hf h1 h2 g3 0 a b 1 1 m one_ne_zero
    simp only [zero_mul,one_mul,zero_add] at hh
    rcases hh with ⟨u1,u2⟩|⟨v,u1,u2⟩
    · apply bad s r q z u1.le _ h3'.le
      · exact .inr ⟨u1,by simpa using u2,h3'⟩
      · simpa using u2.le
    exact bad s r q z u1 (by simpa using u2) h3'.le (.inl v)
  rcases h2.eq_or_lt with e2|g2
  case inr =>
    obtain ⟨s,r,q,z,h2',hh⟩ := slack_attack hy hy' ht hf h1 h3 g2 0 b a 1 m 1 one_ne_zero
    simp only [zero_mul,one_mul,zero_add] at hh
    rcases hh with ⟨u1,u3⟩|⟨v,u1,u3⟩
    · exact bad s r q z u1.le h2'.le u3.le (.inr ⟨u1,h2',u3⟩)
    exact bad s r q z u1 h2'.le u3 (.inl v)
  rcases h1.eq_or_lt with e1|g1
  case inr =>
    obtain ⟨s,r,q,z,h1',hh⟩ := slack_attack hy hy' ht hf h2 h3 g1 a b 0 1 m 1 one_ne_zero
    simp only [zero_mul,one_mul,zero_add] at h1'
    rcases hh with ⟨u2,u3⟩|⟨v,u2,u3⟩
    · exact bad s r q z h1'.le u2.le u3.le (.inr ⟨h1',u2,u3⟩)
    exact bad s r q z h1'.le u2 u3 (.inl v)
  let w := u+1/2
  have a1 : y < d w := by unfold w;rw [add_comm,d_flip];linarith
  have a2 : y < d (w+a*t) := by rw [show w+a*t=1/2+(u+a*t) by unfold w;ring,d_flip];linarith
  have a3 : y ≤ d (m*w+b*t) := by
    unfold w;rw [add_comm _ (b*t)]
    rcases (show m%2=0 ∨ m%2=1 by omega) with h|h
    · rw [even_step h,add_comm];exact h3
    · rw [odd_step h,add_comm];linarith
  obtain ⟨v,hv⟩ := upward hy hy' a3
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := g.mp;omega)
  obtain ⟨e,b1,b2,b3⟩ := ((strict_near a1 (v/m)).and ((strict_near a2 (v/m)).and hv)).exists
  apply b3.not_ge
  rw [show m*w+b*t+e*v=m*(w+e*(v/m))+b*t by field_simp;ring]
  exact g.closed _ _ hf b1 (by rw [show w+e*(v/m)+a*t=w+a*t+e*(v/m) by ring];exact b2)

end FixedCore.Quarter
