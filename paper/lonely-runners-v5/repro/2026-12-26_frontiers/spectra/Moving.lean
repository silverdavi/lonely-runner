import Earlier
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

theorem eighth (C : Core) (r : ℕ) (hr : 3 ≤ r) :
    deriv (spectrum C r) (r-3) ∩ Iic (1/8) = spectrum C 3 ∩ Iic (1/8) := by
  ext y
  have eq (h : y ≤ 1/8) : y ∈ deriv (spectrum C r) (r-3) ↔ y ∈ spectrum C 3 := by
    have e : r-(r-3) = 3 := by omega
    have a := Window.low_iff C (r:=r) (j:=r-3) (by omega) (y:=y)
      (by rw [e];norm_num;exact h)
    rwa [e] at a
  exact ⟨fun h => ⟨(eq h.2).mp h.1,h.2⟩,fun h => ⟨(eq h.2).mpr h.1,h.2⟩⟩

theorem gap_slope {K H z : ℤ} {T η Δ : ℝ}
    (large : ∀ a : ℤ, 0 < a → a ≤ 8 → ∀ j : ℤ, (a:ℝ)*T ≠ j)
    (hs : K < 0) (hh : H ≤ 4) (hp : 0 < η) (hd : η ≤ Δ)
    (hit : K*T = H*(1/2-T)+z) (room : 0 ≤ K*Δ+H*η) :
    K= -H ∧ H%2=0 ∧ Δ=η := by
  have hs' : (K:ℝ) < 0 := by exact_mod_cast hs
  have hb : (0:ℝ) ≤ (K:ℝ)+H := by
    apply nonneg_of_mul_nonneg_left _ hp
    linarith [mul_le_mul_of_nonpos_left hd hs'.le]
  have h' : (0:ℤ) ≤ K+H := by exact_mod_cast hb
  have ke : K= -H := by
    by_contra hn
    apply large (2*(K+H)) (by omega) (by omega) (H+2*z)
    push_cast;linarith
  rw [ke,Int.cast_neg] at hit
  have he : (H:ℝ) = -(2*z) := by linarith
  have e : H= -(2*z) := by exact_mod_cast he
  refine ⟨ke,by omega,le_antisymm ?_ hd⟩
  by_contra! h
  have h1 : (K:ℝ)= -H := by exact_mod_cast ke
  linarith [mul_lt_mul_of_neg_left h hs',congrArg (fun x : ℝ => x*η) h1]

structure Shape (C : Core) (M : ℕ) (y T : ℝ) : Prop where
  mp : 0 < M
  yp : 0 < y
  rat : ∃ q : ℕ, 0 < q ∧ ∃ j : ℤ, q*T = (j:ℝ)
  core : y ≤ f C T
  weak : ∃ u : ℝ, y ≤ d u ∧ y ≤ d (u+4*M*T) ∧
      y ≤ d (2*u-3*M*T) ∧ y ≤ d (2*u-(3*M-2)*T)
  cover : ∀ s, y ≤ f C s → ∃ t : ℝ, (t=s ∨ t= -s) ∧
    ∃ (r X Z : ℝ) (i j k : ℤ), 4*M*t=1/2+r+i ∧ 3*M*t=X+j ∧ (3*M-2)*t=Z+k ∧
      X < 3*y-r - |r| ∧ 1-3*y-r + |r| < Z ∧ Z-X ≤ 2*y ∧
      (Z-X=2*y → ∃ l : ℤ, t=T+l)

variable {C : Core} {M : ℕ} {y T : ℝ}

theorem collapse {u a x z r : ℝ} {i j k : ℤ}
    (hi : a=1/2+r+i) (hx : x < 3*y-r - |r|) (hz : 1-3*y-r + |r| < z)
    (h1 : y ≤ d u) (h2 : y ≤ d (u+a))
    (h3 : y ≤ d (2*u-(x+j))) (h4 : y ≤ d (2*u-(z+k))) : 2*y ≤ z-x := by
  let v := Int.fract u
  let b := ⌊u⌋
  have he : u=v+b := by unfold v b Int.fract;ring
  rw [d_fract,le_min_iff] at h1
  change y ≤ v ∧ y ≤ 1-v at h1
  rw [show u+a=(v-1/2+r)+((b+1+i:ℤ):ℝ) by push_cast;linarith,d_shift] at h2
  have hd := h2.trans (d_le_abs _)
  obtain ⟨w,s,hw,wl,wu⟩ : ∃ (w : ℝ) (s : ℤ), w=2*u-s ∧
      2*y-r - |r| ≤ w ∧ w ≤ 1-2*y-r + |r| := by
    rcases le_total 0 (v-1/2+r) with h|h
    · rw [abs_of_nonneg h] at hd
      exact ⟨2*v-1,2*b+1,by push_cast;linarith,by linarith [le_abs_self r],
        by linarith [le_abs_self r]⟩
    · rw [abs_of_nonpos h] at hd
      exact ⟨2*v,2*b,by push_cast;linarith,by linarith [neg_le_abs r],
        by linarith [neg_le_abs r]⟩
  rw [show 2*u-(x+j)=(w-x)+((s-j:ℤ):ℝ) by push_cast;linarith,d_shift] at h3
  rw [show 2*u-(z+k)=(w-z)+((s-k:ℤ):ℝ) by push_cast;linarith,d_shift] at h4
  have f1 := h3.trans (d_le_abs _)
  have f2 := h4.trans (d_le_abs _)
  have ax : y ≤ w-x := by
    rcases le_total 0 (w-x) with h|h
    · rwa [abs_of_nonneg h] at f1
    · rw [abs_of_nonpos h] at f1;linarith
  rcases le_total 0 (w-z) with h|h
  · rw [abs_of_nonneg h] at f2;linarith
  · rw [abs_of_nonpos h] at f2;linarith


def quad (M N : ℕ) : Fin 4 → ℕ := ![N,N+4*M,2*N-3*M,2*N+2-3*M]

theorem quad_valid (g : Shape C M y T) {N : ℕ} (b : C.speeds.max' C.ne + 7*M < N) :
    Valid C (quad M N) := by
  have hm := g.mp
  constructor
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp [quad] at eq ⊢ <;> omega
  · intro i
    have hl : N ≤ quad M N i := by fin_cases i <;> simp [quad] <;> omega
    have h : C.speeds.max' C.ne < quad M N i := by omega
    exact ⟨by omega,fun hn => h.not_ge (Finset.le_max' _ _ hn)⟩

theorem quad_good {N : ℕ} (b : 7*M < N) (s z : ℝ) :
    Good C (s • vec (quad M N)) z ↔ z ≤ f C s ∧ z ≤ d (N*s) ∧
      z ≤ d (N*s+4*M*s) ∧ z ≤ d (2*(N*s)-3*M*s) ∧ z ≤ d (2*(N*s)-(3*M-2)*s) := by
  simp only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one,quad,Fin.forall_fin_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  rw [Nat.cast_sub (by omega : 3*M ≤ 2*N),Nat.cast_sub (by omega : 3*M ≤ 2*N+2)]
  push_cast
  ring_nf
  simp

theorem quad_forbidden (g : Shape C M y T) {N : ℕ} (b : 7*M < N) (s : ℝ)
    (h : Good C (s • vec (quad M N)) y) {m : ℤ} (hh : N*T=(m:ℝ)) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := (quad_good b s _).mp h
  obtain ⟨t,ht,r,X,Z,i,j,k,hi,hj,hk,hx,hz,hb,he⟩ := g.cover s h0
  have good : Good C (t • vec (quad M N)) y := by
    rcases ht with rfl|rfl
    · exact h
    simpa only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one,neg_mul,f_neg,d_neg] using h
  obtain ⟨_,t1,t2,t3,t4⟩ := (quad_good b t _).mp good
  rw [hj] at t3
  rw [hk] at t4
  have hi' := collapse hi hx hz t1 t2 t3 t4
  obtain ⟨l,hl⟩ := he (le_antisymm hb hi')
  rw [show N*t=0+((m+N*l:ℤ):ℝ) by rw [hl];push_cast;linarith,d_shift] at t1
  simp [d] at t1
  exact g.yp.not_ge t1

theorem quad_value (g : Shape C M y T) {N : ℕ} (b : C.speeds.max' C.ne + 7*M < N)
    {m : ℤ} (hh : N*T=(m:ℝ)) :
    ∃ z ∈ spectrum C 4, z < y ∧ ∀ s w : ℝ, Good C (s • vec (quad M N)) w → w ≤ z := by
  have hv := quad_valid g b
  let D := combine C _ hv
  obtain ⟨z,hu,t,ht⟩ := exists_opt (f_cont D) (f_period D)
  have up : ∀ s w : ℝ, Good C (s • vec (quad M N)) w → w ≤ z :=
    fun s w h => ((combined _ _ hv s w).mp h).trans (hu _)
  have good := (combined _ _ hv t z).mpr ht
  refine ⟨z,⟨_,hv,Submodule.mem_top,⟨t,good⟩,up⟩,?_,up⟩
  by_contra! h
  exact quad_forbidden g (by omega) t (good.mono h) hh

theorem quad_limit (g : Shape C M y T) : y ∈ D (spectrum C 4) := by
  intro l r hl hr
  obtain ⟨q,qp,j,hq⟩ := g.rat
  obtain ⟨u,h1,h2,h3,h4⟩ := g.weak
  let X (n : ℕ) := T+u/(q*(n:ℝ))
  have hx : Tendsto X atTop (𝓝 T) := by
    have h : Tendsto (fun n : ℕ => q*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast qp)
    simpa [X] using (tendsto_const_nhds (x:=T)).add (h.const_div_atTop u)
  have close (p : ℝ → ℝ) (c : Continuous p) (h : y ≤ p T) :
      ∀ᶠ n in atTop, l < p (X n) :=
    (c.continuousAt.tendsto.comp hx).eventually (eventually_gt_nhds (hl.trans_le h))
  have e0 := close _ (f_cont C) g.core
  have e2 := close (fun s => d (u+4*M*s)) (by apply d_cont.comp;fun_prop) h2
  have e3 := close (fun s => d (2*u-3*M*s)) (by apply d_cont.comp;fun_prop) h3
  have e4 := close (fun s => d (2*u-(3*M-2)*s)) (by apply d_cont.comp;fun_prop) h4
  obtain ⟨n,k0,k2,k3,k4,hn⟩ := (e0.and (e2.and (e3.and (e4.and
    (eventually_gt_atTop (C.speeds.max' C.ne + 7*M)))))).exists
  let N := q*n
  have hv : C.speeds.max' C.ne + 7*M < N := hn.trans_le (Nat.le_mul_of_pos_left n qp)
  have he : N*T=((j*n:ℤ):ℝ) := by
    unfold N;push_cast;linarith [congrArg (fun s : ℝ => s*n) hq]
  obtain ⟨z,hz,hzy,hup⟩ := quad_value g hv he
  let s := X n
  have hs : N*s = u+((j*n:ℤ):ℝ) := by
    have hp : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    change (N:ℝ)*(T+u/(q*(n:ℝ)))=_
    rw [show (q:ℝ)*(n:ℝ)=N by unfold N;push_cast;rfl,mul_add,mul_div_cancel₀ _ hp,he,add_comm]
  let w := min (f C s) (min (d u) (min (d (u+4*M*s))
    (min (d (2*u-3*M*s)) (d (2*u-(3*M-2)*s)))))
  have hw : l < w := lt_min k0 (lt_min (hl.trans_le h1) (lt_min k2 (lt_min k3 k4)))
  have good : Good C (s • vec (quad M N)) w := by
    rw [quad_good (by omega)]
    rw [show (N:ℝ)*s+4*M*s=(u+4*M*s)+((j*n:ℤ):ℝ) by linarith,d_shift,
      show 2*((N:ℝ)*s)-3*M*s=(2*u-3*M*s)+((2*(j*n):ℤ):ℝ) by push_cast at hs ⊢;linarith,
      d_shift,show 2*((N:ℝ)*s)-(3*M-2)*s=(2*u-(3*M-2)*s)+((2*(j*n):ℤ):ℝ) by
        push_cast at hs ⊢;linarith,d_shift,hs,d_shift]
    simp only [← le_min_iff]
    exact le_rfl
  exact ⟨z,hz,hzy.ne,hw.trans_le (hup s w good),hzy.trans hr⟩

theorem moving (g : Shape C M y T) (r : ℕ) (hr : 4 ≤ r) :
    y ∈ deriv (spectrum C r) (r-3) := by
  rw [show r-3=r-4+1 by omega,deriv]
  have h : spectrum C 4 ⊆ deriv (spectrum C r) (r-4) := by
    simpa only [Nat.add_sub_of_le hr] using lower_all C (r-4) 4
  exact D_mono h (quad_limit g)

#print axioms eighth
#print axioms moving
#print axioms gap_slope
end FixedCore.Third
