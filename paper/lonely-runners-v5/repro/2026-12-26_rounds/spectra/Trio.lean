import Core
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

variable {n : ℕ}

theorem reduce (D : Core) (t : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1/2 ∧ f D t = f D x := by
  let u := t - round t
  refine ⟨|u|, abs_nonneg _,abs_sub_round t, Finset.inf'_congr _ rfl ?_⟩
  intro k _
  have he : (k:ℝ)*t = k*u + ((k*round t : ℤ):ℝ) := by unfold u; push_cast; ring
  rw [he, d_shift]
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,d_neg]

theorem qt (n : ℕ) : (Q n:ℝ)*T n = 90*n := by
  unfold T
  have q : (Q n:ℝ) = 360*n+1 := by unfold Q;push_cast;rfl
  linarith [qe n]

theorem no_t {v j : ℤ} (n : ℕ) (h : v*T n = Y n + j) : False := by
  have he : (2:ℝ)*v*(90*n) = 180*n+1 + 2*Q n*j := by
    rw [← qt]
    have h1 := congrArg (fun a : ℝ => 2*Q n*a) h
    have q : (Q n:ℝ) = 360*n+1 := by unfold Q;push_cast;rfl
    unfold Y at h1
    unfold T at h1 ⊢
    linarith [qe n]
  have hh : 2*v*(90*n) = 180*(n:ℤ)+1 + 2*Q n*j := by exact_mod_cast he
  rw [mul_assoc,mul_assoc 2 (Q n:ℤ)] at hh
  omega

theorem impossible (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hc : Y n ≤ f (C n) t)
    (v : ℕ) (h1 : Y n ≤ d (v*t)) (h2 : Y n ≤ d ((v+2)*t))
    (h3 : Y n ≤ d ((3*v+Q n+2)*t)) : False := by
  obtain ⟨hl,hu⟩ := region hn ht ht' hc
  let u := Int.fract (v*t)
  let j := ⌊(v:ℝ)*t⌋
  have huj : v*t = u + (j:ℝ) := by unfold u j Int.fract;ring
  rw [d_fract,le_min_iff] at h1
  change Y n ≤ u ∧ Y n ≤ 1-u at h1
  rw [show ((v:ℝ)+2)*t=u+2*t+j by linarith,d_shift] at h2
  have he := ep n
  unfold Y at h1 h2
  have hb := band h2 (k:=0) (by norm_num;linarith) (by norm_num;linarith)
  norm_num at hb
  have lt : t < T n := by
    by_contra! h
    apply no_t (v:=(v:ℤ)) (j:=j) n
    unfold T Y at *
    push_cast;rw [show (1-E n)/4 = t by linarith];linarith
  let z := Y n+3*(u-Y n)-(Q n+2)*(T n-t)
  have eq : (3*(v:ℝ)+Q n+2)*t = z + ((3*j+90*n+1:ℤ):ℝ) := by
    unfold z
    push_cast
    have e : 2*T n=1-2*Y n := by unfold T Y;ring
    linarith [qt n]
  rw [eq,d_shift] at h3
  have hlow : -Y n < z := by
    unfold z T Y
    linarith [qe n,congrArg (fun a : ℝ => a*(1-4*t)) (qb n)]
  have hup : z < Y n := by
    have f' := mul_pos (show (0:ℝ) < Q n+2-6 by linarith [qge hn]) (sub_pos.mpr lt)
    unfold z Y T at *
    linarith
  exact (not_le.mpr (abs_lt.mpr ⟨hlow,hup⟩)) (h3.trans (d_le_abs _))

def trio (n v : ℕ) : Fin 3 → ℕ := ![v,v+2,3*v+Q n+2]

theorem valid_trio (hn : 0 < n) (v : ℕ) (hv : B n < v) : Valid (C n) (trio n v) := by
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp [trio] at * <;> omega
  · intro i
    have h : B n < trio n v i := by fin_cases i <;> simp [trio] <;> omega
    exact ⟨by omega,fun a => h.not_ge (cle hn a)⟩

theorem eq_trio {v : ℕ} (t z : ℝ) : Good (C n) (t • vec (trio n v)) z ↔
    z ≤ f (C n) t ∧ z ≤ d (v*t) ∧ z ≤ d ((v+2)*t) ∧ z ≤ d ((3*v+Q n+2)*t) := by
  simp [Good,vec,trio,Fin.forall_fin_succ,mul_comm]

theorem val_trio (hn : 0 < n) (v : ℕ) (hv : B n < v) :
    ∃ z ∈ spectrum (C n) 3, z < Y n ∧ ∀ t a : ℝ, Good (C n) (t • vec (trio n v)) a → a ≤ z := by
  let V := combine (C n) _ (valid_trio hn v hv)
  obtain ⟨z,hu,t,ht⟩ := exists_opt (f_cont V) (f_period V)
  have up : ∀ s a : ℝ, Good (C n) (s • vec (trio n v)) a → a ≤ z :=
    fun s a ha => ((combined _ _ _ s a).mp ha).trans (hu _)
  have good := (combined (C n) _ (valid_trio hn v hv) t z).mpr ht
  refine ⟨z,⟨_,valid_trio hn v hv,Submodule.mem_top,⟨t,good⟩,up⟩,?_,up⟩
  by_contra! h
  obtain ⟨x,hx,hx',eq⟩ := reduce V t
  obtain ⟨h0,h1,h2,h3⟩ := (eq_trio x _).mp
    ((combined (C n) _ (valid_trio hn v hv) x _).mpr (h.trans (ht.trans eq.le)))
  exact impossible hn hx hx' h0 v h1 h2 h3


theorem limit (hn : 0 < n) : Y n ∈ D (spectrum (C n) 3) := by
  intro l u hl hu
  let X (m : ℕ) : ℝ := T n + Y n / (Q n*(m:ℝ))
  have hx : Tendsto X atTop (𝓝 (T n)) := by
    have h : Tendsto (fun m : ℕ => Q n*(m:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (qpos n)
    simpa [X] using (tendsto_const_nhds (x:=T n)).add (h.const_div_atTop (Y n))
  have hy : 0 < Y n ∧ Y n < 1/2 := by unfold Y;constructor <;> linarith [ep n,es hn]
  have h0 : ∀ᶠ m in atTop, l < f (C n) (X m) := by
    apply ((f_cont _).continuousAt.tendsto.comp hx).eventually
    apply eventually_gt_nhds
    exact hl.trans (by simpa [T] using strict_x hn (x:=1) (by norm_num) (by linarith [(hbounds hn).1]))
  have h1 : ∀ᶠ m in atTop, l < d (Y n+2*X m) := by
    have hc : Continuous (fun x : ℝ => d (Y n+2*x)) := by apply d_cont.comp;fun_prop
    apply (hc.continuousAt.tendsto.comp hx).eventually
    apply eventually_gt_nhds
    exact hl.trans_le (d_lower (by unfold T;linarith [es hn]) (by unfold Y T;linarith))
  have h2 : ∀ᶠ m in atTop, l < d (3*Y n+(Q n+2)*X m) := by
    have hc : Continuous (fun x : ℝ => d (3*Y n+(Q n+2)*x)) := by apply d_cont.comp;fun_prop
    apply (hc.continuousAt.tendsto.comp hx).eventually
    apply eventually_gt_nhds
    rw [show 3*Y n+(Q n+2)*T n=Y n+((90*n+1:ℤ):ℝ) by
          push_cast;have g : 2*Y n + 2*T n = 1 := by unfold Y T;ring
          linarith [qt n],d_shift]
    exact hl.trans_le (d_lower le_rfl (by linarith))
  obtain ⟨m,hm0,hm1,hm2,hm⟩ := (h0.and (h1.and (h2.and (eventually_gt_atTop (B n))))).exists
  let v := Q n*m
  obtain ⟨z,hz,hzy,hup⟩ := val_trio hn v (hm.trans_le (Nat.le_mul_of_pos_left m (by unfold Q;omega)))
  let t := X m
  have ea : (v:ℝ)*t = Y n+((90*n*m:ℤ):ℝ) := by
    have hmp : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    unfold t X v;push_cast
    rw [mul_add,mul_div_cancel₀ _ (mul_ne_zero (qpos n).ne' hmp)]
    linarith [congrArg (fun x : ℝ => x*m) (qt n)]
  have eb : ((v:ℝ)+2)*t = Y n+2*t+((90*n*m:ℤ):ℝ) := by linarith
  have ec : (3*(v:ℝ)+Q n+2)*t = 3*Y n+(Q n+2)*t+((3*(90*n*m):ℤ):ℝ) := by
    push_cast at ea ⊢;linarith
  have c1 : l < d (v*t) := by rw [ea,d_shift];exact hl.trans_le (d_lower le_rfl (by linarith))
  have c2 : l < d ((v+2)*t) := by rw [eb,d_shift];exact hm1
  have c3 : l < d ((3*v+Q n+2)*t) := by rw [ec,d_shift];exact hm2
  let a := min (f (C n) t) (min (d (v*t)) (min (d ((v+2)*t)) (d ((3*v+Q n+2)*t))))
  have ha : l < a := lt_min hm0 (lt_min c1 (lt_min c2 c3))
  have hg : Good (C n) (t • vec (trio n v)) a := by
    rw [eq_trio]
    simp only [← le_min_iff]
    exact le_rfl
  exact ⟨z,hz,ne_of_lt hzy,ha.trans_le (hup t a hg),hzy.trans hu⟩

#print axioms limit
end FixedCore.Quarter
