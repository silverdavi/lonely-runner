import Point
open Filter Set Topology
noncomputable section
namespace FixedCore.Example

def trio (v : ℕ) : Fin 3 → ℕ := ![v,v+2,5*v+55]

theorem valid_trio (v : ℕ) (hv : 12 < v) : Valid C (trio v) := by
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp [trio] at * <;> omega
  · intro i
    fin_cases i <;> simp [fresh,C,trio] <;> omega

theorem eq_trio {v : ℕ} (t z : ℝ) : Good C (t • vec (trio v)) z ↔
    z ≤ f C t ∧ z ≤ d (v*t) ∧ z ≤ d ((v+2)*t) ∧ z ≤ d ((5*v+55)*t) := by
  simp [Good,vec,trio,Fin.forall_fin_succ,mul_comm]

theorem val_trio (v : ℕ) (hv : 12 < v) :
    ∃ z ∈ spectrum C 3, z < Y ∧ ∀ t a : ℝ, Good C (t • vec (trio v)) a → a ≤ z := by
  let V := combine C _ (valid_trio v hv)
  obtain ⟨z,hu,t,ht⟩ := exists_opt (f_cont V) (f_period V)
  have up : ∀ s a : ℝ, Good C (s • vec (trio v)) a → a ≤ z :=
    fun s a ha => ((combined C _ (valid_trio v hv) s a).mp ha).trans (hu _)
  have good := (combined C _ (valid_trio v hv) t z).mpr ht
  refine ⟨z,⟨_,valid_trio v hv,Submodule.mem_top,⟨t,good⟩,up⟩,?_,up⟩
  by_contra! h
  obtain ⟨h0,h1,h2,h3⟩ := (eq_trio t Y).mp (good.mono h)
  exact triple_forbidden v t h0 h1 h2 h3

theorem limit : Y ∈ D (spectrum C 3) := by
  intro l u hl hu
  let X (n : ℕ) : ℝ := 20 + 31 / (51*(n:ℝ))
  have hx : Tendsto X atTop (𝓝 20) := by
    have h : Tendsto (fun n : ℕ => 51*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    simpa [X] using (tendsto_const_nhds (x := (20:ℝ))).add (h.const_div_atTop 31)
  have h0 : ∀ᶠ n in atTop, X n ∈ Ioo L R :=
    hx.eventually (Ioo_mem_nhds (by norm_num [L]) (by norm_num [R]))
  have h1 : ∀ᶠ n in atTop, l < d ((31+2*X n)/102) := by
    have hc : Continuous (fun x : ℝ => d ((31+2*x)/102)) := by apply d_cont.comp; fun_prop
    apply (hc.continuousAt.tendsto.comp hx).eventually
    apply eventually_gt_nhds
    apply hl.trans_le
    exact (hit_iff _).mpr ⟨0,by norm_num⟩
  have h2 : ∀ᶠ n in atTop, l < d ((155+55*X n)/102) := by
    have hc : Continuous (fun x : ℝ => d ((155+55*x)/102)) := by apply d_cont.comp; fun_prop
    apply (hc.continuousAt.tendsto.comp hx).eventually
    apply eventually_gt_nhds
    apply hl.trans_le
    exact (hit_iff _).mpr ⟨12,by norm_num⟩
  obtain ⟨n,⟨hxl,hxu⟩,hn1,hn2,hn⟩ := (h0.and (h1.and (h2.and (eventually_gt_atTop 0)))).exists
  let v := 51*n
  obtain ⟨z,hz,hzy,hup⟩ := val_trio v (by unfold v; omega)
  have he : (v:ℝ)*X n = 102*(10*n:ℤ)+31 := by
    unfold X v
    push_cast
    field_simp
    ring
  let t := X n / 102
  have ea : (v:ℝ)*t = 31/102 + ((10*n:ℤ):ℝ) := by unfold t; linarith
  have eb : ((v:ℝ)+2)*t = (31+2*X n)/102 + ((10*n:ℤ):ℝ) := by unfold t; linarith
  have ec : (5*(v:ℝ)+55)*t = (155+55*X n)/102 + ((50*n:ℤ):ℝ) := by
    unfold t; push_cast at *; linarith
  have c0 := core_interior hxl hxu
  have c1 : l < d (v*t) := by
    rw [ea,d_shift]; exact hl.trans_le ((hit_iff 31).mpr ⟨0,by norm_num⟩)
  have c2 : l < d ((v+2)*t) := by rw [eb,d_shift]; exact hn1
  have c3 : l < d ((5*v+55)*t) := by rw [ec,d_shift]; exact hn2
  let a := min (f C t) (min (d (v*t)) (min (d ((v+2)*t)) (d ((5*v+55)*t))))
  have ha : l < a := lt_min (hl.trans c0) (lt_min c1 (lt_min c2 c3))
  have hg : Good C (t • vec (trio v)) a := by
    rw [eq_trio]
    simp only [← le_min_iff]
    exact le_rfl
  exact ⟨z,hz,ne_of_lt hzy,ha.trans_le (hup t a hg),hzy.trans hu⟩
#print axioms limit
end FixedCore.Example
