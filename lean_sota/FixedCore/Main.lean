import Upper
open Set Filter Topology
noncomputable section
namespace FixedCore
variable {r : ℕ}

theorem one_iff (C : Core) (y : ℝ) : One C y ↔ y ∈ spectrum C 1 := by
  have h (v : Fin 1 → ℕ) (t z : ℝ) : Good C (t • vec v) z ↔
      z ≤ min (f C t) (d (v 0*t)) := by
    simp only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one,le_min_iff]
    constructor
    · exact fun h => ⟨h.1,by simpa [mul_comm] using h.2 0⟩
    · exact fun h => ⟨h.1,fun i => by rw [Subsingleton.elim i 0,mul_comm]; exact h.2⟩
  constructor
  · rintro ⟨w,hw,hu,t,ht⟩
    let v := fun _ : Fin 1 => w
    exact ⟨v,⟨fun i j _ => Subsingleton.elim i j,fun _ => hw⟩,Submodule.mem_top,
      ⟨t,(h v t y).mpr ht⟩,fun s z hz => ((h v s z).mp hz).trans (hu s)⟩
  · rintro ⟨v,hv,_,⟨t,ht⟩,hu⟩
    exact ⟨v 0,hv.2 0,fun s => hu s _ ((h v s _).mpr le_rfl),t,(h v t y).mp ht⟩

theorem pad_limit (C : Core) {y : ℝ} (h : IsOpt (f C) y) (l : ℝ) (hl : l < y) :
    ∃ w : ℕ, fresh C w ∧ ∃ z : ℝ, IsOpt (fun t => min (f C t) (d (w*t))) z ∧ l < z ∧ z < y := by
  obtain ⟨t,ht⟩ := h.2
  let M := C.speeds.max' C.ne
  let N := (2*M).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have htend : Tendsto (fun n : ℕ => ((n*N:ℕ):ℝ)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hnear : Tendsto (fun n : ℕ => t+(1/2)/((n*N:ℕ):ℝ)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add (htend.const_div_atTop (1/2))
  have he := ((f_cont C).continuousAt.tendsto.comp hnear).eventually
    (eventually_gt_nhds (hl.trans_le ht))
  obtain ⟨n,hen,hn⟩ := (he.and (htend.eventually (eventually_gt_atTop (M:ℝ)))).exists
  let w := n*N
  have hw : M < w := by exact_mod_cast hn
  have hpos : 0 < w := by omega
  have hwf : fresh C w := ⟨hpos,fun hin => hw.not_ge (Finset.le_max' _ _ hin)⟩
  have kills (u : ℝ) (hu : y ≤ f C u) : ∃ j : ℤ, (w:ℝ)*u = (j:ℝ) := by
    obtain ⟨q,hq,hq',j,hj⟩ := peak_denom C h.1 hu
    have hqw : q ∣ w := dvd_mul_of_dvd_right (Nat.dvd_factorial hq hq') _
    obtain ⟨m,hm⟩ := hqw
    refine ⟨j*m,?_⟩
    rw [hm]
    push_cast
    rw [← hj]; ring
  obtain ⟨z,hz⟩ := exists_opt (g := fun u => min (f C u) (d (w*u)))
    ((f_cont C).min (d_cont.comp (continuous_const.mul continuous_id))) (by
      intro u
      dsimp
      rw [f_period C u, mul_add, mul_one]
      simpa using congrArg (min (f C u)) (d_shift (w*u) w))
  have hzlt : z < y := by
    by_contra! hzy
    obtain ⟨u,hu⟩ := hz.2
    obtain ⟨j,hj⟩ := kills u (hzy.trans (le_min_iff.mp hu).1)
    have hb := hzy.trans (le_min_iff.mp hu).2
    rw [hj] at hb
    have hp : 0 < y := by
      obtain ⟨s,e,he',hg⟩ := pos_time C (fun _ : Fin 0 => 1)
        ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
      exact he'.trans_le (hg.1.trans (h.1 _))
    simp [d_eq] at hb
    linarith
  refine ⟨w,hwf,z,hz,lt_of_lt_of_le ?_ (hz.1 (t+(1/2)/(w:ℝ))),hzlt⟩
  apply lt_min hen
  obtain ⟨j,hj⟩ := kills t ht
  have hnz : (w:ℝ) ≠ 0 := by positivity
  rw [mul_add,hj,mul_div_cancel₀ _ hnz,add_comm,d_shift]
  apply lt_of_lt_of_le (hl.trans_le (ht.trans (f_half C t)))
  exact d_lower le_rfl (by norm_num)

def combine (C : Core) (v : Fin r → ℕ) (hv : Valid C v) : Core where
  speeds := C.speeds ∪ Finset.univ.image v
  ne := C.ne.mono Finset.subset_union_left
  pos i hi := by
    rcases Finset.mem_union.mp hi with h|h
    · exact C.pos _ h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact (hv.2 j).1

theorem combined (C : Core) (v : Fin r → ℕ) (hv : Valid C v) (t z : ℝ) :
    Good C (t • vec v) z ↔ z ≤ f (combine C v hv) t := by
  simp [Good,vec,f,combine,Finset.le_inf'_iff,or_imp,forall_and,mul_comm]

theorem lower_step (C : Core) (r : ℕ) : spectrum C r ⊆ D (spectrum C (r+1)) := by
  rintro y ⟨v,hv,_,⟨t,ht⟩,hu⟩ l u hl hu'
  let U := combine C v hv
  have h : IsOpt (f U) y :=
    ⟨fun s => hu s _ ((combined C v hv s _).mpr le_rfl), t,(combined C v hv t _).mp ht⟩
  obtain ⟨w,hw,z,hz,hlz,hzy⟩ := pad_limit U h l hl
  have hnew : w ∉ range v := by
    rintro ⟨i,hi⟩
    exact hw.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
  let p : Fin (r+1) → ℕ := Fin.cons w v
  have hp : Valid C p := by
    refine ⟨Fin.cons_injective_iff.mpr ⟨hnew,hv.1⟩,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact ⟨hw.1,fun hi => hw.2 (Finset.mem_union_left _ hi)⟩
    | succ i => exact hv.2 i
  have hiff (s a : ℝ) : Good C (s • vec p) a ↔ a ≤ min (f U s) (d (w*s)) := by
    rw [le_min_iff,← combined C v hv]
    simp only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one,p,Fin.forall_fin_succ,
      Fin.cons_zero,Fin.cons_succ,mul_comm]
    tauto
  obtain ⟨s,hs⟩ := hz.2
  exact ⟨z,⟨p,hp,Submodule.mem_top,⟨s,(hiff s z).mpr hs⟩,
    fun b a ha => ((hiff b a).mp ha).trans (hz.1 b)⟩,ne_of_lt hzy,hlz,hzy.trans hu'⟩

theorem lower_all (C : Core) (n r : ℕ) : spectrum C r ⊆ deriv (spectrum C (r+n)) n := by
  induction n generalizing r with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [show r+n.succ = (r+1)+n by omega]
    exact (lower_step C r).trans (D_mono (ih (r+1)))

/-- All finite nonempty positive integer cores and every number of extra speeds. -/
theorem penultimate (C : Core) (n : ℕ) : deriv (spectrum C (n+1)) n = spectrum C 1 := by
  apply Set.Subset.antisymm
  · exact fun y h => (one_iff C y).mp (upper C n h)
  · simpa [add_comm] using lower_all C n 1

#print axioms G1
#print axioms penultimate
end FixedCore
