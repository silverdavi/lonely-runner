import SliceRank
import Free
open Module Set Filter Topology
noncomputable section
namespace FixedCore.Window
variable {r j : ℕ} {C : Core} {V : Sub r} {y : ℝ}

theorem spectrum_step (C : Core) (r : ℕ) : spectrum C r ⊆ spectrum C (r+1) := by
  rintro y ⟨v,hv,_,⟨t,ht⟩,hu⟩
  let U := combine C v hv
  have h : IsOpt (f U) y :=
    ⟨fun s => hu s _ ((combined C v hv s _).mpr le_rfl), t,(combined C v hv t _).mp ht⟩
  obtain ⟨w,hw,hz⟩ := pad U h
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
  exact ⟨p,hp,Submodule.mem_top,⟨s,(hiff s y).mpr hs⟩,
    fun b a ha => ((hiff b a).mp ha).trans (hz.1 b)⟩

theorem spectrum_mono (C : Core) {a b : ℕ} (h : a ≤ b) : spectrum C a ⊆ spectrum C b := by
  induction b, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact ih.trans (spectrum_step C n)

theorem blocked (h : ∀ x ∈ V, ∀ z : ℝ, Good C x z → z ≤ y) :
    ¬∃ x ∈ V, Clean C y Finset.univ x := by
  rintro ⟨x,hx,hc⟩
  have he : ∀ᶠ z in 𝓝 y, ∀ i : Fin r, z < d (x (some i)) :=
    eventually_all.mpr fun i => eventually_lt_nhds (hc.2 i (Finset.mem_univ i))
  obtain ⟨z,hz,hf,hi⟩ := ((show ∀ᶠ z in 𝓝[>] y, y < z from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hc.1).and he).filter_mono nhdsWithin_le_nhds)).exists
  exact hz.not_ge (h x hx z ⟨hf.le,fun i => (hi i).le⟩)

/-- A minimal obstruction forces every time-preserving movement
on its coordinates to change more than n of them at once. -/
def Distance (V : Sub r) (T : Finset (Fin r)) (n : ℕ) :=
  ∀ p ∈ V, p none = 0 → (∃ i ∈ T, p (some i) ≠ 0) →
    n < (T.filter (fun i => p (some i) ≠ 0)).card

theorem obstruction {n : ℕ} (hn : 0 < n) (hy : 2*y*n ≤ 1) (hy' : 2*y < 1)
    {v : Fin r → ℕ} (hv : Valid C v) (hv' : vec v ∈ V)
    (h : ∀ x ∈ V, ∀ z : ℝ, Good C x z → z ≤ y) :
    ∃ T : Finset (Fin r), (¬∃ x ∈ V, Clean C y T x) ∧ Distance V T n := by
  classical
  let P := fun m => ∃ T : Finset (Fin r), T.card = m ∧ ¬∃ x ∈ V, Clean C y T x
  have hex : ∃ m, P m := ⟨_,_,rfl,blocked h⟩
  obtain ⟨T,he,hT⟩ := Nat.find_spec hex
  refine ⟨T,hT,?_⟩
  rintro p hp ht ⟨i,hi,hni⟩
  by_contra! hcount
  let A := T.filter (fun i => p (some i) ≠ 0)
  have hsub : A ⊆ T := Finset.filter_subset _ _
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hni⟩⟩
  have lt : (T \ A).card < Nat.find hex := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have start : ∃ x ∈ V, Clean C y (T \ A) x := by
    by_contra h'
    exact Nat.find_min hex lt ⟨_,rfl,h'⟩
  have pf : ∀ k ∈ T \ A, p (some k) = 0 := by
    intro k hk
    have h' := Finset.mem_sdiff.mp hk
    by_contra hn
    exact h'.2 (Finset.mem_filter.mpr ⟨h'.1,hn⟩)
  have sol := rescue (A := A) (n := n) hn hcount hy hy' hv hv' hp ht
    (fun k hk => (Finset.mem_filter.mp hk).2) pf start
  rw [Finset.sdiff_union_of_subset hsub] at sol
  exact (hT sol).elim

theorem fixed_witness (hd : j < finrank ℝ V)
    (hy : 2*y*((r-j+1:ℕ):ℝ) ≤ 1) (hy' : 2*y < 1)
    {v : Fin r → ℕ} (hv : Valid C v) (hv' : vec v ∈ V)
    (h : ∀ x ∈ V, ∀ z : ℝ, Good C x z → z ≤ y) :
    ∃ T : Finset (Fin r), Frozen V T ∧ T.card ≤ r-j ∧ ¬∃ x ∈ V, Clean C y T x := by
  obtain ⟨T,hT,hdist⟩ := obstruction (Nat.succ_pos (r-j)) hy hy' hv hv' h
  rcases sparse_or_frozen V hd T with hf|⟨p,hp,ht,hm,hcount⟩
  · exact ⟨T,hf.1,hf.2,hT⟩
  · exact ((hdist p hp ht hm).not_ge hcount).elim

theorem realize_fixed (hy : y ∈ deriv (S C V) j)
    {v : Fin r → ℕ} (hv : Valid C v) (hv' : vec v ∈ V)
    {T : Finset (Fin r)} (hf : Frozen V T) (hno : ¬∃ x ∈ V, Clean C y T x) :
    y ∈ spectrum C T.card := by
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let w := fun i : Fin T.card => v (e i).val
  have hw : Valid C w := ⟨hv.1.comp (Subtype.val_injective.comp e.injective),fun i => hv.2 _⟩
  let U := combine C w hw
  obtain ⟨z,hz⟩ := exists_opt (f_cont U) (f_period U)
  obtain ⟨t,ht⟩ := hz.2
  have hyz : y ≤ z := by
    refine deriv_bound (s := S C V) ?_ j hy
    rintro u ⟨v',_,hv'',⟨a,ha⟩,_⟩
    apply le_trans _ (hz.1 a)
    apply (combined C w hw a u).mp
    simp only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one] at ha ⊢
    refine ⟨ha.1,fun i => ?_⟩
    have heq := hf (vec v'-vec v) (V.sub_mem hv'' hv') (by simp [vec]) (e i).val (e i).property
    simp only [Pi.sub_apply,vec,sub_eq_zero] at heq
    unfold w
    rw [← heq]
    exact ha.2 _
  have hzy : z ≤ y := by
    by_contra! h
    apply hno
    refine ⟨t • vec v,V.smul_mem t hv',?_⟩
    have hh := (combined C w hw t z).mpr ht
    simp only [Good,Clean,Pi.smul_apply,smul_eq_mul,vec,mul_one] at hh ⊢
    refine ⟨h.trans_le hh.1,fun i hi => ?_⟩
    apply h.trans_le
    simpa [w] using hh.2 (e.symm ⟨i,hi⟩)
  rw [le_antisymm hyz hzy]
  exact ⟨w,hw,Submodule.mem_top,⟨t,(combined C w hw t z).mpr ht⟩,
    fun a b h => ((combined C w hw a b).mp h).trans (hz.1 _)⟩

/-- The cutoff only depends on how many added speeds remain. -/
theorem low_iff (C : Core) {r j : ℕ} (hj : j < r) {y : ℝ}
    (h : y ≤ 1 / (2 * ((r-j:ℕ) + 1 : ℝ))) :
    y ∈ deriv (spectrum C r) j ↔ y ∈ spectrum C (r-j) := by
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * ((r-j:ℕ)+1 : ℝ))).mp h
  have h1 : 2*y*((r-j+1:ℕ):ℝ) ≤ 1 := by push_cast; linarith
  have h2 : 2*y < 1 := by
    have h3 : (1:ℝ) ≤ (r-j:ℕ) := by exact_mod_cast (show 1 ≤ r-j by omega)
    by_contra! he
    nlinarith
  constructor
  · intro hy
    obtain ⟨V,hV,hu⟩ := minimal_slice C r j hy
    obtain ⟨_,v,hv,hv',_⟩ := deriv_nonempty hV
    obtain ⟨T,hf,hl,hno⟩ := fixed_witness (dimension C V hV) h1 h2 hv hv' hu
    exact spectrum_mono C hl (realize_fixed hV hv hv' hf hno)
  · intro hy
    have := lower_all C j (r-j) hy
    rwa [Nat.sub_add_cancel hj.le] at this

theorem low_core (C : Core) {r j : ℕ} (hj : j < r)
    (h : ∀ t, f C t ≤ 1 / (2 * ((r-j:ℕ)+1 : ℝ))) :
    deriv (spectrum C r) j = spectrum C (r-j) := by
  ext y
  have bound (a : ℕ) : ∀ z ∈ spectrum C a, z ≤ 1 / (2 * ((r-j:ℕ)+1 : ℝ)) := by
    rintro z ⟨_,_,_,⟨t,ht⟩,_⟩
    exact ht.1.trans (h _)
  constructor
  · exact fun hy => (low_iff C hj (deriv_bound (bound r) j hy)).mp hy
  · exact fun hy => (low_iff C hj (bound _ y hy)).mpr hy

#print axioms low_iff
#print axioms low_core
end FixedCore.Window
