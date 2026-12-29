import Moving
open Filter Set Topology Module
noncomputable section
namespace FixedCore.Third
variable {r : ℕ} {C : Core} {y : ℝ} {V : Sub r} {R : ℕ → (Fin r → ℕ) → Prop}

def Returns (R : ℕ → (Fin r → ℕ) → Prop) (V : Sub r) :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ v, R n v ∧ vec v ∈ V

def Ceiling (C : Core) (V : Sub r) (y : ℝ) := ∀ x ∈ V, ∀ z, Good C x z → z ≤ y

theorem saturated_returns (often : Returns R ⊤)
    (cap : ∀ n v, R n v → ∀ t z : ℝ, Good C (t • vec v) z → z ≤ y) :
    ∃ V, Returns R V ∧ Ceiling C V y := by
  classical
  let P (n : ℕ) := ∃ V, Returns R V ∧ finrank ℝ V = n
  have ne : ∃ n, P n := ⟨_,_,often,rfl⟩
  obtain ⟨V,hv,eq⟩ := Nat.find_spec ne
  refine ⟨V,hv,fun x hx z hz => ?_⟩
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨δ,hd,hδ⟩ := score_open C hz hb'
  obtain ⟨s,hs⟩ := separation (ι:=Option (Fin r)) (div_pos hd (by norm_num : (0:ℝ)<4))
  have avoid : ∀ᶠ n : ℕ in atTop, ∀ m ∈ s, row m x ≠ 0 →
      ∀ v, R n v → vec v ∈ V → row m (vec v) ≠ 0 := by
    apply (Filter.eventually_all_finset s).mpr
    intro m _
    by_cases hm : row m x = 0
    · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hm)
    have low : V ⊓ LinearMap.ker (row m) < V :=
      lt_of_le_not_ge inf_le_left (fun e => hm (e hx).2)
    have bad : ¬Returns R (V ⊓ LinearMap.ker (row m)) := by
      intro hh
      apply Nat.find_min ne ((Submodule.finrank_lt_finrank_of_lt low).trans_eq eq)
      exact ⟨_,hh,rfl⟩
    unfold Returns at bad
    push Not at bad
    obtain ⟨N,hN⟩ := bad
    exact (eventually_ge_atTop N).mono fun n hn _ v vv mem he => hN n hn v vv ⟨mem,he⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp avoid
  obtain ⟨n,hn,v,vv,mem⟩ := hv N
  obtain ⟨m,hm,h0,h1⟩ := hs x (vec v) (by
    intro t
    by_contra! hlt
    exact hb.not_ge (cap n v vv t b (hδ _ (by linarith))))
  exact hN n hn m hm h1 v vv mem h0

def Spread (V : Sub r) (J : Finset (Option (Fin r))) :=
  ∀ f : Space r, ∃ x ∈ V, ∀ i ∈ J, x i = f i

def Separated (R : ℕ → (Fin r → ℕ) → Prop)
    (J : Finset (Option (Fin r))) (degree : Option (Fin r) → ℕ) :=
  ∀ i ∈ J, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ v, R n v →
    vec v i ≠ 0 ∧ ∀ j ∈ J, j ≠ i → degree j ≤ degree i → |vec v j/vec v i| < ε

def restrictMap (V : Sub r) (J : Finset (Option (Fin r))) : V →ₗ[ℝ] (J → ℝ) where
  toFun x i := (x : Space r) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Spread.dimension {J : Finset (Option (Fin r))} (h : Spread V J) :
    J.card ≤ finrank ℝ V := by
  have surj : Function.Surjective (restrictMap V J) := by
    intro f
    obtain ⟨x,hx,hf⟩ := h (fun i => if h : i ∈ J then f ⟨i,h⟩ else 0)
    refine ⟨⟨x,hx⟩,funext fun i => ?_⟩
    change x i = _
    simpa only [dite_eq_left i.property] using hf i i.property
  have := LinearMap.finrank_le_finrank_of_surjective surj
  simpa only [finrank_pi,Fintype.card_coe] using this

theorem Separated.spread {J : Finset (Option (Fin r))} {degree : Option (Fin r) → ℕ}
    (h : Separated R J degree) (ret : Returns R V) : Spread V J := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro f
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,big⟩ := Finset.exists_max_image J degree ne
      have se : Separated R (J.erase i) degree := by
        intro j hj ε he
        filter_upwards [h j (Finset.mem_erase.mp hj).2 ε he] with n hn v hv
        exact ⟨(hn v hv).1,fun k hk => (hn v hv).2 k (Finset.mem_erase.mp hk).2⟩
      obtain ⟨x,hx,ex⟩ := ih _ (Finset.erase_ssubset hi) se f
      let e : J → ℝ := fun j => if j.val=i then 1 else 0
      let P := LinearMap.range (restrictMap V J)
      have mem : e ∈ P := by
        change e ∈ (P : Set _)
        rw [← P.isClosed_of_finiteDimensional.closure_eq]
        apply Metric.mem_closure_iff.mpr
        intro ε hp
        obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h i hi ε hp)
        obtain ⟨n,hn,v,hv,hV⟩ := ret N
        obtain ⟨nn,small⟩ := hN n hn v hv
        let u : V := ⟨(vec v i)⁻¹ • vec v,V.smul_mem _ hV⟩
        refine ⟨restrictMap V J u,⟨u,rfl⟩,(dist_pi_lt_iff hp).mpr ?_⟩
        intro j
        change dist (if j.val=i then (1:ℝ) else 0) ((vec v i)⁻¹ * vec v j.val) < ε
        by_cases eq : j.val=i
        · simpa only [eq,↓reduceIte,inv_mul_cancel₀ nn,dist_self] using hp
        · rw [ite_eq_right eq,Real.dist_eq,zero_sub,abs_neg,mul_comm,← div_eq_mul_inv]
          exact small j j.property eq (big j j.property)
      obtain ⟨u,eu⟩ := mem
      have eq (j) (hj : j ∈ J) : (u : Space r) j = if j=i then 1 else 0 := congrFun eu ⟨j,hj⟩
      refine ⟨x+(f i-x i) • (u : Space r),V.add_mem hx (V.smul_mem _ u.property),fun j hj => ?_⟩
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq j hj]
      by_cases q : j=i
      · subst j;simp
      · simp only [ite_eq_right q,mul_zero,add_zero];exact ex j (Finset.mem_erase.mpr ⟨q,hj⟩)
    · exact ⟨0,V.zero_mem,fun i hi => False.elim (ne ⟨i,hi⟩)⟩

#print axioms saturated_returns
#print axioms Separated.spread
end FixedCore.Third
