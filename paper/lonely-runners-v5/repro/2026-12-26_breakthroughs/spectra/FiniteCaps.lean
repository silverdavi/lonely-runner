import Returning
open Filter Set Topology Module
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 1000000

variable {r : ℕ} {C : Core} {V : Sub r} {y : ℝ}

theorem avoid_finite (s : Finset (Option (Fin r) → ℤ))
    (h : ∀ m ∈ s, ∃ x ∈ V, row m x ≠ 0) :
    ∃ x ∈ V, ∀ m ∈ s, row m x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,V.zero_mem,by simp⟩
  | @insert m s _ ih =>
    obtain ⟨x,hx,g⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    obtain ⟨p,hp,b⟩ := h m (Finset.mem_insert_self _ _)
    by_cases z : row m x=0
    · have good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ s, row k (x+t • p) ≠ 0 := by
        apply (eventually_all_finset s).mpr
        intro k hk
        have c : Continuous (fun t : ℝ => row k x + t * row k p) := by fun_prop
        have a := c.continuousAt (x:=0)
        have e := a.tendsto.eventually (eventually_ne_nhds (by simpa using g k hk :
          (fun t : ℝ => row k x + t * row k p) 0 ≠ 0))
        simpa only [map_add,map_smul,smul_eq_mul] using e.filter_mono
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      obtain ⟨t,ht,tp⟩ := (good.and self_mem_nhdsWithin).exists
      refine ⟨_,V.add_mem hx (V.smul_mem t hp),?_⟩
      rw [Finset.forall_mem_insert,map_add,map_smul,z,zero_add,smul_eq_mul]
      exact ⟨mul_ne_zero (ne_of_gt tp) b,ht⟩
    · exact ⟨x,hx,by rw [Finset.forall_mem_insert];exact ⟨z,g⟩⟩

theorem descend_caps (h : ¬Ceiling C V y) :
    ∃ s : Finset (Sub r), (∀ U ∈ s, U < V) ∧
      ∀ W ≤ V, Ceiling C W y → ∃ U ∈ s, W ≤ U := by
  classical
  unfold Ceiling at h
  push Not at h
  obtain ⟨x,hx,z,hz,h⟩ := h
  obtain ⟨a,ya,az⟩ := exists_between h
  obtain ⟨δ,hd,hδ⟩ := score_open C hz az
  obtain ⟨s,hs⟩ := separation (ι:=Option (Fin r)) (div_pos hd (by norm_num : (0:ℝ)<4))
  let m := s.filter fun k => row k x ≠ 0
  let sub (k : Option (Fin r) → ℤ) := V ⊓ LinearMap.ker (row k)
  refine ⟨m.image sub,?_,?_⟩
  · simp only [Finset.forall_mem_image]
    intro k hk
    exact lt_of_le_not_ge inf_le_left (fun hh => (Finset.mem_filter.mp hk).2 (hh hx).2)
  · intro W hw hc
    by_contra! hn
    have each : ∀ k ∈ m, ∃ v ∈ W, row k v ≠ 0 := by
      intro k hk
      by_contra! bad
      exact hn _ (Finset.mem_image_of_mem sub hk) (fun v hv => ⟨hw hv,bad v hv⟩)
    obtain ⟨v,hv,avoid⟩ := avoid_finite m each
    obtain ⟨k,hk,zero,non⟩ := hs x v (by
      intro t
      by_contra! hlt
      exact ya.not_ge (hc _ (W.smul_mem t hv) a (hδ _ (by linarith))))
    exact avoid _ (Finset.mem_filter.mpr ⟨hk,non⟩) zero

theorem finite_caps_below (C : Core) (y : ℝ) (a : ℕ) (V : Sub r)
    (dim : finrank ℝ V ≤ a) :
    ∃ s : Finset (Sub r), (∀ U ∈ s, Ceiling C U y) ∧
      ∀ W ≤ V, Ceiling C W y → ∃ U ∈ s, W ≤ U := by
  classical
  induction a generalizing V with
  | zero =>
    by_cases h : Ceiling C V y
    · exact ⟨{V},by simpa using h,fun _ hw _ => ⟨_,Finset.mem_singleton_self _,hw⟩⟩
    obtain ⟨s,hs,hc⟩ := descend_caps h
    have emp : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro W hw
      have := Submodule.finrank_lt_finrank_of_lt (hs _ hw)
      omega
    rw [emp] at hc
    exact ⟨∅,by simp,hc⟩
  | succ a ih =>
    by_cases h : Ceiling C V y
    · exact ⟨{V},by simpa using h,fun _ hw _ => ⟨_,Finset.mem_singleton_self _,hw⟩⟩
    obtain ⟨s,hs,hc⟩ := descend_caps h
    choose! t ht cover using fun U hu => ih U (by
      have := Submodule.finrank_lt_finrank_of_lt (hs U hu)
      omega)
    refine ⟨s.biUnion t,?_,?_⟩
    · intro U hu
      obtain ⟨A,ha,hU⟩ := Finset.mem_biUnion.mp hu
      exact ht A ha U hU
    · intro W hw hW
      obtain ⟨A,ha,sub⟩ := hc W hw hW
      obtain ⟨U,hu,le⟩ := cover A ha W sub hW
      exact ⟨U,Finset.mem_biUnion.mpr ⟨A,ha,hu⟩,le⟩

theorem finite_caps (C : Core) (y : ℝ) (r : ℕ) :
    ∃ s : Finset (Sub r), (∀ U ∈ s, Ceiling C U y) ∧
      ∀ W : Sub r, Ceiling C W y → ∃ U ∈ s, W ≤ U := by
  obtain ⟨s,hs,cov⟩ := finite_caps_below C y _ (⊤ : Sub r) le_rfl
  exact ⟨s,hs,fun W => cov W le_top⟩

#print axioms finite_caps
end FixedCore.Third
