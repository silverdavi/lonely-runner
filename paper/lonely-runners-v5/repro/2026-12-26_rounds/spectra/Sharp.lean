import Large
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

variable {n : ℕ}

theorem no_pair (hn : 0 < n) : Y n ∉ spectrum (C n) 2 := by
  intro h
  obtain ⟨v,w,p⟩ := candidate_of hn h
  rcases split p with h|h
  · exact exclude_small p h
  · exact exclude_large p h

theorem sharp (hn : 0 < n) (r : ℕ) (hr : 3 ≤ r) :
    Y n ∈ deriv (spectrum (C n) r) (r-2) \ spectrum (C n) 2 := by
  refine ⟨?_,no_pair hn⟩
  rw [show r-2 = r-3+1 by omega,deriv]
  have h : spectrum (C n) 3 ⊆ deriv (spectrum (C n) r) (r-3) := by
    simpa only [Nat.add_sub_of_le hr] using lower_all (C n) (r-3) 3
  exact D_mono h (limit hn)

theorem tendsto_Y : Tendsto Y atTop (𝓝 (1/4:ℝ)) := by
  have h : Tendsto (fun n : ℕ => (Q n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    exact fun n => by exact_mod_cast (show n ≤ Q n by unfold Q;omega)
  simpa only [add_zero] using! ((tendsto_const_nhds (x:=(1:ℝ))).add (h.const_div_atTop 1)).div_const 4

theorem strictAnti_Y : StrictAnti Y := by
  intro i j h
  have q : (Q i:ℝ) < Q j := by exact_mod_cast (show Q i < Q j by unfold Q;omega)
  have e : E j < E i := one_div_lt_one_div_of_lt (qpos i) q
  unfold Y;linarith

theorem optimal (r : ℕ) (hr : 3 ≤ r) {z : ℝ} (hz : 1/4 < z) :
    ∃ (D : Core) (y : ℝ), 1/4 < y ∧ y < z ∧ y ∈ deriv (spectrum D r) (r-2) ∧
      y ∉ spectrum D 2 := by
  obtain ⟨n,hn,hz'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (tendsto_Y.eventually (eventually_lt_nhds hz))).exists
  exact ⟨C n,Y n,by unfold Y;linarith [ep n],hz',sharp hn r hr⟩

#print axioms no_pair
#print axioms sharp
#print axioms strictAnti_Y
#print axioms tendsto_Y
#print axioms optimal
end FixedCore.Quarter
