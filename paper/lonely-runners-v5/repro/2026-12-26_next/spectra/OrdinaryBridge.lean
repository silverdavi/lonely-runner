import Moving
/- A conditional implication for the ordinary LRC.
   This module is independent of the sharpness proof. -/
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Ordinary

/-- The fixed core has m positive speeds, with m ≥ 3. Suppose every
extension by three speeds satisfies the ordinary bound for m+3 speeds.
Then only finitely many distinct scores of four-speed extensions can
attain or violate the ordinary bound for m+4 speeds. -/
theorem finite_low_scores (C : Core) (hm : 3 ≤ C.speeds.card)
    (prev : ∀ y ∈ spectrum C 3, 1/((C.speeds.card:ℝ)+4) ≤ y) :
    (spectrum C 4 ∩ Iic (1/((C.speeds.card:ℝ)+5))).Finite := by
  let b := 1/((C.speeds.card:ℝ)+5)
  have m : (3:ℝ) ≤ C.speeds.card := by exact_mod_cast hm
  have small : b ≤ 1/8 := by
    unfold b;rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have gap : b < 1/((C.speeds.card:ℝ)+4) := by
    unfold b;rw [div_lt_div_iff₀ (by positivity) (by positivity)];linarith
  by_contra h
  have inf : (spectrum C 4 ∩ Iic b).Infinite := h
  have sub : spectrum C 4 ∩ Iic b ⊆ Icc (0:ℝ) b := by
    rintro z ⟨⟨v,_,_,_,upper⟩,le⟩
    have a := upper 0 0
    exact ⟨a ⟨by simp [f_zero],fun _ => d_nonneg _⟩,le⟩
  obtain ⟨x,hx,acc⟩ := inf.exists_accPt_of_subset_isCompact isCompact_Icc sub
  have mem : x ∈ deriv (spectrum C 4) (4-3) ∩ Iic (1/8) := by
    refine ⟨?_,hx.2.trans small⟩
    intro l u hl hu
    obtain ⟨y,⟨⟨a,c⟩,f,_⟩,ne⟩ := accPt_iff_nhds.mp acc _ (Ioo_mem_nhds hl hu)
    exact ⟨y,f,ne,a,c⟩
  rw [eighth C 4 (by decide)] at mem
  exact (prev x mem.1).not_gt (hx.2.trans_lt gap)

#print axioms finite_low_scores
end FixedCore.Third.Ordinary
