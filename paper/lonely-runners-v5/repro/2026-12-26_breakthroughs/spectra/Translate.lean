import Budget
noncomputable section
namespace FixedCore.Third
variable {r : ℕ} {W : Directions r} {i j k : Fin r} {u v : Phase r}

def Sway (W : Directions r) (i j k : Fin r) :=
  ∃ w ∈ W, |w i| ≤ 13/100 ∧ |w j| ≤ 13/100 ∧ w k=26/100

theorem signed_factor (z : ℝ) : ∃ e : ℝ, |e|=1 ∧ e*z=|z| := by
  rcases le_total 0 z with h|h
  · exact ⟨1,by norm_num,by rw [abs_of_nonneg h];ring⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h];ring⟩

theorem sway_small (hu : u ∈ W) (hv : v ∈ W) (ui : u i=1) (uj : u j=0)
    (vi : v i=0) (vj : v j=1) (small : 2*|u k| ≤ 1+|v k|) :
    Sway W j k i := by
  obtain ⟨e,he,eb⟩ := signed_factor (v k)
  let c := u k/(1+|v k|)
  have p : 0 < 1+|v k| := by positivity
  have b : |c| ≤ 1/2 := by
    rw [show |c|=|u k|/(1+|v k|) by unfold c;rw [abs_div,abs_of_pos p],div_le_iff₀ p]
    linarith
  have a : c*(1+|v k|)=u k := div_mul_cancel₀ _ p.ne'
  refine ⟨(26/100:ℝ) • (u-(c*e) • v),
    W.smul_mem _ (W.sub_mem hu (W.smul_mem _ hv)),?_,?_,?_⟩
  · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,uj,vj,mul_one,zero_sub,abs_mul,abs_neg,he]
    norm_num;linarith
  · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_assoc c,eb]
    rw [show u k-c*|v k|=c by linarith,abs_mul]
    norm_num;linarith
  · simp [ui,vi]

theorem sway (hu : u ∈ W) (hv : v ∈ W) (ui : u i=1) (uj : u j=0)
    (vi : v i=0) (vj : v j=1) (k : Fin r) :
    Sway W i j k ∨ Sway W j k i ∨ Sway W i k j := by
  by_cases h1 : 2*|u k| ≤ 1+|v k|
  · exact Or.inr (Or.inl (sway_small hu hv ui uj vi vj h1))
  by_cases h2 : 2*|v k| ≤ 1+|u k|
  · exact Or.inr (Or.inr (sway_small hv hu vj vi uj ui h2))
  obtain ⟨a,ha,ea⟩ := signed_factor (u k)
  obtain ⟨b,hb,eb⟩ := signed_factor (v k)
  let c := (26/100)/(|u k|+|v k|)
  have p : 0 < |u k|+|v k| := by linarith
  have e : c*(|u k|+|v k|)=26/100 := div_mul_cancel₀ _ p.ne'
  have cp : 0 < c := div_pos (by norm_num) p
  have cb : c ≤ 13/100 := by unfold c;rw [div_le_iff₀ p];linarith
  refine Or.inl ⟨c • (a • u+b • v),W.smul_mem _ (W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)),?_,?_,?_⟩
  · simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,ui,vi,mul_one,mul_zero,add_zero,
      abs_mul,ha,abs_of_pos cp] using cb
  · simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,uj,vj,mul_one,mul_zero,zero_add,
      abs_mul,hb,abs_of_pos cp] using cb
  · simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,ea,eb] using e
end FixedCore.Third
