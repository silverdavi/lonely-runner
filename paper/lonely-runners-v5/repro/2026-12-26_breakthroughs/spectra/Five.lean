import Moments
open Set
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

variable {r : ℕ} {W : Directions r} {F : Finset (Fin r)} {i j k : Fin r}
  {x : Phase r} {y : ℝ}

theorem total_limit (F : Finset (Fin r)) (x : Phase r) (y : ℝ) :
    total F y x ≤ F.card := by
  have h := Finset.sum_le_card_nsmul F (fun i => chip y (x i)) 1 (by
    intro i _;unfold chip;split <;> norm_num)
  simpa only [total,nsmul_eq_mul,mul_one] using h

theorem pressure_nonneg (hc : F.card=5) (h : ∃ i ∈ F, d (x i) ≤ y) :
    0 ≤ pressure F y x := by
  have b := total_limit F x y
  rw [hc] at b
  norm_num at b
  exact mul_nonneg (sub_nonneg.mpr (at_least_one h)) (sub_nonneg.mpr b)

theorem pressure_mid (hc : F.card=5) (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F)
    (ne : i ≠ j) (bi : d (x i) ≤ y) (bj : d (x j) ≤ y) (bk : y < d (x k)) :
    1 ≤ pressure F y x := by
  have l : 2 ≤ total F y x := by
    have e := at_least_one (F:=F.erase i) (x:=x) (y:=y)
      ⟨j,Finset.mem_erase.mpr ⟨ne.symm,hj⟩,bj⟩
    unfold total at e ⊢
    rw [← Finset.sum_erase_add _ _ hi,chip_one bi]
    linarith
  have u : total F y x ≤ 4 := by
    have e := total_limit (F.erase k) x y
    rw [Finset.card_erase_of_mem hk,hc] at e
    norm_num at e
    unfold total at e ⊢
    rw [← Finset.sum_erase_add _ _ hk,show chip y (x k)=0 by simp [chip,bk.not_ge]]
    linarith
  exact one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ total F y x-1)
    (by linarith : 1 ≤ 5-total F y x)

theorem shared {b w : ℝ} (h0 : 1/8 ≤ y) (hw : |w| ≤ 13/100)
    (hh : d (b-(-w/2)) ≤ 1/20) : d b ≤ y ∧ d (b+w) ≤ y := by
  rw [d_eq,abs_le] at hh
  rw [abs_le] at hw
  constructor
  · exact (d_lift_bound _ (round (b-(-w/2)))).trans (abs_le.mpr (by constructor <;> linarith))
  · exact (d_lift_bound _ (round (b-(-w/2)))).trans (abs_le.mpr (by constructor <;> linarith))

theorem separated {b w : ℝ} (hy : y < 1/8+1/1000000) (hw : w=26/100) :
    y < d b ∨ y < d (b+w) := by
  by_contra! hn
  have h : d ((b+w)-b) ≤ d (b+w)+d b := by
    simpa [d] using norm_sub_le ((b+w : ℝ) : UnitAddCircle) (b : UnitAddCircle)
  rw [add_sub_cancel_left,hw,d_small (by norm_num)] at h
  rw [hw] at hn
  norm_num at h hn
  linarith

theorem five_sway (h : AllPairs W F) (hc : F.card=5) (hy : y < 1/8+1/1000000)
    (h0 : 1/8 ≤ y) (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F) (ne : i ≠ j)
    (sw : Sway W i j k) (cover : ∀ v ∈ W, ∃ i ∈ F, d ((x+v) i) ≤ y) : False := by
  obtain ⟨w,hw,wi,wj,wk⟩ := sw
  have a := five_upper h hc h0 hy
  have b := pair_lower (h i hi j hj ne) 10 (by decide) (-(w i)/2) (-(w j)/2)
  norm_num at b
  obtain ⟨v,hv,c⟩ := ((a.add (a.translate w)).add b).exists_le x
  have p := pressure_nonneg hc (cover _ hv)
  have q := pressure_nonneg hc (cover _ (W.add_mem hv hw))
  rw [← add_assoc] at q
  by_cases e : d ((x+v) i- -w i/2) ≤ 1/20
  · by_cases f : d ((x+v) j- -w j/2) ≤ 1/20
    · rw [chip_one e,chip_one f] at c
      obtain ⟨li,ri⟩ := shared h0 wi e
      obtain ⟨lj,rj⟩ := shared h0 wj f
      rcases separated (b:=(x+v) k) hy wk with l|l
      · linarith only [c,q,pressure_mid (x:=x+v) hc hi hj hk ne li lj l]
      · linarith only [c,p,pressure_mid (x:=x+v+w) hc hi hj hk ne ri rj l]
    · rw [show chip (1/20) ((x+v) j- -w j/2)=0 by simp only [chip,f,↓reduceIte]] at c
      linarith only [p,q,c]
  · rw [show chip (1/20) ((x+v) i- -w i/2)=0 by simp only [chip,e,↓reduceIte]] at c
    linarith only [p,q,c]

theorem five_rows (h : AllPairs W F) (hc : F.card=5) (hy : y < 1/8+1/1000000)
    (h0 : 1/8 ≤ y) (x : Phase r) : ∃ v ∈ W, ∀ i ∈ F, y < d ((x+v) i) := by
  by_contra! hn
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
  have hj' := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < ((F.erase i).erase j).card by
    rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,hc];decide)
  obtain ⟨kj,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨ki,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨u,hu,ui,uj⟩ := h i hi j hj ne 1 0
  obtain ⟨v,hv,vi,vj⟩ := h i hi j hj ne 0 1
  rcases sway hu hv ui uj vi vj k with w|w|w
  · exact five_sway h hc hy h0 hi hj hk ne w hn
  · exact five_sway h hc hy h0 hj hk hi kj.symm w hn
  · exact five_sway h hc hy h0 hi hk hj ki.symm w hn

#print axioms few_rows
#print axioms five_rows
end FixedCore.Third
