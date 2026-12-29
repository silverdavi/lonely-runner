import Costs
import Translate
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

variable {r : ℕ} {W : Directions r} {F : Finset (Fin r)} {i j : Fin r} {y : ℝ}

def total (F : Finset (Fin r)) (y : ℝ) (x : Phase r) := ∑ i ∈ F, chip y (x i)
def pressure (F : Finset (Fin r)) (y : ℝ) (x : Phase r) :=
  (total F y x - 1)*(5-total F y x)

def AllPairs (W : Directions r) (F : Finset (Fin r)) :=
  ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Pair W i j

theorem total_upper (hy : y < 1/8+1/1000000) (s : ∀ i ∈ F, FreeRow W i) :
    Budget W (total F y) (F.card * (25001/100000)) := by
  have h := Budget.sum (g:=fun i x => chip y (x i)) (z:=fun _ => 25001/100000) F
    (fun i hi => single_upper (s i hi) hy)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h

theorem at_least_one {x : Phase r} (hb : ∃ i ∈ F, d (x i) ≤ y) :
    1 ≤ total F y x := by
  obtain ⟨i,hi,bi⟩ := hb
  exact (chip_one bi).symm.le.trans
    (Finset.single_le_sum (f:=fun j => chip y (x j)) (fun _ _ => chip_nonneg _ _) hi)

theorem few_rows (hc : F.card ≤ 3) (hy : y < 1/8+1/1000000) (s : ∀ i ∈ F, FreeRow W i)
    (x : Phase r) : ∃ v ∈ W, ∀ i ∈ F, y < d ((x+v) i) := by
  obtain ⟨v,hv,b⟩ := (total_upper hy s).exists_le x
  refine ⟨v,hv,?_⟩
  by_contra! hn
  have a := at_least_one hn
  have hi : (F.card:ℝ) ≤ 3 := by exact_mod_cast hc
  linarith

theorem pair_cost (h : Pair W i j) (hy : 1/8 ≤ y) :
    Budget W (fun x => -(chip y (x i)*chip y (x j))) (-(1/16)) := by
  have e := pair_lower h 4 (by decide) 0 0
  norm_num at e
  apply e.mono
  intro x
  apply neg_le_neg
  have m (z : ℝ) : chip (1/8) z ≤ chip y z := by
    unfold chip;split_ifs <;> first | norm_num1;done | linarith
  exact mul_le_mul (m _) (m _) (chip_nonneg _ _) (chip_nonneg _ _)

theorem pair_sum (h : AllPairs W F) (hc : F.card=5) (hy : 1/8 ≤ y) :
    Budget W (fun x => ∑ i ∈ F, ∑ j ∈ F.erase i, -(chip y (x i)*chip y (x j))) (-(20/16)) := by
  have b (i : Fin r) (hi : i ∈ F) :
      Budget W (fun x => ∑ j ∈ F.erase i, -(chip y (x i)*chip y (x j))) (-(4/16)) := by
    have a := Budget.sum (g:=fun j x => -(chip y (x i)*chip y (x j))) (z:=fun _ => -(1/16))
      (F.erase i) (fun j hj => pair_cost
        (h i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm) hy)
    rw [Finset.sum_const,Finset.card_erase_of_mem hi,hc,nsmul_eq_mul] at a
    convert a using 1
    norm_num
  have t := Budget.sum (g:=fun i x => ∑ j ∈ F.erase i, -(chip y (x i)*chip y (x j)))
    (z:=fun _ => -(4/16)) F b
  rw [Finset.sum_const,hc,nsmul_eq_mul] at t
  convert t using 1
  norm_num

theorem moment_id (F : Finset (Fin r)) (y : ℝ) (x : Phase r) :
    ∑ i ∈ F, ∑ j ∈ F.erase i, -(chip y (x i)*chip y (x j)) =
      -(total F y x * total F y x)+total F y x := by
  have row (i : Fin r) (hi : i ∈ F) :
      ∑ j ∈ F.erase i, -(chip y (x i)*chip y (x j)) =
        -(chip y (x i)*total F y x)+chip y (x i) := by
    have eq := Finset.sum_erase_add F (fun j => chip y (x i)*chip y (x j)) hi
    rw [chip_sq] at eq
    rw [Finset.sum_neg_distrib]
    unfold total
    rw [Finset.mul_sum]
    linarith only [eq]
  rw [Finset.sum_congr rfl row,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_mul]
  rfl

theorem five_upper (h : AllPairs W F) (hc : F.card=5) (h0 : 1/8 ≤ y)
    (hy : y < 1/8+1/1000000) : Budget W (pressure F y) (1/4000) := by
  have hr (i : Fin r) (hi : i ∈ F) : FreeRow W i := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (F.erase i).card by
      rw [Finset.card_erase_of_mem hi,hc];decide)
    intro b
    obtain ⟨v,hv,he,_⟩ := h i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm b 0
    exact ⟨v,hv,he⟩
  have a := (total_upper hy hr).scale 5 (by norm_num)
  rw [hc] at a
  have b := a.add (pair_sum h hc h0)
  have c := b.add (Budget.point (p:=fun _ => -5) (c:= -5) W (fun _ => le_rfl))
  refine (c.upper (b':=1/4000) (by norm_num)).mono ?_
  intro x
  rw [moment_id]
  unfold pressure
  exact le_of_eq (by ring)

end FixedCore.Third
