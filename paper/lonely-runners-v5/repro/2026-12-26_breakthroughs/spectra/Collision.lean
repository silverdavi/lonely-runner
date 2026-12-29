import Smaller
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 900000

structure Blocks (x p : Phase 4) (y : ℝ) : Prop where
  regular : ∀ i, p i ≠ 0
  cover : ∀ t : ℝ, ∃ i, d (x i+t*p i) ≤ y

variable {x p : Phase 4} {y : ℝ} {i j : Fin 4}
abbrev count (x p : Phase 4) (y t : ℝ) :=
  total Finset.univ y (x+t • p)

theorem Blocks.lower (h : Blocks x p y) (t : ℝ) : 1 ≤ count x p y t := by
  obtain ⟨i,hi⟩ := h.cover t
  exact at_least_one ⟨i,Finset.mem_univ _,hi⟩

theorem Blocks.double (ne : i ≠ j) {t : ℝ} (a : d (x i+t*p i) ≤ y)
    (b : d (x j+t*p j) ≤ y) : 2 ≤ count x p y t := by
  have m := at_least_one (F:=Finset.univ.erase i) (x:=x+t • p) (y:=y)
    ⟨j,Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩,b⟩
  have e : chip y ((x+t • p) i)=1 := chip_one a
  unfold count total
  unfold total at m
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),e]
  linarith

theorem Blocks.forbidden (h : Blocks x p y) (hy : y < 1/8+1/1000000)
    {α : Type} [Fintype α] (z : α → ℝ) (size : Fintype.card α ≤ 20000)
    (hit : ∀ t : ℝ, ∃ a, 2 ≤ count x p y (t+z a)) : False := by
  classical
  let W : Directions 4 := Submodule.span ℝ {p}
  have mem : p ∈ W := Submodule.subset_span (by simp)
  have fre : ∀ i ∈ (Finset.univ : Finset (Fin 4)), FreeRow W i :=
    fun i _ => row_free mem (h.regular i)
  have b := total_upper hy fre
  have a := Budget.sum (g:=fun j v => total Finset.univ y (v+z j • p))
    (z:=fun _ => ((Finset.univ : Finset (Fin 4)).card : ℝ)*(25001/100000)) Finset.univ
    (fun j _ => b.translate (z j • p))
  obtain ⟨v,hv,g⟩ := a.exists_le x
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    add_assoc,← add_smul] at g
  obtain ⟨i,hi⟩ := hit t
  have lo := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => h.lower (t+z j))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ] at lo
  have pos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Nat.cast_sub pos] at lo
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at g
  have s : (Fintype.card α:ℝ) ≤ 20000 := by exact_mod_cast size
  unfold count at hi lo
  push_cast at g lo
  linarith only [lo,g,hi,s]

theorem small_step (z a : ℝ) (lo : 1/8 ≤ a) (hi : a ≤ 1/4) :
    ∃ i : Fin 9, d (z+i.val*a) ≤ 1/8 := by
  let t := Int.fract (-z)
  let b := round (t/a)
  have p : 0 < a := by linarith
  have e := abs_sub_round (t/a)
  rw [abs_le] at e
  have q : 0 ≤ t/a := div_nonneg (Int.fract_nonneg _) p.le
  have u : t/a < 8 := (div_lt_iff₀ p).mpr (by linarith [show t < 1 from Int.fract_lt_one _])
  have bl : (-1:ℝ) < b := by unfold b;linarith
  have bh : (b:ℝ) < 9 := by unfold b;linarith
  have k : (-1:ℤ) < b := by exact_mod_cast bl
  have l : b < 9 := by exact_mod_cast bh
  refine ⟨⟨b.toNat,by omega⟩,(d_lift_bound _ (-⌊-z⌋)).trans ?_⟩
  simp only [Int.cast_neg]
  have f : (b.toNat:ℝ)=b := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ b by omega)
  rw [f,abs_le]
  have r := mul_le_mul_of_nonneg_right e.1 p.le
  have s := mul_le_mul_of_nonneg_right e.2 p.le
  rw [sub_mul,div_mul_cancel₀ _ p.ne'] at r s
  unfold b t Int.fract at *
  constructor <;> linarith

end FixedCore.Third
