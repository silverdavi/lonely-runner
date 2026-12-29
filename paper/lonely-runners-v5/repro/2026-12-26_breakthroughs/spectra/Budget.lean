import Progress
open Filter Set Topology
noncomputable section
namespace FixedCore.Third

abbrev Phase (r : ℕ) := Fin r → ℝ
abbrev Directions (r : ℕ) := Submodule ℝ (Phase r)
variable {r : ℕ} {W : Directions r} {p q : Phase r → ℝ} {c b' : ℝ}

/-- A finite average over translations from W bounds the score at every starting point. -/
def Budget (W : Directions r) (p : Phase r → ℝ) (c : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (s : α → Phase r),
    (∀ i, s i ∈ W) ∧ ∀ x, ∑ i, p (x+s i) ≤ (Fintype.card α:ℝ)*c

namespace Budget
theorem point (W : Directions r) (h : ∀ x, p x ≤ c) : Budget W p c := by
  exact ⟨Unit,inferInstance,inferInstance,fun _ => 0,fun _ => W.zero_mem,
    fun x => by simpa using h x⟩

theorem mono (h : Budget W p c) (a : ∀ x, q x ≤ p x) : Budget W q c := by
  obtain ⟨α,f,e,s,t,b⟩ := h
  exact ⟨α,f,e,s,t,fun x => (Finset.sum_le_sum (fun i _ => a (x+s i))).trans (b x)⟩

theorem upper (h : Budget W p c) (a : c ≤ b') : Budget W p b' := by
  obtain ⟨α,f,e,s,t,b⟩ := h
  exact ⟨α,f,e,s,t,fun x => (b x).trans (mul_le_mul_of_nonneg_left a (by positivity))⟩

theorem translate (h : Budget W p c) (v : Phase r) : Budget W (fun x => p (x+v)) c := by
  obtain ⟨α,f,e,s,t,b⟩ := h
  exact ⟨α,f,e,s,t,fun x => by simpa only [add_right_comm x v] using b (x+v)⟩

theorem add (h : Budget W p c) (g : Budget W q b') : Budget W (fun x => p x + q x) (c+b') := by
  obtain ⟨α,f,e,s,t,b⟩ := h
  obtain ⟨β,f',e',s',t',bc⟩ := g
  refine ⟨α × β,inferInstance,inferInstance,fun i => s i.1+s' i.2,
    fun i => W.add_mem (t _) (t' _),fun x => ?_⟩
  have lo := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => b (x+s' j))
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bc (x+s i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo hi
  rw [Finset.sum_comm] at lo
  simp only [add_assoc,add_comm (s' _) (s _)] at lo hi
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Finset.sum_add_distrib,Nat.cast_mul]
  linarith only [lo,hi]

theorem scale (h : Budget W p c) (k : ℝ) (hk : 0 ≤ k) :
    Budget W (fun x => k*p x) (k*c) := by
  obtain ⟨α,f,e,s,t,b⟩ := h
  refine ⟨α,f,e,s,t,fun x => ?_⟩
  rw [← Finset.mul_sum,mul_left_comm (Fintype.card α:ℝ)]
  exact mul_le_mul_of_nonneg_left (b x) hk

theorem sum {ι : Type} {g : ι → Phase r → ℝ} {z : ι → ℝ}
    (F : Finset ι) (h : ∀ i ∈ F, Budget W (g i) (z i)) :
    Budget W (fun x => ∑ i ∈ F, g i x) (∑ i ∈ F, z i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact point W (fun _ => le_rfl)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem exists_le (h : Budget W p c) (x : Phase r) : ∃ v ∈ W, p (x+v) ≤ c := by
  obtain ⟨α,f,e,s,t,b⟩ := h
  by_contra! hn
  have e' : (∑ _ : α, c) < ∑ i, p (x+s i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hn _ (t i))
  simpa using (e'.trans_le (b x)).ne

end Budget

theorem hit_grid (n : ℕ) (hn : 0 < n) (z : ℝ) :
    ∃ i : Fin n, d (z + i.val/(n:ℝ)) ≤ 1/(2*n) := by
  let b := -round (n*z)
  let i : Fin n := ⟨(b%n).toNat, by have := Int.emod_lt_of_pos b (show (0:ℤ) < n by omega);omega⟩
  refine ⟨i,(d_lift_bound _ (-(b/n))).trans ?_⟩
  have pp : (0:ℝ) < n := by exact_mod_cast hn
  have e : (i.val:ℤ) + n*(b/n) = -round (n*z) := by
    change ((b%n).toNat:ℤ) + n*(b/n) = b
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.emod_add_mul_ediv b n
  have e' : (i.val:ℝ) + n*((b/n:ℤ):ℝ) = -(round (n*z):ℝ) := by exact_mod_cast e
  rw [show z+i.val/(n:ℝ)-((-(b/n):ℤ):ℝ) = (n*z-round (n*z))/n by
    push_cast;field_simp;rw [mul_comm (n:ℝ) z] at e';linarith,abs_div,abs_of_pos pp]
  rw [div_le_div_iff₀ pp (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round (n*z)) pp.le]
end FixedCore.Third
