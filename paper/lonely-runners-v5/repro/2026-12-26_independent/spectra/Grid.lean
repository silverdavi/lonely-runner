import Base
import Mathlib.Data.Fintype.BigOperators
open Set Filter Topology
noncomputable section
namespace FixedCore.Window

/-- Assign ties consistently by approaching in the direction of a valid speed list. -/
def Bad (y x : ℝ) := ∃ k : ℤ, -y ≤ x-k ∧ x-k < y

theorem inside {x y : ℝ} (h : d x < y) : Bad y x := by
  rw [d_eq,abs_lt] at h
  exact ⟨_,h.1.le,h.2⟩

theorem right_ok {x y v : ℝ} (hv : 0 < v) (h : ¬ Bad y x) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), y < d (x + e*v) := by
  let k := ⌊x⌋
  have h0 : (k:ℝ) ≤ x := Int.floor_le _
  have h1 : x < k+1 := Int.lt_floor_add_one _
  have hl : y ≤ x-k := by
    by_contra! hn
    exact h ⟨k,by linarith,hn⟩
  have hu : x-k < 1-y := by
    by_contra! hn
    exact h ⟨k+1,by push_cast; constructor <;> linarith⟩
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), e*v < 1-y-(x-k) := by
    have hc : Continuous (fun e : ℝ => e*v) := continuous_id.mul continuous_const
    exact (hc.continuousAt.tendsto.eventually (eventually_lt_nhds
      (show (0:ℝ)*v < 1-y-(x-k) by linarith))).filter_mono nhdsWithin_le_nhds
  filter_upwards [he,self_mem_nhdsWithin] with e he' ep
  have he0 := mul_pos (show 0 < e from ep) hv
  let u := x + e*v-k
  have h' : y < min u (1-u) := by dsimp [u]; apply lt_min <;> linarith
  rw [show x+e*v = u+k by dsimp [u]; ring, d_shift]
  exact h'.trans_le (d_lower (min_le_left _ _) (by linarith [min_le_right u (1-u)]))

theorem bad_boundary {y : ℝ} (hy : 2*y < 1) : ¬ Bad y y := by
  rintro ⟨k,hl,hk⟩
  have h : 0 < (k:ℝ) := by linarith
  have h' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by exact Int.add_one_le_of_lt (by exact_mod_cast h))
  linarith

theorem unique_shift {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 2*y*n ≤ 1)
    {x : ℝ} {a b : Fin n}
    (ha : Bad y (x+(a.val:ℝ)/n)) (hb : Bad y (x+(b.val:ℝ)/n)) : a = b := by
  obtain ⟨i,hi,hii⟩ := ha
  obtain ⟨j,hj,hjj⟩ := hb
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have l : -1 < (a.val:ℝ)-b.val-n*((i:ℝ)-j) := by
    have h := mul_lt_mul_of_pos_right (show -(2*y) <
      (x+a.val/n-i)-(x+b.val/n-j) by linarith) hp
    field_simp at h
    linarith
  have r : (a.val:ℝ)-b.val-n*((i:ℝ)-j) < 1 := by
    have h := mul_lt_mul_of_pos_right (show
      (x+a.val/n-i)-(x+b.val/n-j) < 2*y by linarith) hp
    field_simp at h
    linarith
  have hl : -1 < (a.val:ℤ)-b.val-n*(i-j) := by exact_mod_cast l
  have hr : (a.val:ℤ)-b.val-n*(i-j) < 1 := by exact_mod_cast r
  have eq : (a.val:ℤ)-b.val=(n:ℤ)*(i-j) := by omega
  have hij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have := mul_le_mul_of_nonneg_left (show i-j ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ i-j by omega) (Int.natCast_nonneg n)
      omega
  rw [hij,sub_self,mul_zero] at eq
  exact Fin.ext (by omega)

variable {r n : ℕ}

/-- Average over a product of n-point grids, one direction per active row.
No commensurability of the real slopes is necessary. -/
theorem disjoint (s : Finset (Fin r)) (hn : 0 < n) (hs : s.card ≤ n)
    {y : ℝ} (hy : 2*y*n ≤ 1) (x p : Fin r → ℝ)
    (hp : ∀ i ∈ s, p i ≠ 0)
    (cover : ∀ t : ℝ, ∃ i ∈ s, Bad y (x i+t*p i))
    (i j : Fin r) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (bi : Bad y (x i)) (bj : Bad y (x j)) : False := by
  classical
  let Z := Fin r → Fin n
  let time (z : Fin r → Fin n) := ∑ k, ((z k).val:ℝ) / n / (p k)
  let b (z : Fin r → Fin n) (k : Fin r) := Bad y (x k + time z * p k)
  let B (z : Fin r → Fin n) (k : Fin r) : ℕ := if b z k then 1 else 0
  have cost (k : Fin r) (hk : k ∈ s) : n * (∑ z, B z k) ≤ Fintype.card (Fin r → Fin n) := by
    let e := (Equiv.funSplitAt k (Fin n)).symm
    rw [← e.sum_comp (fun z => B z k), ← Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_fin, Fintype.sum_prod_type, Finset.sum_comm]
    apply Nat.mul_le_mul_left
    apply le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) (by simp)
    intro a _
    simp only [B,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_one.mpr
    intro l hl m hm
    let u := (∑ q ∈ Finset.univ.erase k, ((e (l,a) q).val:ℝ)/n/(p q))
    have ht (w : Fin n) : time (e (w,a)) = u + (w.val:ℝ)/n/(p k) := by
      unfold time
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      congr 1
      · apply Finset.sum_congr rfl
        intro q hq
        have hnq := (Finset.mem_erase.mp hq).1
        simp [e,Equiv.funSplitAt,Equiv.piSplitAt,hnq]
      · simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
    have step (w : Fin n) (hb : b (e (w,a)) k) :
        Bad y (x k+u*p k+(w.val:ℝ)/n) := by
      unfold b at hb
      rwa [ht,add_mul,div_mul_cancel₀ _ (hp k hk),← add_assoc] at hb
    exact unique_shift hn hy (step l (Finset.mem_filter.mp hl).2) (step m (Finset.mem_filter.mp hm).2)
  have low : ∑ _z : Fin r → Fin n, (1:ℕ) < ∑ z, ∑ k ∈ s, B z k := by
    apply Finset.sum_lt_sum
    · intro z _
      obtain ⟨k,hk,hb⟩ := cover (time z)
      have hz : b z k := hb
      simp only [B,Finset.sum_boole,Nat.cast_id]
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk,hz⟩⟩
    · let z : Fin r → Fin n := fun _ => ⟨0,hn⟩
      have hz : time z = 0 := by simp [time,z]
      refine ⟨z,Finset.mem_univ _,?_⟩
      simp only [B,Finset.sum_boole,Nat.cast_id]
      apply Finset.one_lt_card.mpr
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,by simpa [b,hz] using bi⟩,
        j,Finset.mem_filter.mpr ⟨hj,by simpa [b,hz] using bj⟩,hne⟩
  rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ, Finset.sum_comm] at low
  have high := Finset.sum_le_card_nsmul s _ _ cost
  rw [← Finset.mul_sum,smul_eq_mul] at high
  exact (Nat.mul_lt_mul_of_pos_left low hn).not_ge (high.trans (Nat.mul_le_mul_right _ hs))
end FixedCore.Window
