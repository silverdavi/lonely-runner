import Limit
import Bands
open Set
noncomputable section
namespace FixedCore.Example
variable {v w : ℕ}

def NoStrict (v w : ℕ) := ∀ x : ℝ, L < x → x < R → Strict (v*x) → Strict (w*x) → False

theorem blocking (hv : 0 < v) (hw : v < w) (h : NoStrict v w) : Blocked v w := by
  intro k hk
  by_contra hf
  unfold Block at hf
  push Not at hf

  let j := idx v w k
  have v0 : (0:ℝ) < v := by exact_mod_cast hv
  have w0 : (0:ℝ) < w := by exact_mod_cast (lt_trans hv hw)
  have ord : (lo v k:ℝ) < (hi v k:ℝ) := by exact_mod_cast hk
  have h1 : (w:ℝ)*lo v k+744*v < 2448*v*((j:ℝ)+1) := by exact_mod_cast stop_lt w k hv
  have h2 : 2448*(v:ℝ)*(j+1) < w*(hi v k:ℝ)+1704*v := by exact_mod_cast hf
  obtain ⟨a,ha,hb⟩ := exists_between (show
      max ((w:ℝ)*lo v k) ((2448*(j:ℝ)+744)*v) <
      min ((w:ℝ)*hi v k) ((2448*(j:ℝ)+1704)*v) by
    apply max_lt
    · exact lt_min (mul_lt_mul_of_pos_left ord w0) (by linarith)
    · exact lt_min (by linarith) (by linarith))
  rw [max_lt_iff] at ha
  rw [lt_min_iff] at hb
  let x := a/(24*v*w)
  have eq : x * (24*v*w) = a := div_mul_cancel₀ _ (by positivity)
  have hL : (lo v k:ℝ) < 24*v*x := by
    apply lt_of_mul_lt_mul_left _ w0.le
    linarith [ha.1]
  have hU : 24*v*x < (hi v k:ℝ) := by
    apply lt_of_mul_lt_mul_left _ w0.le
    linarith [hb.1]
  simp only [lo, Nat.cast_max,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,max_lt_iff] at hL
  simp only [hi, Nat.cast_min,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,lt_min_iff] at hU
  apply h x
  · apply lt_of_mul_lt_mul_left _ v0.le
    unfold L; linarith [hL.1]
  · apply lt_of_mul_lt_mul_left _ v0.le
    unfold R; linarith [hU.1]
  · refine ⟨k,?_⟩
    push_cast
    constructor <;> linarith [hL.2,hU.2]
  · refine ⟨j,?_⟩
    push_cast
    constructor <;> apply lt_of_mul_lt_mul_left _ v0.le <;> linarith [ha.2,hb.2]

theorem between_nat {x : ℝ} (hx : L ≤ x) (hv : 0 < v) (h : Hits (v*x)) :
    ∃ k : ℕ, (102:ℝ)*k+31 ≤ v*x ∧ v*x ≤ 102*k+71 := by
  obtain ⟨k,hl,hr⟩ := h
  have hk : 0 ≤ k := by
    by_contra! hn
    have hu : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hv' : 0 < (v:ℝ)*x := mul_pos (by positivity) (by unfold L at hx;linarith)
    linarith
  refine ⟨k.toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hk]
  exact ⟨hl,hr⟩

theorem pair_impossible (hv : 0 < v) (hw : v < w) (h : NoStrict v w)
    {x : ℝ} (hx : L ≤ x) (hx' : x ≤ R) (ha : Hits (v*x)) (hb : Hits (w*x)) : False := by
  have block := blocking hv hw h
  by_cases hvs : 250 ≤ v
  · exact large hvs hw block
  obtain ⟨k,hkl,hku⟩ := between_nat hx hv ha
  obtain ⟨l,hll,hlu⟩ := between_nat hx (hv.trans hw) hb
  have v0 : (0:ℝ) < v := by positivity
  have w0 : (0:ℝ) < w := by exact_mod_cast (lt_trans hv hw)
  have hL : (lo v k:ℝ) ≤ 24*v*x := by
    simp only [lo,Nat.cast_max,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    unfold L at hx
    apply max_le <;> linarith [mul_le_mul_of_nonneg_left hx v0.le]
  have hU : 24*v*x ≤ (hi v k:ℝ) := by
    simp only [hi,Nat.cast_min,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    unfold R at hx'
    apply le_min <;> linarith [mul_le_mul_of_nonneg_left hx' v0.le]
  have hle : lo v k ≤ hi v k := by exact_mod_cast (hL.trans hU)
  have hk : k < 54 := by unfold lo hi at hle; omega
  obtain ⟨hlt,hn⟩ := small hv (by omega) hw hk hle block
  apply hn
  rcases lt_or_ge l (idx v w k) with hlt'|hge
  · left
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨idx v w k,le_antisymm ?_ (start_le _ _ _)⟩
    have hli : (l:ℝ)+1 ≤ idx v w k := by exact_mod_cast (show l+1 ≤ idx v w k from hlt')
    have goal : (w:ℝ)*lo v k + 744*v ≤ 2448*v*(idx v w k:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hL w0.le,mul_le_mul_of_nonneg_left hlu v0.le,
        mul_le_mul_of_nonneg_left hli v0.le]
    exact_mod_cast goal
  · right
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨idx v w k + 1,le_antisymm (block k hlt) ?_⟩
    have hli : (idx v w k:ℝ) ≤ l := by exact_mod_cast hge
    have goal : 2448*(v:ℝ)*(idx v w k+1) ≤ w*(hi v k:ℝ) + 1704*v := by
      linarith [mul_le_mul_of_nonneg_left hU w0.le,mul_le_mul_of_nonneg_left hll v0.le,
        mul_le_mul_of_nonneg_left hli v0.le]
    exact_mod_cast goal

theorem exclusion : Y ∉ spectrum C 2 := by
  rintro ⟨v,hv,_,⟨t,hf,hv'⟩,hu⟩
  simp only [Pi.smul_apply,smul_eq_mul,vec,mul_one] at hf hv'
  obtain ⟨x,hl,hr,hx⟩ := norm_time t hf
  have both (i : Fin 2) : Hits (v i*x) := hx _ (by rw [mul_comm];exact hv' i)
  have ns : NoStrict (v 0) (v 1) := by
    intro u hl' hr' h0 h1
    let s := u/102
    have hs : Y < f C s := core_interior hl' hr'
    have hs0 : Y < d (s*v 0) := by unfold s; rw [mul_comm,← mul_div_assoc,strict_iff]; exact h0
    have hs1 : Y < d (s*v 1) := by unfold s; rw [mul_comm,← mul_div_assoc,strict_iff]; exact h1
    let z := min (f C s) (min (d (s*v 0)) (d (s*v 1)))
    have hz : Y < z := lt_min hs (lt_min hs0 hs1)
    apply hz.not_ge
    apply hu s
    simp only [Good,Pi.smul_apply,smul_eq_mul,vec,mul_one]
    refine ⟨min_le_left _ _, fun i => ?_⟩
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hn : v 0 ≠ v 1 := fun he => (by decide : (0:Fin 2) ≠ 1) (hv.1 he)
  rcases hn.lt_or_gt with h|h
  · exact pair_impossible (hv.2 0).1 h ns hl hr (both 0) (both 1)
  · exact pair_impossible (hv.2 1).1 h (fun u a b c e => ns u a b e c) hl hr (both 1) (both 0)

theorem counterexample : (31/102 : ℝ) ∈ D (spectrum C 3) \ spectrum C 2 :=
  ⟨limit,exclusion⟩

/-- The failure one step earlier persists at every depth, with the very same value. -/
theorem sharp (n : ℕ) : (31/102 : ℝ) ∈ deriv (spectrum C (n+3)) (n+1) \ spectrum C 2 := by
  refine ⟨?_,exclusion⟩
  rw [add_comm n 3]
  exact D_mono (lower_all C n 3) limit

#print axioms counterexample
#print axioms sharp
end FixedCore.Example
