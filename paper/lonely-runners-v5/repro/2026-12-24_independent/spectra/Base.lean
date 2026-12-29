import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.IntervalCases
open Filter Topology Set
noncomputable section
namespace FixedCore

def d (x : ℝ) := ‖(x : UnitAddCircle)‖

theorem d_cont : Continuous d :=
  (show Continuous (fun x : ℝ => (x : UnitAddCircle)) from
    AddCircle.continuous_mk' (1 : ℝ)).norm

theorem d_eq (x : ℝ) : d x = |x - round x| := UnitAddCircle.norm_eq

theorem d_fract (x : ℝ) : d x = min (Int.fract x) (1 - Int.fract x) :=
  (d_eq x).trans (abs_sub_round_eq_min x)

theorem d_shift (x : ℝ) (j : ℤ) : d (x+j) = d x := by
  simp only [d_fract, Int.fract_add_intCast]

theorem d_neg (x : ℝ) : d (-x) = d x := by
  simp [d]

theorem d_le (x : ℝ) : d x ≤ 1/2 := (d_eq x).trans_le (abs_sub_round x)
theorem d_nonneg (x : ℝ) : 0 ≤ d x := norm_nonneg _
theorem d_le_abs (x : ℝ) : d x ≤ |x| := by
  simpa [d_eq] using round_le x 0

theorem d_small {x : ℝ} (hx : |x| ≤ 1/2) : d x = |x| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hx)

theorem d_mid {x : ℝ} (hx : |x| ≤ 1/2) : d (1/2 + x) = 1/2 - |x| := by
  obtain h | h := le_total x 0
  · rw [d_small (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hx).1])),
      abs_of_nonneg (by linarith [(abs_le.mp hx).1] : 0 ≤ 1/2+x), abs_of_nonpos h]
    ring
  · rw [show 1/2 + x = (x - 1/2) + ((1 : ℤ) : ℝ) by norm_num; ring, d_shift,
      d_small (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hx).2])),
      abs_of_nonpos (by linarith [(abs_le.mp hx).2] : x - 1/2 ≤ 0), abs_of_nonneg h]
    ring

theorem d_flip (x : ℝ) : d (1/2+x) = 1/2 - d x := by
  conv_lhs => rw [show 1/2+x = (1/2+(x-round x)) + (round x : ℝ) by ring]
  rw [d_shift, d_mid (abs_sub_round x), d_eq]

theorem d_lower {x a : ℝ} (h : a ≤ x) (h' : x ≤ 1-a) : a ≤ d x := by
  by_cases ha : 0 ≤ a
  · have he := d_mid (show |x - 1/2| ≤ 1/2 from abs_le.mpr (by constructor <;> linarith))
    rw [show 1/2 + (x - 1/2) = x by ring] at he
    rw [he]
    have hb : |x - 1/2| ≤ 1/2 - a := abs_le.mpr (by constructor <;> linarith)
    linarith
  · exact le_trans (le_of_not_ge ha) (d_nonneg _)

def IsOpt (f : ℝ → ℝ) (y : ℝ) : Prop := (∀ t, f t ≤ y) ∧ ∃ t, y ≤ f t

theorem IsOpt.unique {f : ℝ → ℝ} {y z : ℝ} (h : IsOpt f y) (g : IsOpt f z) : y = z := by
  obtain ⟨a,ha⟩ := h.2
  obtain ⟨b,hb⟩ := g.2
  exact le_antisymm (ha.trans (g.1 a)) (hb.trans (h.1 b))

structure Core where
  speeds : Finset ℕ
  ne : speeds.Nonempty
  pos : ∀ v ∈ speeds, 0 < v

def f (C : Core) (t : ℝ) := C.speeds.inf' C.ne (fun v => d (v*t))
def fresh (C : Core) (v : ℕ) := 0 < v ∧ v ∉ C.speeds
def One (C : Core) (y : ℝ) := ∃ v : ℕ, fresh C v ∧ IsOpt (fun t => min (f C t) (d (v*t))) y

theorem f_cont (C : Core) : Continuous (f C) :=
  Continuous.finset_inf'_apply (f := fun (v : ℕ) (t : ℝ) => d (v*t)) C.ne
    fun _ _ => d_cont.comp (continuous_const.mul continuous_id)

theorem f_le (C : Core) (t : ℝ) {v : ℕ} (h : v ∈ C.speeds) : f C t ≤ d (v*t) :=
  Finset.inf'_le (fun v : ℕ => d (v*t)) h

theorem f_half (C : Core) (t : ℝ) : f C t ≤ 1/2 := by
  obtain ⟨v,hv⟩ := C.ne
  exact (f_le C t hv).trans (d_le _)

theorem f_zero (C : Core) : f C 0 = 0 := by
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf' C.ne (fun v : ℕ => d (v*(0:ℝ)))
  simp [f,d]

theorem f_neg (C : Core) (t : ℝ) : f C (-t) = f C t := by
  simp only [f, mul_neg,d_neg]

theorem exists_opt {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g 1) :
    ∃ y, IsOpt g y := by
  obtain ⟨x,_,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.continuousOn
  refine ⟨g x, ?_, x,le_rfl⟩
  intro t
  obtain ⟨u,hu,he⟩ := hp.exists_mem_Ico one_pos t 0
  rw [he]
  rw [zero_add] at hu
  exact h (Ico_subset_Icc_self hu)

theorem f_period (C : Core) : Function.Periodic (f C) 1 := by
  intro x
  unfold f
  apply Finset.inf'_congr _ rfl
  intro v _
  simpa [mul_add] using d_shift (v*x) v
end FixedCore
