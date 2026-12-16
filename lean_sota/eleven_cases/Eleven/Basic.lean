import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD

/-!
The observer is stationary. Time is eight times ordinary time. For speed v,
the allowed closed strips are [8k+1,8k+7] in the phase v*t.
-/
namespace Eleven

/-- One speed clears at a point. -/
def Good (v t : ℝ) : Prop :=
  ∃ k : ℤ, 8*k + 1 ≤ v*t ∧ v*t ≤ 8*k + 7

/-- One speed clears an entire interval in the same strip. -/
def Band (v s t : ℝ) : Prop :=
  ∃ k : ℤ, 8*k + 1 ≤ v*s ∧ v*t ≤ 8*k + 7

/-- A blocker must be strictly inside a single open bad strip. -/
def Blocks (w s t : ℝ) : Prop :=
  ∃ k : ℤ, 8*k - 1 < w*s ∧ w*t < 8*k + 1

/-- Six speeds. The order of the two parameters matters. -/
def Row (a b v : ℝ) : Prop :=
  v = a ∨ v = b ∨ v = 3*a+b ∨ v = 2*a+2*b ∨ v = 3*a+2*b ∨ v = 4*a+2*b

def Six (a b : ℝ) (P : ℝ → Prop) : Prop :=
  P a ∧ P b ∧ P (3*a+b) ∧ P (2*a+2*b) ∧ P (3*a+2*b) ∧ P (4*a+2*b)

theorem Six.iff_forall {a b : ℝ} {P : ℝ → Prop} :
    Six a b P ↔ ∀ v, Row a b v → P v := by
  simp only [Six, Row, or_imp, forall_and, forall_eq]

theorem Row.pos {a b v : ℝ} (r : Row a b v) (ha : 0 < a) (hb : 0 < b) : 0 < v := by
  rcases r with h|h|h|h|h|h <;> linarith

def Clear (a b t : ℝ) : Prop := Six a b (fun v => Good v t)

def Edge (a b t : ℝ) : Prop :=
  Clear a b t ∧ ∃ v, Row a b v ∧ ∃ k : ℤ, v*t = 8*k + 1 ∨ v*t = 8*k + 7

def Segment (a b s t : ℝ) : Prop :=
  s ≤ t ∧ Six a b (fun v => Band v s t)

def Longest (a b s t : ℝ) : Prop :=
  Segment a b s t ∧ ∀ x y, Segment a b x y → y - x ≤ t - s

/-- A single fixed endpoint suffices against every integer blocker. -/
def Defended (a b s t : ℝ) : Prop :=
  ∃ z : ℝ, Edge a b z ∧ ∀ w : ℕ, 4*a+2*b < w → Blocks w s t → Good w z

theorem block_length {w s t : ℝ} (h : Blocks w s t) : w*(t-s) < 2 := by
  rcases h with ⟨k,h₁,h₂⟩
  linarith

theorem bad_between {v t : ℝ} {k : ℤ} (lo : 8*(k:ℝ)-1 < v*t)
    (hi : v*t < 8*(k:ℝ)+1) : ¬Good v t := by
  rintro ⟨j,j₁,j₂⟩
  rcases le_or_gt k j with h|h
  · have : (k:ℝ) ≤ j := by exact_mod_cast h
    linarith
  · have : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    linarith

theorem phase_cases (v t : ℝ) :
    Good v t ∨ ∃ k : ℤ, 8*k-1 < v*t ∧ v*t < 8*k+1 := by
  let i := ⌊v*t/8⌋
  have h₁ : (i:ℝ) ≤ v*t/8 := Int.floor_le _
  have h₂ : v*t/8 < (i:ℝ)+1 := Int.lt_floor_add_one _
  by_cases l : 8*(i:ℝ)+1 ≤ v*t
  · by_cases r : v*t ≤ 8*(i:ℝ)+7
    · exact .inl ⟨i,l,r⟩
    · right
      use i+1
      push_cast
      constructor <;> linarith
  · right
    exact ⟨i,by linarith,by linarith⟩

theorem blocks_iff {w s t : ℝ} (hw : 0 < w) (hst : s ≤ t) :
    Blocks w s t ↔ ¬∃ z : ℝ, s ≤ z ∧ z ≤ t ∧ Good w z := by
  constructor
  · rintro ⟨k,l,h⟩ ⟨z,sz,zt,g⟩
    exact bad_between (l.trans_le (mul_le_mul_of_nonneg_left sz hw.le))
      ((mul_le_mul_of_nonneg_left zt hw.le).trans_lt h) g
  · intro h
    rcases phase_cases w s with g|⟨k,l,r⟩
    · exact (h ⟨s,le_rfl,hst,g⟩).elim
    refine ⟨k,l,?_⟩
    by_contra! hh
    let z := (8*(k:ℝ)+1)/w
    have eq : w*z = 8*(k:ℝ)+1 := mul_div_cancel₀ _ hw.ne'
    exact h ⟨z,(mul_le_mul_iff_right₀ hw).mp (by linarith),
      (mul_le_mul_iff_right₀ hw).mp (by linarith),
      ⟨k,by linarith,by linarith⟩⟩

theorem band_iff {v s t : ℝ} (hv : 0 < v) (hst : s ≤ t) :
    Band v s t ↔ ∀ z, s ≤ z → z ≤ t → Good v z := by
  constructor
  · rintro ⟨k,l,r⟩ z sz zt
    exact ⟨k,l.trans (mul_le_mul_of_nonneg_left sz hv.le),
      (mul_le_mul_of_nonneg_left zt hv.le).trans r⟩
  · intro h
    obtain ⟨k,l,r⟩ := h s le_rfl hst
    refine ⟨k,l,?_⟩
    by_contra! hh
    obtain ⟨i,u₁,u₂⟩ := h t hst le_rfl
    have ki : k < i := by
      by_contra! hk
      have : (i:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have ki' : (k:ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
    let z := (8*(k:ℝ)+8)/v
    have eq : v*z = 8*(k:ℝ)+8 := mul_div_cancel₀ _ hv.ne'
    have hz := h z ((mul_le_mul_iff_right₀ hv).mp (by linarith))
      ((mul_le_mul_iff_right₀ hv).mp (by linarith))
    apply bad_between (k:=k+1) _ _ hz <;> push_cast <;> linarith

theorem segment_iff {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Segment a b s t ↔ s ≤ t ∧ ∀ z, s ≤ z → z ≤ t → Clear a b z := by
  simp only [Segment, Clear, Six.iff_forall]
  constructor
  · rintro ⟨st,h⟩
    exact ⟨st,fun z sz zt v r => (band_iff (r.pos ha hb) st).mp (h v r) z sz zt⟩
  · rintro ⟨st,h⟩
    exact ⟨st,fun v r => (band_iff (r.pos ha hb) st).mpr (fun z sz zt => h z sz zt v r)⟩

theorem good_neg {v t : ℝ} (g : Good v t) : Good v (-t) := by
  obtain ⟨k,l,r⟩ := g
  use -k-1
  push_cast
  constructor <;> linarith

theorem edge_neg {a b t : ℝ} (e : Edge a b t) : Edge a b (-t) := by
  obtain ⟨g,v,r,k,h⟩ := e
  refine ⟨Six.iff_forall.mpr (fun u p => good_neg (Six.iff_forall.mp g u p)),v,r,-k-1,?_⟩
  push_cast
  rcases h with h|h
  · right; linarith
  · left; linarith

theorem blocks_neg {w s t : ℝ} (h : Blocks w s t) : Blocks w (-t) (-s) := by
  obtain ⟨k,l,r⟩ := h
  use -k
  push_cast
  constructor <;> linarith

theorem defend_of_reflection {a b s t : ℝ} (h : Defended a b (-t) (-s)) :
    Defended a b s t := by
  obtain ⟨z,e,g⟩ := h
  exact ⟨-z,edge_neg e,fun w hw b => good_neg (g w hw (blocks_neg b))⟩

end Eleven
