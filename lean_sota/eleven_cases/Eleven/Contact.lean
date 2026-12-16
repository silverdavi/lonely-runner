import Eleven.Residue

/-!
When the width cutoff leaves a speed which is bad at the proposed edge,
check every possible left contact for any segment of the required length.
This extra test is used on only three small inputs.
-/
namespace Eleven

theorem contact_rep {v : ℕ} {i : ℤ} {s : ℝ} (hv : 0 < v)
    (eq : (v:ℝ)*s=8*i+1) :
    ∃ (j : ℕ) (k : ℤ), j < v ∧ (v:ℝ)*s = (↑(8*j+1:ℕ):ℝ) + 8*(k:ℝ)*v := by
  have vp : 0 < (v:ℤ) := by exact_mod_cast hv
  let j := (i%(v:ℤ)).toNat
  have nn := Int.emod_nonneg i vp.ne'
  have small := Int.emod_lt_of_pos i vp
  have ij : (j:ℤ) + v*(i/v) = i := by
    unfold j
    rw [Int.toNat_of_nonneg nn]
    exact Int.emod_add_mul_ediv _ _
  have ij' : (j:ℝ) + (v:ℝ)*((i/v:ℤ):ℝ) = i := by exact_mod_cast ij
  refine ⟨j,i/v,by unfold j; omega,?_⟩
  push_cast
  linarith

def inspectStart (a b w p m d : ℕ) : Bool :=
  !allStrips a b p m d || strip w p 0 d || strip w (p+m) 0 d

def inspectContacts (a b w m d : ℕ) : Bool :=
  (speeds a b).all fun v =>
    (List.range v).all fun j => inspectStart a b w ((8*j+1)*d) (v*m) (v*d)

theorem inspectContacts_sound {a b w m d : ℕ} {s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hd : 0 < d)
    (long : Longest a b s t) (low : (m:ℝ) ≤ d*(t-s))
    (inspect : inspectContacts a b w m d = true) :
    ¬Blocks w s t := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have wp : 0 < (w:ℝ) := by exact_mod_cast hw
  obtain ⟨u,ru,i,eq⟩ := long.lower ap bp
  obtain ⟨v,hv,rfl⟩ := row_nat.mp ru
  have vp := speed_pos ha hb hv
  obtain ⟨j,k,jv,s₀⟩ := contact_rep vp eq
  have valid := List.all_eq_true.mp (List.all_eq_true.mp inspect v hv) j
    (List.mem_range.mpr jv)
  let p := (8*j+1)*d
  let n := v*m
  let f := v*d
  let r := s+(m:ℝ)/d
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have fp : 0 < f := Nat.mul_pos vp hd
  have eqr : (d:ℝ)*(r-s)=m := by
    unfold r
    rw [add_sub_cancel_left,mul_div_cancel₀ _ dp.ne']
  have sr : s ≤ r := le_add_of_nonneg_right (by positivity)
  have rt : r ≤ t := by
    apply (mul_le_mul_iff_right₀ dp).mp
    linarith
  have sg : Segment a b s r := by
    apply (segment_iff ap bp).mpr
    exact ⟨sr,fun z sz zr => ((segment_iff ap bp).mp long.1).2 z sz (zr.trans rt)⟩
  have start : (f:ℝ)*s = p+8*(k:ℝ)*f := by
    unfold f p
    push_cast at s₀ ⊢
    linarith only [congrArg ((d:ℝ) * ·) s₀]
  have len : (f:ℝ)*(r-s)=n := by
    unfold f n
    push_cast
    linarith only [congrArg ((v:ℝ) * ·) eqr]
  have fin : (f:ℝ)*r = (↑(p+n:ℕ):ℝ)+8*(k:ℝ)*f := by
    push_cast; linarith
  have ok := (allStrips_iff fp start len a b).mpr sg
  change inspectStart a b w p n f = true at valid
  simp [inspectStart,ok] at valid
  intro h
  apply (blocks_iff wp long.1.1).mp h
  rcases valid with left|right
  · exact ⟨s,le_rfl,long.1.1,strip_point fp start left⟩
  · exact ⟨r,sr,rt,strip_point fp fin right⟩

end Eleven
