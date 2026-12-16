import Eleven.Basic
import Mathlib.Data.Finset.Max

/-! Existence of a longest interval and exact contacts at both ends. -/
namespace Eleven

private theorem max_row (a b : ℝ) (f : ℝ → ℝ) :
    ∃ v, Row a b v ∧ ∀ u, Row a b u → f u ≤ f v := by
  classical
  let rows : Finset ℝ := {a,b,3*a+b,2*a+2*b,3*a+2*b,4*a+2*b}
  have mem : ∀ v, v ∈ rows ↔ Row a b v := by
    intro v
    simp [rows,Row]
  obtain ⟨v,hv,h⟩ := rows.exists_max_image f ⟨a,(mem _).mpr (.inl rfl)⟩
  exact ⟨v,(mem _).mp hv,fun u hu => h u ((mem _).mpr hu)⟩

def Lower (a b x : ℝ) : Prop := ∃ v, Row a b v ∧ ∃ k : ℤ, v*x = 8*k + 1

theorem segment_neg {a b s t : ℝ} (h : Segment a b s t) : Segment a b (-t) (-s) := by
  refine ⟨neg_le_neg h.1, Six.iff_forall.mpr ?_⟩
  intro v hv
  obtain ⟨k,hk,hk'⟩ := Six.iff_forall.mp h.2 v hv
  use -k-1
  push_cast
  constructor <;> linarith

theorem extend_left {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Segment a b s t) :
    ∃ x, x ≤ s ∧ Lower a b x ∧ Segment a b x t := by
  classical
  have strips : ∀ v, ∃ k : ℤ, Row a b v → 8*k+1 ≤ v*s ∧ v*t ≤ 8*k+7 := by
    intro v
    by_cases hv : Row a b v
    · obtain ⟨k,l,r⟩ := Six.iff_forall.mp h.2 v hv
      exact ⟨k,fun _ => ⟨l,r⟩⟩
    · exact ⟨0,fun h' => (hv h').elim⟩
  let k (v : ℝ) := Classical.choose (strips v)
  have strips' (v : ℝ) (r : Row a b v) :
      8*(k v : ℝ)+1 ≤ v*s ∧ v*t ≤ 8*(k v : ℝ)+7 :=
    Classical.choose_spec (strips v) r
  obtain ⟨v,hv,hmax⟩ := max_row a b (fun u => (8*(k u : ℝ)+1)/u)
  have vp := hv.pos ha hb
  let x := (8*(k v : ℝ)+1)/v
  have xs : x ≤ s := (div_le_iff₀ vp).mpr (by rw [mul_comm s v]; exact (strips' v hv).1)
  refine ⟨x,xs,⟨v,hv,k v,mul_div_cancel₀ _ vp.ne'⟩,xs.trans h.1,Six.iff_forall.mpr ?_⟩
  intro u hu
  refine ⟨k u,?_,(strips' u hu).2⟩
  rw [mul_comm u x]
  exact (div_le_iff₀ (hu.pos ha hb)).mp (hmax u hu)

theorem Longest.lower {a b s t : ℝ} (h : Longest a b s t) (ha : 0 < a) (hb : 0 < b) :
    Lower a b s := by
  obtain ⟨x,xs,hx,g⟩ := extend_left ha hb h.1
  have : s = x := by linarith [h.2 x t g]
  rwa [this]

theorem Longest.edge {a b s t : ℝ} (h : Longest a b s t) (ha : 0 < a) (hb : 0 < b) :
    Edge a b s := by
  obtain ⟨v,r,k,l⟩ := h.lower ha hb
  exact ⟨((segment_iff ha hb).mp h.1).2 s le_rfl h.1.1,v,r,k,.inl l⟩

def speeds (a b : ℕ) : List ℕ :=
  [a,b,3*a+b,2*a+2*b,3*a+2*b,4*a+2*b]

theorem row_nat {a b : ℕ} {v : ℝ} :
    Row a b v ↔ ∃ n ∈ speeds a b, v = (n:ℝ) := by
  simp [Row,speeds]

theorem speed_pos {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : n ∈ speeds a b) : 0 < n := by
  simp [speeds] at hn
  omega

private def scale (a b : ℕ) := a*b*(3*a+b)*(2*a+2*b)*(3*a+2*b)*(4*a+2*b)

private theorem scale_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < (scale a b:ℝ) := by
  unfold scale
  positivity

private theorem speed_dvd_scale {a b n : ℕ} (h : n ∈ speeds a b) : n ∣ scale a b := by
  simp only [speeds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold scale <;>
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_right (dvd_refl _) | apply dvd_mul_of_dvd_left

private theorem lower_integer {a b : ℕ} {s : ℝ} (h : Lower a b s) :
    ∃ k : ℤ, (scale a b:ℝ)*s = k := by
  obtain ⟨v,r,k,hk⟩ := h
  obtain ⟨n,hn,rfl⟩ := row_nat.mp r
  obtain ⟨m,hm⟩ := speed_dvd_scale hn
  use (m:ℤ)*(8*k+1)
  rw [hm]
  push_cast
  calc
    _ = (m:ℝ)*(n*s) := by ring
    _ = _ := by rw [hk]

private theorem integer_cover {a b : ℕ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    {s t : ℝ} (h : Segment a b s t) :
    ∃ x y, Segment a b x y ∧ t-s ≤ y-x ∧ ∃ k : ℤ, (scale a b:ℝ)*(y-x) = k := by
  obtain ⟨x,hx,L,g⟩ := extend_left ha hb h
  obtain ⟨z,hz,R,g'⟩ := extend_left ha hb (segment_neg g)
  have g'' := segment_neg g'
  rw [neg_neg] at g''
  obtain ⟨p,hp⟩ := lower_integer L
  obtain ⟨q,hq⟩ := lower_integer R
  refine ⟨x,-z,g'',by linarith,-q-p,?_⟩
  push_cast
  linarith

/-- Attainment is proved by extending to integer multiples of a common resolution. -/
theorem longest_exists {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : ∃ s t, Segment a b s t) : ∃ s t, Longest a b s t := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hq : 0 < (b:ℝ) := by exact_mod_cast hb
  have sp := scale_pos ha hb
  let P (k : ℤ) := ∃ x y, Segment a b x y ∧ (scale a b:ℝ)*(y-x) = k
  have nonempty : ∃ k, P k := by
    obtain ⟨s,t,hst⟩ := hne
    obtain ⟨x,y,h,_,k,e⟩ := integer_cover hp hq hst
    exact ⟨k,x,y,h,e⟩
  have bounded : ∃ d : ℤ, ∀ k, P k → k ≤ d := by
    refine ⟨6*(scale a b:ℤ),?_⟩
    rintro k ⟨x,y,g,e⟩
    obtain ⟨i,l,r⟩ := g.2.1
    have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    have gap : y-x ≤ 6 := by nlinarith [g.1]
    have bound : (k:ℝ) ≤ 6*scale a b := by
      rw [← e, mul_comm (6:ℝ)]
      exact mul_le_mul_of_nonneg_left gap sp.le
    exact_mod_cast bound
  obtain ⟨k,⟨s,t,hst,e⟩,hm⟩ := Int.exists_greatest_of_bdd bounded nonempty
  refine ⟨s,t,hst,?_⟩
  intro x y g
  obtain ⟨u,v,g',len,i,iEq⟩ := integer_cover hp hq g
  apply len.trans
  apply (mul_le_mul_iff_right₀ sp).mp
  rw [iEq,e]
  exact_mod_cast hm i ⟨u,v,g',iEq⟩

end Eleven
