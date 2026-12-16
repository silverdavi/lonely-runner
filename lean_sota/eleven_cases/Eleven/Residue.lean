import Eleven.Rules

/-!
Rational strip certificates. At time x = p/d mod 8, calculate v*x
by a single natural-number remainder. The extra integer k below lets us
use rational representatives even when the given time is negative.
-/
namespace Eleven

def res (v p d : ℕ) : ℕ := (v*p)%(8*d)

def strip (v p m d : ℕ) : Bool :=
  decide (d ≤ res v p d ∧ res v p d + v*m ≤ 7*d)

def wall (v p d : ℕ) : Bool :=
  decide (res v p d = d ∨ res v p d = 7*d)

theorem residue {p d : ℕ} {x : ℝ} {k : ℤ}
    (hx : (d:ℝ)*x = p+8*(k:ℝ)*d) (v : ℕ) :
    ∃ i : ℤ, (d:ℝ)*((v:ℝ)*x-8*i) = res v p d := by
  let q := v*p/(8*d)
  have eq : res v p d + 8*d*q = v*p := Nat.mod_add_div _ _
  have eq' : (res v p d:ℝ) + 8*d*q = (v:ℝ)*p := by exact_mod_cast eq
  use (q:ℤ) + v*k
  push_cast
  linarith only [eq', congrArg ((v:ℝ) * ·) hx]

theorem strip_iff {p m d : ℕ} {x y : ℝ} {k : ℤ}
    (hd : 0 < d) (hx : (d:ℝ)*x = p+8*(k:ℝ)*d) (hy : (d:ℝ)*(y-x)=m)
    (v : ℕ) : strip v p m d = true ↔ Band v x y := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨i,eq⟩ := residue hx v
  have er : (d:ℝ)*((v:ℝ)*y-8*i) = res v p d + (v:ℝ)*m := by
    linarith only [eq,congrArg ((v:ℝ) * ·) hy]
  simp only [strip,decide_eq_true_eq]
  constructor
  · intro test
    have h : (d:ℝ) ≤ res v p d ∧ (res v p d:ℝ)+v*m ≤ 7*d := by exact_mod_cast test
    refine ⟨i,?_,?_⟩ <;> apply (mul_le_mul_iff_right₀ dp).mp <;> linarith only [h,eq,er]
  · rintro ⟨j,lo,hi⟩
    have lower := mul_le_mul_of_nonneg_left lo dp.le
    have upper := mul_le_mul_of_nonneg_left hi dp.le
    have ji : j = i := by
      rcases lt_trichotomy j i with h|h|h
      · have ji : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
        have nn : 0 ≤ (res v p d:ℝ) + v*m := by positivity
        linarith only [er,upper,mul_le_mul_of_nonneg_left ji dp.le,nn,dp]
      · exact h
      · have ij : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
        have lt : (res v p d:ℝ) < 8*d := by
          exact_mod_cast (show res v p d < 8*d from Nat.mod_lt _ (by omega))
        linarith only [eq,lower,mul_le_mul_of_nonneg_left ij dp.le,lt,dp]
    subst j
    have h : (d:ℝ) ≤ res v p d ∧ (res v p d:ℝ)+v*m ≤ 7*d := by
      constructor <;> linarith only [eq,er,lower,upper]
    exact_mod_cast h

theorem strip_point {v p d : ℕ} {x : ℝ} {k : ℤ}
    (hd : 0 < d) (hx : (d:ℝ)*x = p+8*(k:ℝ)*d)
    (h : strip v p 0 d = true) : Good v x :=
  (strip_iff hd hx (by simp : (d:ℝ)*(x-x)=((0:ℕ):ℝ)) v).mp h

def allStrips (a b p m d : ℕ) : Bool :=
  (speeds a b).all fun v => strip v p m d

theorem allStrips_iff {p m d : ℕ} {x y : ℝ} {k : ℤ}
    (hd : 0 < d) (hx : (d:ℝ)*x = p+8*(k:ℝ)*d) (hy : (d:ℝ)*(y-x)=m)
    (a b : ℕ) : allStrips a b p m d = true ↔ Segment a b x y := by
  simp only [allStrips,List.all_eq_true,strip_iff hd hx hy]
  constructor
  · intro valid
    have dp : 0 < (d:ℝ) := by exact_mod_cast hd
    refine ⟨?_,Six.iff_forall.mpr ?_⟩
    · apply (mul_le_mul_iff_right₀ dp).mp
      linarith only [hy,Nat.cast_nonneg (α:=ℝ) m]
    · intro v r
      obtain ⟨n,hn,rfl⟩ := row_nat.mp r
      exact valid n hn
  · intro g v r
    exact Six.iff_forall.mp g.2 v (row_nat.mpr ⟨v,r,rfl⟩)

def edgeTest (a b p d : ℕ) : Bool :=
  allStrips a b p 0 d && (speeds a b).any fun v => wall v p d

theorem edgeTest_sound {a b p d : ℕ} (hd : 0 < d)
    (test : edgeTest a b p d = true) : Edge a b ((p:ℝ)/d) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hx : (d:ℝ)*((p:ℝ)/d) = p+8*((0:ℤ):ℝ)*d := by
    rw [mul_div_cancel₀ _ dp.ne']; simp
  simp only [edgeTest,Bool.and_eq_true,List.any_eq_true] at test
  obtain ⟨safe,v,mem,w⟩ := test
  obtain ⟨i,eq⟩ := residue hx v
  refine ⟨?_,v,row_nat.mpr ⟨v,mem,rfl⟩,i,?_⟩
  · apply Six.iff_forall.mpr
    intro u r
    obtain ⟨n,hn,rfl⟩ := row_nat.mp r
    exact strip_point hd hx (List.all_eq_true.mp safe n hn)
  · simp only [wall,decide_eq_true_eq] at w
    rcases w with h|h
    · left
      rw [h] at eq
      apply mul_left_cancel₀ dp.ne'
      linarith
    · right
      rw [h] at eq
      push_cast at eq
      apply mul_left_cancel₀ dp.ne'
      linarith

end Eleven
