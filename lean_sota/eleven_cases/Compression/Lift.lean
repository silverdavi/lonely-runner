import Compression.Polygon

/-! Affine lifts to a short arc. Ordinary laps throughout this file. -/
namespace Eleven.Large.Polygon

structure Form where
  c : ℝ
  x : ℝ
  y : ℝ

noncomputable def Form.atPt (f : Form) (p : Pt) : ℝ := f.c+f.x*p.1+f.y*p.2

def In (l h r : ℝ) := l≤r ∧ r≤h
def Wrapped (l h r : ℝ) := ∃ k : ℤ, In l h (r-k)

variable {l h : ℝ} {F : Form}

/-- The only lift in an extension by one arc length on both sides. -/
theorem unwrap (narrow : h-l<1/2) {r : ℝ} (modulo : Wrapped l h r)
    (low : 2*l-h ≤ r) (high : r ≤ 2*h-l) : In l h r := by
  obtain ⟨k,a,b⟩ := modulo
  have A : (-1:ℝ)<k := by linarith
  have B : (k:ℝ)<1 := by linarith
  have ha : (-1:ℤ)<k := by exact_mod_cast A
  have hb : k<1 := by exact_mod_cast B
  rw [show k=0 by omega,Int.cast_zero,sub_zero] at a b
  exact ⟨a,b⟩

theorem midpoint (narrow : h-l<1/2) {a b c : Pt}
    (mid : a.1+c.1=2*b.1 ∧ a.2+c.2=2*b.2)
    (left : In l h (F.atPt a)) (middle : In l h (F.atPt b))
    (right : Wrapped l h (F.atPt c)) : In l h (F.atPt c) := by
  have x : (a.1:ℝ) + c.1 = 2*b.1 := by exact_mod_cast mid.1
  have y : (a.2:ℝ) + c.2 = 2*b.2 := by exact_mod_cast mid.2
  have eq : F.atPt a + F.atPt c = 2*F.atPt b := by
    unfold Form.atPt
    linarith only [congrArg (F.x * ·) x,congrArg (F.y * ·) y]
  apply unwrap narrow right <;> linarith [left.1,left.2,middle.1,middle.2]

theorem interpolate {p q r : Pt} (pos : 0 < det p q) (sec : Sector p q r)
    (o : In l h F.c) (a : In l h (F.atPt p)) (b : In l h (F.atPt q)) :
    In l h (F.atPt r) := by
  have d : 0 < (det p q:ℝ) := by exact_mod_cast pos
  have x : 0 ≤ (det r q:ℝ) := by exact_mod_cast sec.2.1
  have y : 0 ≤ (det p r:ℝ) := by exact_mod_cast sec.1
  have z : 0 ≤ (det p q:ℝ) - det r q - det p r := by
    exact_mod_cast (show 0 ≤ det p q-det r q-det p r by linarith [sec.2.2])
  have eq : det p q * F.atPt r =
      det r q * F.atPt p + det p r * F.atPt q + (det p q-det r q-det p r : ℝ) * F.c := by
    unfold Form.atPt det
    push_cast
    ring
  constructor
  · apply le_of_mul_le_mul_left _ d
    linarith only [eq,mul_le_mul_of_nonneg_left a.1 x,mul_le_mul_of_nonneg_left b.1 y,
      mul_le_mul_of_nonneg_left o.1 z]
  · apply le_of_mul_le_mul_left _ d
    linarith only [eq,mul_le_mul_of_nonneg_left a.2 x,mul_le_mul_of_nonneg_left b.2 y,
      mul_le_mul_of_nonneg_left o.2 z]

/-- Extend lifts from (0,0), (1,0) and (0,1) to an affine function
congruent to the ordinary phase of the associated speed. -/
theorem extend (z : ℝ) (a : Wrapped l h (49511523*z))
    (b : Wrapped l h (49510522*z)) (c : Wrapped l h (49584564*z)) :
    ∃ F : Form, In l h F.c ∧ In l h (F.atPt (1,0)) ∧ In l h (F.atPt (0,1)) ∧
      ∀ p, ∃ k : ℤ, F.atPt p = speed p*z-k := by
  obtain ⟨k₀,a⟩ := a
  obtain ⟨k₁,b⟩ := b
  obtain ⟨k₂,c⟩ := c
  refine ⟨⟨49511523*z-k₀,-1001*z+k₀-k₁,73041*z+k₀-k₂⟩,a,?_,?_,?_⟩
  · norm_num [Form.atPt,In] at b ⊢
    constructor <;> linarith
  · norm_num [Form.atPt,In] at c ⊢
    constructor <;> linarith
  · intro p
    refine ⟨k₀+(k₁-k₀)*p.1+(k₂-k₀)*p.2,?_⟩
    unfold Form.atPt speed
    push_cast
    ring

end Eleven.Large.Polygon
