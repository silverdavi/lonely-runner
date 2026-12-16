import Example.Count

/-! Reduced coordinates for the lattice points associated with the 49,704
blockers. A unimodular transformation makes the full polygon small. -/
namespace Eleven.Large.Polygon

abbrev Pt := ℤ × ℤ

def speed (p : Pt) : ℤ := 49511523-1001*p.1+73041*p.2

def point (w m : ℤ) : Pt :=
  (57061*(w-49511523)-73041*(m-38679331),782*(w-49511523)-1001*(m-38679331))

def Triangle (i j : ℤ) :=
  1001*i-73041*j ≤ 1507520 ∧ -3247*i+29119*j ≤ 1513059 ∧ 3993*i+76303*j ≤ 2685860

theorem coordinates (w : ℕ) (hw : w ∈ candidates) :
    ∃ p : Pt, speed p = w ∧ Triangle p.1 p.2 := by
  obtain ⟨h,blk⟩ := (mem_candidates w).mp hw
  have ok := (block_test w).mp blk
  refine ⟨point w (top w),?_,?_⟩
  · simp only [speed,point]
    ring
  · simp only [Triangle,point]
    unfold H at h
    unfold bot top at *
    omega

def Inside (i j : ℤ) :=
  i-68*j ≤ 1456 ∧ i+19*j ≤ 673 ∧ 19*i+363*j ≤ 12779 ∧ 9*i+172*j ≤ 6054 ∧
  7*i+134*j ≤ 4716 ∧ j ≤ 40 ∧ -i+9*j ≤ 467 ∧ -31*i+278*j ≤ 14445 ∧
  -30 ≤ j ∧ i-73*j ≤ 1506

set_option maxHeartbeats 1000000 in
theorem round_in {i j : ℤ} (t : Triangle i j) : Inside i j := by
  obtain ⟨t₀,t₁,t₂⟩ := t
  have f₁ : i+19*j ≤ 673 := by omega
  have f₃ : 9*i+172*j ≤ 6054 := by omega
  have f₅ : j ≤ 40 := by omega
  have f₆ : -i+9*j ≤ 467 := by omega
  have f₇ : -31*i+278*j ≤ 14445 := by omega
  have f₈ : -30 ≤ j := by omega
  have f₉ : i-73*j ≤ 1506 := by omega
  have f₀ : i-68*j ≤ 1456 := by by_cases j ≤ -10 <;> omega
  have f₂ : 19*i+363*j ≤ 12779 := by
    by_cases j ≤ -4
    · omega
    by_cases 15 ≤ j
    · omega
    by_contra! h
    have : 19*i+363*j = 12780 := by omega
    omega
  have f₄ : 7*i+134*j ≤ 4716 := by
    by_contra! h
    have : 7*i+134*j = 4717 := by omega
    omega
  exact ⟨f₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉⟩

end Eleven.Large.Polygon

namespace Eleven.Large.Polygon

def det (p q : Pt) := p.1*q.2-p.2*q.1

/-- Membership of r in the triangle with corners 0,p,q (positive orientation). -/
def Sector (p q r : Pt) :=
  0 ≤ det p r ∧ 0 ≤ det r q ∧ det p r + det r q ≤ det p q
abbrev v0 : Pt := (776, -10)
abbrev v1 : Pt := (844, -9)
abbrev v2 : Pt := (749, -4)
abbrev v3 : Pt := (386, 15)
abbrev v4 : Pt := (42, 33)
abbrev v5 : Pt := (-92, 40)
abbrev v6 : Pt := (-107, 40)
abbrev v7 : Pt := (-179, 32)
abbrev v8 : Pt := (-735, -30)
abbrev v9 : Pt := (-684, -30)

set_option maxHeartbeats 1000000 in
theorem fan {p : Pt} (h : Inside p.1 p.2) :
    Sector v0 v1 p ∨
    Sector v1 v2 p ∨
    Sector v2 v3 p ∨
    Sector v3 v4 p ∨
    Sector v4 v5 p ∨
    Sector v5 v6 p ∨
    Sector v6 v7 p ∨
    Sector v7 v8 p ∨
    Sector v8 v9 p ∨
    Sector v9 v0 p := by
  have flip (v : Pt) : det p v = -det v p := by unfold det; ring
  have sides :
      det v0 p + det p v1 ≤ det v0 v1 ∧
      det v1 p + det p v2 ≤ det v1 v2 ∧
      det v2 p + det p v3 ≤ det v2 v3 ∧
      det v3 p + det p v4 ≤ det v3 v4 ∧
      det v4 p + det p v5 ≤ det v4 v5 ∧
      det v5 p + det p v6 ≤ det v5 v6 ∧
      det v6 p + det p v7 ≤ det v6 v7 ∧
      det v7 p + det p v8 ≤ det v7 v8 ∧
      det v8 p + det p v9 ≤ det v8 v9 ∧
      det v9 p + det p v0 ≤ det v9 v0 := by
    simp only [det]
    unfold Inside at h
    omega
  have a : 0 ≤ det v0 p ∨ 0 ≤ det v4 p ∨ 0 ≤ det v8 p := by
    simp only [det]; omega
  have b : det v0 p ≤ 0 ∨ det v4 p ≤ 0 ∨ det v8 p ≤ 0 := by
    simp only [det]; omega
  simp only [Sector,flip] at sides ⊢
  omega

end Eleven.Large.Polygon
