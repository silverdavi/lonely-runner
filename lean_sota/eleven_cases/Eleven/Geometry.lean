import Eleven.Basic

/-!
A local certificate for long segments. The only combinatorics is a system
of six inequalities on four integers (Lemma Cell.labels).
-/
namespace Eleven

/-- Start at x,y modulo 8. The two coordinate increments are u,v.
The four strip indices refer, in order, to the last four forms. -/
structure Cell (x y u v : ℝ) (i j k l : ℤ) : Prop where
  a₀ : 1 ≤ x
  a₁ : x+u ≤ 7
  b₀ : 1 ≤ y
  b₁ : y+v ≤ 7
  c₀ : 8*i+1 ≤ 3*x+y
  c₁ : 3*(x+u)+(y+v) ≤ 8*i+7
  d₀ : 8*j+1 ≤ 2*x+2*y
  d₁ : 2*(x+u)+2*(y+v) ≤ 8*j+7
  e₀ : 8*k+1 ≤ 3*x+2*y
  e₁ : 3*(x+u)+2*(y+v) ≤ 8*k+7
  f₀ : 8*l+1 ≤ 4*x+2*y
  f₁ : 4*(x+u)+2*(y+v) ≤ 8*l+7

theorem to_cell {a b s t : ℝ} (g : Segment a b s t) :
    ∃ (m n i j k l : ℤ) (x y : ℝ),
      a*s = 8*m+x ∧ b*s = 8*n+y ∧
      Cell x y (a*(t-s)) (b*(t-s)) i j k l := by
  rcases g.2 with ⟨⟨m,h₁,h₂⟩,⟨n,h₃,h₄⟩,⟨i,h₅,h₆⟩,
    ⟨j,h₇,h₈⟩,⟨k,h₉,h₁₀⟩,⟨l,h₁₁,h₁₂⟩⟩
  refine ⟨m,n,i-3*m-n,j-2*m-2*n,k-3*m-2*n,l-4*m-2*n,
    a*s-8*m,b*s-8*n,by ring,by ring,?_⟩
  constructor <;> push_cast <;> linarith

theorem of_cell {a b s t x y : ℝ} {m n i j k l : ℤ}
    (st : s ≤ t) (hx : a*s = 8*m+x) (hy : b*s = 8*n+y)
    (c : Cell x y (a*(t-s)) (b*(t-s)) i j k l) :
    Segment a b s t := by
  rcases c with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩
  refine ⟨st,⟨m,?_,?_⟩,⟨n,?_,?_⟩,⟨i+3*m+n,?_,?_⟩,⟨j+2*m+2*n,?_,?_⟩,
    ⟨k+3*m+2*n,?_,?_⟩,⟨l+4*m+2*n,?_,?_⟩⟩ <;> push_cast <;> linarith

theorem Cell.reflect {x y u v : ℝ} {i j k l : ℤ} (c : Cell x y u v i j k l) :
    Cell (8-x-u) (8-y-v) u v (3-i) (3-j) (4-k) (5-l) := by
  rcases c with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩
  constructor <;> push_cast <;> linarith

private theorem index_bounds (z lo hi : ℤ)
    (p : (lo:ℝ)-1 < z) (q : (z:ℝ) < hi+1) :
    lo ≤ z ∧ z ≤ hi := by
  have h : lo-1 < z := by exact_mod_cast p
  have h' : z < hi+1 := by exact_mod_cast q
  omega

/-- Which cells can carry a chord with (2a+2b)*length > 3/2?
The inequalities come from the additive identities on the six speeds. -/
theorem Cell.labels {x y u v : ℝ} {i j k l : ℤ} (c : Cell x y u v i j k l)
    (hu : 0 < u) (long : 3 < 4*u+4*v) :
    (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=1 ∧ j=1 ∧ k=2 ∧ l=2) ∨
    (i=2 ∧ j=2 ∧ k=2 ∧ l=3) ∨ (i=2 ∧ j=2 ∧ k=3 ∧ l=3) := by
  have h₁ : 0 ≤ 2*l-2*i-j ∧ 2*l-2*i-j ≤ 1 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,long,c.c₀,c.c₁,c.d₀,c.d₁,c.f₀,c.f₁]
  have h₂ : -1 ≤ 3*j-2*k ∧ 3*j-2*k ≤ 2 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,long,c.b₀,c.b₁,c.d₀,c.d₁,c.e₀,c.e₁]
  have h₃ : -1 ≤ i-k ∧ i-k ≤ 0 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,long,c.b₀,c.b₁,c.c₀,c.c₁,c.e₀,c.e₁]
  have h₄ : 1 ≤ l ∧ l ≤ 4 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,long,c.a₀,c.a₁,c.b₀,c.b₁,c.f₀,c.f₁]
  have h₅ : -3 ≤ j-2*i ∧ j-2*i ≤ 0 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,long,c.a₀,c.a₁,c.c₀,c.c₁,c.d₀,c.d₁]
  have h₆ : 0 ≤ 2*j-l ∧ 2*j-l ≤ 1 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,long,c.b₀,c.b₁,c.d₀,c.d₁,c.f₀,c.f₁]
  omega

/-- In the two forward cells the relevant wall is reached after
an increment between 7/2 and 15/4 in the fifth phase. -/
theorem Cell.forward {x y u v : ℝ} {i j k l : ℤ} (c : Cell x y u v i j k l)
    (hu : 0 < u) (long : 3 < 4*u+4*v)
    (forward : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3)) :
    ∃ d : ℝ, 7 ≤ 2*d ∧ 4*d ≤ 15 ∧
      ∀ p q : ℝ, 0 < p → 2*p ≤ q → 3*p+2*q = d →
      Cell (x+p) (y+q) 0 0 i j (k+1) l ∧ 3*(x+p)+2*(y+q) = 8*((k+1:ℤ):ℝ)+1 := by
  rcases forward with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have z := c.b₀
    have w := c.f₀
    have e := c.e₁
    push_cast at w e
    refine ⟨17-(3*x+2*y),by linarith,by linarith,?_⟩
    intro p q hp hq eq
    have e' : 3*(x+p)+2*(y+q)=17 := by linarith
    have x₀ : 2 ≤ x+p := by linarith
    have x₁ : 3*(x+p) ≤ 13 := by linarith
    constructor
    · constructor <;> push_cast <;> linarith only [e',x₀,x₁]
    · push_cast; linarith
  · have z := c.c₀
    have w := c.d₀
    have e := c.e₁
    push_cast at z w e
    refine ⟨25-(3*x+2*y),by linarith,by linarith,?_⟩
    intro p q hp hq eq
    have e' : 3*(x+p)+2*(y+q)=25 := by linarith
    have x₀ : 11 ≤ 3*(x+p) := by linarith
    have x₁ : x+p ≤ 6 := by linarith
    constructor
    · constructor <;> push_cast <;> linarith only [e',x₀,x₁]
    · push_cast; linarith

end Eleven
