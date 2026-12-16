import Seven.Edges

/-! All maximal long crossings in the narrow range enter on one of six
edges, and they reach their designated exit walls. -/
namespace Eleven.Seven
open CellName

private theorem index_bounds (z lo hi : ℤ)
    (p : (lo:ℝ)-1 < z) (q : (z:ℝ) < hi+1) :
    lo ≤ z ∧ z ≤ hi := by
  have h : lo-1 < z := by exact_mod_cast p
  have h' : z < hi+1 := by exact_mod_cast q
  omega

/-- Which cells can carry a chord with (4a+2b)*length > 3/2?
The inequalities come from the additive identities on the six speeds. -/
theorem labels {x y u v : ℝ} {i j k l : ℤ} (c : Cell x y u v i j k l)
    (hu : 0 < u) (hv : 0 < v) (long : 3 < 8*u+4*v) :
    (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=1 ∧ j=1 ∧ k=2 ∧ l=2) ∨
    (i=2 ∧ j=2 ∧ k=2 ∧ l=3) ∨ (i=2 ∧ j=2 ∧ k=3 ∧ l=3) ∨
    (i=2 ∧ j=1 ∧ k=2 ∧ l=3) ∨ (i=1 ∧ j=2 ∧ k=2 ∧ l=2) := by
  have h₁ : 0 ≤ 2*l-2*i-j ∧ 2*l-2*i-j ≤ 1 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,hv,long,c.c₀,c.c₁,c.d₀,c.d₁,c.f₀,c.f₁]
  have h₂ : -1 ≤ 3*j-2*k ∧ 3*j-2*k ≤ 2 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,hv,long,c.b₀,c.b₁,c.d₀,c.d₁,c.e₀,c.e₁]
  have h₃ : -1 ≤ i-k ∧ i-k ≤ 0 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,hv,long,c.b₀,c.b₁,c.c₀,c.c₁,c.e₀,c.e₁]
  have h₄ : 1 ≤ l ∧ l ≤ 4 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,hv,long,c.a₀,c.a₁,c.b₀,c.b₁,c.f₀,c.f₁]
  have h₅ : -3 ≤ j-2*i ∧ j-2*i ≤ 0 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,hv,long,c.a₀,c.a₁,c.c₀,c.c₁,c.d₀,c.d₁]
  have h₆ : -1 ≤ 2*j-l ∧ 2*j-l ≤ 2 := by
    apply index_bounds <;> push_cast <;>
      linarith only [hu,hv,long,c.b₀,c.b₁,c.d₀,c.d₁,c.f₀,c.f₁]
  have lcases : l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
  have jcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases jcases with rfl|rfl|rfl|rfl <;> rcases lcases with rfl|rfl|rfl|rfl <;> omega

private theorem lower_wall {x z : ℝ} {i j k : ℤ}
    (phase : z=8*i+x) (contact : z=8*k+1) (lo : 8*j+1≤x) (hi : x≤8*j+7) :
    x=8*j+1 := by
  have t : (i:ℝ)+j≤k := by linarith
  have s : (k:ℝ)<i+j+1 := by linarith
  have base : i+j≤k := by exact_mod_cast t
  have one : k<i+j+1 := by exact_mod_cast s
  rw [show k=i+j by omega] at contact
  push_cast at contact
  linarith

def Start (x y : ℝ) (i j k l : ℤ) : Prop :=
  x=1 ∨ y=1 ∨ 3*x+y=8*i+1 ∨ 2*x+2*y=8*j+1 ∨ 3*x+2*y=8*k+1 ∨ 4*x+2*y=8*l+1

def Finish (x y : ℝ) (i j k l : ℤ) : Prop :=
  x=7 ∨ y=7 ∨ 3*x+y=8*i+7 ∨ 2*x+2*y=8*j+7 ∨ 3*x+2*y=8*k+7 ∨ 4*x+2*y=8*l+7

variable {a b s t x y : ℝ} {m n i j k l : ℤ}

theorem start (g : Longest a b s t) (ap : 0<a) (bp : 0<b)
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (cell : Cell x y (a*(t-s)) (b*(t-s)) i j k l) :
    Start x y i j k l := by
  have u := mul_nonneg ap.le (sub_nonneg.mpr g.1.1)
  have v := mul_nonneg bp.le (sub_nonneg.mpr g.1.1)
  obtain ⟨w,row,r,e⟩ := g.lower ap bp
  rcases row with rfl|rfl|rfl|rfl|rfl|rfl
  · left
    simpa using (lower_wall (j:=0) hx e (by simpa using cell.a₀)
      (by push_cast; linarith [cell.a₁]))
  · right; left
    simpa using (lower_wall (j:=0) hy e (by simpa using cell.b₀)
      (by push_cast; linarith [cell.b₁]))
  · right; right; left
    exact lower_wall (i:=3*m+n) (by push_cast; linarith) e cell.c₀ (by linarith [cell.c₁])
  · right; right; right; left
    exact lower_wall (i:=2*m+2*n) (by push_cast; linarith) e cell.d₀ (by linarith [cell.d₁])
  · right; right; right; right; left
    exact lower_wall (i:=3*m+2*n) (by push_cast; linarith) e cell.e₀ (by linarith [cell.e₁])
  · right; right; right; right; right
    exact lower_wall (i:=4*m+2*n) (by push_cast; linarith) e cell.f₀ (by linarith [cell.f₁])

theorem finish (g : Longest a b s t) (ap : 0<a) (bp : 0<b)
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (cell : Cell x y (a*(t-s)) (b*(t-s)) i j k l) :
    Finish (x+a*(t-s)) (y+b*(t-s)) i j k l := by
  have rev := cell.reflect
  rw [show t-s= -s- -t by ring] at rev
  have h := start (m:= -m-1) (n:= -n-1) g.neg ap bp
    (by push_cast; linarith) (by push_cast; linarith) rev
  unfold Finish
  unfold Start at h
  push_cast at h
  rcases h with e|e|e|e|e|e
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; left; linarith
  · right; right; right; right; right; linarith

def Exit (c : CellName) (A B L dx dy : ℝ) : Prop :=
  match c with
  | R => (2*A+2*B)*L + 2*dx+2*dy = 3/2
  | _ => (3*A+2*B)*L + 3*dx+2*dy = 7/4

def Shape (x y a b L : ℝ) : Prop :=
  ∃ (c : CellName) (dx dy d : ℝ),
    x=(X c:ℝ)/4+dx ∧ y=(Y c:ℝ)/4+dy ∧ 0≤d ∧ Incoming c dx dy d ∧
    Exit c a b L dx dy ∧
    (match c with
     | R => (2*a+2*b)*L+d=3/2
     | _ => (3*a+2*b)*L+d=7/4)

def Forward (i j k l : ℤ) :=
  (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3) ∨
  (i=2 ∧ j=1 ∧ k=2 ∧ l=3)

set_option maxHeartbeats 2200000 in
theorem shape {L : ℝ} (cell : Cell x y (a*L) (b*L) i j k l)
    (first : Start x y i j k l) (last : Finish (x+a*L) (y+b*L) i j k l)
    (ax : 0<a*L) (_bx : 0<b*L) (cap : (4*a+2*b)*L<2)
    (e : 168/100<(3*a+2*b)*L) (_d : 135/100<(2*a+2*b)*L)
    (o : Forward i j k l) : Shape x y a b L := by
  obtain ⟨a₀,a₁,b₀,b₁,c₀,c₁,d₀,d₁,e₀,e₁,f₀,f₁⟩ := cell
  unfold Start at first
  unfold Finish at last
  rcases o with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    push_cast at first last c₀ c₁ d₀ d₁ e₀ e₁ f₀ f₁
  · have left : 4*x+2*y=17 ∨ y=1 := by
      rcases first with h|h|h|h|h|h <;> first | (left; linarith) | (right; linarith)
    have right : 3*(x+a*L)+2*(y+b*L)=15 := by
      rcases last with h|h|h|h|h|h <;> linarith
    refine ⟨P,x-15/4,y-1,3*x+2*y-53/4,?_,?_,?_,?_,?_,?_⟩
    all_goals norm_num [X,Y,Incoming,Exit]
    all_goals try linarith
    rcases left with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · have left : 3*x+y=17 ∨ 2*x+2*y=17 := by
      rcases first with h|h|h|h|h|h <;> first | (left; linarith) | (right; linarith)
    have right : 3*(x+a*L)+2*(y+b*L)=23 := by
      rcases last with h|h|h|h|h|h <;> linarith
    refine ⟨Q,x-17/4,y-17/4,3*x+2*y-85/4,?_,?_,?_,?_,?_,?_⟩
    all_goals norm_num [X,Y,Incoming,Exit]
    all_goals try linarith
    rcases left with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · have left : 4*x+2*y=25 ∨ y=1 := by
      rcases first with h|h|h|h|h|h <;> first | (left; linarith) | (right; linarith)
    have right : 2*(x+a*L)+2*(y+b*L)=15 := by
      rcases last with h|h|h|h|h|h <;> linarith
    refine ⟨R,x-23/4,y-1,2*x+2*y-27/2,?_,?_,?_,?_,?_,?_⟩
    all_goals norm_num [X,Y,Incoming,Exit]
    all_goals try linarith
    rcases left with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith

end Eleven.Seven
