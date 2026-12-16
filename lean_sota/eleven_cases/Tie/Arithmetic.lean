import Eleven

/-! Equal lengths imply the same incoming wall, except that two walls
can coincide at a corner. -/
namespace Eleven.Tie

inductive Side where | ph | py | qc | qd
open Side

noncomputable def X (d : ℝ) : Side → ℝ
  | ph => 15/4-d
  | py => 15/4+d/3
  | qc => 17/4-d/3
  | qd => 17/4+d

noncomputable def Y (d : ℝ) : Side → ℝ
  | ph => 1+2*d
  | py => 1
  | qc => 17/4+d
  | qd => 17/4-d

def Arrives (a b : ℕ) (s d : ℝ) (l : Side) : Prop :=
  ∃ i j : ℤ, (a:ℝ)*s=8*i+X d l ∧ (b:ℝ)*s=8*j+Y d l

variable {a b : ℕ} {s t d : ℝ} {l m : Side}

def f (a b : ℕ) : ℤ := 15*(b:ℤ)-4*a
def g (a b : ℕ) : ℤ := 17*((b:ℤ)-a)

def Loss (a b : ℕ) (d : ℝ) (k : ℤ) : Side → Prop
  | ph => ((f a b+32*k:ℤ):ℝ)=(8*(a:ℝ)+4*b)*d
  | py => ((f a b+32*k:ℤ):ℝ)= -4*(b:ℝ)*d/3
  | qc => ((g a b+32*k:ℤ):ℝ)=(12*(a:ℝ)+4*b)*d/3
  | qd => ((g a b+32*k:ℤ):ℝ)= -(4*(a:ℝ)+4*b)*d

theorem Arrives.loss (h : Arrives a b s d l) : ∃ k, Loss a b d k l := by
  obtain ⟨i,j,ha,hb⟩ := h
  refine ⟨(b:ℤ)*i-a*j,?_⟩
  cases l <;> simp only [X,Y,Loss,f,g] at ha hb ⊢ <;> push_cast <;>
    linarith only [congrArg ((b:ℝ) * ·) ha,congrArg ((a:ℝ) * ·) hb]

theorem integral (cop : a.Coprime b) {c : ℝ} {i j : ℤ}
    (ha : c*a=i) (hb : c*b=j) : ∃ k : ℤ, c=k := by
  have gcd := Nat.gcd_eq_gcd_ab a b
  rw [cop.gcd_eq_one] at gcd
  have eq : (1:ℝ)=(a:ℝ)*a.gcdA b+(b:ℝ)*a.gcdB b := by exact_mod_cast gcd
  refine ⟨i*a.gcdA b+j*a.gcdB b,?_⟩
  push_cast
  linarith only [congrArg (c * ·) eq,congrArg (· * (a.gcdA b:ℝ)) ha,
    congrArg (· * (a.gcdB b:ℝ)) hb]

private theorem both_even (cop : a.Coprime b) (ha : 2∣a) (hb : 2∣b) : False := by
  have dv := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at dv
  omega

private theorem zero_or_eighth (lo : 0≤d) (hi : d<1/4) (he : ∃ i : ℤ, 8*d=i) :
    d=0 ∨ d=1/8 := by
  obtain ⟨i,e⟩ := he
  have l : 0≤(i:ℝ) := by linarith
  have h : (i:ℝ)<2 := by linarith
  have li : 0≤i := by exact_mod_cast l
  have hi' : i<2 := by exact_mod_cast h
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> push_cast at e <;>
    first | (left; linarith) | (right; linarith)

private theorem sameP (cop : a.Coprime b) (lo : 0≤d) (hi : d<1/4) {i j : ℤ}
    (e : Loss a b d i ph) (u : Loss a b d j py) : d=0 := by
  simp only [Loss] at e u
  have ht : ∃ z : ℤ, 8*d=z := by
    apply integral cop (i:=f a b+32*i+3*(f a b+32*j)) (j:= -6*(f a b+32*j)) <;>
      push_cast at * <;> linarith only [e,u]
  rcases zero_or_eighth lo hi ht with h|h
  · exact h
  rw [h] at e u
  have B : 6*(f a b+32*j)= -(b:ℤ) := by
    exact_mod_cast (show 6*((f a b+32*j:ℤ):ℝ)= -(b:ℝ) by linarith only [u])
  have A : 2*(f a b+32*i)=2*(a:ℤ)+b := by
    exact_mod_cast (show 2*((f a b+32*i:ℤ):ℝ)=2*(a:ℝ)+b by linarith only [e])
  exact (both_even cop (by omega) (by omega)).elim

private theorem sameQ (cop : a.Coprime b) (lo : 0≤d) (hi : d<1/4) {i j : ℤ}
    (e : Loss a b d i qc) (u : Loss a b d j qd) : d=0 := by
  simp only [Loss] at e u
  have ht : ∃ z : ℤ, 8*d=z := by
    apply integral cop (i:=3*(g a b+32*i)+(g a b+32*j)) (j:= -3*(g a b+32*j)-3*(g a b+32*i)) <;>
      push_cast at * <;> linarith only [e,u]
  rcases zero_or_eighth lo hi ht with h|h
  · exact h
  rw [h] at e u
  have B : 2*(g a b+32*j)= -((a:ℤ)+b) := by
    exact_mod_cast (show 2*((g a b+32*j:ℤ):ℝ)= -((a:ℝ)+b) by linarith only [u])
  have A : 6*(g a b+32*i)=3*(a:ℤ)+b := by
    exact_mod_cast (show 6*((g a b+32*i:ℤ):ℝ)=3*(a:ℝ)+b by linarith only [e])
  exact (both_even cop (by omega) (by omega)).elim

private theorem different (cop : a.Coprime b) (lo : 0≤d) (hi : d<1/4) {i j : ℤ}
    (p : Loss a b d i ph ∨ Loss a b d i py)
    (q : Loss a b d j qc ∨ Loss a b d j qd) : False := by
  simp only [Loss] at p q
  have ht : ∃ z : ℤ, 4*d=z := by
    let F := f a b+32*i
    let G := g a b+32*j
    rcases p with e|e <;> rcases q with h|h
    · apply integral cop (i:=3*G-F) (j:=3*F-6*G) <;> unfold F G <;>
        push_cast at * <;> linarith only [e,h]
    · apply integral cop (i:=F+G) (j:= -F-2*G) <;> unfold F G <;>
        push_cast at * <;> linarith only [e,h]
    · apply integral cop (i:=F+G) (j:= -3*F) <;> unfold F <;> (try unfold G) <;>
        push_cast at * <;> linarith only [e,h]
    · apply integral cop (i:=3*F-G) (j:= -3*F) <;> unfold F <;> (try unfold G) <;>
        push_cast at * <;> linarith only [e,h]
  obtain ⟨z,h⟩ := ht
  have l : 0≤(z:ℝ) := by linarith
  have r : (z:ℝ)<1 := by linarith
  have ll : 0≤z := by exact_mod_cast l
  have rr : z<1 := by exact_mod_cast r
  rw [show z=0 by omega] at h
  have zero : d=0 := by push_cast at h; linarith
  have a₀ : f a b+32*i=0 := by
    exact_mod_cast (show ((f a b+32*i:ℤ):ℝ)=0 by rcases p with e|e <;> simpa [zero] using e)
  have b₀ : g a b+32*j=0 := by
    exact_mod_cast (show ((g a b+32*j:ℤ):ℝ)=0 by rcases q with e|e <;> simpa [zero] using e)
  unfold f at a₀
  unfold g at b₀
  exact both_even cop (by omega) (by omega)

theorem same_corner (cop : a.Coprime b) (lo : 0≤d) (hi : d<1/4)
    (p : Arrives a b s d l) (q : Arrives a b t d m) :
    X d l=X d m ∧ Y d l=Y d m := by
  obtain ⟨i,e⟩ := p.loss
  obtain ⟨j,h⟩ := q.loss
  cases l <;> cases m
  · exact ⟨rfl,rfl⟩
  · rw [sameP cop lo hi e h]; norm_num [X,Y]
  · exact (different cop lo hi (.inl e) (.inl h)).elim
  · exact (different cop lo hi (.inl e) (.inr h)).elim
  · rw [sameP cop lo hi h e]; norm_num [X,Y]
  · exact ⟨rfl,rfl⟩
  · exact (different cop lo hi (.inr e) (.inl h)).elim
  · exact (different cop lo hi (.inr e) (.inr h)).elim
  · exact (different cop lo hi (.inl h) (.inl e)).elim
  · exact (different cop lo hi (.inr h) (.inl e)).elim
  · exact ⟨rfl,rfl⟩
  · rw [sameQ cop lo hi e h]; norm_num [X,Y]
  · exact (different cop lo hi (.inl h) (.inr e)).elim
  · exact (different cop lo hi (.inr h) (.inr e)).elim
  · rw [sameQ cop lo hi h e]; norm_num [X,Y]
  · exact ⟨rfl,rfl⟩

theorem same_lift (cop : a.Coprime b) (lo : 0≤d) (hi : d<1/4)
    (p : Arrives a b s d l) (q : Arrives a b t d m) : ∃ k : ℤ, t=s+8*k := by
  obtain ⟨x,y⟩ := same_corner cop lo hi p q
  obtain ⟨i,j,u,v⟩ := p
  obtain ⟨i',j',u',v'⟩ := q
  obtain ⟨k,h⟩ := integral cop (c:=(t-s)/8) (i:=i'-i) (j:=j'-j)
    (by push_cast; linarith only [u,u',x]) (by push_cast; linarith only [v,v',y])
  exact ⟨k,by linarith⟩

end Eleven.Tie
