import Eleven

/-! The actual long crossing for n=1000. The determinant is an integer
multiple of 8. On a hypothetically longer interval it would have to
lie strictly between consecutive such multiples. -/
namespace Eleven.Large

def A : ℕ := 2000000
def B : ℕ := 20002001
def H : ℕ := 48004002

noncomputable def s : ℝ := 162506009 / 26002001
noncomputable def t : ℝ := 287513519 / 46004002
noncomputable def y : ℝ := 628607896 / 100581283
noncomputable def R : ℝ := 379887544 / 100581283

theorem segment : Segment A B s t := by
  refine ⟨?_,⟨1562437,?_,?_⟩,⟨15625938,?_,?_⟩,⟨20313251,?_,?_⟩,⟨34376752,?_,?_⟩,
    ⟨35939189,?_,?_⟩,⟨37501627,?_,?_⟩⟩ <;> norm_num [A,B,s,t]

theorem optimum_clear : Clear A B y := by
  refine ⟨⟨1562437,?_,?_⟩,⟨15625938,?_,?_⟩,⟨20313251,?_,?_⟩,⟨34376752,?_,?_⟩,
    ⟨35939190,?_,?_⟩,⟨37501627,?_,?_⟩⟩ <;> norm_num [A,B,y]

private theorem between {k n : ℤ} (l : (n:ℝ) < k) (r : (k:ℝ) < n+1) : False := by
  have a : n < k := by exact_mod_cast l
  have b : k < n+1 := by exact_mod_cast r
  omega

private theorem impossible {x y L : ℝ} {n i j k l : ℤ}
    (c : Cell x y (2000000*L) (20002001*L) i j k l)
    (det : 20002001*x - 2000000*y = 8*n)
    (h : t-s < L)
    (f : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3)) :
    False := by
  unfold s t at h
  rcases f with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have e := c.e₁
    have b := c.b₀
    have h₀ := c.f₀
    push_cast at e h₀
    apply between (k:=n) (n:=9125937) <;> push_cast <;> linarith
  · have e := c.e₁
    have u := c.c₀
    have v := c.d₀
    push_cast at e u v
    apply between (k:=n) (n:=9563563) <;> push_cast <;> linarith

private theorem rev {x y L : ℝ} {n i j k l : ℤ}
    (c : Cell x y (2000000*L) (20002001*L) i j k l)
    (det : 20002001*x - 2000000*y = 8*n)
    (h : t-s < L)
    (f : (i=1 ∧ j=1 ∧ k=2 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=3 ∧ l=3)) :
    False := by
  apply impossible (n:=18002001-n) c.reflect _ h (by omega)
  push_cast; linarith

theorem longest : Longest A B s t := by
  refine ⟨segment,?_⟩
  intro u v g
  by_contra! h
  obtain ⟨m,n,i,j,k,l,x,y,xs,ys,c⟩ := to_cell g
  norm_num [A,B] at c xs ys
  have det : 20002001*x - 2000000*y = 8*(↑(2000000*n-20002001*m:ℤ):ℝ) := by
    push_cast; linarith
  have long : 3 < 4*(2000000*(v-u))+4*(20002001*(v-u)) := by
    unfold s t at h; linarith
  rcases c.labels (by linarith) long with f|f|f|f
  · exact impossible c det h (.inl f)
  · exact rev c det h (.inl f)
  · exact impossible c det h (.inr f)
  · exact rev c det h (.inr f)

theorem ordinary_longest : LongestGap A B (s/8) (t/8) := by
  apply (longest_iff (by norm_num [A]) (by norm_num [B]) _ _).mpr
  rw [show 8*(s/8)=s by ring,show 8*(t/8)=t by ring]
  exact longest

end Eleven.Large
