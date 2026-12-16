import Tie.Arithmetic
import Adjacent

/-! Orienting two longest intervals so that their phases can be compared. -/
namespace Eleven.Tie
open Side

variable {a b : ℕ} {s t x y u v : ℝ}

noncomputable def loss (a b : ℕ) (s t : ℝ) := 7/4-(3*(a:ℝ)+2*b)*(t-s)

def Center (a b : ℕ) (s t : ℝ) : Prop :=
  0≤loss a b s t ∧ ∃ l : Side, Arrives a b s (loss a b s t) l

set_option maxHeartbeats 1400000 in
private theorem centered {m n i j k l : ℤ}
    (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ)) (ls : Longest a b s t)
    (wide : 3<2*((2*(a:ℝ)+2*b)*(t-s))) (cap : (4*(a:ℝ)+2*b)*(t-s)<2)
    (hx : a*s=8*m+x) (hy : b*s=8*n+y)
    (cell : Cell x y (a*(t-s)) (b*(t-s)) i j k l)
    (o : (i=1 ∧ j=1 ∧ k=1 ∧ l=2) ∨ (i=2 ∧ j=2 ∧ k=2 ∧ l=3)) :
    Center a b s t := by
  have pos := pos_of_mul_pos_right (by linarith : 0 < (2*(a:ℝ)+2*b)*(t-s)) (by positivity)
  have _ax := mul_pos ap pos
  have _bx := mul_pos bp pos
  have first := Seven.start ls ap bp hx hy cell
  have last := Seven.finish ls ap bp hx hy cell
  unfold Seven.Start at first
  unfold Seven.Finish at last
  obtain ⟨a₀,a₁,b₀,b₁,c₀,c₁,d₀,d₁,e₀,e₁,f₀,f₁⟩ := cell
  unfold Center loss
  rcases o with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    push_cast at first last c₀ c₁ d₀ d₁ e₀ e₁ f₀ f₁
  · have left : 4*x+2*y=17 ∨ y=1 := by
      rcases first with h|h|h|h|h|h <;> first | (left; linarith) | (right; linarith)
    have right : 3*(x+a*(t-s))+2*(y+b*(t-s))=15 := by
      rcases last with h|h|h|h|h|h <;> linarith
    refine ⟨by linarith,?_⟩
    rcases left with h|h
    · refine ⟨ph,m,n,?_,?_⟩ <;> simp only [X,Y] <;> linarith only [hx,hy,right,h]
    · refine ⟨py,m,n,?_,?_⟩ <;> simp only [X,Y] <;> linarith only [hx,hy,right,h]
  · have left : 3*x+y=17 ∨ 2*x+2*y=17 := by
      rcases first with h|h|h|h|h|h <;> first | (left; linarith) | (right; linarith)
    have right : 3*(x+a*(t-s))+2*(y+b*(t-s))=23 := by
      rcases last with h|h|h|h|h|h <;> linarith
    refine ⟨by linarith,?_⟩
    rcases left with h|h
    · refine ⟨qc,m,n,?_,?_⟩ <;> simp only [X,Y] <;> linarith only [hx,hy,right,h]
    · refine ⟨qd,m,n,?_,?_⟩ <;> simp only [X,Y] <;> linarith only [hx,hy,right,h]

theorem either (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ)) (ls : Longest a b s t)
    (wide : 3<2*((2*(a:ℝ)+2*b)*(t-s))) (cap : (4*(a:ℝ)+2*b)*(t-s)<2) :
    Center a b s t ∨ Center a b (-t) (-s) := by
  have st := pos_of_mul_pos_right (by linarith : 0 < (2*(a:ℝ)+2*b)*(t-s)) (by positivity)
  obtain ⟨m,n,i,j,k,l,x,y,hx,hy,c⟩ := to_cell ls.1
  rcases c.labels (mul_pos ap st) (by linarith) with f|f|f|f
  · exact .inl (centered ap bp ls wide cap hx hy c (.inl f))
  · right
    have cr := c.reflect
    rw [show t-s= -s- -t by ring] at cr
    refine centered (m:= -m-1) (n:= -n-1) ap bp ls.neg (by linarith) (by linarith)
      ?_ ?_ cr (.inr ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega
  · exact .inl (centered ap bp ls wide cap hx hy c (.inr f))
  · right
    have cr := c.reflect
    rw [show t-s= -s- -t by ring] at cr
    refine centered (m:= -m-1) (n:= -n-1) ap bp ls.neg (by linarith) (by linarith)
      ?_ ?_ cr (.inl ?_)
    · push_cast; linarith
    · push_cast; linarith
    · omega

def Same (s t u v : ℝ) : Prop :=
  ∃ k : ℤ, (u=s+8*k ∧ v=t+8*k) ∨ (u= -t+8*k ∧ v= -s+8*k)

theorem Same.symm (h : Same s t u v) : Same u v s t := by
  obtain ⟨k,h|h⟩ := h
  · exact ⟨-k,.inl (by push_cast; constructor <;> linarith [h.1,h.2])⟩
  · exact ⟨k,.inr (by constructor <;> linarith [h.1,h.2])⟩

theorem Same.trans {r q : ℝ} (a : Same s t u v) (b : Same u v r q) : Same s t r q := by
  obtain ⟨i,h|h⟩ := a <;> obtain ⟨j,k|k⟩ := b
  · exact ⟨i+j,.inl (by push_cast; constructor <;> linarith [h.1,h.2,k.1,k.2])⟩
  · exact ⟨j-i,.inr (by push_cast; constructor <;> linarith [h.1,h.2,k.1,k.2])⟩
  · exact ⟨i+j,.inr (by push_cast; constructor <;> linarith [h.1,h.2,k.1,k.2])⟩
  · exact ⟨j-i,.inl (by push_cast; constructor <;> linarith [h.1,h.2,k.1,k.2])⟩

theorem Same.block {w : ℕ} (h : Same s t u v) : Blocks w s t ↔ Blocks w u v := by
  obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact (Seven.blocks_translate k).symm
  · rw [Seven.blocks_translate]
    exact ⟨blocks_neg,fun g => by simpa using blocks_neg g⟩

theorem pin {S T : ℝ} (ha : 0<a) (hb : 0<b) (p : Seven.Pinned a b S T)
    (ls : Longest a b s t) : Same S T s t := by
  obtain ⟨k,h|h⟩ := Seven.orient ha hb p ls
  · exact ⟨k,.inl h⟩
  · exact ⟨-k,.inr (by push_cast; constructor <;> linarith [h.1,h.2])⟩

theorem center_lift (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ)) (ls : Longest a b s t)
    (wide : 3<2*((2*(a:ℝ)+2*b)*(t-s))) (cap : (4*(a:ℝ)+2*b)*(t-s)<2) :
    ∃ x y : ℝ, Same s t x y ∧ y-x=t-s ∧ Center a b x y := by
  rcases either ap bp ls wide cap with h|h
  · exact ⟨s,t,⟨0,.inl (by simp)⟩,rfl,h⟩
  · exact ⟨-t,-s,⟨0,.inr (by simp)⟩,by ring,h⟩

end Eleven.Tie
