import Example.Floors
import Example.Longest

namespace Eleven.Large
open Finset Floors

/-- Largest integer m with 8m-1 < w*s. -/
def top (w : ℕ) := (162506009*w+26002000)/208016008
/-- Smallest integer m with w*t < 8m+1. -/
def bot (w : ℕ) := (287513519*w+322028014)/368032016

theorem endpoints {w : ℕ} {m : ℤ} :
    8*(m:ℝ)-1 < w*s ∧ (w:ℝ)*t < 8*m+1 ↔
    (bot w:ℤ) ≤ m ∧ m ≤ (top w:ℤ) := by
  have left : 8*(m:ℝ)-1 < w*s ↔
      (208016008:ℤ)*m < 162506009*w+26002001 := by
    rw [show 8*(m:ℝ)-1 < w*s ↔
      208016008*(m:ℝ)<162506009*w+26002001 by
      unfold s; constructor <;> intro h <;> linarith]
    norm_cast
  have right : (w:ℝ)*t < 8*m+1 ↔
      (287513519:ℤ)*w < 368032016*m+46004002 := by
    rw [show (w:ℝ)*t < 8*m+1 ↔
      287513519*(w:ℝ)<368032016*m+46004002 by
      unfold t; constructor <;> intro h <;> linarith]
    norm_cast
  rw [left,right]
  unfold top bot
  omega

theorem block_test (w : ℕ) : Blocks w s t ↔ bot w ≤ top w := by
  constructor
  · rintro ⟨m,h₁,h₂⟩
    have eq := endpoints.mp ⟨h₁,h₂⟩
    omega
  · intro h
    exact ⟨bot w,endpoints.mpr ⟨le_rfl,by exact_mod_cast h⟩⟩

theorem cap {w : ℕ} (h : Blocks w s t) : w ≤ 52576003 := by
  have f := (block_test w).mp h
  unfold top bot at f
  omega

/-- Closed integer window of all possible attacking speeds. -/
def candidates : Finset ℕ :=
  ((range 4572001).filter fun i => bot (48004003+i) ≤ top (48004003+i)).image
    (fun i => 48004003+i)

theorem mem_candidates (w : ℕ) : w ∈ candidates ↔ H<w ∧ Blocks w s t := by
  simp only [candidates,mem_image,mem_filter,mem_range]
  unfold H
  constructor
  · rintro ⟨i,⟨_,ok⟩,rfl⟩
    exact ⟨by omega,(block_test _).mpr ok⟩
  · rintro ⟨lo,block⟩
    have hi := cap block
    refine ⟨w-48004003,⟨by omega,?_⟩,by omega⟩
    rw [show 48004003+(w-48004003)=w by omega]
    exact (block_test _).mp block

theorem floor_sum (n m a b k : ℕ) (hm : 0<m) :
    (∑ i ∈ range n, (a*(k+i)+b)/m) = fast 60 n m a (a*k+b) := by
  rw [fast_eq 60 _ _ _ _ hm]
  unfold total
  apply sum_congr rfl
  intro i _
  rw [show a*(k+i)+b=a*i+(a*k+b) by ring]

private theorem count_by_sum (n k T B c : ℕ) (hi lo : ℕ → ℕ)
    (ht : (∑ i ∈ range n, hi (k+i)) = T)
    (hb : (∑ i ∈ range n, lo (k+i)) = B)
    (hw : ∀ i, i<n → hi (k+i) ≤ lo (k+i) ∧ lo (k+i) ≤ hi (k+i)+1)
    (hc : T+n=c+B) :
    (((range n).filter fun i => lo (k+i) ≤ hi (k+i)).image (fun i => k+i)).card = c := by
  have inj : Function.Injective (fun i : ℕ => k+i) := fun i j hij => Nat.add_left_cancel hij
  rw [card_image_of_injective _ inj,card_filter]
  apply Nat.add_right_cancel (m:=B)
  rw [← hc,← ht,← hb]
  have ones : (∑ _i ∈ range n, (1:ℕ))=n := by simp
  conv_rhs => rhs; rw [← ones]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := hw i (mem_range.mp hi)
  split <;> omega

theorem number : candidates.card = 49704 := by
  refine count_by_sum 4572001 48004003 179622460447029 179622464969326
    49704 top bot ?_ ?_ ?_ (by decide)
  · exact (floor_sum 4572001 208016008 162506009 26002000 48004003
      (by decide)).trans (by decide +kernel)
  · exact (floor_sum 4572001 368032016 287513519 322028014 48004003
      (by decide)).trans (by decide +kernel)
  · intro i hi
    unfold top bot
    omega

end Eleven.Large
