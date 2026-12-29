import Even
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


theorem Oriented.odd_pair (o : Oriented a t) (ho : m%2=1) (b k : ℤ) (hk : k%4=3) :
    d (((b-(m+k)/2*a:ℤ):ℝ)*t) = d (center a b m t-(1/4-k*gap a t/2)) ∧
    d (((b-(m-k)/2*a:ℤ):ℝ)*t) = d (center a b m t+(1/4-k*gap a t/2)) := by
  obtain ⟨j,hj⟩ := o
  constructor
  · have c : (m:ℝ)+k = 2*(((m+k)/2:ℤ):ℝ) := by
      exact_mod_cast (show m+k=2*((m+k)/2) by omega)
    have f : 2*(m:ℝ)+k-1 = 4*(((2*m+k-1)/4:ℤ):ℝ) := by
      exact_mod_cast (show 2*m+k-1=4*((2*m+k-1)/4) by omega)
    apply d_congr (k:= -((m+k)/2)*j-(2*m+k-1)/4)
    unfold center gap;push_cast
    linarith [congrArg (fun x : ℝ => x*d (a*t)) c,
      congrArg (fun x : ℝ => (((m+k)/2:ℤ):ℝ)*x) hj]
  · have c : (m:ℝ)-k = 2*(((m-k)/2:ℤ):ℝ) := by
      exact_mod_cast (show m-k=2*((m-k)/2) by omega)
    have f : 2*(m:ℝ)-k+1 = 4*(((2*m-k+1)/4:ℤ):ℝ) := by
      exact_mod_cast (show 2*m-k+1=4*((2*m-k+1)/4) by omega)
    apply d_congr (k:= -((m-k)/2)*j-(2*m-k+1)/4)
    unfold center gap;push_cast
    linarith [congrArg (fun x : ℝ => x*d (a*t)) c,
      congrArg (fun x : ℝ => (((m-k)/2:ℤ):ℝ)*x) hj]

theorem Fail.odd_choice (g : Fail D y a b m t) (ho : m%2=1) :
    ∃ k : ℤ, k%4=3 ∧ 3 ≤ k ∧ k ≤ m ∧
      y + |1/4-(k:ℝ)*gap a t/2| ≤ d (center a b m t) := by
  have hi := g.high
  have lo := g.low
  have first := g.first
  have trapped' := g.trapped
  have nn := gap_nonneg a t
  have mt := g.mt
  by_cases small : m < 7
  · refine ⟨3,rfl,le_rfl,by omega,?_⟩
    rw [← le_sub_iff_add_le',abs_le]
    obtain ⟨s,hs,os⟩ := g.open_point
    have odd := (g.odd_gap ho hs os).2
    unfold delta at first trapped' odd
    rcases (show m=3 ∨ m=5 by omega) with h|h
    · rw [h] at trapped' ⊢
      push_cast at trapped' ⊢
      constructor <;> linarith
    · have second := g.second (by omega)
      rw [h] at trapped' odd ⊢
      push_cast at trapped' odd ⊢
      constructor <;> linarith
  · refine ⟨7,rfl,by decide,by omega,?_⟩
    rw [← le_sub_iff_add_le',abs_le]
    have load := g.near (by omega)
    have third := g.third (by omega)
    have pos := g.delta_pos
    push_cast
    constructor <;> linarith

theorem split_bad {z x : ℝ} (hc : d z ≤ y) (hl : 0 ≤ x) (hu : x ≤ y)
    (l : y < d (z-x)) (r : y < d (z+x)) : False := by
  obtain ⟨j,h⟩ := signed z
  rcases h with h|h
  · exact l.not_ge (mod_close j (by linarith [d_nonneg z]) (by linarith))
  · exact r.not_ge (mod_close j (by linarith) (by linarith [d_nonneg z]))

theorem Fail.not_odd (g : Fail D y a b m t) (ho : m%2=1) : False := by
  obtain ⟨k,hk,kl,ku,hc⟩ := g.odd_choice ho
  obtain ⟨ep,eq⟩ := (show Oriented a t from g.orient).odd_pair ho b k hk
  let z := center a b m t
  let x := 1/4-k*gap a t/2
  apply g.miss
  apply integer_pair D (b-(m+k)/2*a) (b-(m-k)/2*a) g.pos g.tight.ge
  · rw [ep]
    have h := d_add (z-x) x
    rw [sub_add_cancel] at h
    change y + |x| ≤ d z at hc
    change y ≤ d (z-x)
    linarith
  · rw [eq]
    have h := d_add (z+x) (-x)
    rw [add_neg_cancel_right,abs_neg] at h
    change y + |x| ≤ d z at hc
    change y ≤ d (z+x)
    linarith
  intro s hs hp hq
  have bad (s : ℝ) (hs : y < f D s) (o : Oriented a s)
      (hp : y < d (((b-(m+k)/2*a:ℤ):ℝ)*s))
      (hq : y < d (((b-(m-k)/2*a:ℤ):ℝ)*s)) : False := by
    obtain ⟨e1,e2⟩ := o.odd_pair ho b k hk
    rw [e1] at hp
    rw [e2] at hq
    have hmain := g.triple.main_bound g.high hs o
    have hgap := (g.odd_gap ho hs o).1
    have nn := gap_nonneg a s
    have kk : (3:ℝ) ≤ k := by exact_mod_cast kl
    have mm : (k:ℝ) ≤ m := by exact_mod_cast ku
    have h1 := mul_le_mul_of_nonneg_right mm nn
    have h2 := mul_le_mul_of_nonneg_right kk nn
    have h3 := mul_pos (show (0:ℝ) < m by linarith) g.delta_pos
    apply split_bad _ _ _ hp hq
    · linarith
    · linarith [d_nonneg (center a b m s),g.high]
    · unfold delta at hgap;linarith [g.high]
  obtain ⟨j,h⟩ := signed (a*s)
  rcases h with h|h
  · exact bad s hs ⟨j,h⟩ hp hq
  · exact bad (-s) (by rwa [f_neg]) ⟨-j,by rw [mul_neg,d_neg,Int.cast_neg];linarith⟩
      (by rwa [mul_neg,d_neg]) (by rwa [mul_neg,d_neg])

theorem Fail.false (g : Fail D y a b m t) : False := by
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h
  · exact g.not_even h
  · exact g.not_odd h

#print axioms Fail.false
end FixedCore.Quarter
