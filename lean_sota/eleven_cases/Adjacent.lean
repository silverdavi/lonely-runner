import Seven.Combine

/-!
Explicit adjacent-gap theorem in ordinary laps. After orienting the first
gap, the next one works in its entirety. The single common time in it is
given by a closed formula. All tied longest gaps are covered.
-/
namespace Eleven

def Blocker (a b w : ℕ) (s t : ℝ) : Prop :=
  4*a+2*b<w ∧ ¬∃ x : ℝ, s≤x ∧ x≤t ∧ Away w x

def AdjacentChoice (a b : ℕ) (s t : ℝ) : Prop :=
  ∃ z v p : ℝ, t<z ∧ Gap a b z v ∧ (∀ x, t<x → x<z → ¬Safe a b x) ∧
    ((a=1 ∧ b=2 ∧ z=t+1/32 ∧ p=v) ∨
     (¬(a=1 ∧ b=2) ∧ z=t+1/(4*(3*(a:ℝ)+2*b)) ∧
       p=max z (s+15/(28*(4*(a:ℝ)+2*b))))) ∧
    z≤p ∧ p≤v ∧
    ∀ w : ℕ, Blocker a b w s t → ∀ k : ℤ,
      5/16 < |w*z-k| ∧ 23/56 ≤ |w*p-k| ∧
      ∀ x, z≤x → x≤v → 7/24 < |w*x-k|

variable {a b w : ℕ} {s t : ℝ}

theorem blocker_iff (st : s≤t) :
    Blocker a b w s t ↔ 4*a+2*b<w ∧ Blocks w (8*s) (8*t) := by
  unfold Blocker
  apply and_congr_right
  intro f
  have wp : 0<(w:ℝ) := by exact_mod_cast (show 0<w by omega)
  rw [blocks_iff wp (by linarith : 8*s≤8*t)]
  apply not_congr
  constructor
  · rintro ⟨x,l,r,g⟩
    exact ⟨8*x,by linarith,by linarith,(away_iff _ _).mp g⟩
  · rintro ⟨x,l,r,g⟩
    refine ⟨x/8,by linarith,by linarith,(away_iff _ _).mpr ?_⟩
    rwa [show 8*(x/8)=x by ring]

private theorem scaled_abs (w x : ℝ) (k : ℤ) :
    |w*(8*x)-8*k|=8*|w*x-k| := by
  rw [show w*(8*x)-8*k=8*(w*x-k) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]

private theorem ordinary_jump (ha : 0<a) (hb : 0<b) (st : s≤t) (not12 : ¬(a=1 ∧ b=2))
    (jump : Jump a b (8*s) (8*t)) : AdjacentChoice a b s t := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨z,v,p,tz,step,sg,empty,choose,l,r,works⟩ := jump
  refine ⟨z/8,v/8,p/8,by linarith,?_,?_,.inr ⟨not12,?_,?_⟩,by linarith,by linarith,?_⟩
  · apply (gap_iff ap bp _ _).mpr
    rwa [show 8*(z/8)=z by ring,show 8*(v/8)=v by ring]
  · intro x left right ok
    exact empty (8*x) (by linarith) (by linarith) ((safe_iff _ _ _).mp ok).2.2.2.2.1
  · have eq : z/8-t=1/(4*(3*(a:ℝ)+2*b)) := by
      apply (eq_div_iff (by positivity : 4*(3*(a:ℝ)+2*b)≠0)).mpr
      linarith only [step]
    linarith
  · rw [choose,show s+15/(28*(4*(a:ℝ)+2*b))=(8*s+30/(7*(4*(a:ℝ)+2*b)))/8 by field_simp; ring]
    rcases le_total z (8*s+30/(7*(4*(a:ℝ)+2*b))) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith)]
    · rw [max_eq_left h,max_eq_left (by linarith)]
  · intro w f k
    obtain ⟨fw,blk⟩ := (blocker_iff st).mp f
    obtain ⟨near,inside,all⟩ := works w (by exact_mod_cast fw) blk
    have first := near k
    have common := inside k
    have xz := scaled_abs w (z/8) k
    have xp := scaled_abs w (p/8) k
    rw [show 8*(z/8)=z by ring] at xz
    rw [show 8*(p/8)=p by ring] at xp
    refine ⟨by linarith,by linarith,?_⟩
    intro x lx rx
    have h := all (8*x) (by linarith) (by linarith) k
    rw [scaled_abs] at h
    linarith

private theorem weak_beyond {w z r : ℝ} {k : ℤ}
    (l : 8*k+r ≤ w*z) (h : w*z ≤ 8*k+(8-r)) (j : ℤ) : r ≤ |w*z-8*j| := by
  rcases le_or_gt j k with e|e
  · have d : (j:ℝ) ≤ k := by exact_mod_cast e
    exact le_trans (by linarith : r ≤ w*z-8*j) (le_abs_self _)
  · have d : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1≤j by omega)
    exact le_trans (by linarith : r ≤ -(w*z-8*j)) (neg_le_abs _)

private theorem small_distance (z x : ℝ) (i : ℤ) (zi : z=8*i)
    (l : 17/8+z ≤ x) (r : x ≤ 15/7+z) (h : w=9 ∨ w=13) (k : ℤ) :
    5/2 < |w*x-8*k| ∧ 23/7 ≤ |w*(15/7+z)-8*k| := by
  rcases h with rfl|rfl
  · constructor
    · apply Jump.beyond (k:=2+9*i) _ _ k <;> push_cast <;> linarith
    · apply weak_beyond (k:=2+9*i) _ _ k <;> push_cast <;> linarith
  · constructor
    · apply Jump.beyond (k:=3+13*i) _ _ k <;> push_cast <;> linarith
    · apply weak_beyond (k:=3+13*i) _ _ k <;> push_cast <;> linarith

private theorem ordinary_small {s t : ℝ} (i : ℤ) (first : 8*s=9/5+8*i)
    (last : 8*t=15/8+8*i) : AdjacentChoice 1 2 s t := by
  let z : ℝ := 17/8+8*i
  let v : ℝ := 15/7+8*i
  have e : z≤v := by unfold z v; linarith
  have st : s≤t := by linarith
  obtain ⟨_,_,adj,bad⟩ := Seven.row_1_2.1.2.shift (by decide) (by decide) i
  refine ⟨z/8,v/8,v/8,?_,?_,?_,.inl ⟨rfl,rfl,?_,rfl⟩,by linarith,le_rfl,?_⟩
  · unfold z; linarith
  · apply (gap_iff (by norm_num : 0 < ((1:ℕ):ℝ)) (by norm_num : 0 < ((2:ℕ):ℝ)) _ _).mpr
    rwa [show 8*(z/8)=z by ring,show 8*(v/8)=v by ring]
  · intro x l r ok
    have g := ((safe_iff _ _ _).mp ok).2.2.2.2.2
    norm_num at g bad
    unfold z at r
    exact bad _ (by linarith) (by linarith) g
  · unfold z; linarith
  · intro w f k
    have h := (blocker_iff st).mp f
    rw [first,last,Seven.blocks_translate] at h
    have list := (Seven.row_1_2.2 w).mp h
    simp at list
    obtain ⟨near,best⟩ := small_distance _ z i rfl le_rfl e list k
    have xz := scaled_abs w (z/8) k
    have xp := scaled_abs w (v/8) k
    rw [show 8*(z/8)=z by ring] at xz
    rw [show 8*(v/8)=v by ring] at xp
    change 23/7≤|(w:ℝ)*v-8*k| at best
    refine ⟨by linarith,by linarith,?_⟩
    intro x l r
    have dist := (small_distance (8*i) (8*x) i rfl
      (by change z ≤ 8*x; linarith) (by change 8*x ≤ v; linarith) list k).1
    rw [scaled_abs] at dist
    linarith

/-- The same neighbor, its near endpoint, and a common time within it.
Any tied longest gap with an actual blocker can be used. Negating both
endpoints, in reverse order, permits the neighbor on the other side. -/
theorem adjacent_two_gap (a b : ℕ) (ha : 0<a) (hb : 0<b) (g : a.Coprime b)
    (s t : ℝ) (ls : LongestGap a b s t) (has : ∃ w, Blocker a b w s t) :
    AdjacentChoice a b s t ∨ AdjacentChoice a b (-t) (-s) := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have st := ls.1.1.1
  have scaled := (longest_iff ap bp s t).mp ls
  by_cases h : a=1 ∧ b=2
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,x|x⟩ := Seven.orient ha hb Seven.row_1_2.1.1 scaled
    · exact .inl (ordinary_small z x.1 x.2)
    · exact .inr (ordinary_small z (by linarith [x.1]) (by linarith [x.2]))
  obtain ⟨w,ok⟩ := has
  obtain ⟨fast,blk⟩ := (blocker_iff st).mp ok
  rcases Seven.universal ha hb g h scaled fast blk with j|j
  · exact .inl (ordinary_jump ha hb st h j)
  · rw [← mul_neg,← mul_neg] at j
    exact .inr (ordinary_jump ha hb (neg_le_neg st) h j)

end Eleven

#print axioms Eleven.adjacent_two_gap
