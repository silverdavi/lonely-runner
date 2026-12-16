import Example
import Compression.Lift

/-! The fixed 38-speed certificate. The four anchors are followed by three
chains of integer midpoints and the remaining seven hull vertices. -/
namespace Eleven.Large.Polygon

def chosen : List Pt :=
  [v8, v9, (-367,-15), (-183,-7), v7,
   v6, v5, (-91,-3), (-53,20), (-45,-1),
   (-26,10), (-22,0), (-13,5), (-11,0), (-6,3),
   (-5,0), (-3,2), (-2,0), (-1,0), (-1,1),
   (0,0), (0,1), (1,0), (1,1), (2,0),
   (4,0), (7,0), (14,0), (27,0), v4,
   (53,0), (106,-1), (211,-2), v3, (422,-4),
   v2, v0, v1]

def sample : Finset ℕ := (chosen.map (fun p => (speed p).toNat)).toFinset

theorem card : sample.card = 38 := by decide +kernel

private theorem valid : ∀ p ∈ chosen, 0 ≤ speed p ∧ H < (speed p).toNat ∧
    bot (speed p).toNat ≤ top (speed p).toNat := by decide +kernel

theorem subset : sample ⊆ candidates := by
  intro w hw
  simp only [sample,List.mem_toFinset,List.mem_map] at hw
  obtain ⟨p,hp,rfl⟩ := hw
  exact (mem_candidates _).mpr ⟨(valid p hp).2.1,(block_test _).mpr (valid p hp).2.2⟩

variable {l h : ℝ} {F : Form}

private theorem corners (small : h-l<1/2) (o : In l h F.c)
    (a : In l h (F.atPt (1,0))) (b : In l h (F.atPt (0,1)))
    (test : ∀ p ∈ chosen, Wrapped l h (F.atPt p)) : In l h (F.atPt (1,1)) := by
  apply unwrap small (test _ (by decide +kernel))
  all_goals
    norm_num [In,Form.atPt] at o a b ⊢
    linarith

set_option maxHeartbeats 1000000 in
/-- Three independent lifts at the maximum-area triangle. -/
theorem backbone (small : h-l<1/2) (o : In l h F.c)
    (p22 : In l h (F.atPt (1,0))) (p21 : In l h (F.atPt (0,1)))
    (test : ∀ p ∈ chosen, Wrapped l h (F.atPt p)) :
    In l h (F.atPt v1) ∧ In l h (F.atPt v6) ∧ In l h (F.atPt v8) := by
  have p20 : In l h (F.atPt (0,0)) := by simpa [Form.atPt] using o
  have p23 := corners small o p22 p21 test
  have p18 : In l h (F.atPt (-1,0)) :=
    midpoint small (by decide) p22 p20 (test _ (by decide +kernel))
  have p19 : In l h (F.atPt (-1,1)) :=
    midpoint small (by decide) p23 p21 (test _ (by decide +kernel))
  have p17 : In l h (F.atPt (-2,0)) :=
    midpoint small (by decide) p20 p18 (test _ (by decide +kernel))
  have p24 : In l h (F.atPt (2,0)) :=
    midpoint small (by decide) p20 p22 (test _ (by decide +kernel))
  have p16 : In l h (F.atPt (-3,2)) :=
    midpoint small (by decide) p22 p19 (test _ (by decide +kernel))
  have p25 : In l h (F.atPt (4,0)) :=
    midpoint small (by decide) p20 p24 (test _ (by decide +kernel))
  have p15 : In l h (F.atPt (-5,0)) :=
    midpoint small (by decide) p22 p17 (test _ (by decide +kernel))
  have p14 : In l h (F.atPt (-6,3)) :=
    midpoint small (by decide) p21 p16 (test _ (by decide +kernel))
  have p26 : In l h (F.atPt (7,0)) :=
    midpoint small (by decide) p22 p25 (test _ (by decide +kernel))
  have p13 : In l h (F.atPt (-11,0)) :=
    midpoint small (by decide) p22 p15 (test _ (by decide +kernel))
  have p12 : In l h (F.atPt (-13,5)) :=
    midpoint small (by decide) p23 p14 (test _ (by decide +kernel))
  have p27 : In l h (F.atPt (14,0)) :=
    midpoint small (by decide) p20 p26 (test _ (by decide +kernel))
  have p11 : In l h (F.atPt (-22,0)) :=
    midpoint small (by decide) p20 p13 (test _ (by decide +kernel))
  have p10 : In l h (F.atPt (-26,10)) :=
    midpoint small (by decide) p20 p12 (test _ (by decide +kernel))
  have p28 : In l h (F.atPt (27,0)) :=
    midpoint small (by decide) p22 p27 (test _ (by decide +kernel))
  have p9 : In l h (F.atPt (-45,-1)) :=
    midpoint small (by decide) p23 p11 (test _ (by decide +kernel))
  have p8 : In l h (F.atPt (-53,20)) :=
    midpoint small (by decide) p22 p10 (test _ (by decide +kernel))
  have p30 : In l h (F.atPt (53,0)) :=
    midpoint small (by decide) p22 p28 (test _ (by decide +kernel))
  have p7 : In l h (F.atPt (-91,-3)) :=
    midpoint small (by decide) p23 p9 (test _ (by decide +kernel))
  have p31 : In l h (F.atPt (106,-1)) :=
    midpoint small (by decide) p21 p30 (test _ (by decide +kernel))
  have at6 : In l h (F.atPt v6) :=
    midpoint small (by decide) p22 p8 (test _ (by decide +kernel))
  have p3 : In l h (F.atPt (-183,-7)) :=
    midpoint small (by decide) p23 p7 (test _ (by decide +kernel))
  have p32 : In l h (F.atPt (211,-2)) :=
    midpoint small (by decide) p22 p31 (test _ (by decide +kernel))
  have p2 : In l h (F.atPt (-367,-15)) :=
    midpoint small (by decide) p23 p3 (test _ (by decide +kernel))
  have p34 : In l h (F.atPt (422,-4)) :=
    midpoint small (by decide) p20 p32 (test _ (by decide +kernel))
  have at8 : In l h (F.atPt v8) :=
    midpoint small (by decide) p22 p2 (test _ (by decide +kernel))
  have at1 : In l h (F.atPt v1) :=
    midpoint small (by decide) p21 p34 (test _ (by decide +kernel))
  exact ⟨at1,at6,at8⟩

set_option maxHeartbeats 1500000 in
theorem inside_lift (small : h-l<1/2) (o : In l h F.c)
    (a : In l h (F.atPt (1,0))) (b : In l h (F.atPt (0,1)))
    (test : ∀ p ∈ chosen, Wrapped l h (F.atPt p)) {p : Pt} (ip : Inside p.1 p.2) :
    In l h (F.atPt p) := by
  obtain ⟨at1,at6,at8⟩ := backbone small o a b test
  have basis : In l h (F.atPt v1) ∧ In l h (F.atPt v6) ∧ In l h (F.atPt v8) :=
    ⟨at1,at6,at8⟩
  norm_num [In,Form.atPt] at basis
  have at0 : In l h (F.atPt v0) := by
    apply unwrap small (test _ (by decide +kernel)) <;>
      norm_num [Form.atPt] <;> linarith only [basis]
  have at2 : In l h (F.atPt v2) := by
    apply unwrap small (test _ (by decide +kernel)) <;>
      norm_num [Form.atPt] <;> linarith only [basis]
  have at3 : In l h (F.atPt v3) := by
    apply unwrap small (test _ (by decide +kernel)) <;>
      norm_num [Form.atPt] <;> linarith only [basis]
  have at4 : In l h (F.atPt v4) := by
    apply unwrap small (test _ (by decide +kernel)) <;>
      norm_num [Form.atPt] <;> linarith only [basis]
  have at5 : In l h (F.atPt v5) := by
    apply unwrap small (test _ (by decide +kernel)) <;>
      norm_num [Form.atPt] <;> linarith only [basis]
  have at7 : In l h (F.atPt v7) := by
    apply unwrap small (test _ (by decide +kernel)) <;>
      norm_num [Form.atPt] <;> linarith only [basis]
  have at9 : In l h (F.atPt v9) := by
    apply unwrap small (test _ (by decide +kernel)) <;>
      norm_num [Form.atPt] <;> linarith only [basis]
  rcases fan ip with s|s|s|s|s|s|s|s|s|s
  · exact interpolate (by decide) s o at0 at1
  · exact interpolate (by decide) s o at1 at2
  · exact interpolate (by decide) s o at2 at3
  · exact interpolate (by decide) s o at3 at4
  · exact interpolate (by decide) s o at4 at5
  · exact interpolate (by decide) s o at5 at6
  · exact interpolate (by decide) s o at6 at7
  · exact interpolate (by decide) s o at7 at8
  · exact interpolate (by decide) s o at8 at9
  · exact interpolate (by decide) s o at9 at0

def Band (W : Finset ℕ) (z l h : ℝ) : Prop := ∀ w ∈ W, Wrapped l h (w*z)

/-- The universal quantifier on real times comes *after* the sample is fixed.
The arc may wrap across zero by taking l<0 or h>1. -/
theorem all_times (z l h : ℝ) (narrow : h-l < 1/2) :
    Band sample z l h ↔ Band candidates z l h := by
  refine ⟨?_,fun ok w hw => ok w (subset hw)⟩
  intro ok
  have test (p : Pt) (hp : p ∈ chosen) : Wrapped l h (speed p*z) := by
    have mem : (speed p).toNat ∈ sample := by
      simp only [sample,List.mem_toFinset,List.mem_map]
      exact ⟨p,hp,rfl⟩
    have eq : ((speed p).toNat:ℝ)=speed p := by
      exact_mod_cast Int.toNat_of_nonneg (valid p hp).1
    rw [← eq]
    exact ok _ mem
  have first : Wrapped l h (49511523*z) := by
    simpa [speed] using test (0,0) (by decide +kernel)
  have second : Wrapped l h (49510522*z) := by
    convert test (1,0) (by decide +kernel) using 1
    norm_num [speed]
  have third : Wrapped l h (49584564*z) := by
    convert test (0,1) (by decide +kernel) using 1
    norm_num [speed]
  obtain ⟨F,o,a,b,eq⟩ := extend z first second third
  have lifted (p : Pt) (hp : p ∈ chosen) : Wrapped l h (F.atPt p) := by
    obtain ⟨k,hk⟩ := test p hp
    obtain ⟨j,hj⟩ := eq p
    refine ⟨k-j,?_⟩
    rwa [hj,Int.cast_sub,show speed p*z-(j:ℝ)-(k-j)=speed p*z-k by ring]
  intro w hw
  obtain ⟨p,hw',inside⟩ := coordinates w hw
  obtain ⟨k,hk⟩ := eq p
  refine ⟨k,?_⟩
  have claim := inside_lift narrow o a b lifted (p:=p) (round_in inside)
  rwa [hk,hw',Int.cast_natCast] at claim

/-- Exactly the same common clearance at all levels above one quarter. -/
def AllAway (W : Finset ℕ) (z r : ℝ) : Prop :=
  ∀ w ∈ W, ∀ k : ℤ, r ≤ |(w:ℝ)*z-k|

theorem band_iff (W : Finset ℕ) (z r : ℝ) :
    Band W z r (1-r) ↔ AllAway W z r := by
  constructor
  · intro h w hw k
    obtain ⟨m,l,u⟩ := h w hw
    rcases le_or_gt k m with e|e
    · have k₁ : (k:ℝ) ≤ m := by exact_mod_cast e
      exact le_trans (by linarith : r ≤ (w:ℝ)*z-k) (le_abs_self _)
    · have k₂ : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
      exact le_trans (by linarith : r ≤ -((w:ℝ)*z-k)) (neg_le_abs _)
  · intro h w hw
    let m := ⌊(w:ℝ)*z⌋
    have a : (m:ℝ) ≤ w*z := Int.floor_le _
    have b : (w:ℝ)*z < m+1 := Int.lt_floor_add_one _
    have l := h w hw m
    have u := h w hw (m+1)
    rw [abs_of_nonneg (sub_nonneg.mpr a)] at l
    push_cast at u
    rw [abs_of_nonpos (sub_nonpos.mpr b.le)] at u
    exact ⟨m,l,by linarith⟩

theorem compression_38 :
    candidates.card = 49704 ∧ sample ⊆ candidates ∧ sample.card = 38 ∧
    (∀ z l h : ℝ, h-l<1/2 → (Band sample z l h ↔ Band candidates z l h)) ∧
    ∀ z r : ℝ, 1/4<r → (AllAway sample z r ↔ AllAway candidates z r) := by
  refine ⟨number,subset,card,all_times,?_⟩
  intro z r hr
  rw [← band_iff,← band_iff,all_times z _ _ (by linarith)]

end Eleven.Large.Polygon

#print axioms Eleven.Large.Polygon.compression_38
