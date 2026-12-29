import Trap
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


theorem Oriented.even (o : Oriented a t) (i : ℤ) :
    d (((2*i*a:ℤ):ℝ)*t)=d (2*(i:ℝ)*gap a t) := by
  obtain ⟨j,hj⟩ := o
  rw [← d_neg (2*(i:ℝ)*gap a t)]
  apply d_congr (k:=i+2*i*j)
  unfold gap;push_cast;linarith [congrArg (fun x : ℝ => i*x) hj]

theorem Fail.larger (g : Fail D y a b m t) {s : ℝ} (hs : y < f D s) (o : Oriented a s) :
    gap a s < gap a t := by
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ m by linarith [g.mp])
  linarith [g.high,g.length,g.load hs o]

theorem Fail.second (g : Fail D y a b m t) (hm : 4 ≤ m) : 2*gap a t < y := by
  have h := g.test (2*1*a) (fun s hs o => by
    rw [(show Oriented a s from o).even 1]
    norm_num
    apply (d_le_abs _).trans
    rw [abs_of_nonneg (by linarith [gap_nonneg a s])]
    have hl := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ m by exact_mod_cast hm)
      (add_nonneg g.delta_pos.le (gap_nonneg a s))
    linarith [g.load hs o,g.delta_pos])
  rw [(show Oriented a t from g.orient).even 1,Int.cast_one,mul_one] at h
  have eg : 0 ≤ 2*gap a t := by linarith [gap_nonneg a t]
  rw [d_small (by rw [abs_of_nonneg eg];linarith [g.first,g.delta_pos,g.high]),
    abs_of_nonneg eg] at h
  exact h

theorem Fail.near (g : Fail D y a b m t) (hm : 4 ≤ m) :
    m*(delta y+gap a t)/2 < y+2*gap a t := by
  classical
  have ge : 0 < gap a t := by
    obtain ⟨s,hs,ho⟩ := g.open_point
    exact (gap_nonneg _ _).trans_lt (g.larger hs ho)
  have ex : ∃ n : ℕ, y ≤ 2*n*gap a t := by
    obtain ⟨n,hn⟩ := exists_nat_gt (y/(2*gap a t))
    exact ⟨n,by linarith [(div_lt_iff₀ (by linarith : 0 < 2*gap a t)).mp hn]⟩
  let n := Nat.find ex
  have le : y ≤ 2*n*gap a t := Nat.find_spec ex
  have np : 0 < n := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero] at le;linarith [g.pos]
  have ht : 2*(n:ℝ)*gap a t < y+2*gap a t := by
    have h := not_le.mp (Nat.find_min ex (show n-1 < Nat.find ex by change n-1<n;omega))
    change 2*((n-1:ℕ):ℝ)*gap a t < y at h
    rw [Nat.cast_sub np,Nat.cast_one] at h;linarith
  obtain ⟨s,hs,os,hg⟩ : ∃ s, y < f D s ∧ Oriented a s ∧ y < 2*n*gap a s := by
    by_contra! no
    have bad := g.test (2*(n:ℤ)*a) (fun s hs o => by
      rw [(show Oriented a s from o).even,Int.cast_natCast]
      apply (d_le_abs _).trans
      rw [abs_of_nonneg (mul_nonneg (by positivity) (gap_nonneg _ _))]
      exact no s hs o)
    rw [(show Oriented a t from g.orient).even,Int.cast_natCast] at bad
    have hnn : 0 ≤ 2*(n:ℝ)*gap a t := by linarith [g.pos]
    rw [d_small (by rw [abs_of_nonneg hnn];linarith [g.second hm,g.high]),abs_of_nonneg hnn] at bad
    linarith
  have mp : (0:ℝ) < m := by linarith [g.mp]
  have hd := g.load hs os
  have bound : (m:ℝ) ≤ 4*n := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h.le (gap_nonneg a s),mul_pos mp g.delta_pos]
  linarith [mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr (g.larger hs os).le)]

theorem Fail.third (g : Fail D y a b m t) (hm : 7 ≤ m) : 3*gap a t < y-delta y := by
  have phase (s : ℝ) (o : Oriented a s) : d (((3*a:ℤ):ℝ)*s)=1/2-d (3*gap a s) := by
    obtain ⟨j,hj⟩ := o
    rw [← d_neg (3*gap a s),← d_flip]
    apply d_congr (k:=1+3*j)
    unfold gap;push_cast;linarith
  have h := g.test_high (3*a) (fun s hs o => by
    rw [phase s o]
    have hl := mul_le_mul_of_nonneg_right (show (7:ℝ) ≤ m by exact_mod_cast hm)
      (add_nonneg g.delta_pos.le (gap_nonneg a s))
    have e := d_le_abs (3*gap a s)
    rw [abs_of_nonneg (by linarith [gap_nonneg a s])] at e
    have hg := g.load hs o
    have h' : 3*gap a s ≤ y-delta y := by linarith [g.delta_pos,g.pos]
    unfold delta at h';linarith)
  rw [phase t g.orient] at h
  have ht := g.second (by omega)
  have e : 0 ≤ 3*gap a t := by linarith [gap_nonneg a t]
  rw [d_small (by rw [abs_of_nonneg e];linarith [g.high]),abs_of_nonneg e] at h
  unfold delta;linarith

end FixedCore.Quarter
