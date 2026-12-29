import Kernel
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1000000

variable {S T : ℝ} {s n W : ℕ} {u : Fin (s+4) → ℕ}

theorem d_close {a b : ℝ} : d a ≤ d b + |a-b| := by
  have h := drift (A:=a) (B:=b-a)
  rw [abs_sub_comm,add_sub_cancel] at h
  exact h

theorem d_change {a b : ℝ} {i : ℤ} (e : a=b+i) (v : ℤ) : d (v*a)=d (v*b) := d_int v e

def Complete (n W : ℕ) (u : Fin (s+4) → ℕ) : Prop :=
   (∀ i ∈ aux s, Safe (u i*time n)) ∧
   ∀ i : ℤ, Safe (i*time n) → ∃ j ∈ aux s, ∃ k : ℤ, i=(u j:ℤ)+W*k

theorem universal (hn : 100000 ≤ n) (wp : 0 < W) (per : ∃ j : ℤ, W*time n=j) :
    ∃ (u : Fin (W+4) → ℕ) (_ : Scheme n W u), Complete n W u := by
  classical
  let u := fun j : Fin (W+4) => if Safe ((j.val-4:ℕ)*time n) then j.val-4 else 4
  have sd := (parameters hn (a:=1) le_rfl).coarse
  have dt : 1/8+delta n < 126/1000 := by linarith
  have a : Safe (4*time n) := by
    unfold delta at sd
    have b : 380/1000 < d (4*time n-1) := d_more (by linarith) (by linarith)
    rw [d_lift (z:=4*time n) (j:= -1) (x:=4*time n-1) (by push_cast;ring)] at b
    exact ⟨by linarith,Or.inr (by linarith),Or.inr b⟩
  have f (i) (_ : i ∈ aux W) : Safe (u i*time n) := by
    unfold u;split
    · assumption
    · simpa using a
  refine ⟨u,⟨hn,wp,per,fun i h => dt.trans (f i h).1⟩,f,fun i hi => ?_⟩
  obtain ⟨b,hb⟩ := per
  let r := (i%W).toNat
  have h0 := Int.emod_nonneg i (show (W:ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos i (show (0:ℤ) < W by omega)
  have e : i=(r:ℤ)+W*(i/W) := by
    unfold r;rw [Int.toNat_of_nonneg h0,Int.emod_add_mul_ediv]
  have h : Safe (r*time n) := by
    have q : (i:ℝ)*time n=r*time n+((b*(i/W):ℤ):ℝ) := by
      have e' : (i:ℝ)=r+W*((i/W:ℤ):ℝ) := by exact_mod_cast e
      push_cast
      linarith only [congrArg (fun z : ℝ => z*time n) e',congrArg (fun z : ℝ => z*((i/W:ℤ):ℝ)) hb]
    unfold Safe at hi
    rw [q,d_shift] at hi
    exact hi
  let j : Fin (W+4) := ⟨r+4,by unfold r;omega⟩
  have uj : u j=r := by simp [j,u,h]
  exact ⟨j,by rw [aux_spec];simp [j],i/W,by rw [uj];exact e⟩

def Protect (n W : ℕ) (η t : ℝ) :=
  ∀ S : ℝ, (∃ k : ℤ, W*S=k) → |t-S| ≤ 100*η → Same S (time n)

def step (s n W p : ℕ) := eta n (exponent s W p)

theorem eventual_small (h : Scheme n W u) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ p : ℕ in atTop, step s n W p < c := by
  let i : Fin (s+4) := ⟨0,by omega⟩
  filter_upwards [extra_small h i hc,eventually_gt_atTop 0] with p hp pos
  have low : (1:ℝ) ≤ extra W u p i := by
    have wp := h.pos
    exact_mod_cast (show 1 ≤ extra W u p i from Nat.succ_le_of_lt (by unfold extra;positivity))
  have a := (parameters h.big (exponent_pos s h.pos pos)).fine.1
  unfold step
  linarith only [hp,mul_le_mul_of_nonneg_right low a.le]

def Guard (_h : Scheme n W u) (p : ℕ) := ∀ i ∈ aux s,
   (extra W u p i:ℝ)*step s n W p < min (delta n/1000) (1/10000000)

theorem guarding (h : Scheme n W u) : ∀ᶠ p : ℕ in atTop, Guard h p := by
  have b := (parameters h.big (a:=1) le_rfl).coarse.2.2.2.2.1
  exact (eventually_all_finset _).mpr fun i _ => extra_small h i (lt_min (by positivity) (by norm_num))

theorem protected_at (h : Scheme n W u) (full : Complete n W u)
    {p : ℕ} (gd : Guard h p) (tiny : step s n W p < delta n/2)
    {t : ℝ} (a : ∀ i ∈ aux s, 1/8+delta n-step s n W p ≤ d (extra W u p i*t)) :
    Protect n W (step s n W p) t := by
  rintro S ⟨r,hr⟩ st
  have sd := (parameters h.big (a:=1) le_rfl).coarse
  have l : Linked S (time n) := by
    intro i hi
    obtain ⟨j,hj,k,eq⟩ := full.2 i hi
    let v := extra W u p j
    have x : v*S=i*S+((r*((p:ℤ)^(j.val-3)-k):ℤ):ℝ) := by
      have e : (i:ℝ)=u j+W*k := by exact_mod_cast eq
      unfold v extra;push_cast
      rw [e]
      linarith only [congrArg (fun z : ℝ => z*((p:ℝ)^(j.val-3)-k)) hr]
    have c := d_close (a:=v*t) (b:=v*S)
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),x,d_shift] at c
    have b := mul_le_mul_of_nonneg_left st (Nat.cast_nonneg (α:=ℝ) v)
    unfold v at b c
    linarith only [tiny,sd.2.2.2.2.1,c,b,a j hj, (lt_min_iff.mp (gd j hj)).1]
  unfold delta at sd
  exact l.only h.pos hr (by linarith) (by linarith)

end FixedCore.Third.Family
