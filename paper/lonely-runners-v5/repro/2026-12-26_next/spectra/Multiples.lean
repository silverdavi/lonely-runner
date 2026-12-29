import Catalogue
import Joins
import Amplify
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 600000

def Safe (x : ℝ) := 126/1000 < d x ∧ (d x < 245/1000 ∨ 255/1000 < d x) ∧
  (d x < 370/1000 ∨ 380/1000 < d x)
def Same (S T : ℝ) := ∃ j : ℤ, S=T+j ∨ S= -T+j
def Linked (S T : ℝ) := ∀ i : ℤ, Safe (i*T) → 1/8 < d (i*S)

theorem d_int (i : ℤ) {x z : ℝ} {j : ℤ} (e : x=z+j) : d (i*x)=d (i*z) :=
  d_lift (j:=i*j) (by rw [e];push_cast;ring)

theorem d_reduce (x : ℝ) (i : ℤ) : d (i*x)=d (i*d x) := by
  rw [d_eq x]
  rcases le_total 0 (x-round x) with h|h
  · rw [abs_of_nonneg h]
    exact d_int i (j:=round x) (by ring)
  · rw [abs_of_nonpos h,mul_neg,d_neg]
    exact d_int i (j:=round x) (by ring)

theorem d_mult (x : ℝ) (i : ℕ) : d (i*x) ≤ i*d x := by
  have a := d_reduce x i
  push_cast at a
  rw [a]
  exact (d_le_abs _).trans_eq (abs_of_nonneg (mul_nonneg (by positivity) (d_nonneg x)))

theorem shrink {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2)
    (a : ¬Safe x) (b : ¬Safe (2*x)) (c : ¬Safe (3*x)) (e : ¬Safe (4*x)) : x ≤ 32/1000 := by
  have low : x ≤ 126/1000 := by
    by_contra! hn
    have u : ¬ (x < 245/1000 ∨ 255/1000 < x) ∨ ¬ (x < 370/1000 ∨ 380/1000 < x) := by
      unfold Safe at a
      rw [d_small (by rw [abs_of_nonneg lo]; exact hi),abs_of_nonneg lo] at a
      exact not_and_or.mp (fun h => a ⟨hn,h⟩)
    rcases u with u|u <;> push Not at u
    · have s : 380/1000 < d (2*x) := d_more (by linarith) (by linarith)
      exact b ⟨by linarith,Or.inr (by linarith),Or.inr s⟩
    · have s : 380/1000 < d (4*x-1) := d_more (by linarith) (by linarith)
      rw [d_lift (z:=4*x) (j:= -1) (x:=4*x-1) (by push_cast;ring)] at s
      exact e ⟨by linarith,Or.inr (by linarith),Or.inr s⟩
  have k (z : ℝ) (p : 126/1000 < z) (q : z < 245/1000) : Safe z := by
    unfold Safe
    rw [d_small (by rw [abs_of_pos (by linarith : 0 < z)];linarith),abs_of_pos (by linarith)]
    exact ⟨p,Or.inl q,Or.inl (by linarith)⟩
  have m : x < 12/100 := by
    by_contra! hn
    have s : 380/1000 < d (4*x) := d_more (by linarith) (by linarith)
    exact e ⟨by linarith,Or.inr (by linarith),Or.inr s⟩
  have m2 : x ≤ 63/1000 := by by_contra! hn;exact b (k _ (by linarith) (by linarith))
  have m3 : x ≤ 42/1000 := by by_contra! hn;exact c (k _ (by linarith) (by linarith))
  by_contra! hn; exact e (k _ (by linarith) (by linarith))

variable {S T : ℝ}

theorem Linked.shrink (l : Linked S T) (a : ℤ) (h : d (a*S) ≤ 1/32) :
    d (a*T) ≤ 32/1000 := by
  have k (i : ℕ) (hi : i ≤ 4) : ¬Safe (i*d (a*T)) := by
    intro z
    have q := d_reduce (a*T) i
    push_cast at q
    unfold Safe at z
    rw [← q] at z
    have t := l (i*a) (by push_cast;rw [mul_assoc];exact z)
    push_cast at t
    rw [mul_assoc] at t
    have hi' : (i:ℝ) ≤ 4 := by exact_mod_cast hi
    linarith [d_mult (a*S) i,mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ i by positivity)]
  exact Family.shrink (d_nonneg _) (d_le _) (by simpa using k 1 (by decide))
    (by simpa using k 2 (by decide)) (by simpa using k 3 (by decide))
    (by simpa using k 4 (by decide))

theorem Linked.many (l : Linked S T) (a : ℤ) (n : ℕ)
    (h : n*d (a*S) ≤ 1/32) : n*d (a*T) ≤ 32/1000 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast at h ⊢
    have b := l.shrink a (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (d_nonneg (a*S))])
    have c := ih (by linarith [d_nonneg (a*S)])
    have g : d ((n+1:ℝ)*(a*S)) ≤ 1/32 := by
      have p := d_mult (a*S) (n+1)
      push_cast at p;exact p.trans h
    have e := l.shrink ((n+1)*a) (by push_cast;rw [mul_assoc];exact g)
    have r := d_reduce (a*T) (n+1)
    push_cast at e r
    have p := mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) (d_nonneg (a*T))
    rw [mul_assoc,r,d_small (by rw [abs_of_nonneg p];linarith),abs_of_nonneg p] at e
    exact e

theorem Linked.period (l : Linked S T) {m k : ℤ} (e : m*S=(k:ℝ)) : ∃ r : ℤ, m*T=(r:ℝ) := by
  have small (n : ℕ) := l.many m n (by rw [e,d_lift (x:=(k:ℝ)) (j:=k) (z:=0) (by ring)];simp [d])
  have zero : d (m*T) ≤ 0 := by
    by_contra! p
    obtain ⟨n,hn⟩ := exists_nat_gt ((32/1000)/d (m*T))
    exact (small n).not_gt ((div_lt_iff₀ p).mp hn)
  rw [d_eq,abs_nonpos_iff] at zero
  exact ⟨_,sub_eq_zero.mp zero⟩
end FixedCore.Third.Family
