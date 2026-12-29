import Strict
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1000000

def seedTime (n : ℕ) : ℝ := 3/8+1/(8*period n)
def allowance (n j : ℕ) := 8*(j:ℝ)+1 ≤ 8*period n*(11*delta n/10)
variable {n j : ℕ}

theorem can (hn : 100000 ≤ n) (hj : j ≤ 1) : allowance n j := by
  have jj : (j:ℝ) ≤ 1 := by exact_mod_cast hj
  unfold allowance
  linarith [(scales hn).2.2.2.1]

theorem strict_grid (hn : 100000 ≤ n) (hj : allowance n j) :
    y n < f (fixed hn) ((8*(j:ℝ)+1)*seedTime n) := by
  obtain ⟨_,_,_,_,mp,_⟩ := scales hn
  let r := (8*(j:ℝ)+1)/(8*period n)
  have eq : period n*r=1/8+((j:ℤ):ℝ) := by unfold r;push_cast;field_simp;ring
  have g := (grid hn (show 0 < r by unfold r;positivity)
    (by unfold r;rw [div_le_iff₀ (by positivity),mul_comm (11*delta n/10)];exact hj) eq).1
  have p := (f_period (fixed hn)).nat_mul (3*j) (3/8+r)
  rw [show (8*(j:ℝ)+1)*seedTime n=3/8+r+((3*j:ℕ):ℝ)*1 by unfold seedTime r;push_cast;ring,p]
  exact g

theorem strict_pair (hn : 100000 ≤ n) : ∃ t : ℝ,
    y n < f (fixed hn) t ∧ y n < f (fixed hn) (t+1/2) ∧ 3/8 < t ∧ t < 3/8+1/1000000 := by
  obtain ⟨dp,du,_,big,mp,_⟩ := scales hn
  let i := ⌊period n*delta n/2⌋
  let r := (1/8+(i:ℝ))/period n
  have eq : period n*r=1/8+(i:ℝ) := mul_div_cancel₀ _ mp.ne'
  have l : (i:ℝ) ≤ period n*delta n/2 := Int.floor_le _
  have h : period n*delta n/2 < (i:ℝ)+1 := Int.lt_floor_add_one _
  have a : delta n/3 < r := lt_of_mul_lt_mul_left (by linarith) mp.le
  have b : r ≤ delta n := le_of_mul_le_mul_left (by linarith) mp
  obtain ⟨g,q⟩ := grid hn (show 0 < r by linarith) (by linarith) eq
  exact ⟨_,g,q a,by linarith,by linarith⟩
end FixedCore.Third.Family
