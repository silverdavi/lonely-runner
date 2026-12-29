import Powers
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 800000

variable {s n W p : ℕ} {u : Fin (s+4) → ℕ}

structure Scheme (n W : ℕ) (u : Fin (s+4) → ℕ) : Prop where
  big : 100000 ≤ n
  pos : 0 < W
  period : ∃ b : ℤ, W*time n=b
  room : ∀ i ∈ aux s, 1/8+delta n < d (u i*time n)

theorem exponent_pos (s : ℕ) (wp : 0 < W) (hp : 0 < p) : 1 ≤ exponent s W p := by
  unfold exponent
  exact Nat.succ_le_of_lt (by positivity)

theorem screens_pos (u : Fin (s+4) → ℕ) (wp : 0 < W) (hp : 0 < p) :
    ∀ v ∈ screens W u p, 0 < v := by
  simp only [screens,Finset.forall_mem_image]
  intro i _
  unfold extra
  positivity

def trial (h : Scheme n W u) (hp : 0 < p) :=
  model h.big (exponent_pos s h.pos hp) (screens W u p) (screens_pos u h.pos hp)

def value (s n W p : ℕ) := level n (exponent s W p)

theorem extra_bound (h : Scheme n W u) (hp : 0 < p) (i : Fin (s+4)) :
    extra W u p i * p ≤ (u i+W)*fast n (exponent s W p) := by
  have step : p^(i.val-3) ≤ p^s := Nat.pow_le_pow_right hp (by omega)
  have a : 1 ≤ p^s := Nat.one_le_pow _ _ hp
  have hi : extra W u p i ≤ (u i+W)*p^s := by
    rw [extra,add_mul]
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left (u i) a) (Nat.mul_le_mul_left W step)
  have q : p^(s+1) ≤ fast n (exponent s W p) := by
    have c : p^(s+1) ≤ exponent s W p := by
      simpa [exponent] using Nat.mul_le_mul_right (p^(s+1)) (show 1 ≤ W from h.pos)
    have d := Nat.mul_le_mul_right (exponent s W p) (show 1 ≤ 2*(edge n+1) by omega)
    unfold fast
    omega
  apply (Nat.mul_le_mul_right p hi).trans
  rw [mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_left _ q

theorem extra_small (h : Scheme n W u) (i : Fin (s+4)) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (extra W u p i:ℝ)*eta n (exponent s W p) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((u i:ℝ)+W)/ε)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with p hn hp
  have step := extra_bound h hp i
  have step' : (extra W u p i:ℝ)*p ≤ (u i+W:ℝ)*fast n (exponent s W p) := by exact_mod_cast step
  have a := (parameters h.big (exponent_pos s h.pos hp)).fine
  have b : (u i:ℝ)+W < p*ε := (div_lt_iff₀ ep).mp (hN.trans_le (by exact_mod_cast hn))
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ p by positivity)
  linarith only [b,mul_le_mul_of_nonneg_right step' a.1.le,
    mul_le_mul_of_nonneg_left a.2.1.le (show (0:ℝ) ≤ (u i:ℝ)+W by positivity),
    show (0:ℝ) ≤ (u i:ℝ)+W by positivity]

theorem drift {A B : ℝ} : d A ≤ d (A+B)+|B| := by
  have h : d ((A+B)-B) ≤ d (A+B)+d B := by
    simpa [d] using norm_sub_le (((A+B):ℝ) : UnitAddCircle) (B : UnitAddCircle)
  rw [add_sub_cancel_right] at h
  linarith [d_le_abs B]

theorem passing (h : Scheme n W u) :
    ∀ᶠ p : ℕ in atTop, Pass (screens W u p) (tau n (exponent s W p)) (value s n W p) := by
  obtain ⟨b,hb⟩ := h.period
  simp only [Pass,screens,Finset.forall_mem_image]
  apply (eventually_all_finset (aux s)).mpr
  intro i hi
  have ep := sub_pos.mpr (h.room i hi)
  filter_upwards [extra_small h i ep,eventually_gt_atTop 0] with p hs hp
  let a := exponent s W p
  have ee : tau n a=time n+eta n a := by unfold tau band delta;ring
  have val : value s n W p=1/8+delta n-eta n a := by unfold value level band a;ring
  have eq : (extra W u p i:ℝ)*time n = u i*time n + ((b*p^(i.val-3):ℤ):ℝ) := by
    unfold extra;push_cast
    linarith only [congrArg (fun x : ℝ => x*p^(i.val-3)) hb]
  have pe := (parameters h.big (exponent_pos s h.pos hp)).fine.1
  have d' := drift (A:=(extra W u p i:ℝ)*time n) (B:=(extra W u p i:ℝ)*eta n a)
  rw [← mul_add,← ee,abs_of_nonneg (by unfold a;positivity),eq,d_shift] at d'
  rw [val]
  unfold a at d' ⊢
  linarith only [hs,d',pe]

theorem derivative (h : Scheme n W u) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ r : ℕ, 4 ≤ r →
      value s n W p ∈ deriv (spectrum (trial h hp) r) (r-3) := by
  filter_upwards [passing h] with p pass hp
  exact enters h.big (exponent_pos s h.pos hp) _ (screens_pos u h.pos hp) pass

end FixedCore.Third.Family
