import Endpoint
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000


def Q (n : ℕ) := 360*n+1
def B (n : ℕ) := 120*n+2
def E (n : ℕ) : ℝ := 1 / Q n
def Y (n : ℕ) : ℝ := (1+E n)/4
def T (n : ℕ) : ℝ := (1-E n)/4
def H (n : ℕ) : ℝ := ((Q n:ℝ)-1)/B n
def C (n : ℕ) : Core where
  speeds := insert 3 ((Finset.range (30*n+1)).image fun i => 4*i+2)
  ne := ⟨3,by simp⟩
  pos := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_image] at hv
    rcases hv with rfl|⟨i,_,rfl⟩ <;> omega

variable {n : ℕ}
theorem qb (n : ℕ) : (Q n:ℝ) + 5 = 3*B n := by unfold Q B;push_cast;ring
theorem qpos (n : ℕ) : 0 < (Q n:ℝ) := by unfold Q;positivity
theorem bpos (n : ℕ) : 0 < (B n:ℝ) := by unfold B;positivity
theorem qge (hn : 0 < n) : (361:ℝ) ≤ Q n := by
  exact_mod_cast (show 361 ≤ Q n by unfold Q;omega)
theorem qe (n : ℕ) : (Q n:ℝ)*E n = 1 := by unfold E;field_simp [(qpos n).ne']
theorem heq (n : ℕ) : (B n:ℝ)*H n = Q n-1 := by unfold H;field_simp [(bpos n).ne']
theorem ep (n : ℕ) : 0 < E n := one_div_pos.mpr (qpos n)
theorem es (hn : 0 < n) : E n < 0.003 :=
  (div_lt_iff₀ (qpos n)).mpr (by linarith [qge hn])
theorem hbounds (hn : 0 < n) : 2.95 < H n ∧ H n < 3 :=
  ⟨(lt_div_iff₀ (bpos n)).mpr (by linarith [qb n,qge hn]),
    (div_lt_iff₀ (bpos n)).mpr (by linarith [qb n])⟩
theorem memC {c : ℕ} : c ∈ (C n).speeds ↔ c=3 ∨ ∃ i ≤ 30*n, c=4*i+2 := by
  simp [C,eq_comm]
theorem cle {c : ℕ} (hn : 0 < n) (hc : c ∈ (C n).speeds) : c ≤ B n := by
  rw [memC] at hc
  unfold B
  rcases hc with h|⟨_,_,_⟩ <;> omega

theorem shift_frac (i : ℕ) (t : ℝ) :
    d (((4*i+2:ℕ):ℝ)*t) = d ((2-(4*(i:ℝ)+2)*(1-4*t))/4) := by
  rw [← d_shift ((2-(4*(i:ℝ)+2)*(1-4*t))/4) (i:ℤ)]
  congr 1;push_cast;ring

theorem region (_hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (h : Y n ≤ f (C n) t) :
    E n ≤ 3*(1-4*t) ∧ (B n:ℝ)*(1-4*t) ≤ 1-E n := by
  have he := ep n
  have h2 := h.trans (f_le _ _ (v:=2) (memC.mpr (.inr ⟨0,by omega,rfl⟩)))
  have h3 := h.trans (f_le _ _ (v:=3) (memC.mpr (.inl rfl)))
  norm_num [Y] at h2 h3
  have g2 := band h2 (k:=0) (by norm_num;linarith) (by norm_num;linarith)
  norm_num at g2
  have g3 := band h3 (k:=0) (by norm_num;linarith) (by norm_num;linarith)
  norm_num at g3
  have steps (i : ℕ) (hi : i ≤ 30*n) : (4*(i:ℝ)+2)*(1-4*t) ≤ 1-E n := by
    induction i with
    | zero => norm_num;linarith
    | succ i ih =>
      have hl := ih (by omega)
      have h' := h.trans (f_le _ _ (memC.mpr (.inr ⟨i+1,hi,rfl⟩)))
      rw [shift_frac] at h'
      unfold Y at h'
      push_cast at h' ⊢
      have p := mul_nonneg (show (0:ℝ) ≤ 4*(i+1)+2 by positivity) (show 0 ≤ 1-4*t by linarith)
      have g := band h' (k:=0) (by norm_num;linarith) (by norm_num;linarith)
      norm_num at g
      linarith
  refine ⟨by linarith,?_⟩
  have g := steps (30*n) le_rfl
  unfold B;push_cast at g ⊢;linarith

theorem strict_core (_hn : 0 < n) {t : ℝ}
    (hl : E n < 3*(1-4*t)) (hu : (B n:ℝ)*(1-4*t) < 1-E n) :
    Y n < f (C n) t := by
  have he := ep n
  have hlt : 0 < 1-4*t := by linarith
  have g := mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ B n by unfold B;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]) hlt.le
  apply (Finset.lt_inf'_iff _).mpr
  intro c hc
  rcases memC.mp hc with rfl|⟨i,hi,rfl⟩
  · norm_num [Y];apply d_strict <;> linarith
  · rw [shift_frac]
    have f' := mul_le_mul_of_nonneg_right
      (show 4*(i:ℝ)+2 ≤ B n by exact_mod_cast (show 4*i+2 ≤ B n by unfold B;omega)) hlt.le
    have f'' := mul_nonneg (show (0:ℝ) ≤ 4*i+2 by positivity) hlt.le
    unfold Y;apply d_strict <;> linarith

theorem strict_x (hn : 0 < n) {x : ℝ} (hl : 1/3 < x) (hu : x < H n) :
    Y n < f (C n) ((1-E n*x)/4) := by
  apply strict_core hn
  · linarith [mul_lt_mul_of_pos_left hl (ep n)]
  · linarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hu (bpos n)) (ep n),
      congrArg (fun a : ℝ => E n*a) (heq n),qe n]

theorem xbounds (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (h : Y n ≤ f (C n) t) :
    ∃ x : ℝ, 1/3 ≤ x ∧ x ≤ H n ∧ 4*t = 1-E n*x := by
  obtain ⟨hl,hu⟩ := region hn ht ht' h
  refine ⟨Q n*(1-4*t),?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hl (qpos n).le,qe n]
  · apply (le_div_iff₀ (bpos n)).mpr
    linarith [mul_le_mul_of_nonneg_left hu (qpos n).le,qe n]
  · rw [← mul_assoc,mul_comm (E n),qe];ring

end FixedCore.Quarter
