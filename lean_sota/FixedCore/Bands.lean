import Finite
namespace FixedCore.Example
variable {v w k : ℕ}

def Blocked (v w : ℕ) := ∀ k, lo v k < hi v k → Block v w k

theorem start_le (v w k : ℕ) : 2448*v*idx v w k ≤ w*lo v k + 744*v := by
  rw [mul_comm (2448*v)]
  exact Nat.div_mul_le_self _ _

theorem stop_lt (w k : ℕ) (hv : 0 < v) :
    w*lo v k+744*v < 2448*v*(idx v w k + 1) :=
  Nat.lt_mul_div_succ _ (by omega)

def first (v : ℕ) := (470*v+1704)/2448
def last (v : ℕ) := (519*v-1704)/2448

theorem first_last (hv : 70 ≤ v) : first v ≤ last v := by
  unfold first last
  omega

theorem full_band (hv : 70 ≤ v) (hk : first v ≤ k) (hk' : k ≤ last v)
    (hb : Blocked v w) :
    2448*v*idx v w k ≤ w*(2448*k+744)+744*v ∧
    w*(2448*k+1704)+1704*v ≤ 2448*v*(idx v w k+1) := by
  have hl : lo v k = 2448*k+744 := by unfold lo; unfold first at hk; omega
  have hu : hi v k = 2448*k+1704 := by unfold hi; unfold last at hk'; omega
  have ha := start_le v w k
  have he := hb k (by omega)
  unfold Block at he
  rw [hl] at ha
  rw [hu] at he
  exact ⟨ha,he⟩

theorem ratio (hv : 70 ≤ v) (hb : Blocked v w) : 20*w ≤ 31*v := by
  obtain ⟨h₁,h₂⟩ := full_band hv le_rfl (first_last hv) hb
  linarith

theorem cap_ok (h : lo v k < hi v k) (hb : Blocked v w) : w ≤ cap v k := by
  unfold cap
  split
  next hv => exact (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr (by linarith [ratio hv hb])
  next =>
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have h₁ := start_le v w k
    have h₂ := hb k h
    unfold Block at h₂
    have eq := congrArg (fun a => w*a) (Nat.sub_add_cancel h.le)
    rw [mul_add] at eq
    linarith

theorem check_safe (hb : Blocked v w) : safe v w = true := by
  have go (g : ℕ → Bool) (h : ∀ i, g i = true) (n : ℕ) : run g n = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [run,h,ih]
  apply go
  intro i
  by_cases hi : hi v i ≤ lo v i
  · simp [hi]
  · have he := hb i (by omega)
    unfold Block at he
    simp [he]

theorem small (hv : 0 < v) (hvs : v < 250) (hw : v < w) (hk : k < 54)
    (hle : lo v k ≤ hi v k) (hb : Blocked v w) : lo v k < hi v k ∧ ¬ Contact v w k := by
  have test : scan v k = true := by
    have hc : check (v-1) = true := run_ok checked (by omega)
    unfold check at hc
    rw [Nat.sub_add_cancel hv] at hc
    exact run_ok hc hk
  simp only [scan,ite_eq_right hle.not_gt,Bool.and_eq_true,decide_eq_true_eq] at test
  refine ⟨test.1,?_⟩
  have hcap := cap_ok test.1 hb
  have he := run_ok test.2 (i:=w-(v+1)) (by omega)
  rw [show v+1+(w-(v+1)) = w by omega,check_safe hb] at he
  simpa [Contact] using he

theorem large (hv : 250 ≤ v) (hw : v < w) (hb : Blocked v w) : False := by
  have hv' : 70 ≤ v := by omega
  have rat := ratio hv' hb
  let p := first v
  let q := last v
  have hpq : p ≤ q := first_last hv'
  have step (i : ℕ) (hl : p ≤ i) (hr : i+1 ≤ q) : idx v w (i+1) = idx v w i + 1 := by
    obtain ⟨a,b⟩ := full_band hv' hl (by omega) hb
    obtain ⟨c,d⟩ := full_band hv' (show first v ≤ i+1 from Nat.le_succ_of_le hl) hr hb
    rcases lt_trichotomy (idx v w (i+1)) (idx v w i+1) with h|h|h
    · have e := Nat.mul_le_mul_left (2448*v) (show idx v w (i+1) ≤ idx v w i by omega)
      linarith
    · exact h
    · have e := Nat.mul_le_mul_left (2448*v) (show idx v w i+2 ≤ idx v w (i+1) by omega)
      linarith
  have chain (i : ℕ) (hl : p ≤ i) (hr : i ≤ q) :
      idx v w i + p = idx v w p + i := by
    induction i,hl using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [step i hi hr]; have := ih (by omega); omega
  have hp : p < idx v w p := by
    obtain ⟨_,h⟩ := full_band hv' (le_refl p) hpq hb
    by_contra! hn
    have b := Nat.mul_le_mul_left (2448*v) hn
    have e := Nat.mul_le_mul_right (2448*p+1704) hw.le
    linarith
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ idx v w p from hp)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hw.le
  have st := (full_band hv' (le_refl p) hpq hb).1
  have en := (full_band hv' hpq le_rfl hb).2
  rw [hc,hd] at st
  rw [show idx v w q = q+1+c by have := chain q hpq le_rfl; omega,hd] at en
  have a : 250*(2448*c+960) ≤ 119948*d := by
    apply le_of_mul_le_mul_right _ (show 0 < v by omega)
    have h : 250*(2448*p+744) ≤ 119948*v := by unfold p first; omega
    have := Nat.mul_le_mul_left d h
    linarith
  have b : 127302*d ≤ 250*(2448*c+1488) := by
    apply le_of_mul_le_mul_right _ (show 0 < v by omega)
    have h : 127302*v ≤ 250*(2448*q+1704) := by unfold q last; omega
    have := Nat.mul_le_mul_left d h
    linarith
  have hdp : 0 < d := by omega
  have hc3 : c ≤ 3 := by omega
  clear * - hdp a b hc3
  interval_cases c <;> omega

#print axioms small
#print axioms large
end FixedCore.Example
