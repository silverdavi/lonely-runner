import Progress
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

def rates (r m k : ℕ) : Finset ℕ :=
  insert (2*r) (insert (6*r)
    (((Finset.range (k+1)).image fun i => (4*i+1)*r) ∪
      ((Finset.range m).image fun i => (4*i+3)*r)))

def Pass (S : Finset ℕ) (t y : ℝ) : Prop := ∀ v ∈ S, y ≤ d (v*t)

theorem pass_rates (r m k : ℕ) (t y : ℝ) : Pass (rates r m k) t y ↔ P m k (r*t) y := by
  simp only [Pass,rates,Finset.forall_mem_insert,Finset.forall_mem_union,Finset.forall_mem_image,
    Finset.mem_range,Nat.lt_succ_iff,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,mul_assoc]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.two,h.six,h.right,h.left⟩⟩

theorem rates_pos {r : ℕ} (m k : ℕ) (hr : 0 < r) :
    ∀ v ∈ rates r m k, 0 < v := by
  simp only [rates,Finset.forall_mem_insert,Finset.forall_mem_union,Finset.forall_mem_image]
  refine ⟨by positivity, by positivity,fun i _ => ?_,fun i _ => ?_⟩ <;> positivity

def pool (m k J M Q : ℕ) (U : Finset ℕ) : Finset ℕ :=
  rates 2 m k ∪ (rates (2*M) J J ∪
    insert (3*M) (insert (M-2) (insert (M+6) (insert 7 (insert Q U)))))

def sample (m k J M Q : ℕ) (U : Finset ℕ) (hm : 2 < M) (hq : 0 < Q)
    (hp : ∀ v ∈ U, 0 < v) : Core where
  speeds := pool m k J M Q U
  ne := ⟨7,by simp [pool]⟩
  pos := by
    simp only [pool,Finset.forall_mem_union,Finset.forall_mem_insert]
    exact ⟨rates_pos _ _ (by decide),rates_pos _ _ (by omega),by omega,by omega,by omega,
      by decide,hq,hp⟩

structure Tests (m k J M Q : ℕ) (U : Finset ℕ) (t y : ℝ) : Prop where
  p : P m k (-2*t) y
  h : P J J (2*(M*t)) y
  h3 : y ≤ d (3*(M*t))
  hm : y ≤ d (M*t + -2*t)
  hp : y ≤ d (M*t - 3*(-2*t))
  seven : y ≤ d (7*t)
  fast : y ≤ d (Q*t)
  more : Pass U t y

theorem sample_iff {m k J M Q : ℕ} {U : Finset ℕ} {t y : ℝ} {hm : 2 < M} {hq : 0 < Q}
    {hp : ∀ v ∈ U, 0 < v} :
    y ≤ f (sample m k J M Q U hm hq hp) t ↔ Tests m k J M Q U t y := by
  rw [f,Finset.le_inf'_iff]
  change Pass (pool m k J M Q U) t y ↔ _
  have e : Pass (pool m k J M Q U) t y ↔
      Pass (rates 2 m k) t y ∧ Pass (rates (2*M) J J) t y ∧
      y ≤ d (((3*M:ℕ):ℝ)*t) ∧ y ≤ d (((M-2:ℕ):ℝ)*t) ∧
      y ≤ d (((M+6:ℕ):ℝ)*t) ∧ y ≤ d (((7:ℕ):ℝ)*t) ∧ y ≤ d (Q*t) ∧ Pass U t y := by
    simp only [pool,Pass,Finset.forall_mem_union,Finset.forall_mem_insert]
  rw [e,pass_rates,pass_rates,Nat.cast_sub (by omega : 2 ≤ M)]
  push_cast
  rw [mul_assoc,mul_assoc,show ((M:ℝ)-2)*t=M*t + -2*t by ring,
      show ((M:ℝ)+6)*t=M*t - 3*(-2*t) by ring]
  constructor
  · rintro ⟨p,h,a,b,c,d,e,g⟩
    exact ⟨by simpa [neg_mul] using p.neg,h,a,b,c,d,e,g⟩
  · intro q
    exact ⟨by simpa [neg_mul] using q.p.neg,q.h,q.h3,q.hm,q.hp,q.seven,q.fast,q.more⟩

theorem Tests.neg {m k J M Q : ℕ} {U : Finset ℕ} {t y : ℝ}
    (h : Tests m k J M Q U t y) : Tests m k J M Q U (-t) y := by
  refine ⟨by simpa only [mul_neg] using h.p.neg,
    by simpa only [mul_neg] using h.h.neg,by simpa only [mul_neg,d_neg] using h.h3,
    ?_,?_,by simpa only [mul_neg,d_neg] using h.seven,
    by simpa only [mul_neg,d_neg] using h.fast,
    fun v hv => by simpa only [mul_neg,d_neg] using h.more v hv⟩
  · rw [show (M:ℝ)* -t + -2* -t = -(M*t + -2*t) by ring, d_neg];exact h.hm
  · rw [show (M:ℝ)* -t - 3*(-2* -t) = -(M*t - 3*(-2*t)) by ring, d_neg];exact h.hp
end FixedCore.Third
