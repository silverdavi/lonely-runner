import Small
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

variable {n : ℕ} {u v j k J : ℤ}

theorem at_high (up : 0 < u) (h : (u:ℝ)*H n = ((u*Q n - 2*j:ℤ):ℝ)) :
    (B n:ℤ) ≤ u := by
  have he : (u:ℝ)*((Q n:ℝ)-1) = B n*(u*Q n - 2*(j:ℝ)) := by
    push_cast at h
    linarith [congrArg (fun a : ℝ => B n*a) h,congrArg (fun a : ℝ => u*a) (heq n)]
  have eq : u*((Q n:ℤ)-1) = B n*(u*Q n - 2*j) := by exact_mod_cast he
  have h1 : 3*u = B n*(j-(180*n-1)*u) := by
    unfold Q at eq;unfold B at eq ⊢;push_cast at eq ⊢;linarith
  have h2 : (B n:ℤ) ∣ u := by
    refine ⟨(j-(180*n-1)*u)*(40*n+1)-u,?_⟩
    rw [mul_sub,← mul_assoc,← h1];unfold B;push_cast;ring
  exact Int.le_of_dvd up h2

def Den (k J : ℤ) := if k=1 ∧ J=2 then 2 else if k=2 ∧ J=5 then 6 else 3*J+5*k-1

def Cases (k J : ℤ) := (k=1 ∧ (J=2 ∨ 6 ≤ J)) ∨ (k=2 ∧ (J=5 ∨ 9 ≤ J))

theorem at_low (_vp : 0 < v) (up : 0 < u) (hc : Cases k J) (hv : v=k*B n+J)
    {x : ℝ} (xj : (u:ℝ)*x = ((u*Q n - 2*j:ℤ):ℝ)) (xl : A n v*x = k + E n) :
    2*v ≤ Den k J * u := by
  have eq1 : (v:ℝ)*x = k*Q n+1 := by
    linarith [congrArg (fun a : ℝ => Q n*a) xl,congrArg (fun a : ℝ => a*x) (aq n v),qe n]
  have eq : u*(k*Q n+1) = v*(u*Q n-2*j) := by
    have e : (u:ℝ)*(k*Q n+1) = v*(u*Q n-2*(j:ℝ)) := by
      push_cast at xj
      linarith [congrArg (fun a : ℝ => u*a) eq1,congrArg (fun a : ℝ => v*a) xj]
    exact_mod_cast e
  have hd : 3*J+5*k-1 = 3*v-(k*Q n+1) := by rw [hv];unfold Q B;push_cast;ring
  have dv : 2*v ∣ (3*J+5*k-1)*u := by
    refine ⟨j-(180*n-1)*u,?_⟩
    rw [hd]
    unfold Q at eq ⊢;push_cast at eq ⊢;linarith
  have hp : 0 < Den k J := by unfold Den;unfold Cases at hc;split_ifs <;> omega
  apply Int.le_of_dvd (mul_pos hp up)
  unfold Den
  split_ifs with h h
  · rcases h with ⟨rfl,rfl⟩
    norm_num at dv
    obtain ⟨r,hr⟩ := dv
    refine ⟨r*(24*n+1)-u,?_⟩
    rw [mul_sub,← mul_assoc,← hr,hv]
    unfold B;push_cast;ring
  · rcases h with ⟨rfl,rfl⟩
    norm_num at dv
    obtain ⟨r,hr⟩ := dv
    refine ⟨r*(20*n+1)-u,?_⟩
    rw [mul_sub,← mul_assoc,← hr,hv]
    unfold B;push_cast;ring
  · exact dv

theorem jbounds (hn : 0 < n) (hk : (k=1 ∧ v%4=0) ∨ (k=2 ∧ v%4=1)) (hv : v=k*B n+J)
    (hm : 0 ≤ J*(1-E n)-(k+1)*((B n:ℝ)*E n)) :
    Cases k J ∧ 1.3 < J*(1-E n)-(k+1)*((B n:ℝ)*E n) ∧
    0 < Den k J ∧ 0.85*(Den k J:ℝ) < 4*(J*(1-E n)-(k+1)*((B n:ℝ)*E n)) := by
  have ep' := ep n
  have es' := es hn
  have hB : (B n:ℝ)*E n = (1+5*E n)/3 := by
    linarith [congrArg (fun a : ℝ => a*E n) (qb n),qe n]
  have hc : Cases k J := by
    have hb : (B n:ℤ) = 120*n+2 := by unfold B;push_cast;rfl
    rcases hk with ⟨rfl,hm'⟩|⟨rfl,hm'⟩
    · norm_num at hm hv
      have hj : 0 < J := by
        by_contra! h
        have hp : (J:ℝ) ≤ 0 := by exact_mod_cast h
        linarith [mul_nonpos_of_nonpos_of_nonneg hp (show 0 ≤ 1-E n by linarith)]
      unfold Cases;omega
    · norm_num at hm hv
      have hj : 1 < J := by
        by_contra! h
        have hp : (J:ℝ) ≤ 1 := by exact_mod_cast h
        linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ 1-E n by linarith)]
      unfold Cases;omega
  have lower (x : ℝ) (h : x ≤ J) : 0.997*x ≤ J*(1-E n) := by
    have hp : 0 ≤ (J:ℝ) := by exact_mod_cast (show 0 ≤ J by unfold Cases at hc;omega)
    linarith [mul_le_mul_of_nonneg_left es'.le hp]
  refine ⟨hc,?_,by unfold Cases at hc;unfold Den;split_ifs <;> omega,?_⟩
  · rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩
    · norm_num;linarith [lower 2 (by exact_mod_cast (show 2 ≤ J by omega))]
    · norm_num;linarith [lower 5 (by exact_mod_cast (show 5 ≤ J by omega))]
  · have ht := lower J le_rfl
    rcases hc with ⟨rfl,rfl|h⟩|⟨rfl,rfl|h⟩
    · norm_num [Den] at *;linarith
    · have hj : (6:ℝ) ≤ J := by exact_mod_cast h
      norm_num [Den,show J ≠ 2 by omega];linarith
    · norm_num [Den] at *;linarith
    · have hj : (9:ℝ) ≤ J := by exact_mod_cast h
      norm_num [Den,show J ≠ 5 by omega];linarith

end FixedCore.Quarter
