import Split
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

variable {n : ℕ} {v w : ℤ}

theorem sbound {u : ℤ} (hn : 0 < n)
    (h : 2*(Q n:ℤ)*u = v+w ∨ 2*(Q n:ℤ)*u ≤ w+B n ∨ 2*(Q n:ℤ)*u ≤ 2*B n) :
    2*(u:ℝ) = A n v+A n w ∨ 2*(u:ℝ) ≤ A n w+0.338 ∨ 2*(u:ℝ) ≤ 0.676 := by
  have hp := qpos n
  have hb : (B n:ℝ) < 0.338*Q n := by linarith [qb n,qge hn]
  rcases h with h|h|h
  · left
    have h' : 2*(Q n:ℝ)*u = v+w := by exact_mod_cast h
    apply mul_left_cancel₀ hp.ne'
    linarith [aq n v,aq n w]
  · right;left
    have h' : 2*(Q n:ℝ)*u ≤ w+B n := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ hp
    linarith [aq n w]
  · right;right
    have h' : 2*(Q n:ℝ)*u ≤ 2*B n := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ hp
    linarith

theorem xone (n : ℕ) (v : ℤ) (r : ℤ)
    (h : (v:ℝ)-A n v*1 = 4*(r:ℝ)+(1+E n) ∨ v-A n v*1 = 4*(r:ℝ)-(1+E n)) : False := by
  unfold A at h
  rcases h with h|h
  · apply no_t (v:=v) (j:=r) n
    unfold T Y;linarith
  · apply no_t (v:=-v) (j:=-r) n
    unfold T Y;push_cast;linarith

theorem xtwo (_hn : 0 < n) (hv : 0 < v) (h' : v < 2*(Q n:ℤ)) (r : ℤ)
    (h : (v:ℝ)-A n v*2 = 4*(r:ℝ)+(1+E n) ∨ v-A n v*2 = 4*(r:ℝ)-(1+E n)) :
    v%4=2 ∧ 2*v=3*(Q n:ℤ)+1 := by
  have hq : (Q n:ℤ) = 360*n+1 := by unfold Q;push_cast;rfl
  obtain ⟨k,he⟩ : ∃ k : ℤ, (k=v-4*r-1 ∧ 2*v+1 = Q n*k) ∨ (k=v-4*r+1 ∧ 2*v-1 = Q n*k) := by
    rcases h with h|h
    · refine ⟨v-4*r-1,.inl ⟨rfl,?_⟩⟩
      have he : 2*(v:ℝ)+1 = Q n*(v-4*(r:ℝ)-1) := by
        linarith [congrArg (fun a : ℝ => Q n*a) h,aq n v,qe n]
      exact_mod_cast he
    · refine ⟨v-4*r+1,.inr ⟨rfl,?_⟩⟩
      have he : 2*(v:ℝ)-1 = Q n*(v-4*(r:ℝ)+1) := by
        linarith [congrArg (fun a : ℝ => Q n*a) h,aq n v,qe n]
      exact_mod_cast he
  have k1 : 1 ≤ k := by
    by_contra! hk
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (Q n:ℤ) by omega) (show k ≤ 0 by omega)
    omega
  have k4 : k < 4 := by
    by_contra! hk
    have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ (Q n:ℤ) by omega)
    omega
  interval_cases k <;> omega

theorem exclude_small (p : Candidate n v w) (h : Small n v w) : False := by
  obtain ⟨x,u,j,xl,xu,up,xj,_,bd,ct⟩ := p.hit
  have sp : (u:ℝ) < 3 := by
    unfold Small at h
    rcases sbound p.hn bd with e|e|e <;> linarith
  have us : u < 3 := by exact_mod_cast sp
  obtain ⟨hx,hq⟩ := hbounds p.hn
  have xcase : x = 1 ∨ (u=2 ∧ x=2) := by
    interval_cases u
    · norm_num at xj
      have hj : (0:ℤ) < (Q n:ℤ)-2*j ∧ (Q n:ℤ)-2*j < 3 := by exact_mod_cast
        (show (0:ℝ) < (Q n:ℝ)-2*j ∧ (Q n:ℝ)-2*j < 3 by constructor <;> linarith)
      have hq' : (Q n:ℤ) = 360*n+1 := by unfold Q;push_cast;rfl
      have e : (Q n:ℤ)-2*j=1 := by omega
      have e' : (Q n:ℝ)-2*j=1 := by exact_mod_cast e
      left;linarith
    · norm_num at xj
      have hj : (0:ℤ) < (Q n:ℤ)-j ∧ (Q n:ℤ)-j < 3 := by exact_mod_cast
        (show (0:ℝ) < (Q n:ℝ)-j ∧ (Q n:ℝ)-j < 3 by constructor <;> linarith)
      rcases (show (Q n:ℤ)-j=1 ∨ (Q n:ℤ)-j=2 by omega) with e|e
      · have e' : (Q n:ℝ)-j=1 := by exact_mod_cast e
        left;linarith
      · have e' : (Q n:ℝ)-j=2 := by exact_mod_cast e
        right;exact ⟨rfl,by linarith⟩
  rcases xcase with rfl|⟨rfl,rfl⟩
  · obtain ⟨_,r,hr⟩ := ct (by norm_num) (by linarith)
    exact xone n v r hr
  · obtain ⟨eq,r,hr⟩ := ct (by norm_num) (by linarith)
    have hv := p.hw
    obtain ⟨hm,hv'⟩ := xtwo p.hn p.hv (by omega) r hr
    have hv'' : 2*(v:ℝ)=3*(Q n:ℝ)+1 := by exact_mod_cast hv'
    have he : 2*(Q n:ℝ)*2=v+w := by exact_mod_cast eq
    have gt : 1.5 ≤ A n v := by
      apply le_of_mul_le_mul_left _ (qpos n)
      linarith [aq n v]
    have hw := final_window p hm gt
    linarith [mul_lt_mul_of_pos_left hw (qpos n),aq n w,qge p.hn]

end FixedCore.Quarter
