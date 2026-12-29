import Triple
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
open Window Module
variable {r j : ℕ} {D : Core} {V : Sub r} {S' : Finset (Fin r)} {y : ℝ}
variable {i k l h : Fin r}


def minor (p q : Space r) (i k : Fin r) :=
    p (some i)*q (some k)-q (some i)*p (some k)

variable {p q : Space r} {A : Finset (Fin r)}

theorem opposite (p q : Space r) (i k : Fin r) : minor p q k i = -minor p q i k := by
  unfold minor;ring

theorem Block.minor_rule (b : Block D y V S') (hp : Dir V A p) (hq : Dir V A q)
    (ss : A ⊆ S') (e : A={i,k,l,h}) (_ik : i ≠ k) (_il : i ≠ l) (_ih : i ≠ h)
    (kl : k ≠ l) (kh : k ≠ h) (lh : l ≠ h) (ne : minor p q i k ≠ 0) :
    0 < |minor p q i l| ∧ 0 < |minor p q i h| ∧
      Ratios |minor p q i k| |minor p q i l| |minor p q i h| := by
  let z := p (some i) • q - q (some i) • p
  have dz : Dir V {k,l,h} z := by
    refine ⟨V.sub_mem (V.smul_mem _ hq.1) (V.smul_mem _ hp.1),by simp [z,hp.2.1,hq.2.1],?_⟩
    intro j hj
    by_cases he : j=i
    · simp [he,z,mul_comm]
    have out : j ∉ A := by rw [e];simp [he,hj]
    simp [z,hp.2.2 _ out,hq.2.2 _ out]
  have kp : k ∈ S' := ss (by simp [e])
  obtain ⟨lp,hp'⟩ := b.all_ne kp dz ne
  exact ⟨abs_pos.mpr lp,abs_pos.mpr hp',b.ratios kp (ss (by simp [e])) (ss (by simp [e]))
    kl lh kh.symm dz ne⟩

theorem Ratios.maximal {a b c : ℝ} (h : Ratios a b c) (hb : 0 < b) (hc : 0 < c)
    (ab : b ≤ a) (ac : c ≤ a) :
    b=c ∧ (b=a ∨ 2*b ≤ a) := by
  obtain ⟨m,hm,h⟩ := h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · have := mul_le_mul_of_nonneg_right hm' (show 0 ≤ a by linarith)
    exact ⟨by linarith,.inl (by linarith)⟩
  · refine ⟨h1,?_⟩
    rcases eq_or_lt_of_le hm with e|e
    · rw [← e] at h2;norm_num at h2;exact .inl h2.symm
    exact .inr (by linarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ m by exact_mod_cast (show 2 ≤ m by omega)) hb.le])
  · have := mul_le_mul_of_nonneg_right hm' hc.le
    exact ⟨by linarith,.inl (by linarith)⟩

theorem Ratios.no_min {a b c : ℝ} (h : Ratios a b c) (ha : 0 < a) (ab : a < b) (ac : a < c) :
    False := by
  obtain ⟨m,hm,h⟩ := h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;>
    linarith [mul_le_mul_of_nonneg_right hm' (show 0 ≤ b by linarith)]

theorem double_minor
    (eq1 : |minor p q i l| = |minor p q i h|)
    (eq2 : |minor p q k l| = |minor p q k h|)
    (ne : minor p q i k ≠ 0) (nz : minor p q l h ≠ 0) :
    |minor p q i k| * |minor p q l h| = 2 * |minor p q i l| * |minor p q k l| := by
  have he : minor p q i k * minor p q l h =
      minor p q i l * minor p q k h - minor p q i h * minor p q k l := by unfold minor;ring
  have same : |minor p q i l * minor p q k h| = |minor p q i h * minor p q k l| := by
    rw [abs_mul,abs_mul,eq1,eq2]
  rcases abs_eq_abs.mp same with h'|h'
  · exact (mul_ne_zero ne nz (by linarith)).elim
  rw [← abs_mul,he,h',show -(minor p q i h * minor p q k l)-minor p q i h * minor p q k l =
    -(2*(minor p q i h * minor p q k l)) by ring,abs_neg,abs_mul,abs_mul,eq1,abs_of_pos
      (show (0:ℝ) < 2 by norm_num),mul_assoc]

theorem Block.half_minor (b : Block D y V S') (hp : Dir V A p) (hq : Dir V A q)
    (ss : A ⊆ S') (e : A={i,k,l,h}) (ik : i ≠ k) (il : i ≠ l) (ih : i ≠ h)
    (kl : k ≠ l) (kh : k ≠ h) (lh : l ≠ h) (ne : minor p q i k ≠ 0)
    (mx : ∀ x ∈ A, ∀ z ∈ A, |minor p q x z| ≤ |minor p q i k|) :
    2 * |minor p q i l| ≤ |minor p q i k| ∧ 2 * |minor p q i h| ≤ |minor p q i k| ∧
      minor p q l h ≠ 0 := by
  obtain ⟨pl,ph,r1⟩ := b.minor_rule hp hq ss e ik il ih kl kh lh ne
  obtain ⟨ql,qh,r2⟩ := b.minor_rule hp hq ss
    (show A={k,i,l,h} by rw [e,Finset.insert_comm]) ik.symm kl kh il ih lh
    (by rw [opposite];exact neg_ne_zero.mpr ne)
  rw [opposite p q i k,abs_neg] at r2
  obtain ⟨_,pz,r3⟩ := b.minor_rule hp hq ss
    (show A={l,k,i,h} by rw [e];ext;simp;tauto) kl.symm il.symm lh ik.symm kh ih
    (by rw [opposite];exact neg_ne_zero.mpr (abs_pos.mp ql))
  rw [opposite p q k l,opposite p q i l,abs_neg,abs_neg] at r3
  obtain ⟨eq1,or1⟩ := r1.maximal pl ph (mx _ (by simp [e]) _ (by simp [e]))
    (mx _ (by simp [e]) _ (by simp [e]))
  obtain ⟨eq2,_⟩ := r2.maximal ql qh (mx _ (by simp [e]) _ (by simp [e]))
    (mx _ (by simp [e]) _ (by simp [e]))
  have nz := abs_pos.mp pz
  have half : 2 * |minor p q i l| ≤ |minor p q i k| := by
    rcases or1 with he|he
    · have z := double_minor eq1 eq2 ne nz
      rw [he] at z
      have g : |minor p q l h| = 2 * |minor p q k l| := by
        apply mul_left_cancel₀ (abs_pos.mpr ne).ne';linarith
      have f' := mx l (by simp [e]) h (by simp [e])
      exact (r3.no_min ql (by linarith) (by linarith)).elim
    exact he
  exact ⟨half,eq1 ▸ half,nz⟩

end FixedCore.Quarter
