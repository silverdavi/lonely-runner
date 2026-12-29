import Windows
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

variable {n : ℕ} {v w : ℤ}

theorem idx_of (v k : ℤ) (h : (v-k)%4=3) : ∃ j : ℤ, (v:ℝ)-k=4*(j:ℝ)+3 := by
  refine ⟨(v-k)/4,?_⟩
  exact_mod_cast (show v-k = 4*((v-k)/4)+3 by omega)

theorem three_window (p : Candidate n v w) (hm : v%4=2) (_hl : 1.22 < A n v) :
    A n v < 1.7 ∧ A n v*H n < 5-E n := by
  have es' := es p.hn
  have hs := early p
  have ep' := ep n
  have idx : ∃ j : ℤ, (v:ℝ)-3=4*(j:ℝ)+3 := by simpa using idx_of v 3 (by omega)
  have h : A n v*H n < 5-E n := by
    by_contra! hh
    exact no_full p idx (by linarith) (by linarith) (by linarith)
  exact ⟨by linarith [mul_lt_mul_of_pos_left (hbounds p.hn).1 (ap n p.hv),ep n],h⟩

theorem final_window (p : Candidate n v w) (hm : v%4=2) (hl : 1.5 ≤ A n v) : A n w < 2.2 := by
  have es' := es p.hn
  obtain ⟨_,hu⟩ := three_window p hm (by linarith)
  have idx : ∃ j : ℤ, (v:ℝ)-3=4*(j:ℝ)+3 := by simpa using idx_of v 3 (by omega)
  have h := width p (l:=2.01) (r:=2.95) idx (by norm_num) (hbounds p.hn).1.le
    (by norm_num) (by linarith) (by linarith [mul_lt_mul_of_pos_left (hbounds p.hn).1 (ap n p.hv)])
  linarith

def Small (n : ℕ) (v w : ℤ) := A n v + A n w < 6 ∧ A n w < 4.2

def Large (n : ℕ) (v w : ℤ) := 4 ≤ A n w ∧
    (v%4=0 ∧ A n v < 1.1 ∨ v%4=1 ∧ A n v < 1.4)

theorem split (p : Candidate n v w) : Small n v w ∨ Large n v w := by
  have hs := early p
  have es' := es p.hn
  have ep' := ep n
  have hh := mul_lt_mul_of_pos_left (hbounds p.hn).1 (ap n p.hv)
  have h (b : A n v < 1.4) (r : v%4=0 ∧ A n v < 1.1 ∨ v%4=1) :
      Small n v w ∨ Large n v w := by
    rcases lt_or_ge (A n w) 4 with h|h
    · exact .inl ⟨by linarith,by linarith⟩
    · exact .inr ⟨h,r.imp_right (fun h' => ⟨h',b⟩)⟩
  rcases (show v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 by omega) with hm|hm|hm|hm
  · have ha : A n v < 1.1 := by
      by_contra! hl
      rcases lt_or_ge (A n v) (3-E n) with hi|hi
      · have idx : ∃ j : ℤ, (v:ℝ)-1=4*(j:ℝ)+3 := by simpa using idx_of v 1 (by omega)
        exact no_full p idx (by linarith) (by linarith) (by linarith)
      · have idx : ∃ j : ℤ, (v:ℝ)-5=4*(j:ℝ)+3 := by simpa using idx_of v 5 (by omega)
        exact no_full p idx (by linarith) (by linarith) (by linarith)
    exact h (by linarith) (.inl ⟨hm,ha⟩)
  · apply h _ (.inr hm)
    by_contra! hl
    have idx : ∃ j : ℤ, (v:ℝ)-2=4*(j:ℝ)+3 := by simpa using idx_of v 2 (by omega)
    exact no_full p idx (by linarith) (by linarith) (by linarith)
  · left
    have ht : A n v < 1.7 ∧ A n w < 4.2 := by
      rcases le_or_gt (A n v) 1.22 with hl|hl
      · have idx : ∃ j : ℤ, (v:ℝ)-(-1)=4*(j:ℝ)+3 := by simpa using idx_of v (-1) (by omega)
        have hp := ap n p.hv
        have g := width p (l:=1/3) (r:=1/3+0.48) idx le_rfl (by linarith [(hbounds p.hn).1])
          (by norm_num) (by linarith) (by linarith)
        exact ⟨by linarith,by linarith⟩
      · obtain ⟨h',hu⟩ := three_window p hm hl
        have idx : ∃ j : ℤ, (v:ℝ)-3=4*(j:ℝ)+3 := by simpa using idx_of v 3 (by omega)
        have g := width p (l:=2.47) (r:=2.95) idx (by norm_num) (hbounds p.hn).1.le
          (by norm_num) (by linarith) (by linarith)
        exact ⟨h',by linarith⟩
    exact ⟨by linarith,ht.2⟩
  · left
    have ha : A n v < 2.1 := by
      by_contra! hl
      have idx : ∃ j : ℤ, (v:ℝ)-4=4*(j:ℝ)+3 := by simpa using idx_of v 4 (by omega)
      exact no_full p idx (by linarith) (by linarith) (by linarith)
    have hd : 3*E n ≤ A n v := by
      apply mul_le_mul_of_nonneg_right _ ep'.le
      have := p.hv;have := p.hv3
      exact_mod_cast (show 3 ≤ v by omega)
    have idx : ∃ j : ℤ, (v:ℝ)-0=4*(j:ℝ)+3 := by simpa using idx_of v 0 (by omega)
    have g := width p (l:=1/3) (r:=1/3+0.61) idx le_rfl (by linarith [(hbounds p.hn).1])
      (by norm_num) (by linarith) (by linarith)
    exact ⟨by linarith,by linarith⟩

end FixedCore.Quarter
