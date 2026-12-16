import Example.Count

namespace Eleven.Large
open Finset Floors

/-- If two nondecreasing floors in this proof are ordered and have equal
total, they are equal pointwise. No evaluation at individual w is needed. -/
private theorem agree (k n K : ℕ) (f g : ℕ → ℕ)
    (hf : (∑ i ∈ range n, f (k+i)) = K)
    (hg : (∑ i ∈ range n, g (k+i)) = K)
    (le : ∀ w, k ≤ w → w < k+n → f w ≤ g w)
    (w : ℕ) (l : k ≤ w) (r : w < k+n) : f w = g w := by
  have h : ∀ i ∈ range n, f (k+i) ≤ g (k+i) := by
    intro i hi
    rw [mem_range] at hi
    exact le _ (by omega) (by omega)
  have eq := (sum_eq_sum_iff_of_le h).mp (hf.trans hg.symm) (w-k) (mem_range.mpr (by omega))
  rwa [show k+(w-k)=w by omega] at eq

private theorem add_one (k n m a b : ℕ) (hm : 0<m) :
    (∑ i ∈ range n, ((a*(k+i)+b)/m+1)) = fast 60 n m a (a*k+b)+n := by
  rw [sum_add_distrib,floor_sum n m a b k hm]
  simp

def low (w : ℕ) := (628607896*w+424762720)/804650264
def high (w : ℕ) := (628607896*w+379887543)/804650264

theorem near_start (w : ℕ) (hl : 48004003 ≤ w) (hr : w < 48056061) : low w = top w+1 := by
  refine agree 48004003 52058 1953318326243 low (fun w => top w+1) ?_ ?_ ?_ w hl hr
  · exact (floor_sum 52058 804650264 628607896 424762720 48004003
      (by decide)).trans (by decide +kernel)
  · exact (add_one 48004003 52058 208016008 162506009 26002000
      (by decide)).trans (by decide +kernel)
  · intro i l h
    unfold top low
    omega

theorem near_end (w : ℕ) (hl : 52524867 ≤ w) (hr : w < 52544436) : bot w = high w := by
  refine agree 52524867 19569 803132421561 bot high ?_ ?_ ?_ w hl hr
  · exact (floor_sum 19569 368032016 287513519 322028014 52524867
      (by decide)).trans (by decide +kernel)
  · exact (floor_sum 19569 804650264 628607896 379887543 52524867
      (by decide)).trans (by decide +kernel)
  · intro i l h
    unfold bot high
    omega

theorem tail_empty (w : ℕ) (hl : 52544436 ≤ w) (hr : w < 52576004) : bot w = top w+1 := by
  refine agree 52544436 31568 1296214608411 bot (fun w => top w+1) ?_ ?_ ?_ w hl hr
  · exact (floor_sum 31568 368032016 287513519 322028014 52544436
      (by decide)).trans (by decide +kernel)
  · exact (add_one 52544436 31568 208016008 162506009 26002000
      (by decide)).trans (by decide +kernel)
  · intro i l h
    unfold bot top
    omega

theorem phase_bound {w : ℕ} {m : ℤ} (faster : H<w)
    (h : 8*(m:ℝ)-1 < w*s ∧ (w:ℝ)*t < 8*m+1) :
    R ≤ (w:ℝ)*y-8*m ∧ (w:ℝ)*y-8*m ≤ 8-R := by
  have capw := cap (show Blocks w s t from ⟨m,h⟩)
  have e := endpoints.mp h
  unfold H at faster
  have l : m < (low w:ℤ) := by
    by_cases h : w < 48056061
    · have eq := near_start w (by omega) h
      omega
    · have : top w < low w := by unfold top low; omega
      omega
  have u : (high w:ℤ) ≤ m := by
    by_cases h : w < 52524867
    · have : high w ≤ bot w := by unfold high bot; omega
      omega
    · by_cases h' : w < 52544436
      · have eq := near_end w (by omega) h'
        omega
      · have eq := tail_empty w (by omega) (by omega)
        omega
  unfold low at l
  unfold high at u
  have il : (804650264:ℤ)*m+379887544 ≤ 628607896*w := by omega
  have iu : (628607896:ℤ)*w ≤ 804650264*m+424762720 := by omega
  have rl : 804650264*(m:ℝ)+379887544 ≤ 628607896*w := by exact_mod_cast il
  have ru : 628607896*(w:ℝ) ≤ 804650264*m+424762720 := by exact_mod_cast iu
  unfold y R
  constructor <;> linarith only [rl,ru]

theorem all_clear (w : ℕ) (hw : w ∈ candidates) (k : ℤ) :
    (47485943:ℝ)/100581283 ≤ |w*(78575987/100581283:ℝ)-k| := by
  obtain ⟨f,m,h⟩ := (mem_candidates w).mp hw
  have g := phase_bound f h
  unfold R y at g
  rcases le_or_gt k m with km|km
  · have : (k:ℝ) ≤ m := by exact_mod_cast km
    exact le_trans (by linarith : (47485943:ℝ)/100581283 ≤ w*(78575987/100581283:ℝ)-k)
      (le_abs_self _)
  · have : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
    exact le_trans (by linarith : (47485943:ℝ)/100581283 ≤ -(w*(78575987/100581283:ℝ)-k))
      (neg_le_abs _)

end Eleven.Large
