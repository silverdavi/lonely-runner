import Touch
import Orient
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1200000

variable {n N W a : ℕ} {t S η : ℝ} {K H r : ℤ}

def width (n N : ℕ) := 2*(edge n+1)*N.factorial

theorem width_pos (n N : ℕ) : 0 < width n N := by unfold width; positivity

theorem width_period (n N : ℕ) : ∃ z : ℤ, width n N*time n=z := by
  refine ⟨(2*a0 n+1)*N.factorial,?_⟩
  unfold width;push_cast
  linarith only [congrArg (fun v : ℝ => v*N.factorial) (eqT n)]

def Border (n N : ℕ) (η t : ℝ) (K H r : ℤ) :=
   K ≠ 0 ∧ K.natAbs ≤ N ∧ 0 < H ∧ H ≤ 4 ∧
    -((H:ℝ)*η) ≤ K*t-H*y n-r ∧ K*t-H*y n-r ≤ 0

theorem Border.source (h : Border n N η t K H r) (ep : 0 < η) :
    ∃ S : ℝ, (∃ z : ℤ, width n N*S=z) ∧ |t-S| ≤ 100*η ∧ K*S=H*y n+r := by
  obtain ⟨neq,size,hp,hu,low,high⟩ := h
  let S := (H*y n+r)/(K:ℝ)
  have eq : (K:ℝ)*S=H*y n+r := mul_div_cancel₀ _ (by exact_mod_cast neq)
  refine ⟨S,?_,?_,eq⟩
  · have div : K ∣ (N.factorial:ℤ) := by
      obtain ⟨w,e⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr neq) size
      have e' : (N.factorial:ℤ)=K.natAbs*w := by exact_mod_cast e
      rcases Int.natAbs_eq K with h|h
      · exact ⟨w,by rw [h];exact e'⟩
      · exact ⟨-(w:ℤ),by rw [h];linarith⟩
    obtain ⟨z,q⟩ := div
    have base : 2*((edge n:ℝ)+1)*y n=(edge n:ℝ)-2*a0 n := by
      unfold y delta;linarith only [eqT n]
    refine ⟨z*(H*((edge n:ℤ)-2*a0 n)+2*((edge n:ℤ)+1)*r),?_⟩
    have q' : (N.factorial:ℝ)=K*z := by exact_mod_cast q
    unfold width;push_cast;rw [q']
    linarith only [congrArg (fun v : ℝ => z*H*v) base,
      congrArg (fun v : ℝ => z*2*((edge n:ℝ)+1)*v) eq]
  · have a : 1 ≤ |(K:ℝ)| := by
      have b : 1 ≤ |K| := by rw [le_abs];omega
      exact_mod_cast b
    have hh : (H:ℝ) ≤ 4 := by exact_mod_cast hu
    have hb : |K*(t-S)| ≤ 100*η := abs_le.mpr (by
      constructor <;> linarith only [low,high,eq,mul_le_mul_of_nonneg_right hh ep.le,ep])
    rw [abs_mul] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right a (abs_nonneg (t-S))]

theorem denominator (hn : 100000 ≤ n) (a : ℤ) (ap : 0 < a) (au : a ≤ 8) (j : ℤ) :
    (a:ℝ)*time n ≠ j := by
  intro eq
  have l : (0:ℝ) < a := by exact_mod_cast ap
  have h : (a:ℝ) ≤ 8 := by exact_mod_cast au
  have d := scales hn
  have small : (0:ℝ) < (3:ℝ)*a-8*j := by
    have p := mul_pos l d.1
    unfold delta at p;linarith only [p,eq]
  have b : (3:ℝ)*a-8*j < 1 := by
    have p := mul_lt_mul_of_pos_left d.2.1 l
    unfold delta at p;linarith only [h,p,eq]
  have x : 0 < 3*a-8*j := by exact_mod_cast small
  have z : 3*a-8*j < 1 := by exact_mod_cast b
  omega

theorem Border.lock (h : Border n N η t K H r) (hn : 100000 ≤ n)
    (ep : 0 < η) (tiny : width n N*η < 1/1000)
    (near : |t-time n| ≤ 100*η) (away : η ≤ t-time n) :
    K= -H ∧ H%2=0 ∧ t-time n=η := by
  obtain ⟨w,⟨c,wc⟩,tw,eq⟩ := h.source ep
  obtain ⟨f,hf⟩ := width_period n N
  have wp : (0:ℝ) < width n N := by exact_mod_cast width_pos n N
  have near' := abs_le.mp near
  have wclose := abs_le.mp tw
  have cc : c=f := by
    have l : (c:ℝ)-f < 1 := by
      linarith only [tiny,wc,hf,mul_le_mul_of_nonneg_left near'.2 wp.le,
        mul_le_mul_of_nonneg_left wclose.1 wp.le]
    have u : (f:ℝ)-c < 1 := by
      linarith only [tiny,wc,hf,mul_le_mul_of_nonneg_left near'.1 wp.le,
        mul_le_mul_of_nonneg_left wclose.2 wp.le]
    have a : c-f < 1 := by exact_mod_cast l
    have b : f-c < 1 := by exact_mod_cast u
    omega
  have e : w=time n := mul_left_cancel₀ wp.ne' (by rw [wc,hf,cc])
  rw [e] at eq
  obtain ⟨ne,_,_,top,low,high⟩ := h
  have neg : K < 0 := by
    by_contra! hn
    have gp : (0:ℝ) < K := by exact_mod_cast (lt_of_le_of_ne hn ne.symm)
    linarith only [eq,high,mul_pos gp (ep.trans_le away)]
  exact gap_slope (z:=r) (denominator hn) neg top ep away
    (by unfold y delta at eq;linarith only [eq]) (by linarith only [eq,low])

theorem single_border {v : ℕ} (vn : v ≤ N) (p : 0 < y n-η)
    (l : y n-η ≤ d (v*t)) (h : d (v*t) ≤ y n) :
    ∃ K r, Border n N η t K 1 r := by
  have vp : v ≠ 0 := by
    intro e;rw [e,Nat.cast_zero,zero_mul] at l
    exact p.not_ge (by simpa [d] using l)
  rw [d_eq] at l h
  rcases le_total 0 ((v:ℝ)*t-round (v*t)) with a|a
  · rw [abs_of_nonneg a] at l h
    exact ⟨v,round (v*t),by exact_mod_cast vp,by simpa using vn,by decide,by decide,
      by push_cast;linarith,by push_cast;linarith⟩
  · rw [abs_of_nonpos a] at l h
    exact ⟨-(v:ℤ),-round (v*t),by simp [vp],by simpa using vn,by decide,by decide,
      by push_cast;linarith,by push_cast;linarith⟩

end FixedCore.Third.Family
