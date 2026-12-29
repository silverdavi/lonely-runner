import Multiples
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 800000

theorem lowest {S : ℝ} {W : ℕ} {a : ℤ} (wp : 0 < W) (eq : W*S=(a:ℝ)) :
    ∃ m k c e : ℤ, 0 < m ∧ m*S=(k:ℝ) ∧ c*k+e*m=1 := by
  let g : ℤ := a.gcd (W:ℤ)
  have g0 : 0 < g := by unfold g;exact_mod_cast Int.gcd_pos_of_ne_zero_right a (show (W:ℤ) ≠ 0 by omega)
  obtain ⟨k,hk⟩ : g ∣ a := Int.gcd_dvd_left _ _
  obtain ⟨m,hm⟩ : g ∣ (W:ℤ) := Int.gcd_dvd_right _ _
  have eq' : g=a*a.gcdA W+W*a.gcdB W := Int.gcd_eq_gcd_ab _ _
  refine ⟨m,k,a.gcdA W,a.gcdB W,?_,?_,?_⟩
  · exact pos_of_mul_pos_right (show 0 < g*m by rw [← hm];omega) g0.le
  · have u : (W:ℝ)=(g:ℝ)*m := by exact_mod_cast hm
    rw [u,hk] at eq
    push_cast at eq
    rw [mul_assoc] at eq
    exact mul_left_cancel₀ (by exact_mod_cast g0.ne') eq
  · apply mul_left_cancel₀ g0.ne'
    linarith only [eq',congrArg (fun z : ℤ => z*a.gcdA W) hk,congrArg (fun z : ℤ => z*a.gcdB W) hm]

theorem Linked.only {S T : ℝ} {W : ℕ} {a : ℤ}
    (l : Linked S T) (wp : 0 < W) (eq : W*S=(a:ℝ))
    (tl : 3/8-1/1000000 < T) (tu : T < 3/8) : Same S T := by
  obtain ⟨m,k,c,e,mp,mS,bez⟩ := lowest wp eq
  obtain ⟨r,mT⟩ := l.period mS
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  have bp : (c:ℝ)*k+e*m=1 := by exact_mod_cast bez
  have large : (1000:ℝ) < m := by
    have u : (0:ℝ) < (3:ℝ)*m-8*r := by linarith [mul_lt_mul_of_pos_left tu mp']
    have v : 0 < 3*m-8*r := by exact_mod_cast u
    have b : (1:ℝ) ≤ 3*m-8*r := by exact_mod_cast (show 1 ≤ 3*m-8*r by omega)
    linarith [mul_lt_mul_of_pos_left tl mp']
  let N := ⌊(m:ℝ)/32⌋₊
  have nl : (m:ℝ)/40 < N := by linarith [show (m:ℝ)/32 < N+1 from Nat.lt_floor_add_one _]
  have nh : (N:ℝ) ≤ (m:ℝ)/32 := Nat.floor_le (by positivity)
  have cs : (m:ℝ)*(c*S+e)=1 := by
    linarith only [congrArg (fun x : ℝ => c*x) mS,bp]
  have ms : (m:ℝ)*d (c*S) ≤ 1 := by
    have u := d_lift_bound (c*S) (-e)
    push_cast at u
    have b : 0 < (c:ℝ)*S+e := pos_of_mul_pos_right (by linarith : 0 < (m:ℝ)*(c*S+e)) mp'.le
    rw [sub_neg_eq_add,abs_of_pos b] at u
    linarith only [cs,mul_le_mul_of_nonneg_left u mp'.le]
  have ct := l.many c N (by linarith [mul_le_mul_of_nonneg_right nh (d_nonneg (c*S))])
  let j := round (c*T)
  have sm : (m:ℝ)*|c*T-j| < 2 := by
    change (m:ℝ)*|c*T-round (c*T)| < 2
    rw [← d_eq]
    linarith [mul_le_mul_of_nonneg_right nl.le (d_nonneg (c*T))]
  have eqj : ((c*r-m*j:ℤ):ℝ)=m*(c*T-j) := by
    push_cast;linarith only [congrArg (fun b : ℝ => c*b) mT]
  have eb : |((c*r-m*j:ℤ):ℝ)| < 2 := by rw [eqj,abs_mul,abs_of_pos mp'];exact sm
  have bb : |c*r-m*j| < 2 := by exact_mod_cast eb
  rw [abs_lt] at bb
  let q := c*r-m*j
  have tt : T=S*q+((k*j+e*r:ℤ):ℝ) := by
    unfold q
    push_cast
    linarith only [congrArg (fun b : ℝ => b*r) cs,congrArg (fun b : ℝ => b*j) mS,mT,
      congrArg (fun b : ℝ => b*T) bp,congrArg (fun b : ℝ => e*b) mT,
      congrArg (fun b : ℝ => c*T*b) mS,congrArg (fun b : ℝ => c*S*b) mT]
  rcases show q= -1 ∨ q=0 ∨ q=1 by unfold q;omega with a|a|a <;> rw [a] at tt <;> push_cast at tt
  · exact ⟨k*j+e*r,Or.inr (by push_cast;linarith only [tt])⟩
  · have lo : (0:ℝ) < k*j+e*r := by linarith
    have hi : (k:ℝ)*j+e*r < 1 := by linarith
    have a1 : 0 < k*j+e*r := by exact_mod_cast lo
    have a2 : k*j+e*r < 1 := by exact_mod_cast hi
    omega
  · exact ⟨-(k*j+e*r),Or.inl (by push_cast;linarith only [tt])⟩

end FixedCore.Third.Family
