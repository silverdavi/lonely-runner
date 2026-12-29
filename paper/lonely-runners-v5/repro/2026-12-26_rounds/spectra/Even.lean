import Multiple
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


theorem d_add (x z : ℝ) : d (x+z) ≤ d x+|z| := by
  rw [d_eq x,show x+z=(x-round x+z)+(round x:ℝ) by ring,d_shift]
  exact (d_le_abs _).trans (abs_add_le _ _)

theorem along {x z : ℝ} (hy : y < 1/4) (hz : 0 ≤ z) (small : z < y) (n : ℕ)
    (ok : ∀ i : ℕ, i ≤ n → d (x+i*z) < y ∧ d (x-i*z) < y) :
    d x+n*z < y := by
  induction n with
  | zero => simpa using (ok 0 le_rfl).1
  | succ i ih =>
    have step := ih (fun m hm => ok m (by omega))
    obtain ⟨hp,hn⟩ := ok (i+1) le_rfl
    let v := ((i+1:ℕ):ℝ)*z
    have hv : 0 ≤ v := mul_nonneg (by positivity) hz
    have bound : d x+v < 1/2 := by unfold v;push_cast;linarith
    change d x+v < y
    obtain ⟨j,h⟩ := signed x
    have nn := d_nonneg x
    have eq : d (d x+v)=d x+v := by
      have p := add_nonneg nn hv
      rw [d_small (by rw [abs_of_nonneg p];exact bound.le),abs_of_nonneg p]
    rcases h with h|h
    · rw [← eq,← d_congr (x:=x+v) (k:=j) (by linarith)]
      exact hp
    · rw [← eq,← d_neg,← d_congr (x:=x-v) (k:=j) (by linarith)]
      exact hn

theorem Oriented.lift (o : Oriented a t) (he : m%2=0) (b i : ℤ) :
    d (((b-m/2*a-2*i*a:ℤ):ℝ)*t) = d (center a b m t+2*i*gap a t) := by
  obtain ⟨j,hj⟩ := o
  have e : (m:ℝ) = 2*((m/2:ℤ):ℝ) := by exact_mod_cast (show m=2*(m/2) by omega)
  apply d_congr (k:= -(m/2)*(j+1)-2*i*j-i)
  unfold center gap;push_cast
  linarith [congrArg (fun x : ℝ => x*(1-d (a*t))) e,
    congrArg (fun x : ℝ => ((m/2:ℤ):ℝ)*x) hj,congrArg (fun x : ℝ => i*x) hj]

theorem Fail.even_test (g : Fail D y a b m t) (he : m%2=0)
    (i : ℤ) (h : 4 * |i| ≤ m) : d (center a b m t+2*i*gap a t) < y := by
  rw [← (show Oriented a t from g.orient).lift he]
  apply g.test
  intro s hs o
  rw [(show Oriented a s from o).lift he]
  apply (d_add _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (gap_nonneg _ _),abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have bound : 4 * |(i:ℝ)| ≤ m := by exact_mod_cast h
  linarith [g.triple.main_bound g.high hs o,mul_le_mul_of_nonneg_right bound (gap_nonneg a s),
    mul_pos (show (0:ℝ) < m by linarith [g.mp]) g.delta_pos]

theorem Fail.not_even (g : Fail D y a b m t) (he : m%2=0) : False := by
  have h2 := g.mt
  by_cases h : m=2
  · have l := g.length
    rw [h] at l;norm_num at l;linarith [g.first,g.high]
  have hm : 4 ≤ m := by omega
  let k := m.toNat/4
  have hk : 4*(k:ℤ) ≤ m ∧ m ≤ 4*(k:ℤ)+2 := by unfold k;omega
  have kk : (m:ℝ) ≤ 4*k+2 := by exact_mod_cast hk.2
  have along' := along (x:=center a b m t) g.high
    (show 0 ≤ 2*gap a t by linarith [gap_nonneg a t]) (g.second hm) k (fun i hi => by
      have h1 := g.even_test he (i:ℤ) (by rw [abs_of_nonneg (by omega : (0:ℤ) ≤ i)];omega)
      have h2 := g.even_test he (-(i:ℤ)) (by rw [abs_neg,abs_of_nonneg (by omega : (0:ℤ) ≤ i)];omega)
      push_cast at h1 h2
      rw [show 2*(i:ℝ)*gap a t=i*(2*gap a t) by ring] at h1
      rw [show 2*(-(i:ℝ))*gap a t= -(i*(2*gap a t)) by ring,← sub_eq_add_neg] at h2
      exact ⟨h1,h2⟩)
  obtain ⟨s,hs,ho⟩ := g.open_point
  have hδ : m*delta y/2 ≤ y := by
    linarith [g.load hs ho,mul_nonneg (show (0:ℝ) ≤ m by linarith [g.mp]) (gap_nonneg a s)]
  linarith [g.trapped,g.high,g.second hm,mul_le_mul_of_nonneg_right kk (gap_nonneg a t)]

#print axioms Fail.not_even
end FixedCore.Quarter
