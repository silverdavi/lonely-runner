import Endpoint
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

/-- Half-period number. Its parity indicates which side of the quarter boundary we are on. -/
def zone (x : ℝ) : ℤ := ⌊2*x+1/2⌋

theorem zle (x : ℝ) : (zone x:ℝ) ≤ 2*x+1/2 := Int.floor_le _
theorem zlt (x : ℝ) : 2*x+1/2 < (zone x:ℝ)+1 := Int.lt_floor_add_one _
theorem zodd {x : ℝ} (h : zone x%2=1) : 1/4 ≤ d x := by
  let j := zone x/2
  have hj : (zone x:ℝ)=2*j+1 := by exact_mod_cast (show zone x=2*j+1 by unfold j;omega)
  rw [show x=x-j+(j:ℝ) by ring,d_shift]
  exact d_lower (by linarith [zle x]) (by linarith [zlt x])

theorem zeven {x : ℝ} (h : zone x%2=0) : d x ≤ 1/4 := by
  let j := zone x/2
  have hj : (zone x:ℝ)=2*j := by exact_mod_cast (show zone x=2*j by unfold j;omega)
  rw [show x=x-j+(j:ℝ) by ring,d_shift]
  exact (d_le_abs _).trans (abs_le.mpr ⟨by linarith [zle x],by linarith [zlt x]⟩)

theorem zend (x y : ℝ) (k : ℤ) (e : 2*(y-x)=k) : zone y=zone x+k := by
  unfold zone
  rw [show 2*y+1/2=2*x+1/2+k by linarith,Int.floor_add_intCast]

theorem zstep {x y : ℝ} (l : x ≤ y) (h : 2*(y-x) ≤ 1) :
    zone x ≤ zone y ∧ zone y ≤ zone x+1 := by
  have h1 : (zone x:ℝ) < zone y+1 := by linarith [zle x,zlt y]
  have h2 : (zone y:ℝ) < zone x+2 := by linarith [zle y,zlt x]
  have g1 : zone x < zone y+1 := by exact_mod_cast h1
  have g2 : zone y < zone x+2 := by exact_mod_cast h2
  omega

/-- At samples i/q, a rate p that is not a multiple of q reaches a closed good half. -/
theorem grid {p q : ℤ} (hq : 0 < q) (hp : ¬ q ∣ p) (x : ℝ) :
    ∃ i : ℕ, 1/4 ≤ d (x + p*((i:ℝ)/q)) := by
  by_contra! h
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  let X (i : ℕ) := x+p*((i:ℝ)/q)
  have ev (i : ℕ) : zone (X i)%2=0 := by
    by_contra! hn
    exact (h i).not_ge (zodd (show zone (X i)%2=1 by omega))
  let K := zone (X 1)-zone (X 0)
  have rec' (i : ℕ) : zone (X (i+1))-zone (X i) = K := by
    have eq : X (i+1)-X i=X 1-X 0 := by unfold X;push_cast;ring
    have g1 : (zone (X (i+1)):ℝ)-zone (X i) < (zone (X 1):ℝ)-zone (X 0)+2 :=
      by linarith [zle (X (i+1)),zlt (X i),zlt (X 1),zle (X 0)]
    have g2 : (zone (X 1):ℝ)-zone (X 0) < (zone (X (i+1)):ℝ)-zone (X i)+2 :=
      by linarith [zlt (X (i+1)),zle (X i),zle (X 1),zlt (X 0)]
    have f1 : zone (X (i+1))-zone (X i) < K+2 := by unfold K;exact_mod_cast g1
    have f2 : K < zone (X (i+1))-zone (X i)+2 := by unfold K;exact_mod_cast g2
    unfold K at *
    have := ev 1;have := ev 0;have := ev (i+1);have := ev i
    omega
  have all (i : ℕ) : zone (X i)=zone (X 0)+i*K := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [rec' i]
  have end' := zend (X 0) (X q.toNat) (2*p) (by
    unfold X;push_cast;rw [show (q.toNat:ℝ) = q by exact_mod_cast (Int.toNat_of_nonneg hq.le),div_self qp.ne'];ring)
  have e := all q.toNat
  rw [Int.toNat_of_nonneg hq.le,end'] at e
  have hK : K = 2*(K/2) := by unfold K;have := ev 1;have := ev 0;omega
  apply hp
  refine ⟨K/2,?_⟩
  linarith [congrArg (fun z : ℤ => q*z) hK]

/-- At samples i/q, two distinct positive slow waves have matching parity somewhere. -/
theorem matching {p r q : ℤ} (hp : 0 < p) (hr : 0 < r) (ne : p ≠ r)
    (sp : 2*p ≤ q) (sr : 2*r ≤ q) (x y : ℝ) :
    ∃ i : ℕ, zone (x+p*((i:ℝ)/q))%2=zone (y+r*((i:ℝ)/q))%2 := by
  by_contra! h
  have hq : 0 < q := by omega
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  let X (i : ℕ) := x+p*((i:ℝ)/q)
  let Y (i : ℕ) := y+r*((i:ℝ)/q)
  have step (a : ℤ) (ha : 0 < a) (sa : 2*a ≤ q) (z : ℝ) (i : ℕ) :
      zone (z+a*((i:ℝ)/q)) ≤ zone (z+a*(((i+1:ℕ):ℝ)/q)) ∧
      zone (z+a*(((i+1:ℕ):ℝ)/q)) ≤ zone (z+a*((i:ℝ)/q))+1 := by
    have h' : (0:ℝ) < a/q := div_pos (by exact_mod_cast ha) qp
    have e : 2*((a:ℝ)/q) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ qp,one_mul];exact_mod_cast sa
    push_cast
    rw [show z+a*(((i:ℝ)+1)/q) = z+a*((i:ℝ)/q)+a/q by ring]
    apply zstep <;> linarith
  have all (i : ℕ) : zone (X i)-zone (Y i)=zone (X 0)-zone (Y 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := step p hp sp x i
      have := step r hr sr y i
      have := h i;have := h (i+1)
      unfold X Y at *
      omega
  have g := all q.toNat
  rw [zend (X 0) (X q.toNat) (2*p) (by
    unfold X;push_cast;rw [show (q.toNat:ℝ) = q by exact_mod_cast (Int.toNat_of_nonneg hq.le),div_self qp.ne'];ring),
    zend (Y 0) (Y q.toNat) (2*r) (by
    unfold Y;push_cast;rw [show (q.toNat:ℝ) = q by exact_mod_cast (Int.toNat_of_nonneg hq.le),div_self qp.ne'];ring)] at g
  omega

end FixedCore.Quarter
