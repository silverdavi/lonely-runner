import Seven.Orbit

/-! The six possible incoming edges and their small error bound. -/
namespace Eleven.Seven
open CellName

def Incoming (c : CellName) (x y d : ℝ) : Prop := match c with
  | P => (x= -d ∧ y=2*d) ∨ (x=d/3 ∧ y=0)
  | Q => (x= -d/3 ∧ y=d) ∨ (x=d ∧ y= -d)
  | R => (x= -d/2 ∧ y=d) ∨ (x=d/2 ∧ y=0)

variable {c : CellName} {a b n r q : ℤ} {s x y d u L : ℝ}

theorem Size.nz (h : Size n r) : n≠0 := by unfold Size at h; omega

set_option maxHeartbeats 1200000 in
theorem tiny_error (sz : Size n r) (enter : Incoming c x y d)
    (dp : 0 ≤ d) (up : 0<u)
    (ud : u < (if n<0 then 31 else 54 : ℝ)/14000)
    (dd : d < (if c=R ∧ n<0 then 51 else 27 : ℝ)/14000) :
    |error n r x y u|<1 := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast sz.1
  have r₀ := mul_nonneg rp.le dp
  unfold Size at sz
  by_cases nneg : n<0
  · have n₀ : -27 ≤ (n:ℝ) := by exact_mod_cast (show -27≤n by omega)
    have n₁ : (n:ℝ) < 0 := by exact_mod_cast nneg
    have r₁ : (r:ℝ) ≤ 8 := by exact_mod_cast (show r≤8 by omega)
    have nu := mul_le_mul_of_nonneg_right n₀ up.le
    have nu' := mul_nonpos_of_nonpos_of_nonneg n₁.le up.le
    have nd := mul_le_mul_of_nonneg_right n₀ dp
    have nd' := mul_nonpos_of_nonpos_of_nonneg n₁.le dp
    have rd := mul_le_mul_of_nonneg_right r₁ dp
    cases c <;> simp [Incoming,nneg] at dd ud enter <;>
      rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold error <;>
      rw [abs_lt] <;> constructor <;>
      linarith only [nu,nu',nd,nd',rd,r₀,dp,ud,dd]
  · have n₀ : 0 ≤ (n:ℝ) := by exact_mod_cast (show 0≤n by omega)
    have n₁ : (n:ℝ) ≤ 23 := by exact_mod_cast (show n≤23 by omega)
    have r₁ : (r:ℝ) ≤ 15 := by exact_mod_cast (show r≤15 by omega)
    have nu := mul_nonneg n₀ up.le
    have nu' := mul_le_mul_of_nonneg_right n₁ up.le
    have nd := mul_nonneg n₀ dp
    have nd' := mul_le_mul_of_nonneg_right n₁ dp
    have rd := mul_le_mul_of_nonneg_right r₁ dp
    cases c <;> simp [Incoming,nneg] at dd ud enter <;>
      rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold error <;>
      rw [abs_lt] <;> constructor <;>
      linarith only [nu,nu',nd,nd',rd,r₀,dp,ud,dd]

def LossBound (c : CellName) (a b n : ℤ) (d : ℝ) : Prop :=
  match c with
  | R => 2*(3*(a:ℝ)+2*b)*d<24-n
  | _ => 2*(4*(a:ℝ)+2*b)*d≤31 ∧ (n:ℝ)≤2*(2*(a:ℝ)+2*b)*d

set_option maxHeartbeats 1200000 in
theorem edge_bounds (sz : Size n r) (eq : Aligned c a b n r q x y u)
    (enter : Incoming c x y d) (dp : 0 ≤ d) (up : 0 < u)
    (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ))
    (step : n=b-2*a) (ratio : 190*(a:ℝ) ≤ 100*b)
    (ratio' : 100*(b:ℝ) ≤ 210*a)
    (lb : LossBound c a b n d) : (-31≤q ∧ q≤31) ∧ Edge c n r q := by
  have nz : (n:ℝ)≠0 := by exact_mod_cast sz.nz
  have rp : 0 < (r:ℝ) := by exact_mod_cast sz.1
  have n₀ : -27 ≤ (n:ℝ) := by exact_mod_cast (show -27≤n by unfold Size at sz; omega)
  have sn : 0 < (n:ℝ)*((r:ℝ)*(y-2*x)+n*(4*x+2*y)) := by
    rw [← eq.eq,← mul_assoc]
    exact mul_pos (mul_self_pos.mpr nz) up
  have pos : 0<d := by
    by_contra! nd
    have e : d=0 := by linarith
    subst d
    have xy : x=0 ∧ y=0 := by cases c <;> simpa [Incoming] using enter
    rw [xy.1,xy.2] at sn
    norm_num at sn
  have a₀ := mul_pos ap pos
  have b₀ := mul_pos bp pos
  have ab := mul_le_mul_of_nonneg_right ratio dp
  have ba := mul_le_mul_of_nonneg_right ratio' dp
  have q₀ := eq.loss
  have nu := eq.eq
  have rd := mul_pos rp pos
  cases c <;> simp only [Incoming,LossBound,Edge] at enter lb ⊢
  · rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith only [nu,rd] :
        0 < (n:ℝ)*u) up.le
      have qr : (n:ℝ)<q ∧ (q:ℝ)≤31 := by constructor <;> linarith only [lb,q₀,a₀]
      have t : 0<n ∧ n<q ∧ q≤31 := by exact_mod_cast (show 0<(n:ℝ) ∧ (n:ℝ)<q ∧ (q:ℝ)≤31 from ⟨hn,qr⟩)
      exact ⟨by omega,.inl (by omega)⟩
    · have sign : 0 < (n:ℝ)*(4*n-2*r) := by
        apply (mul_lt_mul_iff_left₀ pos).mp
        linarith only [sn]
      have qr : -6<(q:ℝ) ∧ (q:ℝ)<0 := by constructor <;> linarith only [lb,q₀,b₀,ba]
      have t : -6<q ∧ q<0 := by exact_mod_cast qr
      exact ⟨by omega,.inr ⟨t.1,t.2,by exact_mod_cast sign⟩⟩
  · rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have sign : 0 < (n:ℝ)*(2*n+5*r) := by
        apply (mul_lt_mul_iff_left₀ pos).mp
        linarith only [sn]
      have qr : 0<(q:ℝ) ∧ (q:ℝ)<13 := by constructor <;> linarith only [lb,q₀,b₀,a₀,ab]
      have t : 0<q ∧ q<13 := by exact_mod_cast qr
      exact ⟨by omega,.inl ⟨t.1,t.2,by exact_mod_cast sign⟩⟩
    · have sign : 0 < (n:ℝ)*(2*n-3*r) := by
        apply (mul_lt_mul_iff_left₀ pos).mp
        linarith only [sn]
      have qr : -24<(q:ℝ) ∧ (q:ℝ)<0 := by constructor <;> linarith only [lb,q₀,b₀,a₀,ba]
      have t : -24<q ∧ q<0 := by exact_mod_cast qr
      exact ⟨by omega,.inr ⟨t.1,t.2,by exact_mod_cast sign⟩⟩
  · rcases enter with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith only [nu,rd] :
        0 < (n:ℝ)*u) up.le
      have qr : 0<(q:ℝ) ∧ 7*(q:ℝ)<4*(24-n) := by
        have nd := mul_pos hn pos
        rw [step] at nd
        push_cast at nd
        constructor <;> linarith only [lb,q₀,a₀,b₀,nd]
      have t : 0<q ∧ 0<n ∧ 7*q<4*(24-n) :=
        ⟨by exact_mod_cast qr.1,by exact_mod_cast hn,by exact_mod_cast qr.2⟩
      exact ⟨by omega,.inl t⟩
    · have sign : 0 < (n:ℝ)*(2*n-r) := by
        apply (mul_lt_mul_iff_left₀ pos).mp
        linarith only [sn]
      have qr : -31≤(q:ℝ) ∧ (q:ℝ)<0 ∧ -3*(q:ℝ)<24-n :=
        by refine ⟨?_,?_,?_⟩ <;> linarith only [lb,q₀,b₀,a₀,ba,n₀]
      have t : -31≤q ∧ q<0 ∧ -3*q<24-n := by exact_mod_cast qr
      exact ⟨by omega,.inr ⟨t.2.1,.inr t.2.2,by exact_mod_cast sign⟩⟩

end Eleven.Seven
