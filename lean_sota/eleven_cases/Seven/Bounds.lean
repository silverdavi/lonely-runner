import Seven.Cells

/-! Exact numerical bounds for the last narrow range. -/
namespace Eleven.Seven
open CellName

variable {a b n r : ℤ} {H D E L : ℝ}

structure Estimates (n r : ℤ) (H D E L : ℝ) : Prop where
  size : Size n r
  tall : 8192 ≤ H
  big : 7000 < E
  central : 174/100 < E*L
  third : 149/100 < D*L
  cap : H*L < 2
  theta : 2*H*(7/4-E*L) ≤ 31
  eta : 2*E*(3/2-D*L) < 24-n
  slim : (n:ℝ) ≤ 2*D*(7/4-E*L)
  clearance : 2-(H+r)*L < (if n<0 then 31 else 54 : ℝ)/14000

theorem estimate (high : 8192≤H) (dir : -30≤n ∧ n≤30)
    (he : 8*E=7*H+2*n) (hd : 4*D=3*H+2*n)
    (rp : 0<r) (lp : 0<L)
    (corner : 7*H-62≤4*H*E*L) (blk : (H+r)*L<2)
    (bad : n<0 ∨ D*L≤3/2) (nz : n≠0) :
    Estimates n r H D E L := by
  have low : -30 ≤ (n:ℝ) := by exact_mod_cast dir.1
  have top : (n:ℝ)≤30 := by exact_mod_cast dir.2
  have pos : 0<(r:ℝ) := by exact_mod_cast rp
  have hp : 0<H := by linarith
  have big : 7000<E := by linarith
  have dp : 0<D := by linarith
  have tiny : 2*H*(7/4-E*L) ≤ 31 := by linarith only [corner]
  have central : 174/100<E*L := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith only [tiny,high]
  have ratio : 31*D<24*H := by linarith
  have smallLoss : 2*D*(7/4-E*L)<24 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith only [ratio,mul_le_mul_of_nonneg_left tiny dp.le]
  have link : 2*E*(3/2-D*L) = 2*D*(7/4-E*L)-n := by linarith only [he,hd]
  have eta : 2*E*(3/2-D*L)<24-n := by linarith only [smallLoss,link]
  have third : 149/100<D*L := by
    apply (mul_lt_mul_iff_right₀ (show 0<E by linarith)).mp
    linarith only [big,eta,low]
  have eb : 0<E := by linarith
  have upper : (n:ℝ)<24 := by
    rcases bad with nn|dd
    · exact_mod_cast (show n<24 by omega)
    · linarith only [eta,mul_nonneg eb.le (sub_nonneg.mpr dd)]
  have h : n≤23 := by
    have : n<24 := by exact_mod_cast upper
    omega
  have bound : 4*E*(2-(H+r)*L)+(696/100)*r < 2*n+62 := by
    linarith only [he,tiny,mul_lt_mul_of_pos_right central pos]
  have excess := mul_pos eb (sub_pos.mpr blk)
  have lim : 696*r < 200*n+6200 := by
    exact_mod_cast (show 696*(r:ℝ) < 200*n+6200 by linarith only [bound,excess])
  have sz : Size n r := by unfold Size; omega
  have cap : H*L<2 := by linarith only [blk,mul_pos pos lp]
  -- Only P and Q use this inequality, and there the loss is nonnegative.
  have slim : (n:ℝ) ≤ 2*D*(7/4-E*L) := by
    rcases bad with nn|dd
    · have nd : (n:ℝ)<0 := by exact_mod_cast nn
      -- H*L<2 with n<0 gives E*L<7/4.
      have el : E*L<7/4 := by linarith only [cap,congrArg (· * L) he,mul_neg_of_neg_of_pos nd lp]
      linarith only [nd,mul_pos dp (sub_pos.mpr el)]
    · linarith only [link,mul_nonneg eb.le (sub_nonneg.mpr dd)]
  refine ⟨sz,high,big,central,third,cap,tiny,eta,slim,?_⟩
  apply (mul_lt_mul_iff_right₀ eb).mp
  split
  · have nn : (n:ℝ)<0 := by exact_mod_cast (by assumption : n<0)
    linarith only [nn,bound,pos,big]
  · have nc : (n:ℝ)≤23 := by exact_mod_cast h
    linarith only [nc,bound,pos,big]

theorem Estimates.loss {c : CellName} {d : ℝ}
    (f : Estimates n r (4*a+2*b) (2*a+2*b) (3*a+2*b) L)
    (wall : match c with
     | R => (2*(a:ℝ)+2*b)*L+d=3/2
     | _ => (3*(a:ℝ)+2*b)*L+d=7/4) :
    LossBound c a b n d ∧ d < (if c=R ∧ n<0 then 51 else 27 : ℝ)/14000 := by
  have h := f.tall
  have e := f.big
  have eta := f.eta
  have th := f.theta
  have n₀ : -27 ≤ (n:ℝ) := by
    have size := f.size
    exact_mod_cast (show -27≤n by unfold Size at size; omega)
  have mid : 7/4-(3*(a:ℝ)+2*b)*L < 27/14000 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 4*(a:ℝ)+2*b by linarith)).mp
    linarith only [th,h]
  cases c <;> simp [LossBound] at wall ⊢
  · rw [show d=7/4-(3*(a:ℝ)+2*b)*L by linarith]
    exact ⟨⟨th,f.slim⟩,mid⟩
  · rw [show d=7/4-(3*(a:ℝ)+2*b)*L by linarith]
    exact ⟨⟨th,f.slim⟩,mid⟩
  · rw [show d=3/2-(2*(a:ℝ)+2*b)*L by linarith]
    refine ⟨eta,?_⟩
    apply (mul_lt_mul_iff_right₀ (show 0<3*(a:ℝ)+2*b by linarith)).mp
    split
    · linarith only [eta,n₀,e]
    · have nn : 0≤(n:ℝ) := by exact_mod_cast (show 0≤n by omega)
      linarith only [eta,nn,e]

end Eleven.Seven
