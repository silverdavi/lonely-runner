import Target
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 900000

structure Scalars (n J M L Q δ b η : ℝ) : Prop where
  big : 100000 ≤ n
  j : J=1000000*n
  m : M=2*(48*n-1)*J
  l : L=(8*J+2)*M
  q : 3*L ≤ Q
  phase : M*δ=J/4-1/8-b
  boundary : (8*J+2)*b=δ-1/8
  shift : (Q+1)*η=1/8+5*δ

variable {n J M L Q δ b η : ℝ} (S : Scalars n J M L Q δ b η)
include S

theorem Scalars.growth : 1000000 ≤ J ∧ 1000000 ≤ M ∧ 10*M ≤ L := by
  have j : 1000000 ≤ J := by linarith only [S.big,S.j]
  have m : 1000000 ≤ M := by
    linarith only [j,S.m,mul_le_mul_of_nonneg_right S.big (show 0 ≤ J by linarith)]
  have l : 10*M ≤ L := by
    linarith only [m,S.l,mul_le_mul_of_nonneg_right j (show 0 ≤ M by linarith)]
  exact ⟨j,m,l⟩

theorem Scalars.coarse : -1/100 < b ∧ b < 0 ∧ J/4-1/8 ≤ M*δ ∧ M*δ ≤ J/4 ∧
    0 < δ ∧ δ < 1/1000000 := by
  obtain ⟨hj,hm,hl⟩ := S.growth
  have j : 0 < J := by linarith
  have m : 0 < M := by linarith
  have dp : 0 < δ := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos m.le hn
    have bh : 1 ≤ b := by linarith [S.phase]
    linarith only [hn,hj,bh,S.boundary,mul_le_mul_of_nonneg_left bh j.le]
  have bl : -1/100 < b := by
    by_contra! hn
    linarith only [S.boundary,hj,dp,hn,mul_le_mul_of_nonneg_left hn j.le]
  have md : M*δ ≤ J/4 := by linarith only [S.phase,bl]
  have hx : 4000000*J ≤ M := by
    linarith only [S.m,mul_le_mul_of_nonneg_right S.big j.le,j]
  have du : δ < 1/1000000 := by
    by_contra! hn
    linarith only [hx,md,j,mul_le_mul_of_nonneg_left hn m.le]
  have bu : b < 0 := by
    by_contra! hn
    linarith only [S.boundary,du,hn,mul_nonneg j.le hn]
  exact ⟨bl,bu,by linarith only [S.phase,bu],md,dp,du⟩

theorem Scalars.fine :
    0 < η ∧ Q*η < 13/100 ∧ M*η ≤ 1/20 ∧ b+M*η ≤ 0 ∧
    Q*(L+1)*η ≤ L/6 := by
  obtain ⟨_,_,_,_,dp,du⟩ := S.coarse
  obtain ⟨hj,hm,hl⟩ := S.growth
  have q : 0 < Q := by linarith [S.q]
  have et : 0 < η := by
    by_contra! hn
    linarith [S.shift,mul_nonpos_of_nonneg_of_nonpos q.le hn]
  have qe : Q*η < 13/100 := by linarith only [S.shift,du,et]
  have le : L*η ≤ 1/20 := by linarith only [qe,mul_le_mul_of_nonneg_right S.q et.le]
  have me : M*η ≤ 1/20 := by linarith only [le,mul_le_mul_of_nonneg_right hl et.le]
  have bh : b+M*η ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*J+2 by linarith)
    linarith only [du,S.boundary,le,congrArg (fun a : ℝ => a*η) S.l]
  have b' : Q*(L+1)*η ≤ L/6 := by
    linarith only [hm,hl,qe,mul_le_mul_of_nonneg_left qe.le (show 0 ≤ L by linarith)]
  exact ⟨et,qe,me,bh,b'⟩

theorem Scalars.bounds :
    0 < δ-η ∧ δ-η < 1/1000000 ∧
    (48*n-2)*(δ-η) ≤ 1/8-(δ-η) ∧
    1/8-(δ-η) ≤ (40*n+2)*(123*(δ-η)/100) ∧
    M*(1/8-(δ-η)-(48*n-2)*(δ-η)) ≤ (48*n-2)/4 ∧
    1/8-(δ-η) ≤ (8*J-2)*((δ-η)/100) := by
  obtain ⟨_,_,dl,dh,dp,du⟩ := S.coarse
  obtain ⟨ep,_,me,_,_⟩ := S.fine
  obtain ⟨hj,hm,_⟩ := S.growth
  have mm : 0 < M := by linarith
  have nn := S.big
  have jj := S.j
  have gl : J/4-1/5 ≤ M*(δ-η) := by linarith
  have gu : M*(δ-η) ≤ J/4 := by linarith [mul_pos mm ep]
  have gp : 0 < δ-η := pos_of_mul_pos_right (by linarith : 0 < M*(δ-η)) mm.le
  have p : (48*n-2)*(δ-η) ≤ 1/8-(δ-η) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*J by linarith)
    rw [S.m] at gu
    linarith only [gu]
  have r : 1/8-(δ-η) ≤ (40*n+2)*(123*(δ-η)/100) := by
    apply le_of_mul_le_mul_left _ mm
    have hi := mul_le_mul_of_nonneg_left gl (show 0 ≤ 40*n+2 by linarith)
    have lo := mul_le_mul_of_nonneg_left hj (show 0 ≤ n by linarith)
    linarith only [S.m,hi,lo,nn,hj,mul_pos mm gp]
  have f : M*(1/8-(δ-η)-(48*n-2)*(δ-η)) ≤ (48*n-2)/4 := by
    linarith only [S.m,nn,mul_le_mul_of_nonneg_left gl (show 0 ≤ 48*n-1 by linarith)]
  have a : 1/8-(δ-η) ≤ (8*J-2)*((δ-η)/100) := by
    apply le_of_mul_le_mul_left _ mm
    have hi := mul_le_mul_of_nonneg_left gl (show 0 ≤ 8*J-2 by linarith)
    have lo := mul_le_mul_of_nonneg_left hj (show 0 ≤ J by linarith)
    have eq := congrArg (fun v : ℝ => v*J) jj
    linarith only [S.m,hi,lo,eq,hj,mul_pos mm gp]
  exact ⟨gp,by linarith,p,r,f,a⟩

theorem Scalars.gap :
    0 ≤ 1/8-(δ-η)+(8*J+2)*(b+M*η) ∧
    Q*(1/8-(δ-η)+(8*J+2)*(b+M*η)) ≤ (8*J+2)*M/6 := by
  have eq : 1/8-(δ-η)+(8*J+2)*(b+M*η)=(L+1)*η := by rw [S.l];linarith only [S.boundary]
  rw [eq]
  obtain ⟨_,h1,h2⟩ := S.growth
  exact ⟨mul_nonneg (by linarith) S.fine.1.le, by linarith only [S.fine.2.2.2.2,S.l]⟩

theorem Scalars.small : (δ-η)*n ≤ 1 := by
  obtain ⟨a,_,p,_,_,_⟩ := S.bounds
  linarith
end FixedCore.Third
