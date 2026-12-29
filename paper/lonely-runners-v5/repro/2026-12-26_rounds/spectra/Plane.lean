import Minor
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
open Window Module
variable {r j : ℕ} {D : Core} {V : Sub r} {S' : Finset (Fin r)} {y : ℝ}
variable {i k l h : Fin r}

variable {p q : Space r} {A : Finset (Fin r)}

theorem steer (hp : Dir V A p) (hq : Dir V A q)
    (ne : minor p q i k ≠ 0) (s t : ℝ) :
    ∃ z : Space r, Dir V A z ∧ z (some i)=s ∧ z (some k)=t ∧
      ∀ l, z (some l)*minor p q i k = t*minor p q i l-s*minor p q k l := by
  let u := (s*q (some k)-t*q (some i))/minor p q i k
  let v := (t*p (some i)-s*p (some k))/minor p q i k
  let z := u • p+v • q
  have e (l : Fin r) : z (some l)*minor p q i k = t*minor p q i l-s*minor p q k l := by
    change (u*p (some l)+v*q (some l))*minor p q i k=_
    unfold u v
    field_simp
    unfold minor;ring
  refine ⟨z,⟨V.add_mem (V.smul_mem _ hp.1) (V.smul_mem _ hq.1),by simp [z,hp.2.1,hq.2.1],
    fun j hj => by simp [z,hp.2.2 _ hj,hq.2.2 _ hj]⟩,?_,?_,e⟩
  · apply mul_right_cancel₀ ne;rw [e];unfold minor;ring
  · apply mul_right_cancel₀ ne;rw [e];unfold minor;ring

theorem adjust (x : ℝ) : ∃ s : ℝ, |s| ≤ 1/4 ∧ 1/4 ≤ d (x+s) := by
  by_cases hh : 1/4 ≤ d x
  · exact ⟨0,by norm_num,by simpa only [add_zero]⟩
  rw [d_eq] at hh
  let t := x-round x
  have ht : |t| < 1/4 := lt_of_not_ge hh
  rcases le_total 0 t with h'|h'
  · rw [abs_of_nonneg h'] at ht
    refine ⟨1/4-t,abs_le.mpr (by constructor <;> linarith),?_⟩
    rw [show x+(1/4-t)=1/4+round x by unfold t;ring,d_shift]
    apply d_lower <;> norm_num
  · rw [abs_of_nonpos h'] at ht
    refine ⟨-1/4-t,abs_le.mpr (by constructor <;> linarith),?_⟩
    rw [show x+(-1/4-t)= -(1/4)+round x by unfold t;ring,d_shift,d_neg]
    apply d_lower <;> norm_num

theorem Block.no_plane (b : Block D y V S') (hp : Dir V A p) (hq : Dir V A q)
    (ss : A ⊆ S') (e : A={i,k,l,h}) (ik : i ≠ k) (il : i ≠ l) (ih : i ≠ h)
    (kl : k ≠ l) (kh : k ≠ h) (lh : l ≠ h) (ne : minor p q i k ≠ 0)
    (mx : ∀ x ∈ A, ∀ z ∈ A, |minor p q x z| ≤ |minor p q i k|) : False := by
  obtain ⟨a1,a2,nz⟩ := b.half_minor hp hq ss e ik il ih kl kh lh ne mx
  obtain ⟨b1,b2,_⟩ := b.half_minor hp hq ss (show A={k,i,l,h} by rw [e,Finset.insert_comm])
    ik.symm kl kh il ih lh (by rw [opposite];exact neg_ne_zero.mpr ne)
    (by rw [opposite p q i k,abs_neg];exact mx)
  rw [opposite p q i k,abs_neg] at b1 b2
  obtain ⟨x,hx,hc⟩ := b.drop i (ss (by simp [e]))
  obtain ⟨u,hu,ul,uh,_⟩ := steer hp hq nz (1/2-x (some l)) (1/2-x (some h))
  let w := x+u
  obtain ⟨s,hs,cs⟩ := adjust (w (some i))
  obtain ⟨t,ht,ct⟩ := adjust (w (some k))
  obtain ⟨z,hz,zi,zk,ef⟩ := steer hp hq ne s t
  have hit (j : Fin r) (eq : u (some j)=1/2-x (some j))
      (ai : 2 * |minor p q i j| ≤ |minor p q i k|) (ak : 2 * |minor p q k j| ≤ |minor p q i k|) :
      y < d ((w+z) (some j)) := by
    have bd : |z (some j)| ≤ 1/4 := by
      apply le_of_mul_le_mul_right _ (abs_pos.mpr ne)
      rw [← abs_mul,ef]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul]
      linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (minor p q i j)),
        mul_le_mul_of_nonneg_right hs (abs_nonneg (minor p q k j))]
    rw [Pi.add_apply,show w (some j)=1/2 by simp [w,eq],d_mid (by linarith)]
    exact b.height.trans_le (by linarith)
  apply b.no
  refine ⟨w+z,V.add_mem (V.add_mem hx hu.1) hz.1,?_,?_⟩
  · simpa [w,hu.2.1,hz.2.1] using hc.1
  intro j hj
  by_cases he : j ∈ A
  · rw [e] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [Pi.add_apply,zi];exact b.height.trans_le cs
    · rw [Pi.add_apply,zk];exact b.height.trans_le ct
    · exact hit _ ul a1 b1
    · exact hit _ uh a2 b2
  · have ji : j ≠ i := by intro h';subst j;exact he (by simp [e])
    simpa [w,hu.2.2 _ he,hz.2.2 _ he] using hc.2 j (Finset.mem_erase.mpr ⟨ji,hj⟩)

theorem Block.three (b : Block D y V S') : S'.card=3 := by
  have big := b.big
  by_contra! h'
  obtain ⟨A,ss,ha⟩ := Finset.exists_subset_card_eq (show 4 ≤ S'.card by omega)
  obtain ⟨a,c,d',f',ac,ad,af,cd,cf,df,e⟩ := Finset.card_eq_four.mp ha
  have sub (i k l : Fin r) (hi : i ∈ A) (hk : k ∈ A) (hl : l ∈ A)
      (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l) (m : Fin r)
      (mi : m ≠ i) (mk : m ≠ k) (ml : m ≠ l) :
      ∃ p, Dir V A p ∧ p (some i) ≠ 0 ∧ p (some m)=0 := by
    have hh : ({i,k,l} : Finset (Fin r)) ⊆ A := by simp [Finset.insert_subset_iff,hi,hk,hl]
    obtain ⟨p,hp,hp',he⟩ := b.support {i,k,l} (hh.trans ss) (by simp [ik,il,kl])
    refine ⟨p,⟨hp,hp',fun j hj => not_not.mp (fun hn => hj (hh ((he j).mp hn)))⟩,
      (he i).mpr (by simp),not_not.mp (fun hn => ?_)⟩
    have := (he m).mp hn;simp [mi,mk,ml] at this
  obtain ⟨p,hp,pa,pc⟩ := sub a d' f' (by simp [e]) (by simp [e]) (by simp [e]) ad af df c ac.symm cd cf
  obtain ⟨q,hq,qc,qa⟩ := sub c d' f' (by simp [e]) (by simp [e]) (by simp [e]) cd cf df a ac ad af
  have g : 0 < |minor p q a c| := by simp [minor,qa,pc,pa,qc]
  obtain ⟨⟨i,k⟩,hik,mx⟩ := Finset.exists_max_image (A ×ˢ A)
    (fun z => |minor p q z.1 z.2|) ⟨(a,c),by simp [e]⟩
  have m (x : Fin r) (hx : x ∈ A) (z : Fin r) (hz : z ∈ A) :
      |minor p q x z| ≤ |minor p q i k| := mx (x,z) (Finset.mem_product.mpr ⟨hx,hz⟩)
  have ne : minor p q i k ≠ 0 := abs_pos.mp (g.trans_le (m a (by simp [e]) c (by simp [e])))
  have ik : i ≠ k := by intro hh;subst k;exact ne (by unfold minor;ring)
  obtain ⟨hi,hk⟩ : i ∈ A ∧ k ∈ A := Finset.mem_product.mp hik
  have kk := Finset.mem_erase.mpr ⟨ik.symm,hk⟩
  have card : ((A.erase i).erase k).card=2 := by
    rw [Finset.card_erase_of_mem kk,Finset.card_erase_of_mem hi,ha]
  obtain ⟨l,h,lh,eq⟩ := Finset.card_eq_two.mp card
  have small : l ∈ (A.erase i).erase k ∧ h ∈ (A.erase i).erase k := by simp [eq]
  simp only [Finset.mem_erase] at small
  have e' : A={i,k,l,h} := by rw [← eq,Finset.insert_erase kk,Finset.insert_erase hi]
  exact b.no_plane hp hq ss e' ik small.1.2.1.symm small.2.2.1.symm
    small.1.1.symm small.2.1.symm lh ne m

#print axioms Block.three
end FixedCore.Quarter
