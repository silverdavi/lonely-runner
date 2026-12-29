import Block
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
open Window Module
variable {r j : ℕ} {D : Core} {V : Sub r} {S' : Finset (Fin r)} {y : ℝ}
variable {i k l h : Fin r}


def Ratios (a b c : ℝ) := ∃ m : ℤ, 1 ≤ m ∧
  ((a=b ∧ c=m*a) ∨ (b=c ∧ a=m*b) ∨ (c=a ∧ b=m*c))

theorem Ratios.scale {a b c : ℝ} (h : Ratios a b c) (z : ℝ) :
    Ratios (z*a) (z*b) (z*c) := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m,hm,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,by ring⟩
  · exact .inr (.inl ⟨rfl,by ring⟩)
  · exact .inr (.inr ⟨rfl,by ring⟩)

theorem abs_phase (x a : ℝ) : ∃ z : ℝ, ∀ t : ℝ, d (x+t*a) = d (z+|a| * t) := by
  rcases le_total 0 a with h|h
  · exact ⟨x,fun t => by rw [abs_of_nonneg h,mul_comm]⟩
  · exact ⟨-x,fun t => by rw [abs_of_nonpos h,neg_mul,← neg_add,d_neg,mul_comm]⟩

theorem Block.all_ne (b : Block D y V S')
    (hi : i ∈ S') {p : Space r} (hp : Dir V {i,k,l} p) (pi : p (some i) ≠ 0) :
    p (some k) ≠ 0 ∧ p (some l) ≠ 0 := by
  constructor
  · intro pk
    apply pi;apply b.thin hp.1 hp.2.1 (i:=i) (j:=l) _ i hi
    intro j _ ji jl
    by_cases h : j=k
    · rwa [h]
    exact hp.2.2 j (by simp [ji,jl,h])
  · intro pl
    apply pi;apply b.thin hp.1 hp.2.1 (i:=i) (j:=k) _ i hi
    intro j _ ji jk
    by_cases h : j=l
    · rwa [h]
    exact hp.2.2 j (by simp [ji,jk,h])

theorem Block.integral_ratios (b : Block D y V S') (hi : i ∈ S')
    {p : Space r} (hp : Dir V {i,k,l} p) (pi : p (some i) ≠ 0) (ip : Integral p) :
    Ratios |p (some i)| |p (some k)| |p (some l)| := by
  obtain ⟨pk,pl⟩ := b.all_ne hi hp pi
  obtain ⟨x,hx,hc⟩ := b.drop i hi
  have pos (j : Fin r) (h : p (some j) ≠ 0) :
      ∃ a : ℤ, 0 < a ∧ |p (some j)| = (a:ℝ) ∧
      ∃ z : ℝ, ∀ t : ℝ, d (x (some j)+t*p (some j)) = d (z+a*t) := by
    obtain ⟨a,ha⟩ := ip (some j)
    have e : |p (some j)| = ((|a|:ℤ):ℝ) := by rw [ha,Int.cast_abs]
    have h' : (0:ℝ) < ((|a|:ℤ):ℝ) := e ▸ abs_pos.mpr h
    refine ⟨|a|,by exact_mod_cast h',e,?_⟩
    rw [← e]
    exact abs_phase _ _
  obtain ⟨a,ha,ea,X,eX⟩ := pos i pi
  obtain ⟨c,hc',ec,Y,eY⟩ := pos k pk
  obtain ⟨d',hd,ed,Z,eZ⟩ := pos l pl
  have bad : ¬Hit a c d' := by
    intro good
    obtain ⟨t,h1,h2,h3⟩ := good X Y Z
    apply b.no
    refine ⟨x+t • p,V.add_mem hx (V.smul_mem t hp.1),?_,?_⟩
    · simpa [hp.2.1] using hc.1
    · intro j hj
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases hin : j ∈ ({i,k,l}:Finset (Fin r))
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hin
        rcases hin with rfl|rfl|rfl
        · rw [eX];exact b.height.trans_le h1
        · rw [eY];exact b.height.trans_le h2
        · rw [eZ];exact b.height.trans_le h3
      · rw [hp.2.2 _ hin,mul_zero,add_zero]
        exact hc.2 j (Finset.mem_erase.mpr ⟨by intro h;subst j;exact hin (by simp),hj⟩)
  rw [ea,ec,ed]
  have factor {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (h : u ∣ v) :
      ∃ m : ℤ, 1 ≤ m ∧ (v:ℝ)=m*u := by
    obtain ⟨m,e⟩ := h
    have hm := pos_of_mul_pos_right (show 0 < u*m by omega) hu.le
    exact ⟨m,by omega,by exact_mod_cast (e.trans (mul_comm _ _))⟩
  rcases pattern ha hc' hd bad with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · obtain ⟨m,hm,g⟩ := factor ha hd g
    exact ⟨m,hm,.inl ⟨by rw [h],g⟩⟩
  · obtain ⟨m,hm,g⟩ := factor hc' ha g
    exact ⟨m,hm,.inr (.inl ⟨by rw [h],g⟩)⟩
  · obtain ⟨m,hm,g⟩ := factor hd hc' g
    exact ⟨m,hm,.inr (.inr ⟨by rw [h],g⟩)⟩

theorem Block.ratios (b : Block D y V S') (hi : i ∈ S') (hk : k ∈ S') (hl : l ∈ S')
    (ik : i ≠ k) (kl : k ≠ l) (li : l ≠ i)
    {p : Space r} (hp : Dir V {i,k,l} p) (_pi : p (some i) ≠ 0) :
    Ratios |p (some i)| |p (some k)| |p (some l)| := by
  obtain ⟨q,hq,iq,qi⟩ := b.integral_dir {i,k,l} (by simp [Finset.insert_subset_iff,hi,hk,hl])
    (by simp [ik,kl,li.symm]) i (by simp)
  have rel := b.integral_ratios hi hq qi iq
  let a := p (some i)/q (some i)
  have e : a*q (some i)=p (some i) := div_mul_cancel₀ _ qi
  have zero := b.thin (V.sub_mem hp.1 (V.smul_mem a hq.1)) (by simp [hp.2.1,hq.2.1])
    (i:=k) (j:=l) (by
      intro j _ jk jl
      by_cases h : j=i
      · simp [h,e]
      have out : j ∉ ({i,k,l}:Finset (Fin r)) := by simp [h,jk,jl]
      simp [hp.2.2 _ out,hq.2.2 _ out])
  have g (j : Fin r) (hj : j ∈ S') : p (some j) = a*q (some j) := sub_eq_zero.mp (zero j hj)
  rw [g _ hi,g _ hk,g _ hl,abs_mul,abs_mul,abs_mul]
  exact rel.scale _

#print axioms Block.ratios
end FixedCore.Quarter
