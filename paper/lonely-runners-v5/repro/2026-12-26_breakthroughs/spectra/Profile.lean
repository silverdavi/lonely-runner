import Returning
import Four
open Filter Set Topology Module
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 800000

variable {r : ℕ} {C : Core} {y : ℝ} {V : Sub r} {R : ℕ → (Fin r → ℕ) → Prop}
    {F L : Finset (Fin r)} {i : Fin r}

def outside (L : Finset (Fin r)) : Finset (Option (Fin r)) :=
  insert none ((Lᶜ : Finset (Fin r)).image some)
theorem mem_none (L : Finset (Fin r)) : none ∈ outside L := by simp [outside]
theorem mem_high (hi : i ∉ L) : some i ∈ outside L := by simp [outside,hi]
theorem outside_size (L : Finset (Fin r)) : (outside L).card = r-L.card+1 := by
  rw [outside,Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective _),Finset.card_compl,Fintype.card_fin]

theorem Spread.low (h : Spread V (outside L)) (a : Window.Frozen V F) : F ⊆ L := by
  intro i hi
  by_contra hn
  obtain ⟨x,hx,he⟩ := h (fun j => if j=some i then 1 else 0)
  have ht : x none=0 := by simpa using he none (mem_none L)
  have ei := he (some i) (mem_high hn)
  simp [a x hx ht i hi] at ei

theorem Spread.unique (h : Spread V (outside L)) (cf : F.card=4) (cl : L.card=3)
    (a : OneLine V F) : ∃ i ∉ L, F=insert i L := by
  obtain ⟨i,hi,ine⟩ : ∃ i ∈ F, i ∉ L := by
    by_contra! hn
    have := Finset.card_le_card (show F ⊆ L from hn)
    omega
  refine ⟨i,ine,Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_insert_of_notMem ine,cf,cl])⟩
  intro j hj
  by_contra hn
  rw [Finset.mem_insert,not_or] at hn
  obtain ⟨x,hx,he⟩ := h (fun e => if e=some j then 1 else 0)
  have ht : x none=0 := by simpa using he none (mem_none L)
  have ix : x (some i)=0 := by simpa [Ne.symm hn.1] using he (some i) (mem_high ine)
  have jx : x (some j)=1 := by simpa using he (some j) (mem_high hn.2)
  obtain ⟨v,hv,vt,vg,pa⟩ := a
  obtain ⟨c,hc⟩ := pa x hx ht
  have eq : c=0 := (mul_eq_zero.mp ((hc i hi).symm.trans ix)).resolve_right (vg i hi)
  simpa [eq,jx] using hc j hj

structure Envelope (C : Core) (V : Sub r) (F : Finset (Fin r)) (y : ℝ)
    (b s : Fin r → ℤ) : Prop where
  active : ∀ i ∈ F, s i ≠ 0
  cover : ∀ t : ℝ, y < f C t → ∀ u : ℝ, ∃ i ∈ F, d (b i*t+s i*u) ≤ y
  upper : ∀ x ∈ V, ∃ u : ℝ, ∀ i ∈ F, x (some i)=b i*x none+s i*u

def slope (b q : Fin r → ℕ) (i : Fin r) : ℤ := (q i : ℤ)-b i

theorem Obstruction.envelope (h : Obstruction C V y F) (hy : y < 1/8+1/1000000)
    (cf : F.card=4) {b q : Fin r → ℕ} (vb : vec b ∈ V) (vq : vec q ∈ V)
    (hi : i ∈ F) (ne : q i ≠ b i) :
    Envelope C V F y (fun i => b i) (slope b q) := by
  let v := vec q-vec b
  have hv : v ∈ V := V.sub_mem vq vb
  have vt : v none=0 := by simp [v,vec]
  have eq (j : Fin r) : (slope b q j : ℝ)=v (some j) := by simp [slope,v,vec]
  have vi : v (some i) ≠ 0 := by simp [v,vec,sub_ne_zero,ne]
  have active := (h.rigid hy cf.le hv vt ⟨i,hi,vi⟩).2
  refine ⟨fun j hj => ?_,?_,?_⟩
  · have non := active j hj
    rw [← eq] at non
    exact_mod_cast non
  · intro t hf u
    by_contra! hn
    apply h.no
    refine ⟨_,V.add_mem (V.smul_mem t vb) (V.smul_mem u hv),?_,?_⟩
    · simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vt,vec,mul_one,mul_zero,add_zero] using hf
    · intro j hj
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq,vec,Int.cast_natCast,mul_comm t,
        mul_comm u] using hn j hj
  · intro x hx
    let c := (x (some i)-b i*x none)/v (some i)
    let p := x-x none • vec b-c • v
    have hp : p ∈ V := V.sub_mem (V.sub_mem hx (V.smul_mem _ vb)) (V.smul_mem _ hv)
    have pt : p none=0 := by simp [p,vt,vec]
    have pi : p (some i)=0 := by
      simp only [p,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vec,c,div_mul_cancel₀ _ vi];ring
    refine ⟨c,fun j hj => ?_⟩
    have pj : p (some j)=0 := by
      by_contra hn
      exact (h.rigid hy cf.le hp pt ⟨j,hj,hn⟩).2 i hi pi
    simp only [p,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vec] at pj
    rw [eq,Int.cast_natCast]
    linarith only [pj]

theorem Obstruction.stopped (h : Obstruction C V y F) (a : Window.Frozen V F)
    {b : Fin r → ℕ} (vb : vec b ∈ V) :
    (∀ t : ℝ, y < f C t → ∃ i ∈ F, d (b i*t) ≤ y) ∧
    ∀ x ∈ V, ∀ i ∈ F, x (some i)=b i*x none := by
  constructor
  · intro t hf
    by_contra! hn
    apply h.no
    exact ⟨_,V.smul_mem t vb,by simpa [vec] using hf,
      fun j hj => by simpa [vec,mul_comm] using hn j hj⟩
  · intro x hx i hi
    have eq := a _ (V.sub_mem hx (V.smul_mem (x none) vb)) (by simp [vec]) i hi
    simpa [vec,sub_eq_zero,mul_comm] using eq

theorem profiles (often : Returns R ⊤)
    (cap : ∀ n v, R n v → ∀ t z : ℝ, Good C (t • vec v) z → z ≤ y)
    (cl : L.card=3) {deg : Option (Fin r) → ℕ} (slow : deg none=0)
    (sep : Separated R (outside L) deg)
    (h0 : 1/8 ≤ y) (hy : y < 1/8+1/1000000) :
    ∃ V, Returns R V ∧ Ceiling C V y ∧
      ∃ n b, R n b ∧ vec b ∈ V ∧
      ((∃ F ⊆ L, (∀ t : ℝ, y < f C t → ∃ i ∈ F, d (b i*t) ≤ y) ∧
         ∀ x ∈ V, ∀ i ∈ F, x (some i)=b i*x none) ∨
       ∃ i ∉ L, ∃ m q, R m q ∧ vec q ∈ V ∧
         Envelope C V (insert i L) y (fun j => b j) (slope b q)) := by
  obtain ⟨V,ret,bound⟩ := saturated_returns often cap
  obtain ⟨n,_,b,hb,vb⟩ := ret 0
  refine ⟨V,ret,bound,n,b,hb,vb,?_⟩
  have sp := sep.spread ret
  have dim := sp.dimension
  rw [outside_size,cl] at dim
  obtain ⟨F,h⟩ := obstruct bound
  rcases h.classify h0 hy dim with ⟨_,low⟩|⟨cf,line⟩
  · exact Or.inl ⟨F,sp.low low,h.stopped low vb⟩
  obtain ⟨i,ine,eq⟩ := sp.unique cf cl line
  subst F
  have hp : 0 < (1:ℝ)/(b i+1) := by positivity
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (sep _ (mem_high ine) _ hp)
  obtain ⟨m,hm,q,hq,vq⟩ := ret N
  have e := hN m hm q hq
  have ne : q i ≠ b i := by
    intro same
    have p := e.1
    have b' := e.2 none (mem_none L) (by simp) (by rw [slow];omega)
    simp only [vec,same] at p b'
    have b'' : (0:ℝ) < b i := lt_of_le_of_ne (by positivity) p.symm
    rw [abs_of_pos (by positivity),div_lt_div_iff₀ b'' (by positivity)] at b'
    linarith
  exact Or.inr ⟨i,ine,m,q,hq,vq,h.envelope hy cf vb vq (Finset.mem_insert_self _ _) ne⟩

#print axioms profiles
end FixedCore.Third
