import Lifting
import FiniteCaps
open Filter Set Topology Module
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 1000000

variable {C : Core} {y : ℝ} {T : Sub 4}

def TwoLists (T : Sub 4) : Prop :=
  ∃ b q : Fin 4 → ℕ, vec b ∈ T ∧ vec q ∈ T ∧ ∃ i, q i ≠ b i

def Template (C : Core) (y : ℝ) (T : Sub 4) : Prop :=
   (∃ (b : Fin 4 → ℕ) (F : Finset (Fin 4)), F.card ≤ 3 ∧
     (∀ t : ℝ, y < f C t → ∃ i ∈ F, d (b i*t) ≤ y) ∧
     ∀ x ∈ T, ∀ i ∈ F, x (some i)=b i*x none) ∨
   ∃ b s : Fin 4 → ℤ, Envelope C T Finset.univ y b s

theorem TwoLists.rank (h : TwoLists T) : 2 ≤ finrank ℝ T := by
  obtain ⟨b,q,hb,hq,i,ne⟩ := h
  have sp : Spread T {none,some i} := by
    intro x
    let a : ℝ := (x (some i)-x none*b i)/((q i:ℝ)-b i)
    have n : (q i:ℝ)-b i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    have e : a*((q i:ℝ)-b i)=x (some i)-x none*b i := div_mul_cancel₀ _ n
    refine ⟨_,T.add_mem (T.smul_mem (x none) hb) (T.smul_mem a (T.sub_mem hq hb)),?_⟩
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,Pi.add_apply,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul,vec]
    constructor <;> linarith
  simpa using sp.dimension

theorem Template.mk (cap : Ceiling C T y) (h : TwoLists T)
    (lo : 1/8 ≤ y) (hi : y < 1/8+1/1000000) : Template C y T := by
  obtain ⟨F,obs⟩ := obstruct cap
  have dim := h.rank
  obtain ⟨b,q,hb,hq,i,ne⟩ := h
  rcases obs.classify lo hi (by omega) with ⟨few,fr⟩|⟨four,_⟩
  · exact Or.inl ⟨b,F,few,obs.stopped fr hb⟩
  have eq : F=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [four])
  subst F
  exact Or.inr ⟨_,_,obs.envelope hi four hb hq (Finset.mem_univ i) ne⟩

def Catalogue (C : Core) (y : ℝ) (B : Finset (Sub 4)) : Prop :=
  (∀ T ∈ B, Ceiling C T y ∧ Template C y T) ∧
  ∀ U : Sub 4, Ceiling C U y → TwoLists U → ∃ T ∈ B, U ≤ T

theorem catalogue (C : Core) (y : ℝ) (lo : 1/8 ≤ y) (hi : y < 1/8+1/1000000) :
    ∃ B, Catalogue C y B := by
  classical
  obtain ⟨s,hs,cover⟩ := finite_caps C y 4
  refine ⟨s.filter TwoLists,fun U hu => ?_,fun U hc ht => ?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp hu
    exact ⟨hs U a,Template.mk (hs U a) b lo hi⟩
  · obtain ⟨T,hm,le⟩ := cover U hc
    obtain ⟨b,q,hb,hq,ne⟩ := ht
    exact ⟨T,Finset.mem_filter.mpr ⟨hm,b,q,le hb,le hq,ne⟩,le⟩

variable {r : ℕ} {V : Sub r} {A : Finset (Fin r)}

def select (e : Fin 4 → Fin r) : Space r →ₗ[ℝ] Space 4 where
  toFun x i := x (i.map e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem select_vec (e : Fin 4 → Fin r) (v : Fin r → ℕ) : select e (vec v) = vec (v ∘ e) := by
  ext i
  cases i <;> rfl

theorem subcover {e : Fin 4 → Fin r}
    (all : ∀ i ∈ A, ∃ l, e l=i)
    (blocked : ¬Clear C V y A) : Ceiling C (V.map (select e)) y := by
  rintro _ ⟨x,hx,rfl⟩ z hz
  by_contra! lt
  apply blocked
  refine ⟨x,hx,lt.trans_le hz.1,fun i hi => ?_⟩
  obtain ⟨l,rfl⟩ := all i hi
  exact lt.trans_le (hz.2 l)

namespace Family
variable {s n W : ℕ} {u : Fin (s+4) → ℕ} {h : Scheme n W u}

theorem Profile.obstructs (a : Profile h) :
    ∃ V, Returns (Rival h) V ∧ ∃ i ∉ trio s,
      ¬Clear (fixed h.big) V (1/8+delta n) (insert i (trio s)) := by
  obtain ⟨V,ret,_,p,b,_,_,stat|mobile⟩ := a
  · obtain ⟨F,sub,cap,fixed⟩ := stat
    have notin : (⟨3,by omega⟩ : Fin (s+4)) ∉ trio s := by rw [trio_spec];simp
    refine ⟨V,ret,_,notin,?_⟩
    rintro ⟨x,hx,gt,all⟩
    obtain ⟨i,hi,small⟩ := cap _ gt
    have e := all i (Finset.mem_insert_of_mem (sub hi))
    rw [fixed x hx i hi] at e
    exact small.not_gt e
  · obtain ⟨i,ne,m,q,_,_,env⟩ := mobile
    refine ⟨V,ret,i,ne,?_⟩
    rintro ⟨x,hx,gt,all⟩
    obtain ⟨a,ha⟩ := env.upper x hx
    obtain ⟨j,hj,small⟩ := env.cover _ gt a
    rw [← ha j hj] at small
    exact small.not_gt (all j hj)

def Repeats (h : Scheme n W u) (T : Sub 4) : Prop :=
  ∃ i ∉ trio s, ∃ e : Fin 4 → Fin (s+4),
    (∀ j ∈ insert i (trio s), ∃ l, e l=j) ∧
    ∀ N : ℕ, ∃ p ≥ N, ∃ v, Rival h p v ∧ vec (v ∘ e) ∈ T

theorem Profile.in_catalogue {B : Finset (Sub 4)} (a : Profile h)
    (c : Catalogue (fixed h.big) (1/8+delta n) B) :
    ∃ T ∈ B, Repeats h T := by
  obtain ⟨V,ret,i,ne,block⟩ := a.obstructs
  let A := insert i (trio s)
  have card : A.card=4 := by unfold A;rw [Finset.card_insert_of_notMem ne,trio_card]
  let eqv := Finset.equivFinOfCardEq card
  let e : Fin 4 → Fin (s+4) := fun l => (eqv.symm l).val
  have all (j) (hj : j ∈ A) : ∃ l, e l=j := ⟨eqv ⟨j,hj⟩,by simp [e]⟩
  let U := V.map (select e)
  have cap : Ceiling (fixed h.big) U (1/8+delta n) := subcover all block
  have keep (v) (hv : vec v ∈ V) : vec (v ∘ e) ∈ U := ⟨_,hv,select_vec e v⟩
  have two : TwoLists U := by
    obtain ⟨p,_,b,_,vb⟩ := ret 0
    have sep := track_separated (R:=Rival h) (n:=n) (u:=u) h.pos fun _ _ a => a.2.1
    have hp : 0 < (1:ℝ)/(b i+1) := by positivity
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (sep _ (mem_high ne) _ hp)
    obtain ⟨m,hm,q,hq,vq⟩ := ret N
    obtain ⟨l,hl⟩ := all i (Finset.mem_insert_self _ _)
    refine ⟨_,_,keep b vb,keep q vq,l,?_⟩
    simp only [Function.comp_apply,hl]
    intro same
    obtain ⟨qp,sm⟩ := hN m hm q hq
    have e' := sm none (mem_none _) (by simp) (by rw [degree];omega)
    simp only [vec,same] at qp e'
    have b' : (0:ℝ) < b i := lt_of_le_of_ne (by positivity) qp.symm
    rw [abs_of_pos (by positivity),div_lt_div_iff₀ b' (by positivity)] at e'
    linarith
  obtain ⟨T,ht,le⟩ := c.2 U cap two
  refine ⟨T,ht,i,ne,e,all,fun N => ?_⟩
  obtain ⟨p,hp,v,hv,vv⟩ := ret N
  exact ⟨p,hp,v,hv,le (keep v vv)⟩

theorem uniform_catalogue (hn : 100000 ≤ n) :
    ∃ B : Finset (Sub 4), Catalogue (fixed hn) (1/8+delta n) B ∧
    ∀ (s W : ℕ) (u : Fin (s+4) → ℕ) (h : Scheme n W u), Profile h → ∃ T ∈ B, Repeats h T := by
  have sd := (parameters hn (a:=1) le_rfl).coarse
  obtain ⟨B,c⟩ := catalogue (fixed hn) (1/8+delta n) (by linarith) (by linarith)
  exact ⟨B,c,fun _ _ _ _ a => a.in_catalogue c⟩

#print axioms uniform_catalogue
end Family
end FixedCore.Third
