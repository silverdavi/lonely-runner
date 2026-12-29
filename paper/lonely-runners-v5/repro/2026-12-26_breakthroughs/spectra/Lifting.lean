import Screens
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1200000

variable {s n W p : ℕ} {u : Fin (s+4) → ℕ}

def fixed (hn : 100000 ≤ n) : Core :=
  sample (6*n) (5*n) (coarse n) (period n) 7 ∅
    (geometry hn (a:=1) le_rfl).mp (by decide) (by simp)

def pack (n W : ℕ) (u : Fin (s+4) → ℕ) (p : ℕ) (v : Fin 3 → ℕ) : Fin (s+4) → ℕ :=
  fun i => if h : i.val<3 then v ⟨i.val,h⟩ else
    if i.val=3 then fast n (exponent s W p) else extra W u p i

theorem pack_track (n W : ℕ) (u : Fin (s+4) → ℕ) (p : ℕ) (v : Fin 3 → ℕ) :
    Track n W u p (pack n W u p v) := by
  intro i hi
  simp [pack,not_lt.mpr hi]

theorem fixed_tests (h : Scheme n W u) (hp : 0 < p) (t y : ℝ) :
    y ≤ f (trial h hp) t ↔ y ≤ f (fixed h.big) t ∧
      y ≤ d (fast n (exponent s W p)*t) ∧ ∀ i ∈ aux s, y ≤ d (extra W u p i*t) := by
  unfold trial model fixed
  rw [sample_iff,sample_iff]
  constructor
  · intro a
    refine ⟨⟨a.p,a.h,a.h3,a.hm,a.hp,a.seven,by simpa using a.seven,by simp [Pass]⟩,a.fast,?_⟩
    simpa only [Pass,screens,Finset.forall_mem_image] using a.more
  · rintro ⟨a,b,c⟩
    exact ⟨a.p,a.h,a.h3,a.hm,a.hp,a.seven,b,by simpa only [Pass,screens,Finset.forall_mem_image] using c⟩

theorem packed (h : Scheme n W u) (hp : 0 < p) (v : Fin 3 → ℕ) (t y : ℝ) :
    Good (fixed h.big) (t • vec (pack n W u p v)) y ↔ Good (trial h hp) (t • vec v) y := by
  simp only [Good,Pi.smul_apply,smul_eq_mul,vec,fixed_tests h hp,mul_comm t]
  constructor
  · rintro ⟨low,all⟩
    refine ⟨⟨low,?_,?_⟩,?_⟩
    · simpa [pack] using all ⟨3,by omega⟩
    · intro i hi
      have l := (aux_spec i).mp hi
      simpa [pack,not_lt.mpr l.le,ne_of_gt l] using all i
    · intro i
      simpa [pack,i.isLt] using all ⟨i.val,by omega⟩
  · rintro ⟨⟨low,fast,extra⟩,vok⟩
    refine ⟨low,fun i => ?_⟩
    by_cases hi : i.val<3
    · simpa [pack,hi] using vok ⟨i.val,hi⟩
    by_cases eq : i.val=3
    · simpa [pack,eq] using fast
    simpa [pack,hi,eq] using extra i ((aux_spec i).mpr (by omega))

def Fit {r : ℕ} (C : Core) (v : Fin r → ℕ) (y : ℝ) : Prop :=
  (∃ t : ℝ, Good C (t • vec v) y) ∧ ∀ t z : ℝ, Good C (t • vec v) z → z ≤ y

def Rival (h : Scheme n W u) (p : ℕ) (v : Fin (s+4) → ℕ) :=
  0 < p ∧ Track n W u p v ∧ Fit (fixed h.big) v (value s n W p)

theorem lift_triple (h : Scheme n W u) (hp : 0 < p)
    (g : value s n W p ∈ spectrum (trial h hp) 3) :
    ∃ v, Rival h p v := by
  obtain ⟨v,_,_,⟨t,ht⟩,hi⟩ := g
  exact ⟨pack n W u p v,hp,pack_track _ _ _ _ _,⟨t,(packed h hp v t _).mpr ht⟩,
    fun x y b => hi x y ((packed h hp v x y).mp b)⟩

def Profile (h : Scheme n W u) : Prop :=
  ∃ V, Returns (Rival h) V ∧ Ceiling (fixed h.big) V (1/8+delta n) ∧
    ∃ p b, Rival h p b ∧ vec b ∈ V ∧
    ((∃ F ⊆ trio s, (∀ t : ℝ, 1/8+delta n < f (fixed h.big) t → ∃ i ∈ F, d (b i*t) ≤ 1/8+delta n) ∧
       ∀ x ∈ V, ∀ i ∈ F, x (some i)=b i*x none) ∨
     ∃ i ∉ trio s, ∃ m q, Rival h m q ∧ vec q ∈ V ∧
       Envelope (fixed h.big) V (insert i (trio s)) (1/8+delta n) (fun j => b j) (slope b q))

theorem profile_of_rivals (h : Scheme n W u) (often : Returns (Rival h) ⊤) : Profile h := by
  have d := (parameters h.big (a:=1) le_rfl).coarse
  refine profiles (C:=fixed h.big) (y:=1/8+delta n) often ?_ (trio_card s) (deg:=degree) rfl
    (track_separated (n:=n) (u:=u) h.pos fun _ _ a => a.2.1)
    (by linarith) (by linarith)
  intro p v a t z g
  have b := a.2.2.2 t z g
  have e := (parameters h.big (exponent_pos s h.pos a.1)).fine.1
  unfold value level band at b
  linarith only [b,e]

theorem screened_or_profile (h : Scheme n W u) :
    (∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, value s n W p ∉ spectrum (trial h hp) 3 ∧
      ∀ r : ℕ, 4 ≤ r → value s n W p ∈ deriv (spectrum (trial h hp) r) (r-3)) ∨ Profile h := by
  by_cases a : Returns (Rival h) ⊤
  · exact Or.inr (profile_of_rivals h a)
  unfold Returns at a
  push Not at a
  obtain ⟨N,hN⟩ := a
  left
  filter_upwards [derivative h,eventually_ge_atTop N] with p hh hp pos
  refine ⟨fun mem => ?_,hh pos⟩
  obtain ⟨v,hv⟩ := lift_triple h pos mem
  exact hN p hp v hv Submodule.mem_top

/-- The remaining upper-direction obligation for this family. -/
def Exclude : Prop :=
  ∀ n : ℕ, 100000 ≤ n → ∃ (s W : ℕ) (u : Fin (s+4) → ℕ) (h : Scheme n W u), ¬Profile h

theorem sharp_of_exclude (e : Exclude) {z : ℝ} (high : 1/8 < z) :
    ∃ (C : Core) (y : ℝ), 1/8 < y ∧ y < z ∧ y ∉ spectrum C 3 ∧
      ∀ r : ℕ, 4 ≤ r → y ∈ deriv (spectrum C r) (r-3) := by
  obtain ⟨n,hn,hg⟩ := close high
  obtain ⟨s,W,u,h,bad⟩ := e n hn
  have a := (screened_or_profile h).resolve_right bad
  obtain ⟨p,g,hp⟩ := (a.and (eventually_gt_atTop 0)).exists
  have e := hg _ (exponent_pos s h.pos hp)
  exact ⟨trial h hp,value s n W p,e.1,e.2,g hp⟩

theorem cutoff_of_exclude (e : Exclude) {z : ℝ} (r : ℕ) (hr : 4 ≤ r) :
    (∀ C : Core, deriv (spectrum C r) (r-3) ∩ Iic z = spectrum C 3 ∩ Iic z) ↔ z ≤ 1/8 := by
  constructor
  · intro g
    by_contra! high
    obtain ⟨C,y,_,u,h,mem⟩ := sharp_of_exclude e high
    have a : y ∈ deriv (spectrum C r) (r-3) ∩ Iic z := ⟨mem _ hr,u.le⟩
    rw [g] at a
    exact h a.1
  · intro b C
    ext y
    have small (h : y ≤ z) : y ∈ deriv (spectrum C r) (r-3) ↔ y ∈ spectrum C 3 := by
      have a := Set.ext_iff.mp (eighth C r (by omega)) y
      simpa only [Set.mem_inter_iff,Set.mem_Iic,h.trans b,and_true] using a
    exact ⟨fun h => ⟨(small h.2).mp h.1,h.2⟩,fun h => ⟨(small h.2).mpr h.1,h.2⟩⟩

#print axioms derivative
#print axioms screened_or_profile
#print axioms cutoff_of_exclude
end FixedCore.Third.Family
