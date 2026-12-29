import Main
open Filter Set Topology
noncomputable section
namespace FixedCore.Example

def C : Core := ⟨{2,7,8,12},by decide,by decide⟩
abbrev Y : ℝ := 31/102
abbrev L : ℝ := 235/12
abbrev R : ℝ := 173/8
def Hits (x : ℝ) := ∃ k : ℤ, (102:ℝ)*k+31 ≤ x ∧ x ≤ 102*k+71
def Strict (x : ℝ) := ∃ k : ℤ, (102:ℝ)*k+31 < x ∧ x < 102*k+71

theorem hit_iff (x : ℝ) : Y ≤ d (x/102) ↔ Hits x := by
  constructor
  · intro h
    rw [d_fract, le_min_iff] at h
    refine ⟨⌊x/102⌋,?_⟩
    unfold Int.fract Y at h
    constructor <;> linarith
  · rintro ⟨j,hl,hu⟩
    rw [show x/102 = (x/102-j)+(j:ℝ) by ring,d_shift]
    unfold Y
    exact d_lower (by linarith) (by linarith)

theorem strict_iff (x : ℝ) : Y < d (x/102) ↔ Strict x := by
  constructor
  · intro h
    rw [d_fract,lt_min_iff] at h
    refine ⟨⌊x/102⌋,?_⟩
    unfold Int.fract Y at h
    constructor <;> linarith
  · rintro ⟨j,hl,hu⟩
    rw [show x/102 = (x/102-j)+(j:ℝ) by ring,d_shift]
    unfold Y
    let z := x/102-j
    have h : 31/102 < min z (1-z) := by unfold z; apply lt_min <;> linarith
    exact h.trans_le (d_lower (min_le_left _ _) (by change z ≤ 1-min z (1-z); linarith [min_le_right z (1-z)]))

theorem restrict_hit {x : ℝ} {k : ℤ} (h : Hits x)
    (hl : 102*(k:ℝ)-31 < x) (hu : x < 102*k+133) :
    102*(k:ℝ)+31 ≤ x ∧ x ≤ 102*k+71 := by
  obtain ⟨j,hj,hj'⟩ := h
  rcases lt_trichotomy j k with lt|eq|gt
  · have : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    exfalso; linarith
  · subst j; exact ⟨hj,hj'⟩
  · have : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
    exfalso; linarith

theorem core_region {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 51) (h : Y ≤ f C (x/102)) :
    L ≤ x ∧ x ≤ R := by
  have row' (n : ℕ) (hn : n ∈ C.speeds) : Hits (n*x) := by
    rw [← hit_iff,mul_div_assoc]
    exact h.trans (f_le _ _ hn)
  have h2 : Hits (2*x) := by simpa using row' 2 (by decide)
  have h7 : Hits (7*x) := by simpa using row' 7 (by decide)
  have h8 : Hits (8*x) := by simpa using row' 8 (by decide)
  have h12 : Hits (12*x) := by simpa using row' 12 (by decide)
  have a := restrict_hit (k:=0) h2 (by norm_num; linarith) (by norm_num; linarith)
  norm_num at a
  have b := restrict_hit (k:=1) h7 (by norm_num; linarith)
    (by
      by_contra! hn
      norm_num at hn
      have c := restrict_hit (k:=2) h8 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at c
      have d := restrict_hit (k:=4) h12 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at d
      linarith)
  norm_num at b
  have c := restrict_hit (k:=1) h8 (by norm_num; linarith) (by norm_num; linarith)
  norm_num at c
  have d := restrict_hit (k:=2) h12 (by norm_num; linarith) (by norm_num; linarith)
  norm_num at d
  unfold L R
  constructor <;> linarith

theorem core_interior {x : ℝ} (hl : L < x) (hu : x < R) : Y < f C (x/102) := by
  unfold L at hl
  unfold R at hu
  apply (Finset.lt_inf'_iff _).mpr
  intro n hn
  rw [← mul_div_assoc,strict_iff]
  simp [C] at hn
  rcases hn with h|h|h|h <;> subst n
  · exact ⟨0,by norm_num; constructor <;> linarith⟩
  · exact ⟨1,by norm_num; constructor <;> linarith⟩
  · exact ⟨1,by norm_num; constructor <;> linarith⟩
  · exact ⟨2,by norm_num; constructor <;> linarith⟩

theorem shift_hit {x : ℝ} (j : ℤ) (h : Hits (x+102*j)) : Hits x := by
  obtain ⟨k,hl,hu⟩ := h
  refine ⟨k-j,?_⟩
  push_cast; constructor <;> linarith

theorem reduce (t : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 51 ∧
    ∀ n : ℕ, d (n*t) = d (n*(x/102)) := by
  let u := t - round t
  refine ⟨102*|u|, by positivity,by linarith [show |u| ≤ 1/2 from abs_sub_round t], fun n => ?_⟩
  rw [show 102*|u|/102 = |u| by ring]
  have he : (n:ℝ)*t = n*u + ((n*round t : ℤ):ℝ) := by unfold u; push_cast; ring
  rw [he, d_shift]
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,d_neg]

theorem norm_time (t : ℝ) (h : Y ≤ f C t) : ∃ x : ℝ, L ≤ x ∧ x ≤ R ∧
    ∀ n : ℕ, Y ≤ d (n*t) → Hits (n*x) := by
  obtain ⟨x,hx,hx',he⟩ := reduce t
  have eq : f C t = f C (x/102) := Finset.inf'_congr _ rfl (fun i _ => he i)
  rw [eq] at h
  obtain ⟨hl,hu⟩ := core_region hx hx' h
  refine ⟨x,hl,hu,fun n hn => ?_⟩
  rwa [he,← mul_div_assoc,hit_iff] at hn

theorem triple_forbidden (v : ℕ) (t : ℝ) (h : Y ≤ f C t)
    (h1 : Y ≤ d (v*t)) (h2 : Y ≤ d ((v+2)*t)) (h3 : Y ≤ d ((5*v+55)*t)) : False := by
  obtain ⟨x,hl,hu,hx⟩ := norm_time t h
  unfold L at hl
  unfold R at hu
  obtain ⟨j,hj,hj'⟩ := hx v h1
  let u := (v:ℝ)*x - 102*j
  have h₁ : 31 ≤ u := by unfold u; linarith
  have h₂ : u ≤ 71 := by unfold u; linarith
  have hb : Hits (u+2*x) := by
    apply shift_hit j
    rw [show u+2*x+102*j = ((v+2:ℕ):ℝ)*x by unfold u; push_cast; ring]
    exact hx _ (by push_cast; exact h2)
  have h₃ := restrict_hit (k:=0) hb (by norm_num; linarith) (by norm_num; linarith)
  norm_num at h₃
  have hc : Hits (5*u+55*x) := by
    apply shift_hit (5*j)
    rw [show 5*u+55*x+102*((5*j:ℤ):ℝ) = ((5*v+55:ℕ):ℝ)*x by unfold u; push_cast; ring]
    exact hx _ (by push_cast; exact h3)
  have h₄ := restrict_hit (k:=12) hc (by norm_num; linarith) (by norm_num; linarith)
  norm_num at h₄
  have hxx : x = 20 := by linarith
  have huu : u = 31 := by linarith
  unfold u at huu
  rw [hxx] at huu
  have hpar : (v:ℤ)*20-102*j = 31 := by exact_mod_cast huu
  omega
end FixedCore.Example
