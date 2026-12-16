import Example.Clearance
import Example.Sieve

namespace Eleven.Large
open Sieve

noncomputable def margin : ℝ := 47485943/100581283
noncomputable def best : ℝ := 78575987/100581283

/-- A single ordinary time meeting the six slow speeds and all blockers
of the first gap at the proposed optimum. -/
def Attains (x : ℝ) : Prop :=
  Safe A B x ∧ ∀ w ∈ candidates, ∀ k : ℤ, margin ≤ |(w:ℝ)*x-k|

theorem best_attains : Attains best := by
  refine ⟨(safe_iff A B _).mpr ?_,all_clear⟩
  rw [show 8*best=y by unfold best y; norm_num]
  exact optimum_clear

theorem reflected (x : ℝ) (h : Attains x) : Attains (1-x) := by
  have aux (w : ℕ) (k : ℤ) :
      |(w:ℝ)*(1-x)-k|=|(w:ℝ)*x-↑((w:ℤ)-k)| := by
    push_cast
    rw [show (w:ℝ)*(1-x)-k=-(w*x-((w:ℝ)-k)) by ring,abs_neg]
  constructor
  · intro w hw k
    rw [aux]
    exact h.1 _ hw _
  · intro w hw k
    rw [aux]
    exact h.2 w hw _

private theorem block_mem (w : ℕ) (h : H<w ∧ bot w ≤ top w) : w ∈ candidates :=
  (mem_candidates w).mpr ⟨h.1,(block_test w).mpr h.2⟩

private theorem active_strip {x : ℝ} (h : Attains x) (w : ℕ) (hw : w ∈ candidates)
    (p : 0<w) : Meets (active w) ((D:ℝ)*x) := by
  let i := ⌊(w:ℝ)*x⌋
  have f : (i:ℝ) ≤ w*x := Int.floor_le _
  have f' : (w:ℝ)*x < i+1 := Int.lt_floor_add_one _
  have l := h.2 w hw i
  have r := h.2 w hw (i+1)
  rw [abs_of_nonneg (sub_nonneg.mpr f)] at l
  push_cast at r
  rw [abs_of_nonpos (sub_nonpos.mpr f'.le)] at r
  refine ⟨by simp [active,p],i,?_,?_⟩ <;> unfold margin at l r <;>
    norm_num [D,active] <;> linarith only [l,r]

private theorem diff_strip {x : ℝ} (h : Attains x) (v : ℕ)
    (p : 0<v) (mem : 48004337+v ∈ candidates) :
    Meets (diff v) ((D:ℝ)*x) := by
  obtain ⟨_,i,li,ri⟩ := active_strip h (48004337+v) mem (by omega)
  obtain ⟨_,j,lj,rj⟩ := active_strip h 48004337 (block_mem _ (by decide +kernel)) (by decide)
  refine ⟨by simp [diff,p],i-j,?_,?_⟩ <;>
    norm_num [D,active,diff] at li ri lj rj ⊢ <;> linarith only [li,ri,lj,rj]

private theorem slow_strip {x : ℝ} (h : Attains x) (w : ℕ) (hw : w ∈ speeds A B) :
    Meets (slow w) ((D:ℝ)*x) := by
  have p := speed_pos (by decide : 0<A) (by decide : 0<B) hw
  obtain ⟨i,l,r⟩ := (away_iff w x).mp (h.1 w hw)
  refine ⟨by simp [slow,p],i,?_,?_⟩ <;>
    norm_num [D,slow] <;> linarith only [l,r]

theorem satisfies {x : ℝ} (h : Attains x) (c : Strip) (hc : c ∈ filters) :
    Meets c ((D:ℝ)*x) := by
  simp only [filters,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst c
  · exact diff_strip h 32 (by decide) (block_mem _ (by decide +kernel))
  · exact diff_strip h 192 (by decide) (block_mem _ (by decide +kernel))
  · exact diff_strip h 1161 (by decide) (block_mem _ (by decide +kernel))
  · exact diff_strip h 6975 (by decide) (block_mem _ (by decide +kernel))
  · exact diff_strip h 42010 (by decide) (block_mem _ (by decide +kernel))
  · exact diff_strip h 252156 (by decide) (block_mem _ (by decide +kernel))
  · exact diff_strip h 1512968 (by decide) (block_mem _ (by decide +kernel))
  · exact diff_strip h 4535933 (by decide) (block_mem _ (by decide +kernel))
  · exact slow_strip h 2000000 (by decide)
  · exact slow_strip h 20002001 (by decide)
  · exact slow_strip h 26002001 (by decide)
  · exact slow_strip h 44004002 (by decide)
  · exact slow_strip h 46004002 (by decide)
  · exact slow_strip h 48004002 (by decide)
  · exact active_strip h 48056028 (block_mem _ (by decide +kernel)) (by decide)
  · exact active_strip h 52525255 (block_mem _ (by decide +kernel)) (by decide)

/-- The whole ordinary lap has exactly two times that attain the bound. -/
theorem unique (x : ℝ) (hx : 0≤x) (hx' : x≤1) :
    Attains x ↔ x=best ∨ x=1-best := by
  constructor
  · intro h
    have z0 : 0 ≤ (D:ℝ)*x := mul_nonneg (by norm_num [D]) hx
    have z1 : (D:ℝ)*x ≤ D := by norm_num [D]; linarith
    rcases only_points z0 z1 (satisfies h) with e|e
    · right; norm_num [D,best] at e ⊢; linarith
    · left; norm_num [D,best] at e ⊢; linarith
  · rintro (rfl|rfl)
    · exact best_attains
    · exact reflected _ best_attains

theorem upper (x : ℝ) (hx : 0≤x) (hx' : x≤1) (g : Safe A B x) :
    ∃ w ∈ candidates, ∃ k : ℤ, |(w:ℝ)*x-k| ≤ margin := by
  by_contra! high
  have att : Attains x := ⟨g,fun w hw k => (high w hw k).le⟩
  have mem := block_mem 48056028 (by decide +kernel)
  rcases (unique x hx hx').mp att with rfl|rfl
  · have u := high _ mem 37542271
    norm_num [margin,best] at u
  · have u := high _ mem 10513757
    norm_num [margin,best] at u

end Eleven.Large
