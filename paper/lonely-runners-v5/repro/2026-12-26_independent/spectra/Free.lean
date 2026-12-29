import Grid
import Main
open Set Filter Topology
noncomputable section
namespace FixedCore.Window
variable {r n : ℕ} {C : Core} {y : ℝ} {V : Sub r}

def Clean (C : Core) (y : ℝ) (s : Finset (Fin r)) (x : Space r) :=
  y < f C (x none) ∧ ∀ i ∈ s, y < d (x (some i))

theorem clean_add {s : Finset (Fin r)} {x : Space r} (h : Clean C y s x) (z : Space r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Clean C y s (x + e • z) := by
  have cont (i : Option (Fin r)) : Continuous fun e : ℝ => (x+e • z) i := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply Filter.Eventually.and
  · have hc := ((f_cont C).comp (cont none)).continuousAt (x := (0:ℝ))
    exact hc.tendsto.eventually (eventually_gt_nhds (by simpa using h.1))
  · apply (eventually_all_finset _).mpr
    intro i hi
    have hc := (d_cont.comp (cont (some i))).continuousAt (x := (0:ℝ))
    exact hc.tendsto.eventually (eventually_gt_nhds (by simpa using h.2 i hi))

theorem twoBad {x p : Space r} (hx : x ∈ V) (hp : p ∈ V)
    {i j : Fin r} (pi : p (some i) ≠ 0)
    (hy : 0 < y) (hi : x (some i) = y) (hj : Bad y (x (some j)))
    {s : Finset (Fin r)} (hc : Clean C y s x)
    (fix : ∀ k ∈ s, p (some k) = 0) (pt : p none = 0) :
    ∃ w ∈ V, Clean C y s w ∧ Bad y (w (some i)) ∧ Bad y (w (some j)) := by
  let a := x (some i)
  let b := x (some j)
  let u := p (some i)
  let v := p (some j)
  have hu : u ≠ 0 := pi
  by_cases he : b*u-a*v = 0
  · let t := -a/u
    have wi : (x+t • p) (some i) = 0 := by
      change a+t*u = 0
      unfold t; field_simp; ring
    have wj : (x+t • p) (some j) = 0 := by
      change b+t*v = 0
      unfold t; field_simp; linarith
    have hz : Bad y 0 := ⟨0,by push_cast; constructor <;> linarith⟩
    refine ⟨x+t • p,V.add_mem hx (V.smul_mem t hp),⟨?_,?_⟩,wi.symm ▸ hz,wj.symm ▸ hz⟩
    · simpa [pt] using hc.1
    · intro k hk
      simpa [fix k hk] using hc.2 k hk
  let A := (u+v)/(b*u-a*v)
  let B := -(a+b)/(b*u-a*v)
  let z := A • x + B • p
  have hz : z ∈ V := V.add_mem (V.smul_mem A hx) (V.smul_mem B hp)
  have zi : z (some i) = -1 := by
    change A*a+B*u = -1
    unfold A B; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff he]; ring
  have zj : z (some j) = 1 := by
    change A*b+B*v = 1
    unfold A B; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff he]; ring
  obtain ⟨k,hkl,hkh⟩ := hj
  have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), e < min y (y-(x (some j)-k)) :=
    (eventually_lt_nhds (lt_min hy (sub_pos.mpr hkh))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,ec,el,ep⟩ := ((clean_add hc z).and (ev.and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin))).exists
  rw [lt_min_iff] at el
  refine ⟨_,V.add_mem hx (V.smul_mem e hz),ec,⟨0,?_⟩,⟨k,?_⟩⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zi,hi,Int.cast_zero]
    constructor <;> linarith
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zj]
    constructor <;> linarith

/-- At most n new rows can be cleared strictly at the endpoint if a spare
direction moves all of them without disturbing the earlier rows. -/
theorem rescue {s A : Finset (Fin r)} (hn : 0 < n) (hs : A.card ≤ n)
    (hy : 2*y*n ≤ 1) (hy' : 2*y < 1)
    {v : Fin r → ℕ} (hv : Valid C v) (hv' : vec v ∈ V)
    {p : Space r} (hp : p ∈ V) (pt : p none = 0)
    (pm : ∀ i ∈ A, p (some i) ≠ 0) (pf : ∀ i ∈ s, p (some i) = 0)
    (start : ∃ x ∈ V, Clean C y s x) :
    ∃ w ∈ V, Clean C y (s ∪ A) w := by
  classical
  by_contra! no
  have cover (x : Space r) (hx : x ∈ V) (hc : Clean C y s x) :
      ∃ i ∈ A, Bad y (x (some i)) := by
    by_contra! all
    have h : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i ∈ A, y < d ((x+e • vec v) (some i)) := by
      apply (eventually_all_finset _).mpr
      intro i hi
      exact right_ok (show (0:ℝ) < v i by exact_mod_cast (hv.2 i).1) (all i hi)
    obtain ⟨e,hc',ha⟩ := ((clean_add hc (vec v)).and h).exists
    apply no _ (V.add_mem hx (V.smul_mem e hv'))
    exact ⟨hc'.1,fun i hi => (Finset.mem_union.mp hi).elim (hc'.2 i) (ha i)⟩
  have keep (x : Space r) (hc : Clean C y s x) (t : ℝ) : Clean C y s (x+t • p) := by
    constructor
    · simpa [pt] using hc.1
    · intro i hi
      simpa [pf i hi] using hc.2 i hi
  obtain ⟨x,hx,hc⟩ := start
  obtain ⟨i,hi,⟨_,hl,hu⟩⟩ := cover x hx hc
  have hy0 : 0 < y := by linarith
  let t := (y-x (some i))/p (some i)
  let z := x+t • p
  have hzi : z (some i) = y := by
    change x (some i) + t*p (some i) = y
    unfold t
    rw [div_mul_cancel₀ _ (pm i hi)]
    ring
  have hz : z ∈ V := V.add_mem hx (V.smul_mem t hp)
  obtain ⟨j,hj,bj⟩ := cover z hz (keep x hc t)
  have hne : i ≠ j := by
    rintro rfl
    rw [hzi] at bj
    exact bad_boundary hy' bj
  obtain ⟨w,hw,hc',b1,b2⟩ := twoBad hz hp (pm i hi) hy0 hzi bj (keep x hc t) pf pt
  exact disjoint A hn hs hy (fun k => w (some k)) (fun k => p (some k)) pm
    (fun u => cover _ (V.add_mem hw (V.smul_mem u hp)) (keep w hc' u)) i j hi hj hne b1 b2

#print axioms rescue
end FixedCore.Window
