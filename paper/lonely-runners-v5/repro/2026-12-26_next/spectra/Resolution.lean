import Layout
import Ready
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1500000

variable {n N a : ℕ} {hn : 100000 ≤ n} {V : Sub 4} {l : Fin 4} {t : ℝ} {v : Fin 4 → ℕ}

theorem incompatible (g : Live hn a N t) (q : Protect n (width n N) (eta n a) t)
    (bd : ∀ i ∈ (fixed hn).speeds, i ≤ N) (prep : Prepared hn V l N)
    (mem : vec v ∈ V) (weak : ∀ i, y n-eta n a ≤ d (v i*t))
    (key : Highlight (v l) (time n+eta n a)) : False := by
  have gt := g.better q bd
  rcases prep with ⟨b,F,B,c,e⟩|⟨b,p,line,bi,unit,hr⟩
  · obtain ⟨i,hi,f⟩ := c t gt
    have h := e _ mem i hi
    simp only [vec,mul_one] at h
    have eq : v i=b i := by exact_mod_cast h
    rw [← eq] at f
    exact f.not_gt (g.stationary q (by rw [eq];exact B i) (weak i))
  obtain ⟨w,z,wl,sign,eq⟩ := line.project v mem
  have allB : AllBlocks hn w p := fun _ e => line_blocks line eq e
  have wgood (i) : y n-eta n a ≤ d (atPhase w t i) := by
    rcases sign i with z|z <;> simpa only [atPhase,z,Int.cast_neg,Int.cast_natCast,neg_mul,d_neg] using weak i
  obtain ⟨_,_,_,_,_,border⟩ := contact_border g hr bi eq (allB _ gt) wgood
  obtain ⟨u,twin,near⟩ := align q g.ep border
  have live := g.flip twin
  have strict := allB _ (live.strict near)
  have gu (i) : y n-eta n a ≤ d (atPhase w u i) := by
    unfold atPhase;rw [← twin (w i)];exact wgood i
  obtain ⟨eu,i,j,r,s,m⟩ := meeting live near hr bi eq strict gu
  have light : Highlight (w l) u := by rw [eu,wl];exact key
  exact no_homogeneous (homogeneous live m bi unit strict allB light) allB m.slope m.ne

/-- With sufficiently many fixed safe residues, no recurrent four-row
obstruction survives. The modulus is chosen after the uniform catalogue. -/
theorem exclude_profiles : Exclude := by
  intro n hn
  obtain ⟨B,cat,finite⟩ := uniform_catalogue hn
  obtain ⟨N,bd,prep⟩ := bound_all cat
  obtain ⟨u,h,full⟩ := universal hn (width_pos n N) (width_period n N)
  refine ⟨_,_,u,h,fun P => ?_⟩
  obtain ⟨V,hV,i,out,e,allE,rep⟩ := finite _ _ u h P
  obtain ⟨l,el⟩ := allE i (Finset.mem_insert_self _ _)
  obtain ⟨q,hq⟩ := eventually_atTop.1 (ready h)
  obtain ⟨p,hp,v,rv,mem⟩ := rep q
  obtain ⟨t,g,protect,weak,key⟩ := obtain_live full (hq p hp) rv out
  exact incompatible g protect bd (prep V hV l) mem (fun r => weak (e r))
    (by simpa only [Function.comp_apply,el,step] using key)

/-- Every larger threshold admits a single counterexample working at all heights. -/
theorem sharp {z : ℝ} (high : 1/8 < z) :
    ∃ (C : Core) (y : ℝ), 1/8 < y ∧ y < z ∧ y ∉ spectrum C 3 ∧
      ∀ r : ℕ, 4 ≤ r → y ∈ deriv (spectrum C r) (r-3) :=
  sharp_of_exclude exclude_profiles high

/-- The uniform closed cutoff at depth three. -/
theorem cutoff {z : ℝ} (r : ℕ) (hr : 4 ≤ r) :
    (∀ C : Core, deriv (spectrum C r) (r-3) ∩ Iic z = spectrum C 3 ∩ Iic z) ↔ z ≤ 1/8 :=
  cutoff_of_exclude exclude_profiles r hr

#print axioms protected_at
#print axioms meeting
#print axioms homogeneous
#print axioms no_homogeneous
#print axioms bound_all
#print axioms obtain_live
#print axioms exclude_profiles
#print axioms sharp
#print axioms cutoff
end FixedCore.Third.Family
