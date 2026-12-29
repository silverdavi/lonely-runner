import Projection
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


def score (D : Core) (a b m : ℤ) (p : ℝ × ℝ) :=
    min (f D p.1) (min (d p.2) (min (d (p.2+a*p.1)) (d (m*p.2+b*p.1))))

theorem feasible_iff : Feasible D a b m y t u ↔ y ≤ score D a b m (t,u) := by
  simp only [Feasible,score,le_min_iff]

theorem score_cont (D : Core) (a b m : ℤ) : Continuous (score D a b m) := by
  apply ((f_cont D).comp continuous_fst).min
  apply (d_cont.comp continuous_snd).min
  apply Continuous.min <;> apply d_cont.comp <;> fun_prop

theorem f_shift (D : Core) (t : ℝ) (j : ℤ) : f D (t+j)=f D t := by
  unfold f;apply Finset.inf'_congr _ rfl
  intro v _
  simpa [mul_add] using d_shift (v*t) ((v:ℤ)*j)

theorem coords_shift (D : Core) (a b m : ℤ) (t u : ℝ) (i j : ℤ) :
    score D a b m (t+i,u+j)=score D a b m (t,u) := by
  simp only [score,f_shift,d_shift]
  rw [show u+j+a*(t+i)=u+a*t+((j+a*i:ℤ):ℝ) by push_cast;ring,d_shift,
    show m*(u+j)+b*(t+i)=m*u+b*t+((m*j+b*i:ℤ):ℝ) by push_cast;ring,d_shift]

theorem coords_fract (D : Core) (a b m : ℤ) (t u : ℝ) :
    score D a b m (Int.fract t,Int.fract u)=score D a b m (t,u) := by
  rw [← coords_shift D a b m (Int.fract t) (Int.fract u) ⌊t⌋ ⌊u⌋]
  simp only [Int.fract,sub_add_cancel]

theorem Triple.last (g : Triple D y a b m) (hy : 0 < y) :
    ∃ t u : ℝ, t < 1 ∧ Feasible D a b m y t u ∧
      ∀ s v : ℝ, s ≤ 1 → Feasible D a b m y s v → s ≤ t := by
  let I := Icc (0:ℝ) 1
  let K := I ×ˢ I
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have nz : K.Nonempty := ⟨(0,0),⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  have frac (t : ℝ) : Int.fract t ∈ I := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨p,hp,mx⟩ := compact.exists_isMaxOn nz (score_cont D a b m).continuousOn
  have hy' : y ≤ score D a b m p := by
    apply g.reaches
    intro t u z hz
    apply (feasible_iff.mp hz).trans
    rw [← coords_fract D a b m t u]
    exact mx (show (Int.fract t,Int.fract u) ∈ K from ⟨frac _,frac _⟩)
  have closed := isClosed_le (continuous_const (y:=y)) (score_cont D a b m)
  obtain ⟨⟨t,u⟩,⟨hm,hg⟩,max'⟩ := (compact.inter_right closed).exists_isMaxOn
    ⟨p,hp,hy'⟩ (continuous_fst.continuousOn)
  have h : Feasible D a b m y t u := feasible_iff.mpr hg
  have ht : t ∈ I := hm.1
  refine ⟨t,u,ht.2.lt_of_ne ?_,h,?_⟩
  · intro he
    have h' := h.1
    rw [he,← zero_add (1:ℝ),f_period,f_zero] at h'
    linarith
  · intro s v hs hs'
    rcases le_total 0 s with h0|h0
    · have he := feasible_iff.mp hs'
      rw [show score D a b m (s,v)=score D a b m (s,Int.fract v) by
        simpa only [Int.fract,sub_add_cancel,Int.cast_zero,add_zero] using coords_shift D a b m s (Int.fract v) 0 ⌊v⌋] at he
      exact max' (a:=(s,Int.fract v)) ⟨⟨⟨h0,hs⟩,frac _⟩,he⟩
    exact h0.trans ht.1

theorem upward {x : ℝ} (_hy : 0 < y) (hy' : y < 1/4) (hx : y ≤ d x) :
    ∃ v : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ), y < d (x+e*v) := by
  let z := x-round x
  have hz : y ≤ |z| := by rwa [d_eq] at hx
  have hu : |z| ≤ 1/2 := abs_sub_round x
  have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1/4 :=
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds)
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hz hu
    refine ⟨1,ev.mono (fun e he => ?_)⟩
    rw [show x+e*1=(z+e)+round x by unfold z;ring,d_shift]
    exact d_strict (by linarith) (by linarith)
  · rw [abs_of_nonpos h] at hz hu
    refine ⟨-1,ev.mono (fun e he => ?_)⟩
    rw [show x+e*(-1)= -(-z+e)+round x by unfold z;ring,d_shift,d_neg]
    exact d_strict (by linarith) (by linarith)

theorem strict_near {x : ℝ} (h : y < d x) (v : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), y < d (x+e*v) := by
  have c : Continuous fun e : ℝ => d (x+e*v) := by apply d_cont.comp;fun_prop
  exact (c.continuousAt.tendsto.eventually (eventually_gt_nhds (by simpa using h))).filter_mono
    nhdsWithin_le_nhds

end FixedCore.Quarter
