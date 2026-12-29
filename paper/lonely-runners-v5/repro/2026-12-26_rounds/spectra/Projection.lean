import Plane
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
open Window Module
variable {r j : ℕ} {D : Core} {V : Sub r} {S' : Finset (Fin r)} {y : ℝ}
variable {i k l h : Fin r}


def Feasible (D : Core) (a b m : ℤ) (y t u : ℝ) :=
  y ≤ f D t ∧ y ≤ d u ∧ y ≤ d (u+a*t) ∧ y ≤ d (m*u+b*t)

structure Triple (D : Core) (y : ℝ) (a b m : ℤ) : Prop where
  mp : 1 ≤ m
  closed : ∀ t u : ℝ, y < f D t → y < d u → y < d (u+a*t) → d (m*u+b*t) ≤ y
  reaches : ∀ z : ℝ, (∀ t u q : ℝ, Feasible D a b m q t u → q ≤ z) → y ≤ z

theorem normalized {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ∃ c : ℤ, ∀ t s : ℝ, d (t*n+s*x) = d (c*t+s * |x|) := by
  rcases lt_or_gt_of_ne hx with h|h
  · refine ⟨-(n:ℤ),fun t s => ?_⟩
    rw [abs_of_neg h,← d_neg (t*n+s*x)]
    push_cast;congr 1;ring
  · exact ⟨n,fun t s => by rw [abs_of_pos h,Int.cast_natCast,mul_comm t]⟩

theorem Block.project (g : Block D y V S') (hy : y ∈ deriv (S D V) j)
    (e : S'={i,k,l}) {p : Space r} (hp : p ∈ V) (ht : p none=0)
    (pi : p (some i) ≠ 0) (pk : p (some k) ≠ 0) (pl : p (some l) ≠ 0)
    {m : ℤ} (hm : 1 ≤ m) (eq1 : |p (some i)| = |p (some k)|)
    (eq2 : |p (some l)| = m * |p (some i)|) :
    ∃ a b, Triple D y a b m := by
  obtain ⟨_,v,_,hv,_⟩ := deriv_nonempty hy
  obtain ⟨c,ci⟩ := normalized pi (v i)
  obtain ⟨d',dk⟩ := normalized pk (v k)
  obtain ⟨f',fl⟩ := normalized pl (v l)
  let a := d'-c
  let b := f'-m*c
  let X (t s : ℝ) := t • vec v+s • p
  let U (t s : ℝ) := c*t+s * |p (some i)|
  have inV (t s : ℝ) : X t s ∈ V := V.add_mem (V.smul_mem _ hv) (V.smul_mem _ hp)
  have time (t s : ℝ) : X t s none=t := by simp [X,vec,ht]
  have ui (t s : ℝ) : d (X t s (some i))=d (U t s) := ci t s
  have uk (t s : ℝ) : d (X t s (some k))=d (U t s+a*t) := by
    simp only [X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec,dk,← eq1]
    unfold U a;push_cast;congr 1;ring
  have ul (t s : ℝ) : d (X t s (some l))=d (m*U t s+b*t) := by
    simp only [X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec,fl,eq2]
    unfold U b;push_cast;congr 1;ring
  refine ⟨a,b,hm,?_,?_⟩
  · intro t u h0 h1 h2
    by_contra! h3
    let s := (u-c*t)/|p (some i)|
    have he : U t s=u := by unfold U s;rw [div_mul_cancel₀ _ (abs_pos.mpr pi).ne'];ring
    apply g.no
    refine ⟨X t s,inV _ _,by rwa [time],?_⟩
    intro z hz
    rw [e] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · rwa [ui,he]
    · rwa [uk,he]
    · rwa [ul,he]
  · intro z hz
    apply deriv_bound _ j hy
    rintro q ⟨w,_,hw,⟨t,hq⟩,_⟩
    let x := t • vec w
    let s := (x (some i)-t*v i)/p (some i)
    have ie : x (some i) = X t s (some i) := by
      change x (some i) = t*v i+s*p (some i)
      rw [show s*p (some i)=x (some i)-t*v i from div_mul_cancel₀ _ pi];ring
    have same := g.thin (V.sub_mem (V.smul_mem t hw) (inV t s))
      (by simp [time,vec]) (i:=k) (j:=l) (by
        intro j hj jk jl
        have hji : j=i := by rw [e] at hj;simp [jk,jl] at hj;exact hj
        subst j
        exact sub_eq_zero.mpr ie)
    have good (j : Fin r) (hj : j ∈ S') : q ≤ d (X t s (some j)) := by
      have he : x (some j) = X t s (some j) := sub_eq_zero.mp (same j hj)
      rw [← he]
      exact hq.2 j
    apply hz t (U t s) q
    refine ⟨by simpa [vec] using hq.1,?_,?_,?_⟩
    · rw [← ui];exact good i (by simp [e])
    · rw [← uk];exact good k (by simp [e])
    · rw [← ul];exact good l (by simp [e])

theorem three_rows (hj : r=j+2) (h : y < 1/4) (hy : y ∈ deriv (spectrum D r) j)
    (hne : y ∉ spectrum D 2) : ∃ a b m, Triple D y a b m := by
  obtain ⟨V,T,hV,g⟩ := extract_block hj h hy hne
  obtain ⟨i,k,l,ik,il,kl,e⟩ := Finset.card_eq_three.mp g.three
  obtain ⟨p,hp,ht,hs⟩ := g.support T (Finset.Subset.refl _) g.three
  have hi : i ∈ T := by simp [e]
  have hk : k ∈ T := by simp [e]
  have hl : l ∈ T := by simp [e]
  have pi := (hs _).mpr hi
  have pk := (hs _).mpr hk
  have pl := (hs _).mpr hl
  have dir : Dir V {i,k,l} p := ⟨hp,ht,fun j hj =>
    not_not.mp (fun hn => hj (e ▸ (hs j).mp hn))⟩
  obtain ⟨m,hm,h⟩ := g.ratios hi hk hl ik kl il.symm dir pi
  obtain ⟨a,b,hab⟩ : ∃ a b, Triple D y a b m := by
    rcases h with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩
    · exact g.project hV e hp ht pi pk pl hm e1 e2
    · exact g.project hV (show T={k,l,i} by rw [e];ext;simp;tauto) hp ht pk pl pi hm e1 e2
    · exact g.project hV (show T={l,i,k} by rw [e];ext;simp;tauto) hp ht pl pi pk hm e1 e2
  exact ⟨a,b,m,hab⟩

#print axioms three_rows
end FixedCore.Quarter
