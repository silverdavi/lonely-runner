import Strict
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 900000

def atPhase (b : Fin 4 → ℤ) (t : ℝ) : Phase 4 := fun i => b i*t
def ratesR (s : Fin 4 → ℤ) : Phase 4 := fun i => s i

structure Line (C : Core) (Y : ℝ) (V : Sub 4) (l : Fin 4) (b p : Fin 4 → ℤ) : Prop where
  pos : ∀ i, 0 < p i
  cover : ∀ t : ℝ, Y < f C t → Blocks (atPhase b t) (ratesR p) Y
  project : ∀ v, vec v ∈ V → ∃ (w : Fin 4 → ℤ) (z : ℝ), w l=v l ∧
    (∀ i, w i=v i ∨ w i= -(v i:ℤ)) ∧ ∀ i, (w i:ℝ)=b i+p i*z

variable {C : Core} {Y : ℝ} {V : Sub 4} {l i j : Fin 4} {b p : Fin 4 → ℤ}

theorem oriented (e : Envelope C V Finset.univ Y b p) (l : Fin 4) :
    ∃ b' p', Line C Y V l b' p' := by
  have g (i) : p i ≠ 0 := e.active i (Finset.mem_univ i)
  let a (i) : ℤ := if 0 < p i then 1 else -1
  have ap (i) : 0 < a i*p i := by unfold a;have := g i;split <;> simp <;> omega
  have asq (i) : a i*a i=1 := by unfold a;split <;> simp
  let ε (i) := a l*a i
  have el : ε l=1 := asq l
  have sign (i) : ε i=1 ∨ ε i= -1 := by unfold ε a;split_ifs <;> norm_num
  refine ⟨fun i => ε i*b i,fun i => a i*p i,ap,fun t ht => ⟨?_,?_⟩,?_⟩
  · intro i
    unfold ratesR
    exact_mod_cast (ap i).ne'
  · intro u
    obtain ⟨i,_,h⟩ := e.cover t ht (a l*u)
    have q : ((ε i:ℝ)*(a l:ℝ))=a i := by
      unfold ε;push_cast
      have a' : (a l:ℝ)*a l=1 := by exact_mod_cast asq l
      linarith only [congrArg (fun z : ℝ => z*a i) a']
    refine ⟨i,?_⟩
    unfold atPhase ratesR
    push_cast
    rw [show (ε i:ℝ)*b i*t+u*(a i*p i)=ε i*((b i:ℝ)*t+p i*(a l*u)) by
      linarith only [congrArg (fun z : ℝ => z*p i*u) q]]
    rcases sign i with hi|hi <;> simpa only [hi,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,d_neg] using h
  · intro v hv
    obtain ⟨z,hz⟩ := e.upper (vec v) hv
    refine ⟨fun i => ε i*v i,(a l:ℝ)*z,by simp [el],?_,?_⟩
    · intro i;rcases sign i with hi|hi <;> simp [hi]
    · intro i
      have eq := hz i (Finset.mem_univ i)
      simp only [vec,mul_one] at eq
      unfold ε;push_cast;rw [eq];ring

theorem Line.divide (h : Line C Y V l b p) {m : ℤ} (mp : 0 < m) {s : Fin 4 → ℤ}
    (e : ∀ i, p i=m*s i) : Line C Y V l b s := by
  have sp (i) : 0 < s i := pos_of_mul_pos_right ((e i) ▸ h.pos i) mp.le
  refine ⟨sp,fun t ht => ⟨fun i => by unfold ratesR;exact_mod_cast (sp i).ne',?_⟩,?_⟩
  · intro u
    obtain ⟨i,a⟩ := (h.cover t ht).cover (u/m)
    refine ⟨i,?_⟩
    unfold ratesR at a ⊢
    rw [e,Int.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast mp.ne')] at a
    exact a
  · intro v hv
    obtain ⟨w,z,a,c,hz⟩ := h.project v hv
    refine ⟨w,m*z,a,c,fun i => ?_⟩
    rw [hz,e,Int.cast_mul];ring

theorem ratio {a d : ℤ} (ap : 0 < a) (ad : a ≤ d) (ne : i ≠ j)
    {x s : Phase 4} (h : Blocks x s Y) (hy : Y < 1/8+1/1000000) (hp : 1/8 ≤ Y)
    (e : s i=a) (f : s j=d) : d=a ∨ d=2*a ∨ d=3*a := by
  let m : ℤ := a.gcd d
  have mp : 0 < m := by unfold m;exact_mod_cast Int.gcd_pos_of_ne_zero_left _ ap.ne'
  obtain ⟨r,hr⟩ : m ∣ a := Int.gcd_dvd_left _ _
  obtain ⟨t,ht⟩ : m ∣ d := Int.gcd_dvd_right _ _
  have rp : 0 < r := pos_of_mul_pos_right (by rwa [← hr] : 0 < m*r) mp.le
  have rt : r ≤ t := le_of_mul_le_mul_left (by rwa [← hr,← ht]) mp
  have eq : a.gcdA d*r+a.gcdB d*t=1 := by
    apply mul_left_cancel₀ mp.ne'
    have g : m=a*a.gcdA d+d*a.gcdB d := Int.gcd_eq_gcd_ab _ _
    linarith only [g,congrArg (fun z : ℤ => z*a.gcdA d) hr,congrArg (fun z : ℤ => z*a.gcdB d) ht]
  have lim := (h.invariant hy hp ne (g:=m) (a:=r) (b:=t)
    (by rw [e,hr,Int.cast_mul,mul_comm]) (by rw [f,ht,Int.cast_mul,mul_comm])
    eq rp (rp.trans_le rt)).1
  have nr : r=1 := by
    by_contra! z
    have r2 : r=2 := by omega
    have t2 : t=2 := by omega
    rw [r2,t2] at eq
    omega
  rcases show t=1 ∨ t=2 ∨ t=3 by omega with u|u|u <;> rw [ht,hr,nr,u] <;> omega

theorem Form (h : Line C Y V l b p) (hy : Y < 1/8+1/1000000) (hp : 1/8 ≤ Y)
    {t : ℝ} (ht : Y < f C t) (h9 : Y < f C (9*t)) :
    ∃ s, Line C Y V l b s ∧ (∃ i, s i=1) ∧ ∀ i, s i=1 ∨ s i=2 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have e (j : Fin 4) : ∃ a : ℤ, p j = p i*a ∧ (a=1 ∨ a=2 ∨ a=3) := by
    by_cases ne : i=j
    · exact ⟨1,by simp [ne]⟩
    rcases ratio (h.pos i) (hi j (Finset.mem_univ _)) ne (h.cover t ht) hy hp rfl rfl with a|a|a
    · exact ⟨1,by simp [a]⟩
    · exact ⟨2,by simp [a,mul_comm]⟩
    · exact ⟨3,by simp [a,mul_comm]⟩
  choose s es sn using e
  have line := h.divide (h.pos i) es
  have si : s i=1 := mul_left_cancel₀ (h.pos i).ne' (by rw [mul_one];exact (es i).symm)
  have ct := line.cover t ht
  have ct' : Blocks ((9:ℝ) • atPhase b t) (ratesR s) Y := by
    rw [show (9:ℝ) • atPhase b t = atPhase b (9*t) by ext j;simp [atPhase];ring]
    exact line.cover _ h9
  refine ⟨s,line,⟨i,si⟩,fun j => ?_⟩
  rcases sn j with sj|sj|sj
  · exact Or.inl sj
  · exact Or.inr sj
  have ne : i ≠ j := by intro he;subst j;omega
  obtain ⟨k,km⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ.erase i).erase j).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin];decide)
  obtain ⟨kj,ki⟩ := Finset.mem_erase.mp km
  have kn := (Finset.mem_erase.mp ki).1
  exfalso
  rcases sn k with sk|sk|sk
  · exact ct.no_thirds hy hp kn.symm ne kj (by simp [ratesR,si,sk]) (by simp [ratesR,sj,si]) ct'
  · have r := ratio (a:=2) (d:=3) (by decide) (by decide) kj ct hy hp
      (by simp [ratesR,sk]) (by simp [ratesR,sj])
    omega
  · exact ct.no_two_triples hy hp kj kn ne.symm (by simp [ratesR,sk,sj]) (by simp [ratesR,si,sk])

end FixedCore.Third.Family
