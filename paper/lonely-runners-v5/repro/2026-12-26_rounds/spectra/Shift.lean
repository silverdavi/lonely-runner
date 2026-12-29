import Zones
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

def Hit (a b c : ℤ) : Prop := ∀ x y z : ℝ, ∃ t : ℝ, 1/4 ≤ d (x+a*t) ∧
    1/4 ≤ d (y+b*t) ∧ 1/4 ≤ d (z+c*t)

variable {a b c : ℤ}

theorem Hit.swap (h : Hit a b c) : Hit b a c := by
  intro x y z;obtain ⟨t,h1,h2,h3⟩ := h y x z;exact ⟨t,h2,h1,h3⟩
theorem Hit.rot (h : Hit a b c) : Hit c a b := by
  intro x y z;obtain ⟨t,h1,h2,h3⟩ := h y z x;exact ⟨t,h3,h1,h2⟩

theorem d_boundary {x : ℝ} {k : ℤ} (h : x=1/4+k/2) : d x = 1/4 := by
  rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h'|h'
  · rw [show x=1/4+((k/2:ℤ):ℝ) by
          have e : (k:ℝ)=2*((k/2:ℤ):ℝ) := by exact_mod_cast h'
          linarith,d_shift,d_small (by norm_num)]
    norm_num
  · rw [show x= -1/4+(((k/2+1):ℤ):ℝ) by
          have e : (k:ℝ)=2*((k/2:ℤ):ℝ)+1 := by exact_mod_cast h'
          push_cast;linarith,d_shift,d_small (by norm_num)]
    norm_num

theorem on_boundary (x : ℝ) (a : ℤ) (ha : 0 < a) : ∃ t : ℝ, x+a*t=1/4 := by
  exact ⟨(1/4-x)/a, by rw [mul_div_cancel₀ _ (by exact_mod_cast ha.ne')];ring⟩

theorem odd_step (h : a%2=1) (x t : ℝ) : d (x+a*(t+1/2))=1/2-d (x+a*t) := by
  have e : (a:ℝ)=2*((a/2:ℤ):ℝ)+1 := by exact_mod_cast (show a=2*(a/2)+1 by omega)
  rw [show x+a*(t+1/2)=1/2+(x+a*t)+((a/2:ℤ):ℝ) by linarith,d_shift,d_flip]

theorem even_step (h : a%2=0) (x t : ℝ) : d (x+a*(t+1/2))=d (x+a*t) := by
  have e : (a:ℝ)=2*((a/2:ℤ):ℝ) := by exact_mod_cast (show a=2*(a/2) by omega)
  rw [show x+a*(t+1/2)=x+a*t+((a/2:ℤ):ℝ) by linarith,d_shift]

theorem two_sample (x y : ℝ) (ha : 0 < a) (hd : ¬ a ∣ b) :
    ∃ t : ℝ, d (x+a*t)=1/4 ∧ 1/4 ≤ d (y+b*t) := by
  obtain ⟨t,ht⟩ := on_boundary x a ha
  obtain ⟨i,hi⟩ := grid ha hd (y+b*t)
  refine ⟨t+(i:ℝ)/a,?_,by rwa [show y+b*(t+(i:ℝ)/a)=y+b*t+b*((i:ℝ)/a) by ring]⟩
  apply d_boundary (k:=2*i)
  push_cast;rw [mul_add,mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]
  linarith

theorem flip_hit (ha : a%2=1) (hb : b%2=0) (hc : 0 < c) (hd : ¬c ∣ b) :
    Hit a b c := by
  intro x y z
  obtain ⟨t,hz,hy⟩ := two_sample z y hc hd
  rcases le_total (1/4) (d (x+a*t)) with h|h
  · exact ⟨t,h,hy,hz.ge⟩
  refine ⟨t+1/2,by rw [odd_step ha];linarith,by rwa [even_step hb],?_⟩
  rcases (show c%2=0 ∨ c%2=1 by omega) with hh|hh
  · rw [even_step hh,hz]
  · rw [odd_step hh,hz];norm_num

theorem matched_hit (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b)
    (oa : a%2=1) (ob : b%2=1) {q : ℤ} (sa : 2*a ≤ q) (sb : 2*b ≤ q)
    (qc : q=c ∨ q=2*c) : Hit a b c := by
  intro x y z
  have hc : 0 < c := by omega
  obtain ⟨t,ht⟩ := on_boundary z c hc
  obtain ⟨i,hi⟩ := matching ha hb ne sa sb (x+a*t) (y+b*t)
  let s := t+(i:ℝ)/q
  have hx : x+a*s=x+a*t+a*((i:ℝ)/q) := by unfold s;ring
  have hy : y+b*s=y+b*t+b*((i:ℝ)/q) := by unfold s;ring
  rw [← hx,← hy] at hi
  have hz : d (z+c*s) = 1/4 := by
    rcases qc with rfl|rfl
    · apply d_boundary (k:=2*i)
      unfold s;push_cast;rw [mul_add,mul_div_cancel₀ _ (by exact_mod_cast hc.ne')];linarith
    · apply d_boundary (k:=i)
      unfold s;push_cast
      rw [mul_add,show (c:ℝ)*(i/(2*(c:ℝ))) = i/2 by
        have hp : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
        field_simp]
      linarith
  rcases (show zone (x+a*s)%2=1 ∨ zone (x+a*s)%2=0 by omega) with h|h
  · exact ⟨s,zodd h,zodd (hi ▸ h),hz.ge⟩
  refine ⟨s+1/2,?_,?_,?_⟩
  · rw [odd_step oa];linarith [zeven h]
  · rw [odd_step ob];linarith [zeven (x:=y+b*s) (hi ▸ h)]
  rcases (show c%2=0 ∨ c%2=1 by omega) with hh|hh
  · rw [even_step hh,hz]
  · rw [odd_step hh,hz];norm_num

theorem one_odd (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ne : b ≠ c)
    (oa : a%2=1) (eb : b%2=0) (ec : c%2=0) : Hit a b c := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact flip_hit oa eb hc (fun h' => h.not_ge (Int.le_of_dvd hb h'))
  · exact (flip_hit oa ec hb (fun h' => h.not_ge (Int.le_of_dvd hc h'))).swap.rot.rot

theorem two_odd (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ne : a ≠ b)
    (oa : a%2=1) (ob : b%2=1) (ec : c%2=0) : Hit a b c := by
  by_cases h : a ∣ c
  · by_cases h' : b ∣ c
    · have bound (d : ℤ) (hd : 0 < d) (od : d%2=1) (hdc : d ∣ c) : 2*d ≤ c := by
        obtain ⟨u,hu⟩ := hdc
        have hup : 0 < u := pos_of_mul_pos_right (hu ▸ hc) hd.le
        have hu2 : 2 ≤ u := by
          by_contra! h
          have : u=1 := by omega
          rw [this,mul_one] at hu;omega
        exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left hu2 hd.le).trans_eq hu.symm)
      exact matched_hit ha hb ne oa ob (bound _ ha oa h) (bound _ hb ob h') (.inl rfl)
    · exact (flip_hit oa ec hb h').swap.rot.rot
  · exact (flip_hit ob ec ha h).rot


theorem all_odd (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (oa : a%2=1) (ob : b%2=1) (oc : c%2=1) :
    Hit a b c := by
  rcases (show (a≤c ∧ b≤c) ∨ (b≤a ∧ c≤a) ∨ (c≤b ∧ a≤b) by omega) with h|h|h
  · exact matched_hit ha hb ab oa ob (q:=2*c) (by omega) (by omega) (.inr rfl)
  · exact (matched_hit hb hc bc ob oc (q:=2*a) (by omega) (by omega) (.inr rfl)).rot
  · exact (matched_hit hc ha ca oc oa (q:=2*b) (by omega) (by omega) (.inr rfl)).rot.rot

/-- A self-contained shifted three-rate theorem. -/
theorem shifted_three {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : Hit a b c := by
  have parity (i : ℤ) : i%2=0 ∨ i%2=1 := by omega
  rcases parity a with oa|oa <;> rcases parity b with ob|ob <;> rcases parity c with oc|oc
  · have h := shifted_three (a:=a/2) (b:=b/2) (c:=c/2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    intro x y z
    obtain ⟨t,hx,hy,hz⟩ := h x y z
    have he (i : ℤ) (hi : i%2=0) : (i:ℝ)*(t/2) = ((i/2:ℤ):ℝ)*t := by
      have e : (i:ℝ)=2*((i/2:ℤ):ℝ) := by exact_mod_cast (show i=2*(i/2) by omega)
      rw [e];ring
    exact ⟨t/2,by rwa [he _ oa],by rwa [he _ ob],by rwa [he _ oc]⟩
  · exact (one_odd hc ha hb ab oc oa ob).rot.rot
  · exact (one_odd hb hc ha ca ob oc oa).rot
  · exact (two_odd hb hc ha bc ob oc oa).rot
  · exact one_odd ha hb hc bc oa ob oc
  · exact (two_odd hc ha hb ca oc oa ob).rot.rot
  · exact two_odd ha hb hc ab oa ob oc
  · exact all_odd ha hb hc ab bc ca oa ob oc
termination_by a.toNat
decreasing_by omega

theorem repeated_hit (ha : 0 < a) (hd : ¬ a ∣ c) : Hit a a c := by
  intro x y z
  obtain ⟨t,ht⟩ := on_boundary x a ha
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨s,hx,hy⟩ : ∃ s : ℝ, 1/4 ≤ d (x+a*s) ∧ 1/4 ≤ d (y+a*s) := by
    rcases le_total (1/4) (d (y+a*t)) with h|h
    · exact ⟨t,by rw [ht];apply d_lower <;> norm_num,h⟩
    refine ⟨t+1/(2*a),?_,?_⟩
    · rw [mul_add,show (a:ℝ)*(1/(2*a))=1/2 by field_simp,← add_assoc,ht]
      apply d_lower <;> norm_num
    · rw [show y+a*(t+1/(2*a))=1/2+(y+a*t) by field_simp;ring,d_flip]
      linarith
  obtain ⟨i,hi⟩ := grid ha hd (z+c*s)
  refine ⟨s+(i:ℝ)/a,?_,?_,by rw [mul_add,← add_assoc];exact hi⟩
  · rw [mul_add,mul_div_cancel₀ _ hp.ne',← add_assoc,← Int.cast_natCast,d_shift];exact hx
  · rw [mul_add,mul_div_cancel₀ _ hp.ne',← add_assoc,← Int.cast_natCast,d_shift];exact hy

theorem pattern (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (bad : ¬ Hit a b c) :
    (a=b ∧ a ∣ c) ∨ (b=c ∧ b ∣ a) ∨ (c=a ∧ c ∣ b) := by
  by_cases ab : a=b
  · subst b;exact .inl ⟨rfl,Classical.byContradiction fun h => bad (repeated_hit ha h)⟩
  by_cases bc : b=c
  · subst c;exact .inr (.inl ⟨rfl,Classical.byContradiction fun h => bad (repeated_hit hb h).rot⟩)
  by_cases ca : c=a
  · subst a;exact .inr (.inr ⟨rfl,Classical.byContradiction fun h => bad (repeated_hit hc h).rot.rot⟩)
  exact False.elim (bad (shifted_three ha hb hc ab bc ca))

#print axioms shifted_three
#print axioms pattern
end FixedCore.Quarter
