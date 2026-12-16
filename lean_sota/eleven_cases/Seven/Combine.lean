import Seven.Rows

namespace Eleven.Seven

variable {a b w : ℕ} {S T Z V P s t : ℝ} {W : List ℕ}

theorem shift_listed (ha : 0<a) (hb : 0<b) (pin : Pinned a b S T) (ls : Longest a b s t)
    (all : Listed a b S T W) : Listed a b s t W := by
  obtain ⟨z,h|h⟩ := orient ha hb pin ls
  · intro w
    rw [h.1,h.2,blocks_translate]
    exact all w
  · intro v
    have rev : Blocks v s t ↔ Blocks v (-t) (-s) := by
      constructor
      · exact blocks_neg
      · intro f
        simpa using blocks_neg f
    rw [rev,h.1,h.2,blocks_translate]
    exact all v

theorem six_rows (ex : Exceptional a b) (not12 : ¬(a=1 ∧ b=2)) :
    ∃ (S T Z V P : ℝ) (w : ℕ), Model a b S T Z V P ∧ Listed a b S T [w] := by
  rcases ex with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (not12 h).elim
  · exact ⟨_,_,_,_,_,_,row_4_7⟩
  · exact ⟨_,_,_,_,_,_,row_6_31⟩
  · exact ⟨_,_,_,_,_,_,row_7_10⟩
  · exact ⟨_,_,_,_,_,_,row_7_25⟩
  · exact ⟨_,_,_,_,_,_,row_9_34⟩
  · exact ⟨_,_,_,_,_,_,row_47_106⟩

theorem short_list (ha : 0<a) (hb : 0<b) (ex : Exceptional a b) (ls : Longest a b s t) :
    (a=1 ∧ b=2 ∧ Listed a b s t [9,13]) ∨ ∃ v, Listed a b s t [v] := by
  by_cases h : a=1 ∧ b=2
  · obtain ⟨rfl,rfl⟩ := h
    exact .inl ⟨rfl,rfl,shift_listed ha hb row_1_2.1.1 ls row_1_2.2⟩
  obtain ⟨_,_,_,_,_,w,model,list⟩ := six_rows ex h
  exact .inr ⟨w,shift_listed ha hb model.pin ls list⟩

/-- If even one integer speed blocks the oriented first gap, the prescribed
displacement works against all real blockers in this orientation. -/
theorem universal (ha : 0<a) (hb : 0<b) (g : a.Coprime b) (not12 : ¬(a=1 ∧ b=2))
    (ls : Longest a b s t) (fast : 4*a+2*b<w) (blk : Blocks w s t) :
    Jump a b s t ∨ Jump a b (-t) (-s) := by
  by_cases ex : Exceptional a b
  · obtain ⟨S,T,Z,V,P,_,model,_⟩ := six_rows ex not12
    obtain ⟨z,h|h⟩ := orient ha hb model.pin ls
    · exact .inl (by rw [h.1,h.2]; exact model.jump ha hb z)
    · exact .inr (by rw [h.1,h.2]; exact model.jump ha hb z)
  exact all_but_seven ha hb g ex ls fast blk

/-- Three distinct blockers force the analytic hypothesis. -/
theorem three {w₁ w₂ w₃ : ℕ} (ha : 0<a) (hb : 0<b) (g : a.Coprime b)
    (ls : Longest a b s t) (ord : 4*a+2*b<w₁ ∧ w₁<w₂ ∧ w₂<w₃)
    (f₁ : Blocks w₁ s t) (f₂ : Blocks w₂ s t) (f₃ : Blocks w₃ s t) :
    2*(a:ℝ)≤b ∧ 3<2*((2*(a:ℝ)+2*b)*(t-s)) := by
  apply needed ha hb g _ ls ord.1 f₁
  intro ex
  obtain (⟨_,_,h⟩|⟨_,h⟩) := short_list ha hb ex ls
  all_goals
    have p := (h w₁).mp ⟨ord.1,f₁⟩
    have q := (h w₂).mp ⟨by omega,f₂⟩
    have r := (h w₃).mp ⟨by omega,f₃⟩
    simp at p q r
    omega

end Eleven.Seven

#print axioms Eleven.Seven.universal
#print axioms Eleven.Seven.three
