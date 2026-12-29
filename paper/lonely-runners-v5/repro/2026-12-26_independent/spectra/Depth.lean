import Window
open Set
noncomputable section
namespace FixedCore.Window
variable {r j : ℕ} {y : ℝ}

/-- At every height if two additions remain. Up to the next cutoff otherwise. -/
theorem next_iff (C : Core) (hj : j+2 ≤ r)
    (ht : r = j+2 ∨ y ≤ 1 / (2 * ((r-j:ℕ):ℝ))) :
    y ∈ deriv (spectrum C r) (j+1) ↔ y ∈ spectrum C (r-j-1) := by
  rcases ht with e|h
  · rw [e,show j+2-j-1=1 by omega,penultimate C (j+1)]
  · rw [show r-j-1 = r-(j+1) by omega]
    apply low_iff C (by omega)
    rw [show ((r-(j+1):ℕ):ℝ)+1 = ((r-j:ℕ):ℝ) by
      exact_mod_cast (show r-(j+1)+1=r-j by omega)]
    exact h

/-- One more limit is impossible for a value not attainable with d-1
additions. This includes every exception from the d-addition spectrum. -/
theorem isolated (C : Core) (hj : j+2 ≤ r)
    (ht : r = j+2 ∨ y ≤ 1 / (2 * ((r-j:ℕ):ℝ)))
    (hne : y ∉ spectrum C (r-j-1)) :
    ∃ l u : ℝ, l < y ∧ y < u ∧ ∀ z ∈ deriv (spectrum C r) j, l < z → z < u → z = y := by
  have hn : y ∉ D (deriv (spectrum C r) j) := fun hh => hne ((next_iff C hj ht).mp hh)
  by_contra! h
  apply hn
  intro l u hl hu
  obtain ⟨z,hz,h1,h2,h3⟩ := h l u hl hu
  exact ⟨z,hz,h3,h1,h2⟩

/-- A value first attained with d additions occurs at level r-d
and drops out at the next level, for every r at least d. -/
theorem depth (C : Core) {d : ℕ} (hd : 2 ≤ d) (hr : d ≤ r)
    (ht : d = 2 ∨ y ≤ 1 / (2 * (d:ℝ)))
    (hy : y ∈ spectrum C d) (hne : y ∉ spectrum C (d-1)) :
    y ∈ deriv (spectrum C r) (r-d) ∧ y ∉ deriv (spectrum C r) (r-d+1) := by
  constructor
  · have := lower_all C (r-d) d hy
    rwa [Nat.add_sub_of_le hr] at this
  · have he : r-(r-d) = d := by omega
    have hh : r = r-d+2 ∨ y ≤ 1 / (2 * ((r-(r-d):ℕ):ℝ)) := by
      rw [he]; exact ht.imp_left (fun _ => by omega)
    rw [next_iff C (by omega) hh,he]
    exact hne

#print axioms depth
#print axioms isolated
end FixedCore.Window
