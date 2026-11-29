import Mathlib

/-!
# Completeness of the translate-nogood rule (abstract form)

Inductive soundness and completeness of orbit-reduced translate-nogood cover search.

Setting. A group `G` acts on a type `α` of classes, hence on finite sets of classes.
`𝓜` is a `G`-invariant family of finite sets (the minimal covers with at most `K`
classes) and `Em` is the set of emitted covers. As in the report,

  `Phi P` : every `C ∈ 𝓜` with `P ⊆ C` has a translate `g • C` in `Em`.

`Closed S` is an inductive certificate that the search has disposed of the node with
selection `S`. Its four rules are the four ways in which the report's proof obtains
`Φ(S)`:

* `emitted`: `S` was emitted and no member of `𝓜` properly contains it (the case `U = ∅`:
  `S` is a cover and the members of `𝓜` are minimal);
* `vacuous`: no member of `𝓜` contains `S` (irredundance failure, step (d); a class
  without gain, step 2);
* `translate`: some translate `g • P` of an already closed `P` is contained in `S`
  (the new rule, steps (e) and (g); with `g = 1` this is monotonicity);
* `branch`: there is a set `X` of classes such that every member of `𝓜` containing `S`
  contains a class of `X`, and `S ∪ {x}` is closed for every `x ∈ X`
  (the candidate loop, step 5).

Proved here (no `sorry`): `Closed S → Phi S` (`Closed.phi`), and the completeness theorem
`complete`: if `{x₀}` is closed and every member of `𝓜` has a translate containing `x₀`,
every member of `𝓜` has a translate in `Em`.

Not formalised: that the run of `sbdd.cpp` produces such a certificate. In particular the
side condition of `branch` for the actual candidate loop (gain bound, sibling cut, the
choice of the time `t`; the paragraph (I3) of the report) is a hypothesis here.
-/

open Pointwise

namespace LRC16.Nogood

variable (G : Type*) {α : Type*} [Group G] [DecidableEq α] [MulAction G α]

/-- `Φ(P)` of the report: every member of `𝓜` containing `P` has a translate in `Em`. -/
def Phi (𝓜 Em : Set (Finset α)) (P : Finset α) : Prop :=
  ∀ C ∈ 𝓜, P ⊆ C → ∃ g : G, g • C ∈ Em

variable {G}

/-- Property (i): `Φ(P)` implies `Φ(P')` for `P ⊆ P'`. -/
theorem Phi.mono {𝓜 Em : Set (Finset α)} {P P' : Finset α} (h : Phi G 𝓜 Em P)
    (hPP' : P ⊆ P') : Phi G 𝓜 Em P' :=
  fun C hC hsub => h C hC (hPP'.trans hsub)

/-- Property (ii): `Φ(P)` implies `Φ(g • P)`, when `𝓜` is `G`-invariant. -/
theorem Phi.smul {𝓜 Em : Set (Finset α)} (hinv : ∀ (g : G), ∀ C ∈ 𝓜, g • C ∈ 𝓜)
    {P : Finset α} (h : Phi G 𝓜 Em P) (g : G) : Phi G 𝓜 Em (g • P) := by
  intro C hC hsub
  have hP : P ⊆ g⁻¹ • C := Finset.smul_finset_subset_iff.mp hsub
  obtain ⟨k, hk⟩ := h (g⁻¹ • C) (hinv g⁻¹ C hC) hP
  exact ⟨k * g⁻¹, by rwa [mul_smul]⟩

variable (G)

/-- Certificates that a selection `S` has been disposed of by the search. -/
inductive Closed (𝓜 Em : Set (Finset α)) : Finset α → Prop
  | emitted (S : Finset α) : S ∈ Em → (∀ C ∈ 𝓜, S ⊆ C → C = S) → Closed 𝓜 Em S
  | vacuous (S : Finset α) : (∀ C ∈ 𝓜, ¬ S ⊆ C) → Closed 𝓜 Em S
  | translate (P S : Finset α) (g : G) : Closed 𝓜 Em P → g • P ⊆ S → Closed 𝓜 Em S
  | branch (S X : Finset α) : (∀ C ∈ 𝓜, S ⊆ C → ∃ x ∈ X, x ∈ C) →
      (∀ x ∈ X, Closed 𝓜 Em (insert x S)) → Closed 𝓜 Em S

variable {G}

/-- **Soundness of the certificates.** A closed selection satisfies `Φ`. -/
theorem Closed.phi {𝓜 Em : Set (Finset α)} (hinv : ∀ (g : G), ∀ C ∈ 𝓜, g • C ∈ 𝓜)
    {S : Finset α} (h : Closed G 𝓜 Em S) : Phi G 𝓜 Em S := by
  induction h with
  | emitted S hS hmin =>
    intro C hC hsub
    exact ⟨1, by rw [one_smul, hmin C hC hsub]; exact hS⟩
  | vacuous S hvac =>
    intro C hC hsub
    exact absurd hsub (hvac C hC)
  | translate P S g _ hsub ih => exact (ih.smul hinv g).mono hsub
  | branch S X hX _ ih =>
    intro C hC hsub
    obtain ⟨x, hxX, hxC⟩ := hX C hC hsub
    exact ih x hxX C hC (Finset.insert_subset hxC hsub)

/-- **Completeness.** Let `𝓜` be `G`-invariant, let every member of `𝓜` have a translate
containing the class `x₀`, and let `{x₀}` be closed. Then every member of `𝓜` (every
`G`-orbit in `𝓜`) has a translate in the emitted set `Em`. -/
theorem complete {𝓜 Em : Set (Finset α)} (hinv : ∀ (g : G), ∀ C ∈ 𝓜, g • C ∈ 𝓜)
    (x₀ : α) (h0 : ∀ C ∈ 𝓜, ∃ g : G, x₀ ∈ g • C) (hcl : Closed G 𝓜 Em {x₀}) :
    ∀ C ∈ 𝓜, ∃ g : G, g • C ∈ Em := by
  intro C hC
  obtain ⟨g, hg⟩ := h0 C hC
  obtain ⟨k, hk⟩ := hcl.phi hinv (g • C) (hinv g C hC) (Finset.singleton_subset_iff.mpr hg)
  exact ⟨k * g, by rwa [mul_smul]⟩

/-- The same for a transitive action and non-empty members of `𝓜` (the situation of the
report: `G = (Z/q)^* / ±1` acts simply transitively on the classes, `x₀` is the class 1). -/
theorem complete_of_transitive [MulAction.IsPretransitive G α] {𝓜 Em : Set (Finset α)}
    (hinv : ∀ (g : G), ∀ C ∈ 𝓜, g • C ∈ 𝓜) (hne : ∀ C ∈ 𝓜, C.Nonempty)
    (x₀ : α) (hcl : Closed G 𝓜 Em {x₀}) :
    ∀ C ∈ 𝓜, ∃ g : G, g • C ∈ Em := by
  refine complete hinv x₀ (fun C hC => ?_) hcl
  obtain ⟨y, hy⟩ := hne C hC
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y x₀
  exact ⟨g, hg ▸ Finset.smul_mem_smul_finset hy⟩

end LRC16.Nogood

#print axioms LRC16.Nogood.Closed.phi
#print axioms LRC16.Nogood.complete_of_transitive
