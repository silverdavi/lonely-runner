import Engine
/-!
# Proof by exclusion of supports

A model represents a possible missed exception. For a cut with pivot e
in support m, any model containing m would give a second event t in the
same direction. The checker exhibits an earlier forbidden support inside
m ∪ t for every such t. This includes all possible second events because
the ordering of every board is checked. The final forbidden support is
contained in the two mandatory indices.
-/

namespace Gale
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def NoSingle (B : Board) (s : Finset ℕ) :=
  ∀ h : Pt, h ≠ (0,0) → ∀ i ∈ s, ∀ j ∈ s, Hit (B.f h) i j →
    ∃ u ∈ s, ∃ v ∈ s, pair u v ≠ pair i j ∧ Hit (B.f h) u v

structure Model (B : Board) (s : Finset ℕ) : Prop where
  inside : ∀ i ∈ s, i < B.n
  card : s.card ≤ B.cap
  compat : ∀ i ∈ s, ∀ j ∈ s, proj (B.p i) (B.p j) ≤ B.D * B.D
  hard : NoSingle B s
  exc : B.exc ≠ 0 → ¬Holds s B.exc

theorem fits_use {s m b} (sub : fits m b = true) (hb : Holds s b) : Holds s m :=
  holds_sub hb (beq_iff_eq.mp sub)

theorem refSound {s a k m e}
    (prev : ∀ u, u < k → ¬Holds s (claim a u))
    (hm : Holds s m) (xs : List ℕ) (r : ℕ)
    (ok : checkRefs a k m e xs r = true) :
    ∀ t ∈ xs, t ≠ e → ¬Holds s t := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [checkRefs] at ok
    split at ok
    · intro t ht ne
      rcases List.mem_cons.mp ht with eq|mem
      · exact (ne (by omega)).elim
      exact ih _ ok t mem ne
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    intro t ht ne hold
    rcases List.mem_cons.mp ht with eq|mem
    · subst t
      exact prev _ ok.1.1 (fits_use ok.1.2 (holds_join hm hold))
    exact ih _ ok.2 t mem ne hold

theorem stepSound {B s a k z} (model : Model B s)
    (prev : ∀ u, u < k → ¬Holds s (claim a u))
    (ok : step B a k z = true) : ¬Holds s (claim a k) := by
  intro hm
  unfold step at ok
  dsimp only at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨hi,hj⟩ := holds_pair.mp (fits_use ok.1 hm)
    exact (not_lt.mpr (model.compat _ hi _ hj)) ok.2
  · have ht := decide_eq_true_eq.mp ok
    have : pop (claim a k) ≤ s.card := by
      apply Finset.card_le_card
      exact fun i hi => hm i (Finset.mem_filter.mp hi).2
    exact (not_lt.mpr (this.trans model.card)) ht
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact model.exc ok.2 (fits_use ok.1 hm)
  · simp only [Bool.and_eq_true, decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨cover,ord⟩,nz⟩,hit⟩,sub⟩,refs⟩ := ok
    obtain ⟨hi,hj⟩ := holds_pair.mp (fits_use sub hm)
    obtain ⟨u,hu,v,hv,ne,h⟩ := model.hard _ nz _ hi _ hj hit
    have mem := events_mem _ _ u v (sorted_ok _ _ ord)
      (covers cover (model.inside _ hu)) (covers cover (model.inside _ hv)) h
    exact refSound prev hm _ _ refs _ mem ne (holds_pair.mpr ⟨hu,hv⟩)

def Prefix (B : Board) (a k : ℕ) :=
  ∀ s, Model B s → ∀ u, u < k → ¬Holds s (claim a u)

theorem start (B : Board) (a : ℕ) : Prefix B a 0 :=
  fun _ _ _ h => (Nat.not_lt_zero _ h).elim

theorem extend {B a k} (p : Prefix B a k) (xs : List ℕ)
    (ok : steps B a k xs = true) : Prefix B a (k + xs.length) := by
  induction xs generalizing k with
  | nil => simpa using p
  | cons z zs ih =>
    rw [steps,Bool.and_eq_true] at ok
    have h : Prefix B a (k+1) := by
      intro s model u hu
      by_cases e : u=k
      · subst u
        exact stepSound model (p s model) ok.1
      exact p s model u (by omega)
    have := ih h ok.2
    rw [List.length_cons, show k + (zs.length + 1) = k+1 + zs.length by omega]
    exact this

def Rejects (B : Board) : Prop := ∀ s, Model B s → 0 ∈ s → 1 ∈ s → False

theorem finish {B a k} (p : Prefix B a (k+1))
    (ok : fits (claim a k) 3 = true) : Rejects B := by
  intro s model h0 h1
  apply p s model k (Nat.lt_succ_self _)
  exact fits_use ok ((holds_pair (i:=0) (j:=1)).mpr ⟨h0,h1⟩)

end Gale
