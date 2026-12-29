import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Incidences and coverage of equal projections

A mask stands for a set of row indices. One bit records a zero, two
bits record a pair of equal absolute projections. Given a sorted order,
the event scan may stop as soon as a different projection is encountered.
Theorem events_mem ensures that no event on covered indices is missed.
-/

namespace Gale

abbrev Pt := ℤ × ℤ

def det (u v : Pt) := u.1 * v.2 - u.2 * v.1
def proj (h x : Pt) := (det h x).natAbs

def Hit (f : ℕ → ℕ) (i j : ℕ) : Prop :=
  if i = j then f i = 0 else f i = f j

instance (f : ℕ → ℕ) (i j : ℕ) : Decidable (Hit f i j) := by
  unfold Hit; split <;> infer_instance

def pair (i j : ℕ) := (2^i : ℕ) ||| 2^j

def Holds (s : Finset ℕ) (m : ℕ) : Prop :=
  ∀ i, m.testBit i = true → i ∈ s

theorem holds_pair {s : Finset ℕ} {i j : ℕ} : Holds s (pair i j) ↔ i ∈ s ∧ j ∈ s := by
  simp only [Holds,pair,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h i (.inl rfl),h j (.inr rfl)⟩
  · rintro ⟨hi,hj⟩ k (rfl|rfl) <;> assumption

theorem holds_join {s : Finset ℕ} {m n : ℕ} (hm : Holds s m) (hn : Holds s n) :
    Holds s (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

theorem holds_sub {s : Finset ℕ} {m n : ℕ} (hm : Holds s m)
    (le : (n &&& m) = n) : Holds s n := by
  intro i hi
  have h := congrArg (fun u : ℕ => u.testBit i) le
  simp [Nat.testBit_and,hi] at h
  exact hm i h

theorem pair_eq {i j k l : ℕ} (e : pair i j = pair k l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have h : ∀ x : ℕ, (i=x ∨ j=x) ↔ (k=x ∨ l=x) := by
    intro x
    have t := congrArg (fun z : ℕ => z.testBit x) e
    simpa [pair,Nat.testBit_or,Nat.testBit_two_pow] using congrArg (· = true) t
  have hi := (h i).mp (.inl rfl)
  have hj := (h j).mp (.inr rfl)
  have hk := (h k).mpr (.inl rfl)
  have hl := (h l).mpr (.inr rfl)
  omega

def mask : List ℕ → ℕ
| [] => 0
| i::is => 2^i ||| mask is

theorem mem_mask (is : List ℕ) (i : ℕ) : (mask is).testBit i = true ↔ i ∈ is := by
  induction is with
  | nil => simp [mask]
  | cons j js ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,decide_eq_true_eq,List.mem_cons]
    rw [eq_comm (a:=j)]

theorem covers {is : List ℕ} {n i : ℕ} (all : mask is = 2^n-1) (lt : i<n) :
    i ∈ is := by
  rw [← mem_mask,all,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true lt

/-- The least-significant fields in an encoded order come first. -/
def readIds : ℕ → ℕ → List ℕ
| 0, _ => []
| n+1, w => (w % 64) :: readIds n (w >>> 6)

def sorted (f : ℕ → ℕ) : List ℕ → Bool
| [] | [_] => true
| i::j::js => decide (f i ≤ f j) && sorted f (j::js)

theorem sorted_ok (f : ℕ → ℕ) (xs : List ℕ) (h : sorted f xs = true) :
    xs.Pairwise (fun i j => f i ≤ f j) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    cases is with
    | nil => simp
    | cons j js =>
      simp only [sorted,Bool.and_eq_true,decide_eq_true_eq] at h
      have ij := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,ij⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact h.1
      exact h.1.trans ((List.pairwise_cons.mp ij).1 k hk)

def equalTail (f : ℕ → ℕ) (i : ℕ) : List ℕ → List ℕ
| [] => []
| j::js => if f i = f j then pair i j :: equalTail f i js else []

def events (f : ℕ → ℕ) : List ℕ → List ℕ
| [] => []
| i::is =>
  let rest := equalTail f i is ++ events f is
  if f i = 0 then pair i i :: rest else rest

theorem in_tail (f : ℕ → ℕ) (i j : ℕ) (is : List ℕ)
    (ord : (i::is).Pairwise (fun a b => f a ≤ f b))
    (hj : j ∈ is) (e : f i = f j) : pair i j ∈ equalTail f i is := by
  induction is with
  | nil => simp at hj
  | cons k ks ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hj with rfl|h
    · simp [equalTail,e]
    obtain ⟨c,d⟩ := List.pairwise_cons.mp b
    have e' : f i = f k := le_antisymm (a k (by simp)) ((c j h).trans e.ge)
    have o : (i::ks).Pairwise (fun a b => f a ≤ f b) := List.pairwise_cons.mpr (show (∀ l ∈ ks, f i ≤ f l) ∧ ks.Pairwise
      (fun a b => f a ≤ f b) from ⟨fun l hl => a l (by simp [hl]),d⟩)
    rw [equalTail, ite_eq_left e']
    exact List.mem_cons_of_mem _ (ih o h)

theorem events_mem (f : ℕ → ℕ) (is : List ℕ) (i j : ℕ)
    (ord : is.Pairwise (fun a b => f a ≤ f b)) (hi : i ∈ is) (hj : j ∈ is)
    (hit : Hit f i j) : pair i j ∈ events f is := by
  induction is with
  | nil => simp at hi
  | cons k ks ih =>
    rw [events]
    by_cases h : i = k ∧ j = k
    · obtain ⟨rfl,rfl⟩ := h
      simp [Hit] at hit
      simp [hit]
    have ht : pair i j ∈ equalTail f k ks ++ events f ks := by
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
      · exact (h ⟨rfl,rfl⟩).elim
      · have ne : i ≠ j := fun e => h ⟨rfl,e.symm⟩
        exact .inl (in_tail f i j ks ord hj' (by simpa [Hit,ne] using hit))
      · have ne : i ≠ j := fun e => h ⟨e,rfl⟩
        rw [show pair i j = pair j i by unfold pair; exact Nat.or_comm _ _]
        exact .inl (in_tail f j i ks ord hi' (by simpa [Hit,ne,eq_comm] using hit))
      · exact .inr (ih (List.pairwise_cons.mp ord).2 hi' hj')
    split
    · exact List.mem_cons_of_mem _ ht
    · exact ht

end Gale
