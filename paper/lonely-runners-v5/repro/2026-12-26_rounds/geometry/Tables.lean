import Transfer

/-!
# Coverage of all lattice parameters

Every divisor a of D and every residue b below a must appear in the
list of verified jobs. The third parameter is necessarily D/a.
-/

namespace Gale
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def Complete (D : ℕ) :=
  ∀ a b c : ℕ, a*c = D → b < a → Works D a b c

inductive Docket (D : ℕ) : List (ℕ × ℕ × ℕ) → Prop where
| nil : Docket D []
| more {a b c rest} (h : Works D a b c) (t : Docket D rest) :
    Docket D ((a,b,c)::rest)

theorem Docket.use {D : ℕ} {jobs} (h : Docket D jobs) (a b c : ℕ)
    (mem : (a,b,c) ∈ jobs) : Works D a b c := by
  induction h with
  | nil => simp at mem
  | more h _ ih =>
    rcases List.mem_cons.mp mem with eq|mem
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact h
    exact ih mem

def AllPairs (D : ℕ) (jobs : List (ℕ × ℕ × ℕ)) :=
  ∀ a b : Fin (D+1), b.val < a.val → D % a.val = 0 →
    (a.val,b.val,D/a.val) ∈ jobs
instance (D jobs) : Decidable (AllPairs D jobs) := by unfold AllPairs; infer_instance

theorem closeDocket (D : ℕ) (jobs : List (ℕ × ℕ × ℕ))
    (hd : 0 < D) (cover : AllPairs D jobs) (done : Docket D jobs) : Complete D := by
  intro a b c mul lt
  have hdvd : a ∣ D := ⟨c,mul.symm⟩
  have bound := Nat.le_of_dvd hd hdvd
  have eq : D / a = c := by
    rw [← mul,Nat.mul_div_cancel_left _ (show 0 < a by omega)]
  have mem : (a,b,D/a) ∈ jobs := cover ⟨a,by omega⟩ ⟨b,by omega⟩ lt
    (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  rw [eq] at mem
  exact done.use a b c mem
end Gale
