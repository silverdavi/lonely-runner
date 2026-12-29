import Sound
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# From checked bitmasks to point sets

Verified includes an address table for every relevant grid coordinate.
A finite point set is mapped back to board indices, assigning the anchors
indices 0 and 1. The proof neither assumes an injective encoding of the
whole board nor trusts the program that selected its entries.
-/

namespace Gale
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open Finset

/-- At a zero projection the index itself contributes an event.
    Otherwise an event is a coincident pair of absolute projections. -/
def Event (h x y : Pt) := if x = y then proj h x = 0 else proj h x = proj h y

def Same (x y u v : Pt) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Some nonzero integral normal yields just one event, up to ordering. -/
def Single (s : Finset Pt) : Prop :=
  ∃ h : Pt, h ≠ (0,0) ∧ ∃ x ∈ s, ∃ y ∈ s, Event h x y ∧
    ∀ u ∈ s, ∀ v ∈ s, Event h u v → Same x y u v

def cap (D : ℕ) := if D ≤ 12 then 12 else 11

def sample (r : Bool) : Finset Pt :=
  let t := fun x y => ((x : ℤ), if r then y else -y)
  {(8,0),(0,8),t 1 (-5),t 2 6,t 3 (-7),t 4 (-4),t 4 4,t 5 (-1),
   t 5 7,t 6 2,t 7 (-3),t 7 5}

theorem sample_card : ∀ r, (sample r).card = 12 := by decide +kernel

def Special (D : ℕ) (s : Finset Pt) := D = 8 ∧ ∃ r, s = sample r

def right (x : Pt) := 0 < x.1 ∨ x.1 = 0 ∧ 0 < x.2
instance (x : Pt) : Decidable (right x) := by unfold right; infer_instance

def cell (a b c : ℕ) (t k : ℕ) : Pt :=
  let m := (t : ℤ) - a
  ((b * m) % a + a * (k : ℤ), c * m)

def addr (c z t k : ℕ) := (z >>> (6 * (t * (c+1) + k))) % 64

def InBox (D : ℕ) (x : Pt) := x.1 ≤ (D : ℤ) ∧ right x
instance (D : ℕ) (x : Pt) : Decidable (InBox D x) := by unfold InBox; infer_instance

def Contains (B : Board) (r : Bool) : Prop :=
  ∀ x ∈ sample r, ∃ i : Fin 64, B.exc.testBit i.val = true ∧ B.p i.val = x
instance (B : Board) (r : Bool) : Decidable (Contains B r) := by unfold Contains; infer_instance

def Verified (B : Board) (a b c z : ℕ) : Prop :=
  B.cap = cap B.D ∧ 0 < B.D ∧ 1 < B.n ∧ B.p 0 = (↑B.D,0) ∧ B.p 1 = (0,↑B.D) ∧
  (B.exc = 0 ∨ B.D = 8 ∧ ∃ r, Contains B r) ∧
  ∀ t : Fin (2*a+1), ∀ k : Fin (c+1), InBox B.D (cell a b c t k) →
    addr c z t k < B.n ∧ B.p (addr c z t k) = cell a b c t k

instance (B : Board) (a b c z : ℕ) : Decidable (Verified B a b c z) := by
  unfold Verified; infer_instance

def OnGrid (D a b c : ℕ) (s : Finset Pt) :=
  ∀ p ∈ s, InBox D p ∧ ∃ t : Fin (2*a+1), ∃ k : Fin (c+1), p = cell a b c t k

def Works (D a b c : ℕ) :=
  ∀ s : Finset Pt, s.card ≤ cap D → ((D : ℤ),0) ∈ s → (0,(D : ℤ)) ∈ s →
    OnGrid D a b c s → (∀ p ∈ s, ∀ q ∈ s, proj p q ≤ D*D) →
      Single s ∨ Special D s

theorem fromBoard (B : Board) (a b c z : ℕ)
    (verified : Verified B a b c z) (clear : Rejects B) : Works B.D a b c := by
  obtain ⟨hcap,hD,hn,h0,h1,hexc,hcells⟩ := verified
  intro s hc hx hy grid compat
  by_contra fail
  have nons : ¬Single s := fun e => fail (.inl e)
  have witness (p) (hp : p ∈ s) :
      ∃ i, i < B.n ∧ B.p i = p ∧ (p = ((B.D : ℤ),0) → i=0) ∧
        (p = (0,(B.D : ℤ)) → i=1) := by
    by_cases e : p=((B.D : ℤ),0)
    · subst p
      refine ⟨0,by omega,h0,fun _ => rfl,?_⟩
      intro f
      have := congrArg Prod.fst f
      simp only at this
      omega
    by_cases f : p=(0,(B.D : ℤ))
    · subst p
      exact ⟨1,hn,h1,fun h => (e h).elim,fun _ => rfl⟩
    obtain ⟨hr,t,k,rfl⟩ := grid p hp
    obtain ⟨lt,eq⟩ := hcells t k hr
    exact ⟨_,lt,eq,fun h => (e h).elim,fun h => (f h).elim⟩
  choose! g hg using witness
  let I := s.image g
  have ing {p} (h : p ∈ s) : g p ∈ I := Finset.mem_image_of_mem _ h
  have eq {p} (hp : p ∈ s) : B.p (g p) = p := (hg p hp).2.1
  have pair_hit (h : Pt) {p q} (hp : p ∈ s) (hq : q ∈ s) :
      Hit (B.f h) (g p) (g q) ↔ Event h p q := by
    have inj : g p = g q ↔ p=q :=
      ⟨fun he => (eq hp).symm.trans ((congrArg B.p he).trans (eq hq)),congrArg g⟩
    simp only [Hit,Event,Board.f,eq hp,eq hq,inj]
  have hi : 0 ∈ I := by simpa only [(hg _ hx).2.2.1 rfl] using ing hx
  have hj : 1 ∈ I := by simpa only [(hg _ hy).2.2.2 rfl] using ing hy
  apply clear I _ hi hj
  constructor
  · intro i h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact (hg p hp).1
  · rw [hcap]
    exact Finset.card_image_le.trans hc
  · intro i h j k
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp k
    rw [eq hp,eq hq]
    exact compat _ hp _ hq
  · intro h nz i hI j hJ hit
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hJ
    by_contra miss
    apply nons
    refine ⟨h,nz,p,hp,q,hq,(pair_hit h hp hq).mp hit,?_⟩
    intro u hu v hv ev
    have same : pair (g u) (g v) = pair (g p) (g q) :=
      by_contradiction fun ne => miss ⟨_,ing hu,_,ing hv,ne,(pair_hit h hu hv).mpr ev⟩
    have lift {x y} (h1 : x ∈ s) (h2 : y ∈ s) (e : g x = g y) : y = x :=
      (eq h2).symm.trans ((congrArg B.p e.symm).trans (eq h1))
    rcases pair_eq same with ⟨e,f⟩|⟨e,f⟩
    · exact .inl ⟨lift hu hp e,lift hv hq f⟩
    · exact .inr ⟨lift hv hp f,lift hu hq e⟩
  · intro ne hold
    obtain ⟨hd,r,hr⟩ := hexc.resolve_left ne
    apply fail
    right
    refine ⟨hd,r,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
    · intro p hp
      obtain ⟨i,hbit,e⟩ := hr p hp
      obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp (hold _ hbit)
      rw [← hxe,eq hx] at e
      exact e ▸ hx
    · rw [sample_card]
      rwa [hd,show cap 8 = 12 by decide] at hc

end Gale
