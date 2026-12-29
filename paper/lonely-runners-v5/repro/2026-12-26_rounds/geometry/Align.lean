import General
namespace Gale
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- The Blanco–Criado–Santos diagram in the order of the dimension-ten example. -/
def S : Fin 12 → Pt := ![
  (0,2),(1,-3),(1,-2),(1,1),(1,2),(2,-3),(2,-2),(2,-1),
  (2,0),(2,1),(3,-2),(3,-1)]

theorem S_eq : rows S = standard := by decide +kernel
theorem S_ad : Admissible S 8 := by
  unfold Admissible
  rw [S_eq]
  refine ⟨?_,standard_clean,standard_max⟩
  intro i j; exact (show ∀ i j, S i = S j → i=j by decide +kernel) i j

theorem S_orbit {s : Fin 12 → Pt} (he : Equivalent (rows s) standard) :
    ∃ (x y : Pt) (e : Fin 12 ≃ Fin 12) (σ : Fin 12 → ℤ),
      det x y = 1 ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i, s (e i) = σ i • pull x y (S i) := by
  obtain ⟨x,y,h1,h2⟩ := he
  have mem (i) : S i ∈ standard := S_eq ▸ mem_rows S i
  have aux (i) : ∃ j, fixSign (s j) = fixSign (pull x y (S i)) := by
    have hm := mem_image_of_mem (fun p => fixSign (pull x y p)) (mem i)
    rw [← h2] at hm
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hm
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ⟨j,hz'⟩
  choose f hf using aux
  have inj : Function.Injective f := by
    intro i j h
    have eq := hf i
    rw [h,hf j] at eq
    have back (p) : raw x y (pull x y p) = p := by simp [raw_pull,h1]
    rcases fixSign_eq eq with e|e
    · have ee := congrArg (raw x y) e
      rw [back,back] at ee
      exact S_ad.1 ee.symm
    · have ee := congrArg (raw x y) e
      rw [raw_neg,back,back] at ee
      exact (standard_clean _ (mem i) (ee ▸ mem j)).elim
  let σ := fun i => if s (f i) = pull x y (S i) then (1 : ℤ) else -1
  refine ⟨x,y,Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,σ,h1,?_,?_⟩
  · intro i; unfold σ; split <;> simp
  intro i
  change s (f i) = σ i • _
  unfold σ
  split
  · rename_i h; simp [h]
  rename_i h
  simpa using (fixSign_eq (hf i)).resolve_left h

variable {d n : ℕ}

def signed (U : Fin n → Vec d) (e : Fin n ≃ Fin n) (σ : Fin n → ℤ)
    (i : Fin n) (j : Fin d) := σ i * U (e i) j

theorem signed_kernel {s : Fin 12 → Pt} {U : Fin 12 → Vec d} (k : Kernel U s)
    {x y : Pt} {e : Fin 12 ≃ Fin 12} {σ : Fin 12 → ℤ}
    (h1 : det x y = 1) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (h2 : ∀ i, s (e i) = σ i • pull x y (S i)) :
    Kernel (signed U e σ) S := by
  intro z
  let a := fun j => σ (e.symm j) * z (e.symm j)
  have tr : Dep (signed U e σ) z ↔ Dep U a := by
    have eq (j : Fin d) :
        ∑ i, z i * signed U e σ i j = ∑ i, a i * U i j := by
      apply Fintype.sum_equiv e
      intro i
      simp [signed,a]; ring
    simp only [Dep,eq]
  rw [tr,k]
  have rel (h : Pt) (i) : a (e i) = det h (s (e i)) ↔ z i = det (raw x y h) (S i) := by
    have g : det h (s (e i)) = σ i * det (raw x y h) (S i) := by
      rw [h2]; simp [det,raw,pull]; ring
    simp only [g,a,Equiv.symm_apply_apply]
    rcases hs i with hi|hi <;> simp [hi]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨raw x y h,fun i => (rel h i).mp (hh _)⟩
  rintro ⟨h,hh⟩
  refine ⟨pull x y h,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  apply (rel _ _).mpr
  simp [raw_pull,h1,hh]

theorem signed_fits {U : Fin n → Vec d} {e : Fin n ≃ Fin n} {σ : Fin n → ℤ}
    {W : Fin (d+1) → Vec d} {ρ : ℝ} (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (fit : Fits (signed U e σ) W ρ) : Fits U W ρ := by
  obtain ⟨t,ht⟩ := fit
  let b := fun i => if σ i = 1 then (0 : ℝ) else 1
  let r := ∑ i, b i • toR (U (e i))
  refine ⟨ρ • r + t,?_⟩
  intro p hp
  obtain ⟨q,⟨c,hc,rfl⟩,eq⟩ := ht p hp
  let a := fun j => b (e.symm j) + (σ (e.symm j) : ℝ) * c (e.symm j)
  refine ⟨_,⟨a,?_,rfl⟩,?_⟩
  · intro j
    have := hc (e.symm j)
    rcases hs (e.symm j) with h|h <;> norm_num [a,b,h] <;> constructor <;> linarith
  · rw [add_assoc,eq,← smul_add]
    congr 1
    unfold r
    rw [← sum_add_distrib]
    apply Fintype.sum_equiv e
    intro i
    funext j
    simp [a,toR,signed]; ring

end Gale
