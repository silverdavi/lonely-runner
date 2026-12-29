import Profile
import Family
open Filter Set Topology
noncomputable section
namespace FixedCore.Third

variable {r : ℕ} {R : ℕ → (Fin r → ℕ) → Prop} {J : Finset (Option (Fin r))}
    {a b d : Option (Fin r) → ℕ}

theorem powers_separated
    (inj : ∀ i ∈ J, ∀ j ∈ J, d i = d j → i=j)
    (positive : ∀ i ∈ J, 0 < b i)
    (e : ∀ n v, R n v → ∀ i ∈ J, vec v i = ((a i + b i*n^(d i) : ℕ) : ℝ)) :
    Separated R J d := by
  intro i hi ε he
  have zero : ∀ᶠ n : ℕ in atTop, ∀ v, R n v → vec v i ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn v hv
    rw [e n v hv i hi]
    have bp := positive i hi
    have np : 0 < n := hn
    positivity
  have small : ∀ᶠ n : ℕ in atTop, ∀ j ∈ J, j ≠ i → d j ≤ d i →
      ∀ v, R n v → |vec v j / vec v i| < ε := by
    apply (Filter.eventually_all_finset J).mpr
    intro j hj
    obtain ⟨N,hN⟩ := exists_nat_gt (((a j:ℝ)+b j)/ε)
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn' ne le v hv
    have lt : d j < d i := lt_of_le_of_ne le (fun h => ne (inj j hj i hi h))
    have hi' : n^(d j+1) ≤ n^(d i) := Nat.pow_le_pow_right hn' lt
    have high : n^(d j)*n ≤ a i+b i*n^(d i) := by
      rw [← pow_succ]
      have h := Nat.mul_le_mul_right (n^(d i)) (show 1 ≤ b i from positive i hi)
      rw [one_mul] at h
      omega
    have hh : (n:ℝ)^(d j)*n ≤ ((a i+b i*n^(d i) : ℕ) : ℝ) := by exact_mod_cast high
    have low : a j+b j*n^(d j) ≤ (a j+b j)*n^(d j) := by
      rw [add_mul]
      have p : 1 ≤ n^d j := Nat.one_le_pow _ _ hn'
      have l := Nat.mul_le_mul_left (a j) p
      omega
    have ll : ((a j+b j*n^(d j) : ℕ) : ℝ) ≤ ((a j:ℝ)+b j)*n^(d j) := by exact_mod_cast low
    have np : 0 < n := hn'
    have bp := positive i hi
    have bound : (a j:ℝ)+b j < n*ε :=
      (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hn : (N:ℝ) ≤ n))
    rw [e n v hv j hj,e n v hv i hi,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
    linarith only [ll,mul_le_mul_of_nonneg_left hh he.le,
      mul_lt_mul_of_pos_right bound (show (0:ℝ) < (n:ℝ)^d j by positivity)]
  filter_upwards [zero,small] with n h g v hv
  exact ⟨h v hv,fun j hj ne le => g j hj ne le v hv⟩

namespace Family
variable {s n W : ℕ}

def trio (s : ℕ) : Finset (Fin (s+4)) := {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩}
def aux (s : ℕ) : Finset (Fin (s+4)) := Finset.univ.filter fun i => 3 < i.val
theorem trio_spec (i : Fin (s+4)) : i ∈ trio s ↔ i.val < 3 := by
  simp only [trio,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
  omega
theorem trio_card (s : ℕ) : (trio s).card=3 := by
  have p : (⟨0,by omega⟩ : Fin (s+4)) ∉ ({⟨1,by omega⟩,⟨2,by omega⟩} : Finset _) := by
    simp [Fin.ext_iff]
  have q : (⟨1,by omega⟩ : Fin (s+4)) ∉ ({⟨2,by omega⟩} : Finset _) := by simp [Fin.ext_iff]
  rw [trio,Finset.card_insert_of_notMem p,Finset.card_insert_of_notMem q,Finset.card_singleton]
theorem aux_spec (i : Fin (s+4)) : i ∈ aux s ↔ 3 < i.val := by simp [aux]

def degree : Option (Fin (s+4)) → ℕ
  | none => 0
  | some i => if i.val=3 then s+1 else i.val-3

theorem degree_distinct :
    ∀ i ∈ outside (trio s), ∀ j ∈ outside (trio s), degree i=degree j → i=j := by
  intro i hi j hj eq
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have p : 3 ≤ j.val := le_of_not_gt (by simpa [outside,trio_spec] using hj)
      simp only [degree] at eq
      split at eq <;> omega
  | some i =>
    have p : 3 ≤ i.val := le_of_not_gt (by simpa [outside,trio_spec] using hi)
    cases j with
    | none =>
      simp only [degree] at eq
      split at eq <;> omega
    | some j =>
      have q : 3 ≤ j.val := le_of_not_gt (by simpa [outside,trio_spec] using hj)
      apply congrArg some
      simp only [degree] at eq
      split_ifs at eq <;> omega

def exponent (s W n : ℕ) := W*n^(s+1)
def extra (W : ℕ) (u : Fin (s+4) → ℕ) (p : ℕ) (i : Fin (s+4)) := u i+W*p^(i.val-3)
def screens (W : ℕ) (u : Fin (s+4) → ℕ) (p : ℕ) := (aux s).image (extra W u p)

def start (n : ℕ) (u : Fin (s+4) → ℕ) : Option (Fin (s+4)) → ℕ
  | none => 0
  | some i => if i.val=3 then edge n+5 else u i
def coef (n W : ℕ) : Option (Fin (s+4)) → ℕ
  | none => 1
  | some i => if i.val=3 then 2*(edge n+1)*W else W

def Track (n W : ℕ) (u : Fin (s+4) → ℕ) (p : ℕ) (v : Fin (s+4) → ℕ) :=
  ∀ i, 3 ≤ i.val → v i = if i.val=3 then fast n (exponent s W p) else extra W u p i

theorem track_separated {u : Fin (s+4) → ℕ} (wp : 0 < W)
    {R : ℕ → (Fin (s+4) → ℕ) → Prop} (h : ∀ p v, R p v → Track n W u p v) :
    Separated R (outside (trio s)) degree := by
  apply powers_separated (a:=start n u) (b:=coef n W) degree_distinct
  · rintro (_|i) hi
    · exact Nat.zero_lt_one
    · simp only [coef];split <;> positivity
  · rintro p v hv (_|i) hi
    · simp [vec,start,coef,degree]
    · have he : i ∉ trio s := by simpa [outside] using hi
      have hn : 3 ≤ i.val := le_of_not_gt (by rwa [← trio_spec])
      rw [vec,h p v hv _ hn]
      simp only [start,coef,degree]
      split <;> simp [extra,fast,exponent,mul_assoc]

end Family
end FixedCore.Third
