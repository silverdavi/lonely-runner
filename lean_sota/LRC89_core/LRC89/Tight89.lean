module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Shift
public import LonelyRunner.Criterion
public import LonelyRunner.LRC5
public import LonelyRunner.UpTo15.FlagNumerics

@[expose] public section

/-!
# Pure-Kernel Tight-Orbit Closure for `K = 8` (`P8`) and `K = 9` (`P9`)

Proves `tight_contra_P8` and `tight_contra_P9` (`0 sorry`, `0 axiom`, `0 native_decide`)
via `O(m * d)` block-shift cylinder masks in GMP `Nat` arithmetic:
* **`K = 8` (`N = 9 = 3^2`):** 2-stage `3`-adic covering on `3 * q` (`3^8 = 6,561` bits)
  followed by `9 * q` on the `2..8` surviving mod-`3` fibres, with primitivity closing the
  unique `3 ∣ x` fibre.
* **`K = 9` (`N = 10 = 2 · 5`):** mod-`2` covering on `2 * q` (`2^9 = 512` bits) + mod-`5`
  covering on `5 * q` (`125` prefixes × `5^6 = 15,625` bits) + finite CRT check on `10 * q`
  with primitivity and `HypH 9` weighted-shift closing `≤ 1` non-multiple of `2` or `5`.
-/

namespace LonelyRunner

namespace Tight89

/-! ## §1  `O(m * d)` Block-Shift Base-`d` Cylinder Masks & Soundness -/

def encodeTuple (d : ℕ) : {m : ℕ} → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, u => encodeTuple d (fun i : Fin m => u i.castSucc) + d ^ m * u (Fin.last m)

def encodeListVec (d m : ℕ) (l : List ℕ) : ℕ :=
  encodeTuple d (fun i : Fin m => l.getD i.val 0)

theorem encodeTuple_lt {d : ℕ} (hd : 0 < d) : ∀ {m : ℕ} (u : Fin m → ℕ),
    (∀ i, u i < d) → encodeTuple d u < d ^ m
  | 0, _, _ => by simp [encodeTuple]
  | m + 1, u, hu => by
    simp only [encodeTuple]
    have h1 := encodeTuple_lt hd (fun i : Fin m => u i.castSucc) (fun i => hu i.castSucc)
    have h2 : u (Fin.last m) + 1 ≤ d := hu (Fin.last m)
    calc encodeTuple d (fun i : Fin m => u i.castSucc) + d ^ m * u (Fin.last m)
        < d ^ m + d ^ m * u (Fin.last m) := Nat.add_lt_add_right h1 _
      _ = d ^ m * (u (Fin.last m) + 1) := by ring
      _ ≤ d ^ m * d := Nat.mul_le_mul_left _ h2
      _ = d ^ (m + 1) := by rw [pow_succ]

theorem encodeTuple_inj {d : ℕ} (hd : 0 < d) : ∀ {m : ℕ} {u₁ u₂ : Fin m → ℕ},
    (∀ i, u₁ i < d) → (∀ i, u₂ i < d) → encodeTuple d u₁ = encodeTuple d u₂ → u₁ = u₂
  | 0, u₁, u₂, _, _, _ => funext fun i => i.elim0
  | m + 1, u₁, u₂, hu₁, hu₂, heq => by
    simp only [encodeTuple] at heq
    set L := d ^ m
    have h1 := encodeTuple_lt hd (fun i : Fin m => u₁ i.castSucc) (fun i => hu₁ i.castSucc)
    have h2 := encodeTuple_lt hd (fun i : Fin m => u₂ i.castSucc) (fun i => hu₂ i.castSucc)
    have hlast : u₁ (Fin.last m) = u₂ (Fin.last m) := by
      change encodeTuple d (fun i : Fin m => u₁ i.castSucc) < L at h1
      change encodeTuple d (fun i : Fin m => u₂ i.castSucc) < L at h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : L * u₁ (Fin.last m) + L ≤ L * u₂ (Fin.last m) := by
          have := Nat.mul_le_mul_left L hlt; linarith
        omega
      · have hle : L * u₂ (Fin.last m) + L ≤ L * u₁ (Fin.last m) := by
          have := Nat.mul_le_mul_left L hgt; linarith
        omega
    have hinit_eq : encodeTuple d (fun i : Fin m => u₁ i.castSucc) =
        encodeTuple d (fun i : Fin m => u₂ i.castSucc) := by
      rw [hlast] at heq; omega
    have hinit := encodeTuple_inj hd (fun i => hu₁ i.castSucc) (fun i => hu₂ i.castSucc) hinit_eq
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congrFun hinit j
    · exact hlast

def blockMask (L v : ℕ) : ℕ :=
  ((1 <<< L) - 1) <<< (v * L)

def repMask : (k L mask : ℕ) → ℕ
  | 0, _, _ => 0
  | k + 1, L, mask => mask ||| (repMask k L mask <<< L)

def fastPat (d : ℕ) : (m a v : ℕ) → ℕ
  | 0, _, _ => 0
  | m + 1, a, v =>
    if a < m then repMask d (d ^ m) (fastPat d m a v)
    else if a == m then blockMask (d ^ m) v
    else 0

private theorem blockMask_lt {d L v : ℕ} (_hL : 0 < L) (hv : v < d) :
    blockMask L v < 2 ^ (d * L) := by
  unfold blockMask
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have h1 : 2 ^ L - 1 < 2 ^ L := Nat.sub_lt (by positivity) (by norm_num)
  calc (2 ^ L - 1) * 2 ^ (v * L)
      < 2 ^ L * 2 ^ (v * L) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ ((v + 1) * L) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (d * L) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L hv)

private theorem repMask_lt {L mask : ℕ} (hmask : mask < 2 ^ L) :
    ∀ k : ℕ, repMask k L mask < 2 ^ (k * L)
  | 0 => by simp [repMask]
  | k + 1 => by
    simp only [repMask]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    · rw [Nat.shiftLeft_eq]
      calc repMask k L mask * 2 ^ L
          < 2 ^ (k * L) * 2 ^ L := Nat.mul_lt_mul_of_pos_right (repMask_lt hmask k) (by positivity)
        _ = 2 ^ ((k + 1) * L) := by rw [← pow_add]; congr 1; ring

private theorem fastPat_lt {d : ℕ} (hd : 0 < d) :
    ∀ (m a v : ℕ), v < d → fastPat d m a v < 2 ^ (d ^ m)
  | 0, _, _, _ => by simp [fastPat]
  | m + 1, a, v, hv => by
    simp only [fastPat]
    have hL : 0 < d ^ m := Nat.pow_pos hd
    split_ifs with hlt heq
    · have ih := fastPat_lt hd m a v hv
      have hr := repMask_lt ih d
      rwa [show d * d ^ m = d ^ (m + 1) by rw [pow_succ']] at hr
    · have hb := blockMask_lt hL hv
      rwa [show d * d ^ m = d ^ (m + 1) by rw [pow_succ']] at hb
    · positivity

private theorem testBit_blockMask_eq {L v idx₀ uL : ℕ} (h₀ : idx₀ < L)
    (ht : Nat.testBit (blockMask L v) (idx₀ + L * uL) = true) : uL = v := by
  unfold blockMask at ht
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hge, hbit⟩ := ht
  have hv_le : v ≤ uL := by
    by_contra hlt
    have h1 : L * (uL + 1) ≤ v * L := by
      have : uL + 1 ≤ v := by omega
      nlinarith
    nlinarith
  have hsub_lt : idx₀ + L * uL - v * L < L := by
    by_contra hnot
    have hle : 2 ^ L ≤ 2 ^ (idx₀ + L * uL - v * L) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt2 : (1 <<< L) - 1 < 2 ^ (idx₀ + L * uL - v * L) := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num)) hle
    rw [Nat.testBit_lt_two_pow hlt2] at hbit
    exact Bool.false_ne_true hbit
  by_contra hne
  have hgt : v + 1 ≤ uL := by omega
  have hmul : v * L + L ≤ L * uL := by nlinarith
  omega

private theorem testBit_repMask {L mask idx₀ : ℕ} (h₀ : idx₀ < L) (hmask : mask < 2 ^ L) :
    ∀ (k uL : ℕ), Nat.testBit (repMask k L mask) (idx₀ + L * uL) = true →
      Nat.testBit mask idx₀ = true
  | 0, _, ht => by simp [repMask] at ht
  | k + 1, uL, ht => by
    simp only [repMask, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · by_cases hu0 : uL = 0
      · subst hu0; simpa using h1
      · exfalso
        have hge : L ≤ idx₀ + L * uL := by
          have : 1 ≤ uL := by omega
          nlinarith
        have hlt2 : mask < 2 ^ (idx₀ + L * uL) :=
          lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by norm_num) hge)
        rw [Nat.testBit_lt_two_pow hlt2] at h1
        exact Bool.false_ne_true h1
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hge, hbit⟩ := h2
      have hu_pos : 1 ≤ uL := by
        by_contra h0
        have : uL = 0 := by omega
        subst this; omega
      have hsub : idx₀ + L * uL - L = idx₀ + L * (uL - 1) := by
        have hmul : L * uL = L * (uL - 1) + L := by
          cases uL with
          | zero => omega
          | succ u' => simp [Nat.mul_succ]
        omega
      rw [hsub] at hbit
      exact testBit_repMask h₀ hmask k (uL - 1) hbit

theorem testBit_fastPat_eq {d : ℕ} (hd : 0 < d) :
    ∀ {m : ℕ} (u : Fin m → ℕ) (_hu : ∀ i, u i < d) (a : Fin m) (v : ℕ) (_hv : v < d),
      Nat.testBit (fastPat d m a.val v) (encodeTuple d u) = true → u a = v
  | 0, _, _, a, _, _, _ => a.elim0
  | m + 1, u, hu, a, v, hv, ht => by
    simp only [fastPat, encodeTuple] at ht
    have h₀ : encodeTuple d (fun i : Fin m => u i.castSucc) < d ^ m :=
      encodeTuple_lt hd _ (fun i => hu i.castSucc)
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a₀, rfl⟩ | rfl
    · have ha_lt : a₀.castSucc.val < m := a₀.isLt
      simp only [ha_lt, ↓reduceIte] at ht
      have hbit0 := testBit_repMask h₀ (fastPat_lt hd m a₀.val v hv) d (u (Fin.last m)) ht
      exact testBit_fastPat_eq hd (fun i : Fin m => u i.castSucc) (fun i => hu i.castSucc)
        a₀ v hv hbit0
    · have ha_nlt : ¬ (Fin.last m).val < m := by simp
      have ha_eq : ((Fin.last m).val == m) = true := by simp
      simp only [ha_nlt, ↓reduceIte, ha_eq] at ht
      exact testBit_blockMask_eq h₀ ht

def mkPatTable (d m : ℕ) : List (List ℕ) :=
  (List.range m).map fun a => (List.range d).map fun v => fastPat d m a v

def coordGoodMask (K G q d coord off step T : ℕ) (patRow : List ℕ) : ℕ :=
  (List.range d).foldl (fun acc v =>
    if Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T then acc
    else acc ||| patRow.getD v 0) 0

def killMaskG (K G q d m full coordStart step T : ℕ) (offset : List ℕ) (pats : List (List ℕ)) : ℕ :=
  (List.range m).foldl (fun acc a =>
    acc &&& coordGoodMask K G q d (coordStart + a) (offset.getD a 0) step T (pats.getD a [])) full

private theorem testBit_foldl_coordGood {K G q d m coord off step T idx : ℕ}
    (a : Fin m) :
    ∀ (l : List ℕ) (acc : ℕ),
      (∀ v ∈ l, v < d) →
      Nat.testBit (l.foldl (fun acc v =>
        if Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T then acc
        else acc ||| ((List.range d).map (fastPat d m a.val)).getD v 0) acc) idx = true →
      Nat.testBit acc idx = true ∨
        ∃ v < d, Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T = false ∧
          Nat.testBit (fastPat d m a.val v) idx = true
  | [], acc, _, ht => Or.inl ht
  | v :: vs, acc, hvs, ht => by
    simp only [List.foldl_cons] at ht
    have hv_lt : v < d := hvs v (List.mem_cons_self ..)
    rcases ih : testBit_foldl_coordGood a vs _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) ht with
      hacc | hfound
    · by_cases hb : Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T = true
      · simp only [hb, ↓reduceIte] at hacc
        exact Or.inl hacc
      · have hbf : Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T = false :=
          Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
        rcases hacc with h0 | h1
        · exact Or.inl h0
        · rw [List.getD_eq_getElem _ _ (by simp; exact hv_lt), List.getElem_map,
            List.getElem_range] at h1
          exact Or.inr ⟨v, hv_lt, hbf, h1⟩
    · exact Or.inr hfound

private theorem testBit_foldl_and_true {α : Type*} (f : α → ℕ) (idx : ℕ) :
    ∀ (l : List α) (acc : ℕ),
      Nat.testBit (l.foldl (fun acc a => acc &&& f a) acc) idx = true →
      Nat.testBit acc idx = true ∧ ∀ a ∈ l, Nat.testBit (f a) idx = true
  | [], acc, ht => ⟨ht, fun _ h => by simp at h⟩
  | a :: as, acc, ht => by
    simp only [List.foldl_cons] at ht
    obtain ⟨h1, h2⟩ := testBit_foldl_and_true f idx as (acc &&& f a) ht
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbs
    · exact h1.2
    · exact h2 b hbs

theorem isBad_false_of_testBit_killMaskG {K G q d m full coordStart step T : ℕ}
    (hd : 0 < d) (offset : List ℕ)
    {u : Fin m → ℕ} (hu : ∀ i, u i < d)
    (ht : Nat.testBit (killMaskG K G q d m full coordStart step T offset (mkPatTable d m))
      (encodeTuple d u) = true) :
    ∀ a : Fin m,
      Sieve567.isBad K G ((coordStart + a.val + 1) + q * (offset.getD a.val 0 + step * u a)) T =
        false := by
  unfold killMaskG at ht
  obtain ⟨_, hall⟩ := testBit_foldl_and_true _ (encodeTuple d u) (List.range m) full ht
  intro a
  have ha_mem : a.val ∈ List.range m := List.mem_range.mpr a.isLt
  have hca := hall a.val ha_mem
  have hpat : (mkPatTable d m).getD a.val [] = (List.range d).map (fastPat d m a.val) := by
    unfold mkPatTable
    have ha_len : a.val < ((List.range m).map fun a => (List.range d).map fun v => fastPat d m a v).length := by
      simp
    rw [List.getD_eq_getElem _ _ ha_len]
    simp
  rw [hpat] at hca
  unfold coordGoodMask at hca
  rcases testBit_foldl_coordGood a (List.range d) 0 (fun v hv => List.mem_range.mp hv) hca with
    h0 | ⟨v, hv_lt, hbf, hbit⟩
  · simp at h0
  · have hueq : u a = v := testBit_fastPat_eq hd u hu a v hv_lt hbit
    rwa [hueq]

private theorem testBit_foldl_or_true {α : Type*} (f : α → ℕ) (idx : ℕ) :
    ∀ (l : List α) (acc : ℕ),
      Nat.testBit (l.foldl (fun acc x => acc ||| f x) acc) idx = true →
      Nat.testBit acc idx = true ∨ ∃ x ∈ l, Nat.testBit (f x) idx = true
  | [], acc, ht => Or.inl ht
  | x :: xs, acc, ht => by
    simp only [List.foldl_cons] at ht
    rcases testBit_foldl_or_true f idx xs (acc ||| f x) ht with h1 | ⟨y, hy, hbit⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h0 | hx
      · exact Or.inl h0
      · exact Or.inr ⟨x, List.mem_cons_self .., hx⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hbit⟩

private theorem testBit_bit (r p : ℕ) :
    Nat.testBit (1 <<< r) p = true ↔ r = p := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

private theorem testBit_or_and_full {a b m idx : ℕ} (h : idx < m)
    (heq : ((a ||| b) &&& ((1 <<< m) - 1)) = (1 <<< m) - 1) :
    Nat.testBit a idx = true ∨ Nat.testBit b idx = true := by
  have hbit := congrArg (fun x => Nat.testBit x idx) heq
  rw [Nat.testBit_and] at hbit
  have hfull : Nat.testBit ((1 <<< m) - 1) idx = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact h
  rw [hfull, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  exact hbit

private theorem testBit_and_full {a m idx : ℕ} (h : idx < m)
    (heq : (a &&& ((1 <<< m) - 1)) = (1 <<< m) - 1) :
    Nat.testBit a idx = true := by
  have hbit := congrArg (fun x => Nat.testBit x idx) heq
  rw [Nat.testBit_and] at hbit
  have hfull : Nat.testBit ((1 <<< m) - 1) idx = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact h
  rwa [hfull, Bool.and_true] at hbit

/-! ## §2  Shared Tight-Orbit Lift Normalization & Primitivity / Weighted-Shift Lemma -/

theorem tight_lift_normalized {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift K q (fun i => (v i : ℤ))) :
    ∃ (x m : Fin K → ℤ),
      (∀ j : Fin K, x j = (j.val : ℤ) + 1 + (q : ℤ) * m j) ∧
      (∀ M : ℕ, 0 < M → WitnessFree K M x) ∧
      (∀ p : ℕ, p.Prime → p ∣ K + 1 → 2 * p ≤ K + 1 →
        (¬ ∀ j : Fin K, (p : ℤ) ∣ x j) ∧
        (∀ j₀ : Fin K, ¬ ∀ j : Fin K, j ≠ j₀ → (p : ℤ) ∣ x j)) := by
  obtain ⟨b, b', ε, σ, hbb', hε, hw⟩ := hlift
  have hcop : Nat.Coprime (K + 1) q := by
    refine ((Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hd => ?_)).symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨u0, v0, huv0⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  set b0 : ℤ := b' * (u0 * ((K + 1 : ℕ) : ℤ)) + 1 * (v0 * (q : ℤ))
  have hb0_q : b0 ≡ b' [ZMOD (q : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(b' - 1) * v0, ?_⟩
    dsimp only [b0]
    linear_combination -b' * huv0
  have hb0_N : b0 ≡ 1 [ZMOD ((K + 1 : ℕ) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(1 - b') * u0, ?_⟩
    dsimp only [b0]
    linear_combination -huv0
  let x : Fin K → ℤ := fun j => ε (σ.symm j) * (b0 * (v (σ.symm j) : ℤ))
  have hx_mod : ∀ j : Fin K, x j ≡ (j.val : ℤ) + 1 [ZMOD (q : ℤ)] := by
    intro j
    dsimp only [x]
    have h1 : b0 * (v (σ.symm j) : ℤ) ≡ b' * (b * (ε (σ.symm j) * (((σ (σ.symm j) : ℕ) : ℤ) + 1)))
        [ZMOD (q : ℤ)] := hb0_q.mul (hw (σ.symm j))
    rw [Equiv.apply_symm_apply] at h1
    have h2 := h1.mul_left (ε (σ.symm j))
    have hε2 : ε (σ.symm j) * ε (σ.symm j) = 1 := by
      rcases hε (σ.symm j) with h | h <;> rw [h] <;> norm_num
    have hrew : ε (σ.symm j) * (b' * (b * (ε (σ.symm j) * ((j.val : ℤ) + 1)))) =
        (b * b') * ((ε (σ.symm j) * ε (σ.symm j)) * ((j.val : ℤ) + 1)) := by ring
    rw [hrew, hε2, one_mul] at h2
    have h3 : (b * b') * ((j.val : ℤ) + 1) ≡ 1 * ((j.val : ℤ) + 1) [ZMOD (q : ℤ)] :=
      hbb'.mul_right _
    rw [one_mul] at h3
    exact h2.trans h3
  have hm_ex : ∀ j : Fin K, ∃ mj : ℤ, x j = (j.val : ℤ) + 1 + (q : ℤ) * mj := by
    intro j
    obtain ⟨mj, hmj⟩ := Int.modEq_iff_dvd.mp (hx_mod j).symm
    exact ⟨mj, by linarith⟩
  choose m hm using hm_ex
  have hWF : ∀ M : ℕ, 0 < M → WitnessFree K M x := by
    intro M _
    have h0 := ((witnessFree_of_counterexample v hv.2 M).smul b0).perm σ.symm
    exact h0.signs (fun j => ε (σ.symm j)) (fun j => hε (σ.symm j))
  refine ⟨x, m, hm, hWF, fun p hp hpN h2p => ?_⟩
  have hpZ_N : (p : ℤ) ∣ ((K + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpN
  have hb0_p : b0 ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.of_dvd hpZ_N hb0_N
  have hnb0_p : ¬ (p : ℤ) ∣ b0 := by
    intro hd
    have h1 : (0 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := (Int.modEq_zero_iff_dvd.mpr hd).symm.trans hb0_p
    have hp1 : (p : ℤ) ∣ 1 := by simpa using h1.symm.dvd
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
    exact hp.not_dvd_one this
  have hvp_iff : ∀ i : Fin K, (p : ℤ) ∣ x (σ i) → p ∣ v i := by
    intro i h1
    dsimp only [x] at h1
    rw [Equiv.symm_apply_apply] at h1
    have hεu : IsUnit (ε i) := by rcases hε i with h | h <;> rw [h] <;> simp
    have h2 : (p : ℤ) ∣ b0 * (v i : ℤ) := hεu.dvd_mul_left.mp h1
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h3 | h3
    · exact absurd h3 hnb0_p
    · exact Int.natCast_dvd_natCast.mp h3
  refine ⟨?_, ?_⟩
  · intro hall
    have := hprim p (fun i => hvp_iff i (hall (σ i)))
    exact hp.ne_one this
  · intro j₀ hall
    have hcost := sum_cost_ge_of_counterexample H hv hprim hp.two_le
    have hc1 : ∀ i ∈ Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i), cost K p (v i) = 1 := by
      intro i hi
      have hnd : ¬ p ∣ v i := (Finset.mem_filter.mp hi).2
      have hg : Nat.gcd (v i) p = 1 := (hp.coprime_iff_not_dvd.mpr hnd).symm
      unfold cost ceilDiv
      rw [hg, one_mul, mul_one]
      have hp2 := hp.two_le
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hsum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i), cost K p (v i) =
          (Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i)).card := by
      rw [Finset.sum_congr rfl hc1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_eq] at hcost
    have hsub : Finset.univ.filter (fun i : Fin K => ¬ p ∣ v i) ⊆ {σ.symm j₀} := by
      intro i hi
      rw [Finset.mem_singleton]
      by_contra hne
      have hj : σ i ≠ j₀ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      exact (Finset.mem_filter.mp hi).2 (hvp_iff i (hall (σ i) hj))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    have hp2 := hp.two_le
    omega

/-! ## §3  `K = 8` (`N = 9 = 3^2`) Two-Stage `3`-Adic Checker & Soundness -/

def checkTight8Prime (q : ℕ) (div3Vec : List ℕ) (ts3 : List ℕ)
    (lifts : List (List ℕ × List ℕ)) : Bool :=
  let full := (1 <<< 6561) - 1
  let pats := mkPatTable 3 8
  let div3Ok := (div3Vec.length == 8) &&
    (List.range 8).all (fun a =>
      let v := div3Vec.getD a 0
      (v < 3) && (((a + 1) + q * v) % 3 == 0))
  let cov3 := ts3.foldl (fun acc T =>
    acc ||| killMaskG 8 (3 * q) q 3 8 full 0 1 T [0, 0, 0, 0, 0, 0, 0, 0] pats) 0
  let liftMask := lifts.foldl (fun acc (m3, _) => acc ||| (1 <<< encodeListVec 3 8 m3))
    (1 <<< encodeListVec 3 8 div3Vec)
  let stage1Ok := ((cov3 ||| liftMask) &&& full) == full
  let stage2Ok := lifts.all fun (m3, ts9) =>
    (m3.length == 8) && (m3.all (· < 3)) &&
    (((ts9.foldl (fun acc T =>
      acc ||| killMaskG 8 (9 * q) q 3 8 full 0 3 T m3 pats) 0) &&& full) == full)
  div3Ok && stage1Ok && stage2Ok

theorem tight8_contra_of_check {q : ℕ} (hq : q.Prime) (hqK : 9 < q) (H8 : HypH 8)
    {div3Vec ts3 : List ℕ} {lifts : List (List ℕ × List ℕ)}
    (hchk : checkTight8Prime q div3Vec ts3 lifts = true)
    {v : Fin 8 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 8 q (fun i => (v i : ℤ))) : False := by
  obtain ⟨x, m, hm, hWF, hpProp⟩ := tight_lift_normalized hq hqK H8 hv hprim hlift
  obtain ⟨hndiv3, _⟩ := hpProp 3 Nat.prime_three (by decide) (by decide)
  unfold checkTight8Prime at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hdivLen, hdivAll⟩, hstage1⟩, hstage2⟩ := hchk
  let m3 : Fin 8 → ℕ := fun j => (m j % 3).toNat
  let u3 : Fin 8 → ℕ := fun j => ((m j / 3) % 3).toNat
  have hm3_lt : ∀ j, m3 j < 3 := fun j => by
    have h0 : 0 ≤ m j % 3 := Int.emod_nonneg _ (by norm_num)
    have h1 : m j % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    dsimp [m3]; omega
  have hu3_lt : ∀ j, u3 j < 3 := fun j => by
    have h0 : 0 ≤ (m j / 3) % 3 := Int.emod_nonneg _ (by norm_num)
    have h1 : (m j / 3) % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    dsimp [u3]; omega
  have hx_mod3q : ∀ j : Fin 8, x j ≡ (((j.val + 1) + q * m3 j : ℕ) : ℤ) [ZMOD ((3 * q : ℕ) : ℤ)] := by
    intro j
    rw [hm j]
    have hm_m3 : m j ≡ (m3 j : ℤ) [ZMOD 3] := by
      show m j % 3 = (m3 j : ℤ) % 3
      have h0 : 0 ≤ m j % 3 := Int.emod_nonneg _ (by norm_num)
      dsimp [m3]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm_m3
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast; linear_combination (q : ℤ) * hk
  have hx_mod9q : ∀ j : Fin 8,
      x j ≡ (((j.val + 1) + q * (m3 j + 3 * u3 j) : ℕ) : ℤ) [ZMOD ((9 * q : ℕ) : ℤ)] := by
    intro j
    rw [hm j]
    have hm_m9 : m j ≡ ((m3 j + 3 * u3 j : ℕ) : ℤ) [ZMOD 9] := by
      have h0 : 0 ≤ m j % 3 := Int.emod_nonneg _ (by norm_num)
      have h1 : 0 ≤ (m j / 3) % 3 := Int.emod_nonneg _ (by norm_num)
      have hc1 : (m3 j : ℤ) = m j % 3 := Int.toNat_of_nonneg h0
      have hc2 : (u3 j : ℤ) = (m j / 3) % 3 := Int.toNat_of_nonneg h1
      have hdiv1 : m j = 3 * (m j / 3) + m j % 3 := (Int.mul_ediv_add_emod (m j) 3).symm
      have hdiv2 : m j / 3 = 3 * ((m j / 3) / 3) + (m j / 3) % 3 :=
        (Int.mul_ediv_add_emod (m j / 3) 3).symm
      refine Int.modEq_iff_dvd.mpr ⟨-((m j / 3) / 3), ?_⟩
      push_cast; linarith
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm_m9
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast at hk ⊢; linear_combination (q : ℤ) * hk
  set idx3 := encodeTuple 3 m3
  have hidx3_lt : idx3 < 6561 := by simpa using encodeTuple_lt (by norm_num) m3 hm3_lt
  have hbit1 := testBit_or_and_full hidx3_lt hstage1
  rcases hbit1 with hcov3 | hlift3
  · rcases testBit_foldl_or_true _ idx3 ts3 0 hcov3 with h0 | ⟨T, _, hT⟩
    · simp at h0
    · have hgood := isBad_false_of_testBit_killMaskG (by norm_num) [0, 0, 0, 0, 0, 0, 0, 0] hm3_lt hT
      obtain ⟨j, hj⟩ := hWF (3 * q) (by omega) (T : ℤ)
      have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod3q j) hj
      have hgj := hgood j
      have hget0 : ([0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD j.val 0 = 0 := by
        fin_cases j <;> rfl
      simp only [Nat.zero_add, hget0, Nat.one_mul] at hgj
      rw [hgj] at hb
      exact Bool.false_ne_true hb
  · rcases testBit_foldl_or_true _ idx3 lifts (1 <<< encodeListVec 3 8 div3Vec) hlift3 with
      hdivBit | ⟨⟨m3L, ts9⟩, hmem, hbitL⟩
    · rw [testBit_bit] at hdivBit
      have hm3_eq : m3 = fun j : Fin 8 => div3Vec.getD j.val 0 :=
        encodeTuple_inj (by norm_num) hm3_lt (fun j => (hdivAll j.val j.isLt).1) hdivBit.symm
      apply hndiv3
      intro j
      have hmod0 : ((j.val + 1) + q * m3 j) % 3 = 0 := by
        rw [congrFun hm3_eq j]; exact (hdivAll j.val j.isLt).2
      have h3_3q : (3 : ℤ) ∣ ((3 * q : ℕ) : ℤ) := ⟨q, by push_cast; ring⟩
      have hx3 : x j ≡ (((j.val + 1) + q * m3 j : ℕ) : ℤ) [ZMOD 3] :=
        Int.ModEq.of_dvd h3_3q (hx_mod3q j)
      have hr3 : (3 : ℤ) ∣ (((j.val + 1) + q * m3 j : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hmod0)
      exact Int.modEq_zero_iff_dvd.mp (hx3.trans (Int.modEq_zero_iff_dvd.mpr hr3))
    · rw [testBit_bit] at hbitL
      obtain ⟨⟨hm3Len, hm3Lt⟩, hcov9⟩ := hstage2 (m3L, ts9) hmem
      have hm3L_lt_fin : ∀ j : Fin 8, m3L.getD j.val 0 < 3 := by
        intro j
        have hj : j.val < m3L.length := by rw [hm3Len]; exact j.isLt
        rw [List.getD_eq_getElem _ _ hj]
        exact hm3Lt _ (List.getElem_mem hj)
      have hm3_eq : m3 = fun j : Fin 8 => m3L.getD j.val 0 :=
        encodeTuple_inj (by norm_num) hm3_lt hm3L_lt_fin hbitL.symm
      set idx9 := encodeTuple 3 u3
      have hidx9_lt : idx9 < 6561 := by simpa using encodeTuple_lt (by norm_num) u3 hu3_lt
      have hbit9 := testBit_and_full hidx9_lt hcov9
      rcases testBit_foldl_or_true _ idx9 ts9 0 hbit9 with h0 | ⟨T, _, hT⟩
      · simp at h0
      · have hgood := isBad_false_of_testBit_killMaskG (by norm_num) m3L hu3_lt hT
        obtain ⟨j, hj⟩ := hWF (9 * q) (by omega) (T : ℤ)
        have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod9q j) hj
        have hgj := hgood j
        simp only [Nat.zero_add, ← congrFun hm3_eq j] at hgj
        rw [hgj] at hb
        exact Bool.false_ne_true hb

/-! ## §4  `K = 9` (`N = 10 = 2 · 5`) Mod-`2` × Mod-`5` CRT Checker & Soundness -/

def prefix125Mask (q T : ℕ) : ℕ :=
  let G5 := 5 * q
  (List.range 125).foldl (fun acc p =>
    let u0 := p % 5
    let u1 := (p / 5) % 5
    let u2 := p / 25
    if !Sieve567.isBad 9 G5 (1 + q * u0) T &&
       !Sieve567.isBad 9 G5 (2 + q * u1) T &&
       !Sieve567.isBad 9 G5 (3 + q * u2) T then
      acc ||| (1 <<< p)
    else acc) 0

def checkCRTList (q : ℕ) : List (List ℕ × List ℕ) → List ℕ → Bool
  | [], [] => true
  | (m2, m5) :: rest, T10 :: ts =>
    let m10 : List ℕ := (List.range 9).map fun a => (5 * m2.getD a 0 + 6 * m5.getD a 0) % 10
    let ok :=
      if T10 == 0 then
        let nd2 := ((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 2 != 0).length
        let nd5 := ((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 5 != 0).length
        decide (nd2 ≤ 1) || decide (nd5 ≤ 1)
      else
        (List.range 9).all fun a => !Sieve567.isBad 9 (10 * q) ((a + 1) + q * m10.getD a 0) T10
    ok && checkCRTList q rest ts
  | _, _ => false

def checkTight9Prime (q : ℕ) (ts2 : List ℕ) (surv2 : List (List ℕ))
    (ts5 : List ℕ) (surv5 : List (List ℕ)) (crtWits : List ℕ) : Bool :=
  let full2 := (1 <<< 512) - 1
  let pats2 := mkPatTable 2 9
  let cov2 := ts2.foldl (fun acc T =>
    acc ||| killMaskG 9 (2 * q) q 2 9 full2 0 1 T [0, 0, 0, 0, 0, 0, 0, 0, 0] pats2) 0
  let s2Mask := surv2.foldl (fun acc m2 => acc ||| (1 <<< encodeListVec 2 9 m2)) 0
  let ok2 := (((cov2 ||| s2Mask) &&& full2) == full2) &&
    surv2.all (fun m2 => (m2.length == 9) && m2.all (· < 2))
  let full6 := (1 <<< 15625) - 1
  let pats6 := mkPatTable 5 6
  let tPairs : List (ℕ × ℕ) := ts5.map fun T =>
    (prefix125Mask q T, killMaskG 9 (5 * q) q 5 6 full6 3 1 T [0, 0, 0, 0, 0, 0] pats6)
  let ok5 := surv5.all (fun m5 => (m5.length == 9) && m5.all (· < 5)) &&
    (List.range 125).all fun p =>
      let covP := tPairs.foldl (fun acc (m125, km6) =>
        if Nat.testBit m125 p then acc ||| km6 else acc) 0
      let s5P := surv5.foldl (fun acc m5 =>
        if m5.getD 0 0 + 5 * m5.getD 1 0 + 25 * m5.getD 2 0 == p then
          acc ||| (1 <<< encodeTuple 5 (fun i : Fin 6 => m5.getD (i.val + 3) 0))
        else acc) 0
      ((covP ||| s5P) &&& full6) == full6
  let pairs := surv2.flatMap fun m2 => surv5.map fun m5 => (m2, m5)
  ok2 && ok5 && checkCRTList q pairs crtWits

private theorem testBit_prefix125Mask {q T p : ℕ}
    (ht : Nat.testBit (prefix125Mask q T) p = true) :
    Sieve567.isBad 9 (5 * q) (1 + q * (p % 5)) T = false ∧
    Sieve567.isBad 9 (5 * q) (2 + q * ((p / 5) % 5)) T = false ∧
    Sieve567.isBad 9 (5 * q) (3 + q * (p / 25)) T = false := by
  unfold prefix125Mask at ht
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      Nat.testBit (l.foldl (fun acc r =>
        if !Sieve567.isBad 9 (5 * q) (1 + q * (r % 5)) T &&
           !Sieve567.isBad 9 (5 * q) (2 + q * ((r / 5) % 5)) T &&
           !Sieve567.isBad 9 (5 * q) (3 + q * (r / 25)) T then
          acc ||| (1 <<< r)
        else acc) acc) p = true →
      Nat.testBit acc p = true ∨
        (Sieve567.isBad 9 (5 * q) (1 + q * (p % 5)) T = false ∧
         Sieve567.isBad 9 (5 * q) (2 + q * ((p / 5) % 5)) T = false ∧
         Sieve567.isBad 9 (5 * q) (3 + q * (p / 25)) T = false) := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons r rs ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with hacc | hok
      · by_cases hc : (!Sieve567.isBad 9 (5 * q) (1 + q * (r % 5)) T &&
            !Sieve567.isBad 9 (5 * q) (2 + q * ((r / 5) % 5)) T &&
            !Sieve567.isBad 9 (5 * q) (3 + q * (r / 25)) T) = true
        · simp only [hc, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_bit] at hacc
          rcases hacc with h0 | rfl
          · exact Or.inl h0
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact Or.inr ⟨hc.1.1, hc.1.2, hc.2⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hacc
          exact Or.inl hacc
      · exact Or.inr hok
  rcases haux (List.range 125) 0 ht with h0 | hok
  · simp at h0
  · exact hok

private theorem checkCRTList_mem {q : ℕ} :
    ∀ (pairs : List (List ℕ × List ℕ)) (wits : List ℕ),
      checkCRTList q pairs wits = true →
      ∀ pr ∈ pairs, ∃ T10 : ℕ,
        let m10 : List ℕ := (List.range 9).map fun a => (5 * pr.1.getD a 0 + 6 * pr.2.getD a 0) % 10
        if T10 == 0 then
          (((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 2 != 0).length ≤ 1) ∨
          (((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 5 != 0).length ≤ 1)
        else
          ∀ a < 9, Sieve567.isBad 9 (10 * q) ((a + 1) + q * m10.getD a 0) T10 = false
  | [], [], _, _, hmem => by simp at hmem
  | [], _ :: _, h, _, _ => by simp [checkCRTList] at h
  | _ :: _, [], h, _, _ => by simp [checkCRTList] at h
  | (m2, m5) :: rest, T10 :: ts, h, pr, hmem => by
    simp only [checkCRTList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hrest
    · refine ⟨T10, ?_⟩
      dsimp only
      by_cases hT0 : T10 == 0
      · simp only [hT0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        exact h.1
      · simp only [hT0, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range,
          Bool.not_eq_true'] at h ⊢
        exact h.1
    · exact checkCRTList_mem rest ts h.2 pr hrest

private theorem filter_range_len_le_one_contra {n : ℕ} {P : ℕ → Bool}
    (hlen : ((List.range n).filter P).length ≤ 1)
    (hnot0 : ¬ ∀ j : Fin n, P j.val = false)
    (hnot1 : ∀ j₀ : Fin n, ¬ ∀ j : Fin n, j ≠ j₀ → P j.val = false) : False := by
  have hex : ∃ j₀ : Fin n, P j₀.val = true := by
    by_contra hall
    push Not at hall
    exact hnot0 fun j => Bool.eq_false_iff.mpr (hall j)
  obtain ⟨j₀, hj₀⟩ := hex
  have hex2 : ∃ j₁ : Fin n, j₁ ≠ j₀ ∧ P j₁.val = true := by
    by_contra hall
    push Not at hall
    exact hnot1 j₀ fun j hj => Bool.eq_false_iff.mpr (hall j hj)
  obtain ⟨j₁, hne, hj₁⟩ := hex2
  have hnodup : ((List.range n).filter P).Nodup := List.nodup_range.filter P
  have hm0 : j₀.val ∈ (List.range n).filter P :=
    List.mem_filter.mpr ⟨List.mem_range.mpr j₀.isLt, hj₀⟩
  have hm1 : j₁.val ∈ (List.range n).filter P :=
    List.mem_filter.mpr ⟨List.mem_range.mpr j₁.isLt, hj₁⟩
  have hval_ne : j₁.val ≠ j₀.val := fun h => hne (Fin.ext h)
  rcases hL : (List.range n).filter P with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · rw [hL] at hm0; simp at hm0
  · rw [hL] at hm0 hm1
    simp only [List.mem_singleton] at hm0 hm1
    exact hval_ne (hm1.trans hm0.symm)
  · rw [hL] at hlen
    simp only [List.length_cons] at hlen
    omega

theorem tight9_contra_of_check {q : ℕ} (hq : q.Prime) (hqK : 10 < q) (H9 : HypH 9)
    {ts2 : List ℕ} {surv2 : List (List ℕ)} {ts5 : List ℕ} {surv5 : List (List ℕ)}
    {crtWits : List ℕ}
    (hchk : checkTight9Prime q ts2 surv2 ts5 surv5 crtWits = true)
    {v : Fin 9 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 9 q (fun i => (v i : ℤ))) : False := by
  obtain ⟨x, m, hm, hWF, hpProp⟩ := tight_lift_normalized hq hqK H9 hv hprim hlift
  obtain ⟨hndiv2, hndiv2_1⟩ := hpProp 2 Nat.prime_two (by decide) (by decide)
  obtain ⟨hndiv5, hndiv5_1⟩ := hpProp 5 (by decide) (by decide) (by decide)
  unfold checkTight9Prime at hchk
  obtain ⟨hchk12, hcrt⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hok2, hok5⟩ := Bool.and_eq_true_iff.mp hchk12
  obtain ⟨hcov2_b, hsurv2_b⟩ := Bool.and_eq_true_iff.mp hok2
  have hcov2_eq := beq_iff_eq.mp hcov2_b
  have hsurv2_wf : ∀ m2L ∈ surv2, m2L.length = 9 ∧ ∀ v ∈ m2L, v < 2 := by
    simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using hsurv2_b
  obtain ⟨hsurv5_b, hcov5_b⟩ := Bool.and_eq_true_iff.mp hok5
  have hsurv5_wf : ∀ m5L ∈ surv5, m5L.length = 9 ∧ ∀ v ∈ m5L, v < 5 := by
    simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using hsurv5_b
  have hcov5_all : ∀ p < 125,
      (((ts5.map fun T =>
          (prefix125Mask q T,
            killMaskG 9 (5 * q) q 5 6 ((1 <<< 15625) - 1) 3 1 T [0, 0, 0, 0, 0, 0]
              (mkPatTable 5 6))).foldl
          (fun acc (m125, km6) => if Nat.testBit m125 p then acc ||| km6 else acc) 0 |||
        surv5.foldl (fun acc m5 =>
          if m5.getD 0 0 + 5 * m5.getD 1 0 + 25 * m5.getD 2 0 == p then
            acc ||| (1 <<< encodeTuple 5 (fun i : Fin 6 => m5.getD (i.val + 3) 0))
          else acc) 0) &&& ((1 <<< 15625) - 1)) = (1 <<< 15625) - 1 := by
    intro p hp
    have hall := List.all_eq_true.mp hcov5_b p (List.mem_range.mpr hp)
    exact beq_iff_eq.mp hall
  let m10 : Fin 9 → ℕ := fun j => (m j % 10).toNat
  have hm10_lt : ∀ j, m10 j < 10 := fun j => by
    have h0 : 0 ≤ m j % 10 := Int.emod_nonneg _ (by norm_num)
    have h1 : m j % 10 < 10 := Int.emod_lt_of_pos _ (by norm_num)
    dsimp [m10]; omega
  let m2 : Fin 9 → ℕ := fun j => m10 j % 2
  let m5 : Fin 9 → ℕ := fun j => m10 j % 5
  have hm2_lt : ∀ j, m2 j < 2 := fun j => Nat.mod_lt _ (by norm_num)
  have hm5_lt : ∀ j, m5 j < 5 := fun j => Nat.mod_lt _ (by norm_num)
  have hx_mod10q : ∀ j : Fin 9,
      x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD ((10 * q : ℕ) : ℤ)] := by
    intro j
    rw [hm j]
    have hm_m10 : m j ≡ (m10 j : ℤ) [ZMOD 10] := by
      show m j % 10 = (m10 j : ℤ) % 10
      have h0 : 0 ≤ m j % 10 := Int.emod_nonneg _ (by norm_num)
      dsimp [m10]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm_m10
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast; linear_combination (q : ℤ) * hk
  have hx_mod2q : ∀ j : Fin 9,
      x j ≡ (((j.val + 1) + q * m2 j : ℕ) : ℤ) [ZMOD ((2 * q : ℕ) : ℤ)] := by
    intro j
    have h1 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD ((2 * q : ℕ) : ℤ)] :=
      Int.ModEq.of_dvd ⟨5, by push_cast; ring⟩ (hx_mod10q j)
    set k2 : ℕ := m10 j / 2
    have hdiv : (m10 j : ℤ) = 2 * (k2 : ℤ) + (m2 j : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (m10 j) 2).symm
    refine h1.trans (Int.modEq_iff_dvd.mpr ⟨-(k2 : ℤ), ?_⟩)
    push_cast; linear_combination -(q : ℤ) * hdiv
  have hx_mod5q : ∀ j : Fin 9,
      x j ≡ (((j.val + 1) + q * m5 j : ℕ) : ℤ) [ZMOD ((5 * q : ℕ) : ℤ)] := by
    intro j
    have h1 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD ((5 * q : ℕ) : ℤ)] :=
      Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ (hx_mod10q j)
    set k5 : ℕ := m10 j / 5
    have hdiv : (m10 j : ℤ) = 5 * (k5 : ℤ) + (m5 j : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (m10 j) 5).symm
    refine h1.trans (Int.modEq_iff_dvd.mpr ⟨-(k5 : ℤ), ?_⟩)
    push_cast; linear_combination -(q : ℤ) * hdiv
  -- Step 1: `m2` matches some `m2L ∈ surv2`:
  set idx2 := encodeTuple 2 m2
  have hidx2_lt : idx2 < 512 := by simpa using encodeTuple_lt (by norm_num) m2 hm2_lt
  have hbit2 := testBit_or_and_full hidx2_lt hcov2_eq
  have hex_m2 : ∃ m2L ∈ surv2, ∀ j : Fin 9, m2 j = m2L.getD j.val 0 := by
    rcases hbit2 with hcov2 | hs2
    · exfalso
      rcases testBit_foldl_or_true _ idx2 ts2 0 hcov2 with h0 | ⟨T, _, hT⟩
      · simp at h0
      · have hgood := isBad_false_of_testBit_killMaskG (by norm_num)
          [0, 0, 0, 0, 0, 0, 0, 0, 0] hm2_lt hT
        obtain ⟨j, hj⟩ := hWF (2 * q) (by omega) (T : ℤ)
        have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod2q j) hj
        have hgj := hgood j
        have hget0 : ([0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD j.val 0 = 0 := by
          fin_cases j <;> rfl
        simp only [Nat.zero_add, hget0, Nat.one_mul] at hgj
        rw [hgj] at hb
        exact Bool.false_ne_true hb
    · rcases testBit_foldl_or_true _ idx2 surv2 0 hs2 with h0 | ⟨m2L, hm2_mem, hbitL⟩
      · simp at h0
      · rw [testBit_bit] at hbitL
        obtain ⟨hlen2, hlt2⟩ := hsurv2_wf m2L hm2_mem
        have hm2L_lt : ∀ j : Fin 9, m2L.getD j.val 0 < 2 := fun j => by
          have hj : j.val < m2L.length := by rw [hlen2]; exact j.isLt
          rw [List.getD_eq_getElem _ _ hj]; exact hlt2 _ (List.getElem_mem hj)
        have heq := encodeTuple_inj (by norm_num) hm2_lt hm2L_lt hbitL.symm
        exact ⟨m2L, hm2_mem, fun j => congrFun heq j⟩
  obtain ⟨m2L, hm2_mem, hm2_eq⟩ := hex_m2
  -- Step 2: `m5` matches some `m5L ∈ surv5`:
  set p0 := m5 0 + 5 * m5 1 + 25 * m5 2
  have hp0_lt : p0 < 125 := by
    have := hm5_lt 0; have := hm5_lt 1; have := hm5_lt 2; dsimp [p0]; omega
  let m5Tail : Fin 6 → ℕ := fun i => m5 ⟨i.val + 3, by omega⟩
  have hm5Tail_lt : ∀ i, m5Tail i < 5 := fun i => hm5_lt _
  set idx6 := encodeTuple 5 m5Tail
  have hidx6_lt : idx6 < 15625 := by simpa using encodeTuple_lt (by norm_num) m5Tail hm5Tail_lt
  have hbit5 := testBit_or_and_full hidx6_lt (hcov5_all p0 hp0_lt)
  have hex_m5 : ∃ m5L ∈ surv5, ∀ j : Fin 9, m5 j = m5L.getD j.val 0 := by
    rcases hbit5 with hcov5 | hs5
    · exfalso
      have hfold_cov : ∀ (l : List ℕ) (acc : ℕ),
          Nat.testBit ((l.map fun T =>
            (prefix125Mask q T,
              killMaskG 9 (5 * q) q 5 6 ((1 <<< 15625) - 1) 3 1 T [0, 0, 0, 0, 0, 0]
                (mkPatTable 5 6))).foldl
            (fun acc (m125, km6) => if Nat.testBit m125 p0 then acc ||| km6 else acc) acc)
            idx6 = true →
          Nat.testBit acc idx6 = true ∨
            ∃ T ∈ l, Nat.testBit (prefix125Mask q T) p0 = true ∧
              Nat.testBit (killMaskG 9 (5 * q) q 5 6 ((1 <<< 15625) - 1) 3 1 T [0, 0, 0, 0, 0, 0]
                (mkPatTable 5 6)) idx6 = true := by
        intro l
        induction l with
        | nil => intro acc h; exact Or.inl h
        | cons T ts ih =>
          intro acc h
          simp only [List.map_cons, List.foldl_cons] at h
          rcases ih _ h with hacc | ⟨T', hT', h1, h2⟩
          · by_cases htb : Nat.testBit (prefix125Mask q T) p0 = true
            · simp only [htb, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
              rcases hacc with h0 | hk
              · exact Or.inl h0
              · exact Or.inr ⟨T, List.mem_cons_self .., htb, hk⟩
            · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hacc
              exact Or.inl hacc
          · exact Or.inr ⟨T', List.mem_cons_of_mem _ hT', h1, h2⟩
      rcases hfold_cov ts5 0 hcov5 with h0 | ⟨T, _, hp_ok, hk_ok⟩
      · simp at h0
      · obtain ⟨hg0, hg1, hg2⟩ := testBit_prefix125Mask hp_ok
        have hgood6 := isBad_false_of_testBit_killMaskG (by norm_num)
          [0, 0, 0, 0, 0, 0] hm5Tail_lt hk_ok
        obtain ⟨j, hj⟩ := hWF (5 * q) (by omega) (T : ℤ)
        have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod5q j) hj
        have hp0_0 : p0 % 5 = m5 0 := by have := hm5_lt 0; dsimp [p0]; omega
        have hp0_1 : (p0 / 5) % 5 = m5 1 := by
          have := hm5_lt 0; have := hm5_lt 1; dsimp [p0]; omega
        have hp0_2 : p0 / 25 = m5 2 := by
          have := hm5_lt 0; have := hm5_lt 1; have := hm5_lt 2; dsimp [p0]; omega
        rw [hp0_0] at hg0; rw [hp0_1] at hg1; rw [hp0_2] at hg2
        by_cases hj3 : j.val < 3
        · rcases j with ⟨_ | _ | _ | j', hjlt⟩
          · change Sieve567.isBad 9 (5 * q) (1 + q * m5 0) T = true at hb
            rw [hg0] at hb; exact Bool.false_ne_true hb
          · change Sieve567.isBad 9 (5 * q) (2 + q * m5 1) T = true at hb
            rw [hg1] at hb; exact Bool.false_ne_true hb
          · change Sieve567.isBad 9 (5 * q) (3 + q * m5 2) T = true at hb
            rw [hg2] at hb; exact Bool.false_ne_true hb
          · simp at hj3; omega
        · let a6 : Fin 6 := ⟨j.val - 3, by omega⟩
          have hg_a := hgood6 a6
          have hget0 : ([0, 0, 0, 0, 0, 0] : List ℕ).getD a6.val 0 = 0 := by
            have ha6_lt : a6.val < 6 := a6.isLt
            interval_cases a6.val <;> rfl
          have hcoord : 3 + a6.val + 1 = j.val + 1 := by dsimp [a6]; omega
          have htail_j : m5Tail a6 = m5 j := by
            dsimp [m5Tail, a6]; congr 1; ext; dsimp; omega
          rw [hget0, Nat.zero_add, Nat.one_mul, hcoord, htail_j] at hg_a
          rw [hg_a] at hb
          exact Bool.false_ne_true hb
    · have hfold_s5 : ∀ (l : List (List ℕ)) (acc : ℕ),
          Nat.testBit (l.foldl (fun acc m5L =>
            if m5L.getD 0 0 + 5 * m5L.getD 1 0 + 25 * m5L.getD 2 0 == p0 then
              acc ||| (1 <<< encodeTuple 5 (fun i : Fin 6 => m5L.getD (i.val + 3) 0))
            else acc) acc) idx6 = true →
          Nat.testBit acc idx6 = true ∨
            ∃ m5L ∈ l,
              m5L.getD 0 0 + 5 * m5L.getD 1 0 + 25 * m5L.getD 2 0 = p0 ∧
              encodeTuple 5 (fun i : Fin 6 => m5L.getD (i.val + 3) 0) = idx6 := by
        intro l
        induction l with
        | nil => intro acc h; exact Or.inl h
        | cons m5L ls ih =>
          intro acc h
          simp only [List.foldl_cons] at h
          rcases ih _ h with hacc | ⟨m5', hm', h1, h2⟩
          · by_cases hpeq : (m5L.getD 0 0 + 5 * m5L.getD 1 0 + 25 * m5L.getD 2 0 == p0) = true
            · simp only [hpeq, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_bit] at hacc
              rcases hacc with h0 | heq6
              · exact Or.inl h0
              · rw [beq_iff_eq] at hpeq
                exact Or.inr ⟨m5L, List.mem_cons_self .., hpeq, heq6⟩
            · simp only [hpeq, Bool.false_eq_true, ↓reduceIte] at hacc
              exact Or.inl hacc
          · exact Or.inr ⟨m5', List.mem_cons_of_mem _ hm', h1, h2⟩
      rcases hfold_s5 surv5 0 hs5 with h0 | ⟨m5L, hm5_mem, hpeq, heq6⟩
      · simp at h0
      · obtain ⟨hlen5, hlt5⟩ := hsurv5_wf m5L hm5_mem
        have hm5L_lt : ∀ j : Fin 9, m5L.getD j.val 0 < 5 := fun j => by
          have hj : j.val < m5L.length := by rw [hlen5]; exact j.isLt
          rw [List.getD_eq_getElem _ _ hj]; exact hlt5 _ (List.getElem_mem hj)
        have htail_eq := encodeTuple_inj (by norm_num) (fun i : Fin 6 => hm5L_lt ⟨i.val + 3, by omega⟩)
          hm5Tail_lt heq6
        refine ⟨m5L, hm5_mem, fun j => ?_⟩
        have hl0 := hm5L_lt 0; have hl1 := hm5L_lt 1; have hl2 := hm5L_lt 2
        have hr0 := hm5_lt 0; have hr1 := hm5_lt 1; have hr2 := hm5_lt 2
        change m5L.getD 0 0 < 5 at hl0
        change m5L.getD 1 0 < 5 at hl1
        change m5L.getD 2 0 < 5 at hl2
        by_cases hj3 : j.val < 3
        · rcases j with ⟨_ | _ | _ | j', hjlt⟩
          · change m5 0 = m5L.getD 0 0; dsimp [p0] at hpeq; omega
          · change m5 1 = m5L.getD 1 0; dsimp [p0] at hpeq; omega
          · change m5 2 = m5L.getD 2 0; dsimp [p0] at hpeq; omega
          · simp at hj3; omega
        · have h6 := congrFun htail_eq ⟨j.val - 3, by omega⟩
          dsimp [m5Tail] at h6
          let j' : Fin 9 := ⟨j.val - 3 + 3, by omega⟩
          have hj'_eq : j' = j := Fin.ext (by dsimp [j']; omega)
          have hsub : j.val - 3 + 3 = j.val := by omega
          change m5L.getD (j.val - 3 + 3) 0 = m5 j' at h6
          rw [hj'_eq, hsub] at h6
          exact h6.symm
  obtain ⟨m5L, hm5_mem, hm5_eq⟩ := hex_m5
  -- Step 3: CRT pair `(m2L, m5L)` closes `m10`!
  have hpair_mem : (m2L, m5L) ∈ (surv2.flatMap fun a => surv5.map fun b => (a, b)) :=
    List.mem_flatMap.mpr ⟨m2L, hm2_mem, List.mem_map.mpr ⟨m5L, hm5_mem, rfl⟩⟩
  obtain ⟨T10, hT10⟩ := checkCRTList_mem _ _ hcrt (m2L, m5L) hpair_mem
  dsimp only at hT10
  set m10L : List ℕ := (List.range 9).map fun a => (5 * m2L.getD a 0 + 6 * m5L.getD a 0) % 10
  have hm10_eq : ∀ j : Fin 9, m10L.getD j.val 0 = m10 j := by
    intro j
    dsimp only [m10L]
    have ha_len : j.val < ((List.range 9).map fun a => (5 * m2L.getD a 0 + 6 * m5L.getD a 0) % 10).length := by
      simp
    rw [List.getD_eq_getElem _ _ ha_len, List.getElem_map, List.getElem_range,
      ← hm2_eq j, ← hm5_eq j]
    dsimp only [m2, m5]
    have hlt := hm10_lt j
    omega
  by_cases hT0 : T10 == 0
  · simp only [hT0, ↓reduceIte] at hT10
    rcases hT10 with hle2 | hle5
    · apply filter_range_len_le_one_contra hle2
      · intro hall
        apply hndiv2; intro j
        have hf := hall j
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx2 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 2] :=
          Int.ModEq.of_dvd ⟨5 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr2 : (2 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx2.trans (Int.modEq_zero_iff_dvd.mpr hr2))
      · intro j₀ hall
        apply hndiv2_1 j₀; intro j hj
        have hf := hall j hj
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx2 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 2] :=
          Int.ModEq.of_dvd ⟨5 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr2 : (2 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx2.trans (Int.modEq_zero_iff_dvd.mpr hr2))
    · apply filter_range_len_le_one_contra hle5
      · intro hall
        apply hndiv5; intro j
        have hf := hall j
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx5 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 5] :=
          Int.ModEq.of_dvd ⟨2 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr5 : (5 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx5.trans (Int.modEq_zero_iff_dvd.mpr hr5))
      · intro j₀ hall
        apply hndiv5_1 j₀; intro j hj
        have hf := hall j hj
        simp only [hm10_eq j, bne_eq_false_iff_eq] at hf
        have hx5 : x j ≡ (((j.val + 1) + q * m10 j : ℕ) : ℤ) [ZMOD 5] :=
          Int.ModEq.of_dvd ⟨2 * q, by push_cast; ring⟩ (hx_mod10q j)
        have hr5 : (5 : ℤ) ∣ (((j.val + 1) + q * m10 j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hf)
        exact Int.modEq_zero_iff_dvd.mp (hx5.trans (Int.modEq_zero_iff_dvd.mpr hr5))
  · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at hT10
    obtain ⟨j, hj⟩ := hWF (10 * q) (by omega) (T10 : ℤ)
    have hb := Sieve567.isBad_eq_true_of_badAt (by omega) (hx_mod10q j) hj
    have hgj := hT10 j.val j.isLt
    change Sieve567.isBad 9 (10 * q) ((j.val + 1) + q * m10L.getD j.val 0) T10 = false at hgj
    rw [hm10_eq j] at hgj
    rw [hgj] at hb
    exact Bool.false_ne_true hb

/-! ## §5  Per-Prime Kernel Certificates for `P8` and `P9` -/

theorem tight8_p67 : checkTight8Prime 67 [2, 1, 0, 2, 1, 0, 2, 1] [5, 32, 34, 80, 73, 13, 100, 88, 46, 62, 47, 92, 43, 22, 61, 53, 94, 8, 29, 25, 59, 37, 7, 23, 55, 28, 38, 40, 74, 95] [([0, 0, 0, 0, 0, 0, 0, 0], [67, 14, 97, 98, 218, 184, 298, 40, 127, 161, 220, 269, 17, 119, 182, 19, 68, 280, 79]), ([0, 1, 1, 1, 2, 1, 0, 0], [67, 10, 191, 211]), ([2, 2, 0, 2, 1, 1, 2, 0], [29, 169, 32, 172]), ([0, 2, 0, 0, 0, 2, 0, 1], [67, 97, 104, 100, 101]), ([1, 0, 0, 1, 2, 1, 1, 1], [34, 37, 40, 161, 167]), ([1, 2, 0, 1, 2, 0, 1, 2], [67, 31, 34, 37, 50, 115, 94, 83, 295, 107, 175, 7, 1, 26, 13, 146, 52, 16, 4, 55, 44, 47, 86, 92]), ([1, 1, 2, 0, 0, 2, 1, 2], [67, 25, 176, 226]), ([2, 0, 0, 2, 1, 2, 2, 2], [35, 38, 163, 166])] = true := by
  decide +kernel

theorem tight8_p71 : checkTight8Prime 71 [1, 2, 0, 1, 2, 0, 1, 2] [5, 34, 35, 85, 77, 14, 106, 92, 50, 76, 49, 97, 13, 44, 65, 29, 95, 43, 64, 28, 101, 41, 100, 25, 7, 58, 8, 23, 32, 79, 103] [([0, 0, 0, 0, 0, 0, 0, 0], [71, 16, 103, 104, 232, 194, 316, 41, 134, 169, 233, 286, 19, 127, 193, 20, 73, 296, 83]), ([2, 2, 0, 2, 1, 1, 2, 0], [32, 181, 245]), ([0, 2, 0, 0, 0, 2, 0, 1], [71, 103, 110, 316]), ([2, 1, 0, 2, 1, 0, 2, 1], [71, 32, 35, 38, 52, 304, 91, 8, 115, 98, 101, 28, 7, 161, 199, 56, 1, 122, 157, 46, 59]), ([1, 0, 1, 2, 1, 2, 0, 2], [46, 49, 164]), ([1, 1, 2, 0, 0, 1, 2, 2], [22, 25, 188])] = true := by
  decide +kernel

theorem tight8_p73 : checkTight8Prime 73 [2, 1, 0, 2, 1, 0, 2, 1] [5, 35, 88, 37, 58, 59, 14, 109, 68, 26, 47, 67, 43, 95, 22, 103, 7, 80, 16, 29, 44, 89, 25, 104, 10, 31, 46, 8, 64, 65, 82] [([0, 0, 0, 0, 0, 0, 0, 0], [73, 16, 106, 107, 238, 200, 293, 43, 325, 262, 176, 263, 199, 74, 20, 19, 88, 307, 239, 128, 136]), ([0, 2, 0, 0, 0, 2, 0, 1], [73, 109, 110, 106, 113]), ([1, 0, 0, 1, 2, 1, 1, 1], [37, 40, 43, 176, 182]), ([2, 2, 1, 0, 0, 1, 2, 1], [26, 85, 184, 29, 23, 128, 187, 91, 134]), ([2, 0, 2, 1, 2, 2, 2, 1], [47, 61, 41, 44, 50, 164, 181, 67, 55]), ([1, 2, 0, 1, 2, 0, 1, 2], [73, 34, 37, 40, 53, 92, 127, 4, 116, 103, 272, 1, 166, 46, 7, 205, 161, 311, 55, 58])] = true := by
  decide +kernel

theorem tight8_p79 : checkTight8Prime 79 [2, 1, 0, 2, 1, 0, 2, 1] [7, 38, 86, 40, 118, 16, 95, 55, 103, 26, 73, 65, 106, 28, 47, 43, 49, 110, 32, 115, 14, 31, 53, 70, 88, 71, 8, 97] [([0, 0, 0, 0, 0, 0, 0, 0], [79, 16, 113, 115, 257, 217, 350, 46, 148, 188, 259, 317, 20, 140, 215, 22, 80, 331, 94]), ([0, 1, 1, 1, 2, 1, 0, 0], [79, 13, 224, 250]), ([1, 1, 0, 1, 2, 2, 1, 0], [34, 200, 37, 203]), ([0, 1, 0, 0, 0, 1, 0, 2], [79, 113, 121, 355, 116, 124]), ([1, 2, 0, 1, 2, 0, 1, 2], [79, 34, 37, 40, 59, 338, 101, 7, 109, 125, 112, 269, 5, 178, 218, 173, 2, 136, 61, 56, 64]), ([1, 1, 2, 0, 0, 2, 1, 2], [79, 28, 209, 265])] = true := by
  decide +kernel

theorem tight8_p83 : checkTight8Prime 83 [1, 2, 0, 1, 2, 0, 1, 2] [7, 41, 67, 100, 17, 124, 40, 16, 68, 77, 53, 88, 49, 29, 116, 28, 11, 92, 118, 110, 94, 35, 101, 34, 50, 76, 19, 74] [([0, 0, 0, 0, 0, 0, 0, 0], [83, 17, 119, 121, 271, 227, 368, 50, 155, 199, 272, 334, 22, 148, 226, 23, 85, 347, 98]), ([0, 1, 1, 1, 2, 1, 0, 0], [13, 113, 136, 362]), ([2, 1, 0, 2, 1, 0, 2, 1], [83, 38, 41, 44, 61, 143, 310, 8, 5, 133, 188, 365, 106, 53, 2, 265, 65, 355, 68, 184]), ([2, 0, 2, 1, 2, 2, 2, 1], [53, 196, 302]), ([0, 1, 0, 0, 0, 1, 0, 2], [83, 119, 130, 122, 127]), ([2, 0, 0, 2, 1, 2, 2, 2], [44, 47, 202, 205])] = true := by
  decide +kernel

theorem tight8_p89 : checkTight8Prime 89 [1, 2, 0, 1, 2, 0, 1, 2] [7, 43, 107, 44, 71, 106, 17, 133, 82, 32, 124, 83, 28, 79, 37, 52, 125, 53, 10, 70, 58, 8, 35, 80, 98, 97] [([0, 0, 0, 0, 0, 0, 0, 0], [89, 19, 128, 130, 290, 244, 358, 53, 395, 320, 214, 319, 242, 91, 25, 23, 104, 371, 292, 157, 167]), ([0, 2, 2, 2, 1, 2, 0, 0], [89, 14, 253, 281]), ([2, 1, 0, 2, 1, 0, 2, 1], [89, 41, 44, 47, 64, 379, 112, 5, 392, 142, 125, 233, 1, 203, 17, 71, 4, 155, 68, 58, 74]), ([2, 2, 1, 0, 0, 1, 2, 1], [89, 32, 235, 299])] = true := by
  decide +kernel

theorem tight8_p97 : checkTight8Prime 97 [2, 1, 0, 2, 1, 0, 2, 1] [7, 47, 49, 116, 77, 20, 106, 19, 145, 61, 127, 59, 89, 136, 137, 34, 38, 88, 55, 131, 11, 40, 79, 10, 29, 58, 86, 107, 115] [([0, 0, 0, 0, 0, 0, 0, 0], [97, 20, 139, 140, 316, 266, 389, 58, 430, 349, 233, 347, 265, 98, 26, 25, 115, 406, 317, 170, 181]), ([1, 2, 0, 1, 2, 0, 1, 2], [97, 43, 46, 49, 71, 413, 122, 4, 427, 155, 136, 41, 8, 220, 19, 73, 5, 169, 76, 59, 79])] = true := by
  decide +kernel

theorem tight8_p101 : checkTight8Prime 101 [1, 2, 0, 1, 2, 0, 1, 2] [7, 49, 122, 50, 80, 121, 20, 151, 94, 35, 92, 136, 34, 13, 28, 88, 61, 59, 46, 110, 79, 143, 11, 40, 41, 64, 112, 142] [([0, 0, 0, 0, 0, 0, 0, 0], [101, 22, 145, 146, 329, 277, 406, 59, 448, 362, 241, 361, 275, 103, 28, 26, 119, 422, 331, 178, 188]), ([0, 2, 2, 2, 1, 2, 0, 0], [101, 104, 190, 407]), ([2, 1, 0, 2, 1, 0, 2, 1], [101, 44, 47, 50, 73, 176, 143, 76, 163, 140, 40, 5, 2, 43, 17, 80, 77, 23, 1, 83, 61, 67, 127, 130]), ([2, 2, 1, 0, 0, 1, 2, 1], [101, 35, 268, 338])] = true := by
  decide +kernel

theorem tight8_p103 : checkTight8Prime 103 [2, 1, 0, 2, 1, 0, 2, 1] [7, 50, 124, 52, 82, 83, 20, 154, 95, 35, 65, 61, 94, 28, 134, 13, 47, 139, 46, 56, 92, 37, 149, 11, 112, 113, 145, 41, 62] [([0, 0, 0, 0, 0, 0, 0, 0], [103, 22, 148, 149, 335, 280, 457, 61, 193, 245, 337, 413, 26, 182, 281, 28, 104, 430, 121]), ([0, 2, 0, 0, 0, 2, 0, 1], [103, 148, 158, 463]), ([1, 0, 0, 1, 2, 1, 1, 1], [52, 55, 58]), ([1, 2, 0, 1, 2, 0, 1, 2], [103, 46, 49, 52, 74, 131, 142, 80, 164, 145, 44, 1, 4, 41, 25, 79, 82, 19, 2, 85, 62, 68, 134, 137])] = true := by
  decide +kernel

theorem tight8_p107 : checkTight8Prime 107 [1, 2, 0, 1, 2, 0, 1, 2] [8, 52, 128, 53, 85, 86, 22, 158, 115, 37, 67, 65, 98, 29, 139, 14, 44, 143, 49, 97, 58, 121, 10, 151, 116, 43, 64, 149] [([0, 0, 0, 0, 0, 0, 0, 0], [107, 22, 154, 155, 349, 293, 475, 62, 200, 256, 350, 430, 28, 190, 292, 29, 109, 446, 125]), ([2, 1, 0, 2, 1, 0, 2, 1], [107, 47, 50, 53, 79, 457, 136, 8, 149, 152, 172, 364, 7, 242, 20, 83, 1, 185, 89, 73, 86])] = true := by
  decide +kernel

theorem tight8_p109 : checkTight8Prime 109 [2, 1, 0, 2, 1, 0, 2, 1] [8, 52, 131, 53, 88, 130, 22, 161, 101, 37, 152, 100, 32, 95, 44, 65, 154, 64, 14, 86, 68, 10, 49, 97, 43, 119, 121, 158] [([0, 0, 0, 0, 0, 0, 0, 0], [109, 22, 157, 158, 355, 296, 437, 64, 484, 391, 260, 392, 298, 110, 29, 28, 130, 457, 356, 191, 205]), ([1, 2, 0, 1, 2, 0, 1, 2], [109, 49, 52, 55, 80, 137, 140, 4, 151, 173, 154, 41, 8, 247, 19, 82, 5, 187, 85, 68, 88])] = true := by
  decide +kernel

theorem tight8_p113 : checkTight8Prime 113 [1, 2, 0, 1, 2, 0, 1, 2] [8, 55, 56, 136, 91, 22, 23, 167, 121, 98, 128, 71, 158, 89, 157, 46, 67, 44, 137, 82, 10, 104, 14, 92, 13, 62, 68, 100, 124, 164] [([0, 0, 0, 0, 0, 0, 0, 0], [113, 23, 163, 164, 368, 307, 454, 65, 502, 404, 271, 406, 308, 115, 31, 29, 134, 473, 370, 199, 212]), ([2, 1, 0, 2, 1, 0, 2, 1], [113, 50, 53, 56, 82, 142, 161, 85, 181, 158, 296, 5, 2, 43, 26, 89, 86, 23, 1, 92, 70, 76, 145, 148])] = true := by
  decide +kernel

theorem tight8_p127 : checkTight8Prime 127 [2, 1, 0, 2, 1, 0, 2, 1] [10, 61, 152, 62, 101, 26, 97, 139, 25, 116, 172, 77, 79, 43, 170, 92, 115, 50, 182, 11, 178, 112, 38, 52, 13, 76, 100, 140, 179, 188] [([0, 0, 0, 0, 0, 0, 0, 0], [127, 26, 182, 184, 413, 346, 563, 73, 238, 302, 415, 509, 32, 224, 347, 34, 128, 532, 151]), ([1, 2, 0, 1, 2, 0, 1, 2], [127, 55, 58, 61, 92, 542, 161, 1, 175, 181, 178, 53, 2, 95, 25, 97, 8, 220, 100, 80, 103])] = true := by
  decide +kernel

theorem tight8_p131 : checkTight8Prime 131 [1, 2, 0, 1, 2, 0, 1, 2] [10, 64, 158, 65, 104, 157, 25, 106, 194, 122, 121, 46, 182, 41, 53, 79, 83, 116, 17, 184, 77, 26, 52, 13, 115, 142, 143] [([0, 0, 0, 0, 0, 0, 0, 0], [131, 28, 188, 190, 427, 356, 581, 77, 245, 313, 428, 526, 34, 232, 358, 35, 133, 548, 155]), ([2, 1, 0, 2, 1, 0, 2, 1], [131, 59, 62, 65, 94, 227, 97, 2, 8, 211, 299, 185, 166, 83, 5, 25, 104, 559, 101, 107])] = true := by
  decide +kernel

theorem tight8_p137 : checkTight8Prime 137 [1, 2, 0, 1, 2, 0, 1, 2] [10, 67, 164, 68, 109, 110, 28, 203, 127, 46, 85, 80, 125, 38, 178, 17, 56, 185, 61, 124, 76, 154, 13, 193, 149, 55, 82, 191] [([0, 0, 0, 0, 0, 0, 0, 0], [137, 28, 196, 197, 446, 373, 550, 80, 607, 491, 328, 490, 374, 139, 37, 35, 161, 572, 448, 241, 257]), ([2, 1, 0, 2, 1, 0, 2, 1], [137, 59, 62, 65, 100, 239, 175, 5, 191, 194, 220, 58, 1, 311, 26, 107, 4, 172, 104, 85, 110])] = true := by
  decide +kernel

theorem tight8_p139 : checkTight8Prime 139 [2, 1, 0, 2, 1, 0, 2, 1] [10, 67, 167, 68, 112, 166, 28, 206, 128, 49, 127, 188, 47, 17, 38, 122, 83, 82, 62, 151, 110, 196, 13, 55, 56, 89, 152, 194] [([0, 0, 0, 0, 0, 0, 0, 0], [139, 28, 199, 200, 452, 379, 616, 82, 259, 332, 454, 557, 35, 245, 380, 37, 140, 580, 163]), ([0, 1, 1, 1, 2, 1, 0, 0], [139, 22, 395, 439]), ([1, 2, 0, 1, 2, 0, 1, 2], [139, 61, 64, 67, 101, 176, 196, 107, 193, 221, 53, 1, 4, 59, 25, 106, 109, 28, 2, 112, 86, 89, 179, 182]), ([1, 1, 2, 0, 0, 2, 1, 2], [139, 49, 52, 37, 55, 44, 373])] = true := by
  decide +kernel

theorem tight8_p149 : checkTight8Prime 149 [1, 2, 0, 1, 2, 0, 1, 2] [10, 71, 178, 73, 118, 179, 29, 119, 220, 139, 137, 50, 208, 46, 58, 89, 94, 130, 19, 209, 14, 167, 68, 59, 88, 131, 163] [([0, 0, 0, 0, 0, 0, 0, 0], [149, 31, 214, 215, 485, 406, 598, 86, 661, 533, 355, 535, 407, 151, 40, 38, 176, 623, 487, 262, 278]), ([2, 1, 0, 2, 1, 0, 2, 1], [149, 65, 68, 71, 109, 187, 206, 112, 209, 212, 58, 5, 2, 61, 26, 116, 113, 32, 1, 119, 94, 97, 190, 193])] = true := by
  decide +kernel

theorem tight8_p151 : checkTight8Prime 151 [2, 1, 0, 2, 1, 0, 2, 1] [11, 73, 182, 74, 121, 29, 122, 181, 223, 139, 140, 53, 211, 46, 61, 89, 94, 133, 19, 212, 14, 170, 68, 59, 91, 131, 166] [([0, 0, 0, 0, 0, 0, 0, 0], [151, 31, 217, 218, 491, 412, 670, 88, 283, 359, 493, 605, 38, 266, 410, 40, 152, 631, 178]), ([1, 2, 0, 1, 2, 0, 1, 2], [151, 67, 70, 73, 110, 194, 214, 116, 211, 208, 62, 1, 4, 59, 34, 115, 118, 28, 2, 121, 95, 98, 191, 197])] = true := by
  decide +kernel

theorem tight8_p157 : checkTight8Prime 157 [2, 1, 0, 2, 1, 0, 2, 1] [11, 76, 188, 77, 125, 187, 31, 127, 232, 146, 145, 55, 221, 47, 62, 94, 98, 137, 20, 220, 92, 32, 64, 16, 139, 172, 173] [([0, 0, 0, 0, 0, 0, 0, 0], [157, 32, 226, 227, 511, 428, 629, 91, 697, 562, 374, 563, 427, 158, 41, 40, 184, 655, 512, 275, 292]), ([1, 2, 0, 1, 2, 0, 1, 2], [157, 70, 73, 76, 113, 197, 200, 7, 217, 223, 220, 65, 5, 116, 31, 121, 2, 271, 124, 101, 118])] = true := by
  decide +kernel

theorem tight9_p83 : checkTight9Prime 83 [7, 77, 21, 39, 35, 49, 37, 45, 31, 9, 55, 25, 51, 65, 27, 67] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 21, 129, 77, 71, 153, 103, 182, 193, 173, 78, 186, 9, 133, 63, 106, 199, 47, 27, 196, 31, 61, 139, 81, 92, 192, 123, 29, 74, 44, 152, 112, 151, 104, 13, 17, 202, 136, 57, 33, 59, 91, 116, 102, 79, 11, 23, 131, 132, 174, 12, 119, 113, 206, 68, 134, 46, 157, 38, 64, 36] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [83, 83, 83, 83, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p89 : checkTight9Prime 89 [7, 83, 37, 49, 41, 19, 67, 9, 47, 25, 29, 57, 55, 73] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 23, 57, 63, 49, 161, 79, 86, 212, 82, 61, 102, 12, 108, 67, 99, 32, 71, 53, 143, 131, 83, 13, 194, 16, 218, 117, 124, 136, 162, 208, 214, 186, 46, 149, 19, 168, 118, 87, 172, 103, 158, 39, 206, 69, 28, 121, 202, 31, 147, 14, 27, 66, 134, 129, 221, 111, 38, 54, 6, 132, 26, 36, 74] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [89, 89, 89, 0, 89, 89, 89, 89, 0, 89, 89, 89, 89, 0, 89, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p97 : checkTight9Prime 97 [7, 89, 39, 57, 43, 51, 73, 11, 37, 31, 45, 67, 53, 63, 77, 59, 79] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 26, 149, 217, 136, 178, 128, 228, 93, 127, 74, 92, 167, 22, 43, 23, 94, 169, 118, 171, 112, 202, 57, 73, 168, 58, 71, 232, 41, 14, 108, 51, 234, 81, 236, 64, 47, 209, 158, 33, 34, 179, 124, 156, 208, 182, 126, 96, 82, 104, 134, 13, 32, 31, 72, 159, 153, 147, 66, 12] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [97, 0, 97, 97, 97, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p101 : checkTight9Prime 101 [7, 93, 25, 47, 11, 41, 55, 21, 29, 61, 33, 49, 65, 81] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 26, 64, 71, 53, 232, 136, 156, 137, 91, 238, 98, 213, 148, 174, 112, 14, 82, 22, 57, 178, 123, 129, 83, 158, 18, 42, 211, 182, 107, 217, 99, 244, 167, 72, 236, 121, 114, 219, 144, 176, 248, 189, 113, 133, 226, 34, 242, 68, 251, 44, 142, 96, 227, 214, 16, 36, 37, 33] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [101, 101, 0, 101, 101, 101, 101, 0, 101, 101, 101, 101, 0, 101, 101, 101, 101, 0, 101, 101, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p103 : checkTight9Prime 103 [7, 95, 43, 57, 21, 19, 67, 31, 55, 87, 47, 77, 63, 33, 39, 49] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 1, 1, 0, 1, 0, 1]] [1, 26, 64, 56, 72, 99, 63, 181, 249, 81, 161, 233, 101, 164, 98, 194, 42, 247, 46, 142, 78, 19, 222, 138, 134, 119, 214, 177, 251, 173, 17, 62, 146, 113, 18, 197, 27, 162, 149, 218, 89, 117, 87, 237, 123, 248, 221, 49, 116, 198, 234, 13, 34, 187, 244, 148, 16, 183, 66, 59] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 0, 0, 3, 1, 4, 2], [3, 1, 4, 1, 0, 3, 1, 4, 2], [3, 1, 4, 2, 0, 3, 1, 4, 2], [3, 1, 4, 3, 0, 3, 1, 4, 2], [3, 1, 4, 4, 0, 3, 1, 4, 2]] [103, 103, 103, 103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p107 : checkTight9Prime 107 [9, 99, 27, 49, 59, 43, 23, 11, 57, 31, 35, 65, 69, 87] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 27, 68, 77, 56, 244, 98, 43, 189, 248, 187, 69, 104, 121, 188, 132, 123, 153, 23, 232, 136, 31, 106, 102, 174, 134, 34, 246, 223, 162, 19, 87, 171, 124, 71, 259, 191, 103, 16, 62, 17, 117, 84, 141, 261, 142, 58, 73, 148, 149, 42, 172, 49, 91, 133, 78, 116, 168, 9, 94] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [107, 0, 107, 107, 107, 107, 0, 107, 107, 107, 107, 0, 107, 107, 107, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p109 : checkTight9Prime 109 [9, 101, 27, 51, 39, 45, 61, 67, 71, 23, 33, 59, 31, 49, 11, 89] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 28, 67, 58, 76, 107, 59, 88, 193, 262, 143, 197, 79, 87, 253, 43, 52, 186, 259, 211, 104, 106, 247, 142, 151, 127, 189, 27, 241, 233, 19, 123, 173, 91, 239, 144, 46, 207, 16, 166, 266, 182, 44, 204, 229, 93, 94, 164, 68, 37, 74, 18, 31, 72, 12, 176, 184, 14, 81, 42, 131] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [109, 109, 109, 0, 109, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p113 : checkTight9Prime 113 [9, 103, 29, 53, 47, 63, 69, 35, 75, 23, 37, 51, 33, 61, 13, 91] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 29, 71, 79, 57, 267, 181, 258, 131, 174, 102, 216, 43, 132, 73, 36, 89, 167, 139, 271, 109, 163, 96, 49, 188, 247, 264, 203, 111, 107, 206, 128, 182, 202, 209, 129, 159, 21, 103, 18, 12, 37, 143, 77, 251, 52, 147, 257, 244, 59, 197, 68, 151, 191, 14, 278, 83, 19, 208, 38] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [113, 113, 113, 113, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p127 : checkTight9Prime 127 [9, 117, 51, 71, 59, 27, 95, 13, 67, 35, 41, 77, 83, 103] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 32, 78, 67, 28, 203, 177, 169, 168, 237, 202, 264, 123, 119, 136, 103, 24, 307, 278, 157, 228, 48, 94, 76, 46, 209, 293, 143, 82, 294, 276, 221, 13, 243, 56, 272, 194, 17, 166, 236, 284, 301, 26, 151, 116, 149, 84, 137, 181, 14, 108, 68, 139, 42, 74, 91, 107, 99, 161, 12] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [127, 0, 127, 127, 127, 127, 0, 127, 127, 127, 127, 0, 127, 127, 127, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p131 : checkTight9Prime 131 [9, 121, 33, 61, 71, 27, 49, 73, 93, 15, 85, 43, 105] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 33, 82, 93, 69, 301, 173, 198, 119, 156, 304, 212, 102, 54, 272, 26, 122, 167, 297, 186, 271, 238, 216, 313, 48, 242, 283, 68, 234, 294, 251, 116, 321, 17, 94, 18, 174, 24, 139, 193, 152, 192, 148, 149, 227, 86, 41, 298, 113, 176, 317, 52, 12, 218, 108, 97, 206, 124, 66, 67] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [131, 131, 0, 131, 131, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p137 : checkTight9Prime 137 [11, 125, 35, 63, 15, 55, 75, 29, 39, 65, 83, 45, 89, 95, 107, 111] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 36, 84, 71, 34, 219, 186, 216, 133, 104, 182, 78, 324, 111, 193, 164, 132, 134, 184, 28, 54, 299, 238, 222, 126, 21, 168, 297, 254, 291, 149, 102, 317, 323, 262, 157, 38, 236, 311, 91, 103, 13, 247, 117, 199, 46, 92, 234, 183, 171, 57, 53, 158, 253, 156, 293, 127, 128, 89, 232, 9] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [137, 0, 137, 137, 137, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p139 : checkTight9Prime 139 [11, 127, 35, 65, 57, 77, 85, 43, 91, 29, 45, 63, 39, 75, 15, 113] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 36, 89, 96, 73, 241, 328, 247, 334, 286, 288, 112, 176, 38, 253, 147, 108, 287, 187, 317, 309, 164, 261, 316, 52, 59, 223, 63, 229, 168, 183, 196, 21, 194, 259, 81, 48, 14, 161, 336, 114, 268, 39, 92, 324, 308, 262, 296, 51, 211, 337, 209, 13, 127, 22, 74, 204, 226, 86, 252, 24] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [139, 139, 139, 0, 139, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p149 : checkTight9Prime 149 [11, 137, 37, 69, 83, 61, 31, 15, 79, 41, 47, 103, 97, 91, 121] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 38, 92, 78, 32, 237, 203, 233, 144, 112, 196, 84, 352, 123, 307, 177, 207, 209, 339, 137, 246, 34, 143, 98, 18, 184, 171, 346, 59, 114, 121, 248, 271, 226, 323, 192, 62, 277, 317, 337, 31, 257, 319, 274, 163, 63, 61, 14, 239, 321, 51, 86, 22, 364, 111, 16, 181, 47, 244, 176] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [149, 149, 149, 0, 149, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p151 : checkTight9Prime 151 [11, 139, 37, 71, 61, 89, 67, 81, 57, 97, 17, 99, 121, 49, 91] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 1, 1, 1, 1, 1], [1, 0, 0, 1, 1, 1, 1, 1, 1]] [1, 38, 97, 108, 79, 346, 137, 242, 177, 191, 146, 36, 218, 56, 169, 268, 337, 183, 222, 328, 126, 59, 243, 354, 293, 229, 143, 189, 34, 257, 147, 371, 52, 321, 101, 171, 324, 63, 251, 216, 93, 37, 197, 119, 23, 253, 339, 99, 358, 347, 139, 168, 231, 91, 111, 112, 192, 248, 21, 78] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [151, 151, 0, 151, 151, 0, 0, 0, 0, 0, 227, 69, 0, 47, 49, 227, 69, 0, 47, 49] = true := by
  decide +kernel

theorem tight9_p157 : checkTight9Prime 157 [11, 145, 39, 73, 85, 17, 33, 59, 101, 87, 111, 51, 127] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 41, 99, 111, 83, 282, 138, 152, 278, 379, 303, 29, 184, 178, 227, 141, 27, 191, 343, 291, 253, 236, 122, 33, 354, 197, 171, 21, 119, 91, 44, 153, 386, 259, 361, 47, 113, 329, 67, 204, 252, 71, 64, 367, 239, 51, 368, 172, 336, 169, 327, 221, 142, 238, 203, 43, 229, 251, 18, 351, 66, 148] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [157, 0, 157, 157, 157, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p163 : checkTight9Prime 163 [11, 149, 41, 75, 87, 17, 33, 61, 105, 91, 115, 53, 131] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 41, 104, 116, 83, 372, 149, 259, 207, 152, 378, 246, 173, 206, 68, 124, 208, 267, 122, 32, 43, 156, 356, 209, 182, 226, 286, 397, 24, 49, 289, 347, 348, 97, 136, 133, 23, 61, 108, 52, 101, 369, 84, 396, 39, 237, 271, 239, 154, 192, 299, 398, 188, 119, 229, 262, 151, 13, 96, 29] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [163, 163, 163, 163, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p167 : checkTight9Prime 167 [13, 153, 41, 77, 93, 67, 35, 17, 79, 47, 53, 107, 101, 135] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 42, 103, 87, 38, 268, 198, 359, 156, 106, 351, 224, 267, 323, 221, 254, 177, 394, 39, 178, 407, 243, 303, 138, 362, 358, 46, 242, 139, 306, 378, 191, 68, 71, 403, 77, 207, 292, 122, 21, 286, 239, 142, 22, 189, 382, 307, 299, 182, 381, 18, 136, 119, 153, 206, 112, 284, 101, 141, 154] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [167, 0, 167, 167, 167, 167, 0, 167, 167, 167, 167, 0, 167, 167, 167, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p173 : checkTight9Prime 173 [13, 159, 43, 81, 71, 101, 77, 93, 65, 111, 19, 53, 113, 139, 55, 105] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 44, 106, 89, 41, 276, 239, 228, 167, 232, 131, 312, 62, 102, 401, 278, 331, 418, 164, 191, 192, 419, 236, 71, 361, 264, 113, 412, 114, 296, 47, 314, 303, 68, 143, 368, 292, 74, 393, 253, 161, 219, 404, 22, 144, 422, 26, 19, 251, 198, 189, 142, 322, 387, 23, 59, 46, 124, 88, 101] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [173, 173, 173, 173, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p179 : checkTight9Prime 179 [13, 165, 45, 83, 97, 19, 37, 67, 115, 99, 127, 57, 145] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 46, 114, 126, 93, 322, 158, 172, 318, 429, 348, 117, 48, 403, 237, 297, 243, 342, 412, 47, 49, 309, 203, 441, 197, 373, 346, 288, 32, 377, 433, 391, 102, 23, 271, 146, 26, 374, 77, 206, 234, 24, 142, 246, 204, 171, 73, 226, 91, 299, 116, 261, 149, 168, 148, 212, 81, 418, 151] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [179, 179, 179, 0, 179, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p181 : checkTight9Prime 181 [13, 165, 45, 83, 97, 19, 37, 67, 127, 101, 117, 57, 145] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 46, 114, 126, 93, 316, 428, 327, 439, 117, 192, 174, 351, 67, 242, 138, 73, 412, 171, 246, 313, 238, 239, 329, 74, 421, 307, 76, 199, 221, 23, 394, 134, 203, 314, 217, 31, 342, 446, 39, 331, 393, 206, 152, 286, 283, 151, 163, 53, 387, 132, 164, 37, 287, 207, 22, 237, 224, 137, 336] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [181, 181, 0, 181, 181, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p191 : checkTight9Prime 191 [13, 175, 47, 89, 103, 21, 39, 71, 123, 135, 161, 61] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 48, 117, 98, 42, 307, 263, 251, 184, 254, 147, 344, 69, 114, 442, 306, 111, 371, 252, 367, 144, 458, 83, 461, 202, 434, 123, 71, 353, 327, 418, 406, 172, 216, 336, 28, 126, 161, 27, 402, 158, 26, 323, 441, 219, 459, 234, 396, 34, 174, 217, 243, 394, 433, 41, 24, 49, 127, 11, 138] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [191, 191, 0, 191, 191, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p193 : checkTight9Prime 193 [13, 177, 49, 89, 103, 21, 39, 71, 137, 107, 125, 61, 155] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 49, 121, 134, 97, 334, 457, 348, 466, 128, 212, 52, 211, 183, 468, 147, 303, 373, 337, 258, 58, 256, 163, 431, 397, 438, 264, 28, 419, 356, 72, 252, 182, 474, 146, 26, 291, 61, 326, 64, 422, 403, 244, 27, 406, 304, 98, 164, 34, 219, 367, 414, 243, 319, 99, 444, 178, 239, 222] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [193, 193, 193, 193, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p197 : checkTight9Prime 197 [15, 181, 49, 91, 109, 79, 41, 21, 93, 55, 63, 137, 127, 119, 159] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 51, 124, 136, 103, 341, 261, 408, 449, 259, 282, 379, 314, 218, 37, 412, 101, 39, 371, 224, 148, 353, 226, 26, 86, 166, 471, 127, 222, 349, 382, 179, 428, 482, 33, 128, 322, 283, 313, 252, 406, 64, 457, 419, 253, 311, 169, 77, 347, 458, 29, 162, 61, 99, 459, 178, 28, 58, 73] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [197, 0, 197, 197, 197, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p199 : checkTight9Prime 199 [15, 183, 49, 91, 107, 21, 41, 73, 141, 111, 129, 63, 161] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 51, 124, 101, 137, 189, 123, 351, 484, 161, 311, 448, 314, 379, 411, 82, 272, 216, 483, 86, 259, 281, 328, 471, 273, 37, 432, 74, 472, 423, 89, 337, 243, 192, 78, 378, 344, 251, 191, 376, 28, 168, 29, 224, 222, 352, 36, 58, 131, 233, 449, 162, 419, 184, 17, 103, 112, 143, 16, 116] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [199, 199, 199, 0, 199, 0, 0, 0, 0, 0] = true := by
  decide +kernel

theorem tight9_p211 : checkTight9Prime 211 [15, 193, 53, 97, 113, 23, 43, 79, 149, 117, 137, 67, 169] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1]] [1, 53, 132, 148, 109, 481, 192, 337, 247, 266, 201, 46, 308, 224, 27, 279, 301, 358, 258, 198, 259, 302, 334, 452, 173, 202, 88, 477, 449, 159, 516, 372, 29, 468, 136, 81, 484, 59, 346, 241, 333, 42, 451, 194, 518, 172, 139, 233, 272, 123, 82, 389, 166, 378, 56, 21, 396, 297, 231] [[0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 1, 3, 0, 2, 4, 1, 3], [4, 3, 2, 1, 0, 4, 3, 2, 1], [1, 2, 3, 4, 0, 1, 2, 3, 4], [3, 1, 4, 2, 0, 3, 1, 4, 2]] [211, 211, 0, 211, 211, 0, 0, 0, 0, 0] = true := by
  decide +kernel

end Tight89

/-- Tight-orbit contradiction for every prime `q ∈ P8` (`K = 8`). -/
theorem tight_contra_P8 {q : ℕ} (hq : q ∈ P8) (H8 : HypH 8)
    {v : Fin 8 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 8 q (fun i => (v i : ℤ))) : False := by
  have hqp : q.Prime := P8_prime q hq
  simp only [P8, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p67 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p71 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p73 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p79 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p83 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p89 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p97 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p101 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p103 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p107 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p109 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p113 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p127 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p131 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p137 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p139 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p149 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p151 hv hprim hlift
  · exact Tight89.tight8_contra_of_check hqp (by decide) H8 Tight89.tight8_p157 hv hprim hlift

/-- Tight-orbit contradiction for every prime `q ∈ P9` (`K = 9`). -/
theorem tight_contra_P9 {q : ℕ} (hq : q ∈ P9) (H9 : HypH 9)
    {v : Fin 9 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (hlift : IsTightLift 9 q (fun i => (v i : ℤ))) : False := by
  have hqp : q.Prime := P9_prime q hq
  simp only [P9, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p83 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p89 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p97 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p101 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p103 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p107 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p109 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p113 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p127 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p131 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p137 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p139 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p149 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p151 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p157 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p163 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p167 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p173 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p179 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p181 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p191 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p193 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p197 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p199 hv hprim hlift
  · exact Tight89.tight9_contra_of_check hqp (by decide) H9 Tight89.tight9_p211 hv hprim hlift

end LonelyRunner
