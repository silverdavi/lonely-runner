import LNCover

/-!
# PHSeg: a Nat-only segmented covering checker with a two-level runner lookup

Track `LN2_lean_ph`.  LN's `LNCover.segR` works on `Int` and looks runner `i` up in a flat list
(`i` kernel recursion steps per certificate entry); for the 668- and 835-speed rosters (N = 672,
840) this made each 2500-entry segment cost about 17 s and 2 GB.  `segN` below is the same chain
pass with three changes: all arithmetic is on `Nat` with explicit `Nat.add/mul/sub/div/mod/ble`
(the kernel evaluates these with GMP, without unfolding `Int`/`Rat` instances); the runners are
given as blocks of `B`, runner `i` being entry `i % B` of block `i / B`; and the chain covers the
time interval `[1, 2]` instead of `[0, 1]` (arc around `j + v` instead of `j`), so that every
endpoint is a natural number.  Its arcs are exactly LN's integer arcs `LNCover.iarc` (`narc_eq`),
and `segN_sound` threads "every rational t in [1, reach) is covered" through the segments.
`fails_of_coveredFrom1` turns a cover of `[1, 2]` into a cover of every rational time, using LN's
`all_of_unit`, `near_shift` and `near_iff_nd` unchanged.
-/

namespace PHL

open LNCover

/-- Length by the recursor (kernel-friendly). -/
noncomputable def lenR {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ ih => ih + 1) l

theorem lenR_eq {α : Type} : ∀ l : List α, lenR l = l.length
  | [] => rfl
  | _ :: xs => by
    show lenR xs + 1 = _
    rw [lenR_eq xs]; rfl

/-! ## Nat-only segmented checker on the time interval [1, 2]

All arithmetic is on `Nat` (explicit `Nat.add/mul/sub/div/mod/ble`, no instance unfolding), which
is much cheaper in the kernel than `Int`.  To keep every arc endpoint nonnegative the chain covers
`[1, 2]` (one period later) instead of `[0, 1]`.  A system entry `(v, S)` (`S : Nat`) is LN's
integer runner `(v, (S : Int))`, i.e. speed `v` and phase `S/D`; its arc around `j : Nat` at radius
`R/D` is `[(S + jD − R)/(Dv), (S + jD + R)/(Dv)]` (with `R ≤ S + jD` checked), exactly LN's
`iarc D R (v, S) j`. -/

/-- `a/p ≤ b/q` by cross-multiplication in `Nat`. -/
def nle (a p b q : Nat) : Bool := Nat.ble (Nat.mul a q) (Nat.mul b p)

theorem nle_iff {a p b q : Nat} (hp : 0 < p) (hq : 0 < q) :
    nle a p b q = true ↔ (a : Rat) / (p : Rat) ≤ (b : Rat) / (q : Rat) := by
  have e : nle a p b q = fle (a : Int) p (b : Int) q := by
    unfold nle fle
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
    show a * q ≤ b * p ↔ _
    rw [← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_le]
  rw [e, fle_iff hp hq]
  rfl

/-- The Nat system as LN's integer system. -/
def toI (l : List (Nat × Nat)) : List (Nat × Int) := l.map fun r => (r.1, (r.2 : Int))

/-- Two-level lookup in a Nat system: entry `i % B` of block `i / B`. -/
noncomputable def getN (B : Nat) (bl : List (List (Nat × Nat))) (i : Nat) : Nat × Nat :=
  getR (1, 0) (getR [] bl (Nat.div i B)) (Nat.mod i B)

/-- The index `i` names an entry of the blocks. -/
noncomputable def validN (B nb : Nat) (bl : List (List (Nat × Nat))) (i : Nat) : Bool :=
  Nat.blt (Nat.div i B) nb && Nat.blt (Nat.mod i B) (lenR (getR [] bl (Nat.div i B)))

theorem getN_mem (B nb : Nat) (bl : List (List (Nat × Nat))) (hnb : nb ≤ bl.length) (i : Nat)
    (h : validN B nb bl i = true) : getN B bl i ∈ bl.flatten := by
  simp only [validN, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : i / B < nb := h1
  have hb : i / B < bl.length := Nat.lt_of_lt_of_le h1' hnb
  have e1 : getR [] bl (i / B) = bl[i / B] := by
    rw [getR_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
  have h2' : i % B < (bl[i / B]).length := by
    have : Nat.mod i B < lenR (getR [] bl (Nat.div i B)) := h2
    rw [show Nat.div i B = i / B from rfl, e1, lenR_eq] at this
    exact this
  have e2 : getN B bl i = bl[i / B][i % B] := by
    unfold getN
    rw [show Nat.div i B = i / B from rfl, show Nat.mod i B = i % B from rfl, e1, getR_eq]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2']
  rw [e2]
  exact List.mem_flatten.mpr ⟨bl[i / B], List.getElem_mem hb, List.getElem_mem h2'⟩

/-- Decode `k` entries `(i, j)` from a packed natural number: base `M`, entry `i * K + j`.
(Any decoding is sound: the soundness theorem quantifies over all certificates.) -/
noncomputable def unpackN (K M : Nat) : Nat → Nat → List (Nat × Nat) :=
  Nat.rec (fun _ => [])
    (fun _ ih c => (Nat.div (Nat.mod c M) K, Nat.mod (Nat.mod c M) K) :: ih (Nat.div c M))

/-- One segment.  State: the reach `rb/rq`.  For each entry `(i, j)`: `i` valid, the runner
`(v, S)` has `R ≤ S + jD`, the arc's left end `(S + jD − R)/(Dv)` is `≤` the reach, and the
reach becomes the maximum of itself and the right end `(S + jD + R)/(Dv)`.  At the end:
`eb/eq ≤` reach.  (Sortedness is not needed for soundness and is not checked.) -/
noncomputable def segN (D R B nb : Nat) (bl : List (List (Nat × Nat))) (eb eq : Nat) :
    List (Nat × Nat) → Nat → Nat → Bool :=
  List.rec (fun rb rq => nle eb eq rb rq)
    (fun e _ ih rb rq =>
      validN B nb bl e.1 &&
      (fun (r : Nat × Nat) =>
        Nat.ble R (Nat.add r.2 (Nat.mul e.2 D)) &&
        (fun (a b p : Nat) => nle a p rb rq && cond (nle rb rq b p) (ih b p) (ih rb rq))
          (Nat.sub (Nat.add r.2 (Nat.mul e.2 D)) R) (Nat.add (Nat.add r.2 (Nat.mul e.2 D)) R)
          (Nat.mul D r.1))
        (getN B bl e.1))

/-- Every rational `t ∈ [1, x)` has a runner within `R/D`. -/
def CoveredFrom1 (D R : Nat) (sys : List (Nat × Int)) (x : Rat) : Prop :=
  ∀ t : Rat, 1 ≤ t → t < x → ∃ r ∈ sys, Near (irunner D r) ((R : Rat) / (D : Rat)) t

theorem coveredFrom1_one (D R : Nat) (sys : List (Nat × Int)) :
    CoveredFrom1 D R sys (((1 : Nat) : Rat) / ((1 : Nat) : Rat)) := by
  intro t h0 h1
  have : ((1 : Nat) : Rat) / ((1 : Nat) : Rat) = 1 := by decide +kernel
  rw [this] at h1
  exact absurd h0 (Rat.not_le.mpr h1)

theorem coveredFrom1_mono {D R : Nat} {sys : List (Nat × Int)} {x y : Rat}
    (h : CoveredFrom1 D R sys x) (hyx : y ≤ x) : CoveredFrom1 D R sys y :=
  fun t h0 h1 => h t h0 (by grind)

/-- The Nat arc is LN's integer arc. -/
theorem narc_eq (D R : Nat) (r : Nat × Nat) (j : Nat) (h : R ≤ r.2 + j * D) :
    (((r.2 + j * D - R : Nat) : Int) : Rat) = ((iarc D R (r.1, (r.2 : Int)) (j : Int)).a : Rat) ∧
    (((r.2 + j * D + R : Nat) : Int) : Rat) = ((iarc D R (r.1, (r.2 : Int)) (j : Int)).b : Rat) := by
  simp only [iarc]
  constructor
  · rw [Int.ofNat_sub h, Int.natCast_add, Int.natCast_mul]
  · rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]

theorem segN_sound (D R : Nat) (hD : 0 < D) (B nb : Nat) (bl : List (List (Nat × Nat)))
    (hnb : nb ≤ bl.length) (hpos : ∀ r ∈ bl.flatten, 0 < r.1) (eb eq : Nat) (heq : 0 < eq) :
    ∀ (l : List (Nat × Nat)) (rb rq : Nat), 0 < rq →
      segN D R B nb bl eb eq l rb rq = true →
      CoveredFrom1 D R (toI bl.flatten) ((rb : Rat) / (rq : Rat)) →
      CoveredFrom1 D R (toI bl.flatten) ((eb : Rat) / (eq : Rat))
  | [], rb, rq, hrq, h, hc => by
    have h' : nle eb eq rb rq = true := h
    exact coveredFrom1_mono hc ((nle_iff heq hrq).mp h')
  | e :: rest, rb, rq, hrq, h, hc => by
    have h' : (validN B nb bl e.1 &&
        (Nat.ble R (Nat.add (getN B bl e.1).2 (Nat.mul e.2 D)) &&
         (nle (Nat.sub (Nat.add (getN B bl e.1).2 (Nat.mul e.2 D)) R) (Nat.mul D (getN B bl e.1).1)
            rb rq &&
          cond (nle rb rq (Nat.add (Nat.add (getN B bl e.1).2 (Nat.mul e.2 D)) R)
                  (Nat.mul D (getN B bl e.1).1))
            (segN D R B nb bl eb eq rest (Nat.add (Nat.add (getN B bl e.1).2 (Nat.mul e.2 D)) R)
                  (Nat.mul D (getN B bl e.1).1))
            (segN D R B nb bl eb eq rest rb rq)))) = true := h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h'
    obtain ⟨hv, hR, hlo, hrest⟩ := h'
    have hmem := getN_mem B nb bl hnb e.1 hv
    generalize getN B bl e.1 = r at hmem hR hlo hrest
    have hvpos := hpos r hmem
    have hmemI : (r.1, (r.2 : Int)) ∈ toI bl.flatten := List.mem_map_of_mem hmem
    have hR' : R ≤ r.2 + e.2 * D := hR
    have hp : 0 < D * r.1 := Nat.mul_pos hD hvpos
    have hlo' := (nle_iff hp hrq).mp hlo
    obtain ⟨ea, eb'⟩ := narc_eq D R r e.2 hR'
    have harc := iarc_toIv D R hD (r.1, (r.2 : Int)) hvpos (e.2 : Int)
    simp only [FIv.toIv] at harc
    have e1 := congrArg Prod.fst harc
    have e2 := congrArg Prod.snd harc
    simp only at e1 e2
    have hden : ((iarc D R (r.1, (r.2 : Int)) (e.2 : Int)).p : Rat) = ((D * r.1 : Nat) : Rat) := rfl
    have hden' : ((iarc D R (r.1, (r.2 : Int)) (e.2 : Int)).q : Rat) = ((D * r.1 : Nat) : Rat) := rfl
    -- the arc covers every t with lo ≤ t ≤ hi
    have hcov : ∀ t : Rat, ((r.2 + e.2 * D - R : Nat) : Rat) / ((D * r.1 : Nat) : Rat) ≤ t →
        t ≤ ((r.2 + e.2 * D + R : Nat) : Rat) / ((D * r.1 : Nat) : Rat) →
        ∃ r' ∈ toI bl.flatten, Near (irunner D r') ((R : Rat) / (D : Rat)) t := by
      intro t h1 h2
      rw [← Rat.intCast_natCast, ea, ← hden, e1] at h1
      rw [← Rat.intCast_natCast, eb', ← hden', e2] at h2
      exact ⟨(r.1, (r.2 : Int)), hmemI, (e.2 : Int), arc_lemma _ hvpos _ t (e.2 : Int) h1 h2⟩
    cases hcmp : nle rb rq (Nat.add (Nat.add r.2 (Nat.mul e.2 D)) R) (Nat.mul D r.1)
    · rw [hcmp] at hrest
      simp only [cond_false] at hrest
      exact segN_sound D R hD B nb bl hnb hpos eb eq heq rest rb rq hrq hrest hc
    · rw [hcmp] at hrest
      simp only [cond_true] at hrest
      have hle := (nle_iff hrq hp).mp hcmp
      refine segN_sound D R hD B nb bl hnb hpos eb eq heq rest _ _ hp hrest ?_
      intro t h0 h1
      by_cases ht : t < (rb : Rat) / (rq : Rat)
      · exact hc t h0 ht
      · exact hcov t (by grind) (Rat.le_of_lt h1)

/-- From covering `[1, x)` with `x ≥ 2`, to every rational time. -/
theorem all_of_coveredFrom1 (D R : Nat) (sys : List (Nat × Int)) (x : Rat)
    (h : CoveredFrom1 D R sys x) (hx : 2 ≤ x) (t : Rat) :
    ∃ r ∈ sys, Near (irunner D r) ((R : Rat) / (D : Rat)) t := by
  refine all_of_unit (P := fun t => ∃ r ∈ sys, Near (irunner D r) ((R : Rat) / (D : Rat)) t)
    ?_ ?_ t
  · rintro t m ⟨r, hr, hn⟩
    exact ⟨r, hr, near_shift _ _ t m hn⟩
  · intro t h0 h1
    obtain ⟨r, hr, hn⟩ := h (t + 1) (by grind) (by grind)
    refine ⟨r, hr, near_shift _ _ t (-1) ?_⟩
    have e : t - (((-1 : Int)) : Rat) = t + 1 := by
      rw [Rat.intCast_neg, Rat.intCast_one]; grind
    rw [e]; exact hn

/-- Instance wrapper for Nat-presented segmented certificates. -/
theorem fails_of_coveredFrom1 (D R : Nat) (sysN : List (Nat × Nat)) (sys : List Runner)
    (δ x : Rat) (hsys : (toI sysN).map (irunner D) = sys) (hδ : (R : Rat) / (D : Rat) = δ)
    (h : CoveredFrom1 D R (toI sysN) x) (hx : 2 ≤ x) :
    ∀ t : Rat, ∃ r ∈ sys, nd ((r.v : Rat) * t - r.s) ≤ δ := by
  intro t
  obtain ⟨r, hr, hn⟩ := all_of_coveredFrom1 D R (toI sysN) x h hx t
  refine ⟨irunner D r, hsys ▸ List.mem_map_of_mem hr, ?_⟩
  rw [hδ] at hn
  exact (near_iff_nd _ _ _).mp hn

end PHL
