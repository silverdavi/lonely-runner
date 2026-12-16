import PHRules

/-!
# CombinationTheorem: general-N combination, padding, and scale-disjointness theorems

Formalizes in core Lean 4 (no Std, no Mathlib) the general-`N` combination lemma and all-`n`
padding theorem that were left informal in `LN2_lean_ph/REPORT.md` line 34:

1. `dirichlet_even_cover`: for every `N ≥ 1` and `t : Rat`, some base speed `2j` (`1 ≤ j ≤ N`)
   satisfies `nd ((2j) * t) ≤ 1 / (N + 1)`.
2. `combination_theorem`: for every `N ≥ 1` and every application list `apps` satisfying
   `CombHyp N apps`, `(∀ a ∈ apps, RuleWF a.1)`, and `(∀ a ∈ apps, FC a.1)`, the modified roster
   `roster N apps` has `N - gainSum apps` distinct positive speeds `≤ 2N` and forms a closed
   `1/(N+1)`-cover over all rational times (`QCover (roster N apps) (1 / (N + 1))`).
3. `combination_pad_gain`: padding `roster N apps` with `n - (N - gainSum apps)` speeds `> 2N`
   proves `GainQ n (N - n)` for every `N ≥ 1` and every `n ≥ N - gainSum apps`.
4. `scheme_combHyp` and `scheme_all_n_gain`: proves `CombHyp N (scheme N)` unconditionally for
   ALL `N : Nat` (via unique factorization decoding on `s = 243^i * 25^j * b`), yielding
   `GainQ n (N - n)` for all `N ≥ 1` and `n ≥ N - G N`.
5. `scheme81_combHyp` and `scheme81_all_n_gain`: proves the same for the refined scale lattice
   `s = 81^i * 25^j * b`, which raises the asymptotic gain slope from `101/15387` to `101/15259`.
-/

set_option Elab.async false

namespace PHCombo

open LNCover PHL

/-- Well-formedness of a local rule `(R, S, A)`. -/
def RuleWF (r : Rule) : Prop :=
  r.qs.Nodup ∧
  (r.A.map RR.x).Nodup ∧
  (∀ q ∈ r.qs, 0 < q ∧ q % 2 = 0 ∧ q ≤ r.L) ∧
  (∀ y ∈ r.A, y.x % 2 = 1 ∧ y.x ≤ r.L) ∧
  r.A.length ≤ r.R.length

instance RuleWF.dec (r : Rule) : Decidable (RuleWF r) :=
  inferInstanceAs (Decidable (r.qs.Nodup ∧ (r.A.map RR.x).Nodup ∧
    (∀ q ∈ r.qs, 0 < q ∧ q % 2 = 0 ∧ q ≤ r.L) ∧
    (∀ y ∈ r.A, y.x % 2 = 1 ∧ y.x ≤ r.L) ∧ r.A.length ≤ r.R.length))

theorem wf_sec3 : RuleWF sec3 := by decide +kernel
theorem wf_t98 : RuleWF t98 := by decide +kernel
theorem wf_t1917 : RuleWF t1917 := by decide +kernel
theorem wf_t2421 : RuleWF t2421 := by decide +kernel
theorem wf_t1614 : RuleWF t1614 := by decide +kernel
theorem wf_t1514 : RuleWF t1514 := by decide +kernel
theorem wf_ilp192 : RuleWF ilp192 := by decide +kernel

/-- Gain `g = |R| - |A|` of a rule, and total gain of an application list. -/
def gain (r : Rule) : Nat := r.R.length - r.A.length
def gainSum (apps : List (Rule × Nat)) : Nat := (apps.map fun a => gain a.1).sum
def G (N : Nat) : Nat := gainSum (scheme N)

/-! ## 1. Rational division helpers, pigeonhole, and Dirichlet base cover -/

theorem div_le_of_le_mul {x y v : Rat} (hv : 0 < v) (h : x ≤ y * v) : x / v ≤ y := by
  have h1 : (x / v) * v = x := Rat.div_mul_cancel (Rat.ne_of_gt hv)
  rw [← h1] at h
  exact Rat.le_of_mul_le_mul_right h hv

theorem le_div_of_mul_le {x y v : Rat} (hv : 0 < v) (h : x * v ≤ y) : x ≤ y / v := by
  have h1 : (y / v) * v = y := Rat.div_mul_cancel (Rat.ne_of_gt hv)
  rw [← h1] at h
  exact Rat.le_of_mul_le_mul_right h hv

theorem pigeonhole_fin : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i ≤ n, f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, hf => by
    by_cases hlast : ∃ i ≤ n, f i = f (n + 1)
    · obtain ⟨i, hi, heq⟩ := hlast
      exact ⟨i, n + 1, Nat.lt_succ_of_le hi, Nat.le_refl _, heq⟩
    · let g : Nat → Nat := fun i => if f i < f (n + 1) then f i else f i - 1
      have hg : ∀ i ≤ n, g i < n := by
        intro i hi
        have h1 : f i < n + 1 := hf i (Nat.le_succ_of_le hi)
        have h2 : f (n + 1) < n + 1 := hf (n + 1) (Nat.le_refl _)
        have hne : f i ≠ f (n + 1) := fun heq => hlast ⟨i, hi, heq⟩
        dsimp [g]
        split <;> omega
      obtain ⟨i, j, hij, hjn, hgij⟩ := pigeonhole_fin n g hg
      have hne1 : f i ≠ f (n + 1) := fun heq => hlast ⟨i, Nat.le_of_lt (Nat.lt_of_lt_of_le hij hjn), heq⟩
      have hne2 : f j ≠ f (n + 1) := fun heq => hlast ⟨j, hjn, heq⟩
      have heq : f i = f j := by
        dsimp [g] at hgij
        split at hgij <;> split at hgij <;> omega
      exact ⟨i, j, hij, Nat.le_succ_of_le hjn, heq⟩

theorem fract_nonneg (x : Rat) : 0 ≤ fract x := by
  unfold fract
  have hf := Rat.floor_le x
  grind

theorem fract_lt_one (x : Rat) : fract x < 1 := by
  unfold fract
  have hc := Rat.lt_floor_add_one x
  rw [LNCover.intCast_add_one] at hc
  grind

theorem floor_zero_eq : (0 : Rat).floor = 0 := by decide +kernel

theorem floor_nonneg_of_nonneg {x : Rat} (hx : 0 ≤ x) : (0 : Int) ≤ x.floor := by
  have hc := Rat.lt_floor_add_one x
  rw [LNCover.intCast_add_one] at hc
  have hlt : (-1 : Rat) < (x.floor : Rat) := by grind
  have hltZ : (-1 : Int) < x.floor := Rat.intCast_lt_intCast.mp hlt
  omega

theorem dirichlet_even_cover (N : Nat) (hN : 1 ≤ N) (t : Rat) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ N ∧
      nd (((2 * j : Nat) : Rat) * t) ≤ 1 / ((N + 1 : Nat) : Rat) := by
  let M : Rat := ((N + 1 : Nat) : Rat)
  have hMpos : (0 : Rat) < M := Rat.natCast_pos.mpr (by omega)
  let p : Nat → Rat := fun i => fract (((2 * i : Nat) : Rat) * t)
  let box : Nat → Nat := fun i => ((p i * M).floor).toNat
  have hfl_nonneg : ∀ i, (0 : Int) ≤ (p i * M).floor := fun i =>
    floor_nonneg_of_nonneg (Rat.mul_nonneg (fract_nonneg _) (Rat.le_of_lt hMpos))
  have hbox_le : ∀ i, box i < N + 1 := by
    intro i
    have hp1 : p i < 1 := fract_lt_one _
    have hmul1 : p i * M < M := by
      have h := (Rat.mul_lt_mul_right hMpos).mpr hp1
      simpa [Rat.one_mul] using h
    have hfl0 : (0 : Int) ≤ (p i * M).floor := hfl_nonneg i
    have hfl1 : (p i * M).floor < ((N + 1 : Nat) : Int) := by
      have h1 : ((p i * M).floor : Rat) < M := LNCover.le_lt_trans (Rat.floor_le _) hmul1
      have h1' : ((p i * M).floor : Rat) < (((N + 1 : Nat) : Int) : Rat) := by
        simpa [M, Rat.intCast_natCast] using h1
      exact Rat.intCast_lt_intCast.mp h1'
    dsimp [box]
    omega
  by_cases htop : ∃ j : Nat, 1 ≤ j ∧ j ≤ N ∧ box j = N
  · obtain ⟨j, hj1, hj2, hbj⟩ := htop
    refine ⟨j, hj1, hj2, ?_⟩
    rw [nd_le_iff]
    refine ⟨(((2 * j : Nat) : Rat) * t).floor + 1, ?_⟩
    have hfl_ge : ((N : Nat) : Rat) ≤ p j * M := by
      have hfl0 := hfl_nonneg j
      have heqZ : (p j * M).floor = ((N : Nat) : Int) := by
        dsimp [box] at hbj; omega
      have hle := Rat.floor_le (p j * M)
      rw [heqZ, Rat.intCast_natCast] at hle
      exact hle
    have hMN : ((N : Nat) : Rat) + 1 = M := by
      dsimp [M]; rw [Rat.natCast_add]; rfl
    have hp1 : p j < 1 := fract_lt_one _
    rw [LNCover.intCast_add_one]
    have hdiff : (((2 * j : Nat) : Rat) * t) - ((((2 * j : Nat) : Rat) * t).floor + 1) = p j - 1 := by
      dsimp [p, fract]; grind
    rw [hdiff]
    apply LNCover.abs_le_of
    · have hmul : (-1 : Rat) ≤ (p j - 1) * M := by grind
      have hneg : -(1 / M) = (-1 : Rat) / M := by grind
      rw [hneg]
      exact div_le_of_le_mul hMpos hmul
    · have hmul : (p j - 1) * M ≤ 1 := by
        have hlt : p j * M < M := by
          have h := (Rat.mul_lt_mul_right hMpos).mpr hp1
          simpa [Rat.one_mul] using h
        grind
      exact le_div_of_mul_le hMpos hmul
  · have hbox0 : box 0 = 0 := by
      have hp0 : p 0 = 0 := by
        dsimp [p, fract]
        rw [Rat.zero_mul, floor_zero_eq]
        decide +kernel
      dsimp [box]
      rw [hp0, Rat.zero_mul, floor_zero_eq]
      rfl
    have hall : ∀ i ≤ N, box i < N := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; omega
      · have hlt := hbox_le i
        have hne : box i ≠ N := fun he => htop ⟨i, by omega, hi, he⟩
        omega
    obtain ⟨i1, i2, hlt, hi2, hbeq⟩ := pigeonhole_fin N box hall
    refine ⟨i2 - i1, by omega, by omega, ?_⟩
    rw [nd_le_iff]
    let f1 : Int := (((2 * i1 : Nat) : Rat) * t).floor
    let f2 : Int := (((2 * i2 : Nat) : Rat) * t).floor
    refine ⟨f2 - f1, ?_⟩
    have hcast_sub : ((2 * (i2 - i1) : Nat) : Rat) = ((2 * i2 : Nat) : Rat) - ((2 * i1 : Nat) : Rat) := by
      have hadd : (2 * (i2 - i1) + 2 * i1 : Nat) = 2 * i2 := by omega
      have hc : (((2 * (i2 - i1) + 2 * i1 : Nat)) : Rat) = ((2 * i2 : Nat) : Rat) := by rw [hadd]
      rw [Rat.natCast_add] at hc
      grind
    have hexpr : ((2 * (i2 - i1) : Nat) : Rat) * t - ((f2 - f1 : Int) : Rat) = p i2 - p i1 := by
      dsimp [p, fract, f1, f2]
      rw [hcast_sub, Rat.intCast_sub]
      grind
    rw [hexpr]
    have hfl_eq : (p i1 * M).floor = (p i2 * M).floor := by
      have h01 := hfl_nonneg i1
      have h02 := hfl_nonneg i2
      dsimp [box] at hbeq
      omega
    have ha1 := Rat.floor_le (p i1 * M)
    have hb1 := Rat.lt_floor_add_one (p i1 * M)
    have ha2 := Rat.floor_le (p i2 * M)
    have hb2 := Rat.lt_floor_add_one (p i2 * M)
    rw [LNCover.intCast_add_one] at hb1 hb2
    rw [hfl_eq] at ha1 hb1
    have hdiff1 : (p i2 - p i1) * M ≤ 1 := by grind
    have hdiff2 : (-1 : Rat) ≤ (p i2 - p i1) * M := by grind
    apply LNCover.abs_le_of
    · have hneg : -(1 / M) = (-1 : Rat) / M := by grind
      rw [hneg]
      exact div_le_of_le_mul hMpos hdiff2
    · exact le_div_of_mul_le hMpos hdiff1

theorem exists_min_nat {P : Nat → Prop} :
    ∀ j, P j → ∃ m, m ≤ j ∧ P m ∧ ∀ i < m, ¬ P i := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases h : ∃ i < j, P i
    · obtain ⟨i, hij, hi⟩ := h
      obtain ⟨m, hmi, hm, hmin⟩ := ih i hij hi
      exact ⟨m, Nat.le_of_lt (Nat.lt_of_le_of_lt hmi hij), hm, hmin⟩
    · exact ⟨j, Nat.le_refl j, hj, fun i hij hi => h ⟨i, hij, hi⟩⟩

theorem min_hit_coprime (j : Nat) (t δ : Rat) (k : Int)
    (hj1 : 1 ≤ j) (hδ : 0 ≤ δ)
    (hk : Rat.abs (((2 * j : Nat) : Rat) * t - (k : Rat)) ≤ δ)
    (hmin : ∀ j' : Nat, 1 ≤ j' → j' < j → ¬ nd (((2 * j' : Nat) : Rat) * t) ≤ δ) :
    Nat.gcd k.natAbs j = 1 := by
  have hd_dvd_j : Nat.gcd k.natAbs j ∣ j := Nat.gcd_dvd_right k.natAbs j
  have hd_dvd_k : Nat.gcd k.natAbs j ∣ k.natAbs := Nat.gcd_dvd_left k.natAbs j
  generalize hd_eq : Nat.gcd k.natAbs j = d at hd_dvd_j hd_dvd_k
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0
      obtain ⟨c, hc⟩ := hd_dvd_j
      omega
    · omega
  by_cases hd1 : d = 1
  · exact hd1
  · have hd_gt1 : 1 < d := by omega
    obtain ⟨j', hj'⟩ := hd_dvd_j
    have hj'_pos : 1 ≤ j' := by
      by_cases h0 : j' = 0
      · subst h0; simp at hj'; omega
      · omega
    have hj'_lt : j' < j := by
      rw [hj']
      have hmul : 1 * j' < d * j' := Nat.mul_lt_mul_of_pos_right hd_gt1 (by omega)
      simpa using hmul
    have hkZ : ((d : Nat) : Int) ∣ k := by
      have h1 : ((d : Nat) : Int).natAbs ∣ k.natAbs := by simpa using hd_dvd_k
      exact Int.natAbs_dvd_natAbs.mp h1
    obtain ⟨k', hk'⟩ := hkZ
    have hdR_pos : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd_pos
    have hdR_ge1 : (1 : Rat) ≤ (d : Rat) := by
      have : ((1 : Nat) : Rat) ≤ ((d : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      simpa using this
    have h2j : (2 * j : Nat) = d * (2 * j') := by
      rw [hj', ← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
    have hcast2j : ((2 * j : Nat) : Rat) = (d : Rat) * ((2 * j' : Nat) : Rat) := by
      rw [h2j, Rat.natCast_mul]
    have hcastk : (k : Rat) = (d : Rat) * (k' : Rat) := by
      rw [hk', Rat.intCast_mul, Rat.intCast_natCast]
    have hfac : ((2 * j : Nat) : Rat) * t - (k : Rat) =
        (d : Rat) * (((2 * j' : Nat) : Rat) * t - (k' : Rat)) := by
      rw [hcast2j, hcastk]; grind
    rw [hfac, abs_le_iff] at hk
    have hbound : Rat.abs (((2 * j' : Nat) : Rat) * t - (k' : Rat)) ≤ δ := by
      rw [abs_le_iff]
      have hδd : δ ≤ (d : Rat) * δ := by
        have := Rat.mul_le_mul_of_nonneg_right hdR_ge1 hδ
        simpa [Rat.one_mul] using this
      constructor
      · have h2 : (-δ) * (d : Rat) ≤ (((2 * j' : Nat) : Rat) * t - (k' : Rat)) * (d : Rat) := by grind
        exact Rat.le_of_mul_le_mul_right h2 hdR_pos
      · have h1 : (((2 * j' : Nat) : Rat) * t - (k' : Rat)) * (d : Rat) ≤ δ * (d : Rat) := by grind
        exact Rat.le_of_mul_le_mul_right h1 hdR_pos
    have hnd : nd (((2 * j' : Nat) : Rat) * t) ≤ δ := (nd_le_iff _ _).mpr ⟨k', hbound⟩
    exact absurd hnd (hmin j' hj'_pos hj'_lt)

/-! ## 2. Roster structure, membership, and cardinality -/

def rowAt (δ : Rat) (apps : List (Rule × Nat)) (v : Nat) : Option Runner :=
  match apps.findSome? (fun a => actOn δ a.1 a.2 v) with
  | some none => none
  | some (some b) => some ⟨v, fract b⟩
  | none => if v % 2 == 0 then some ⟨v, 0⟩ else none

theorem roster_eq_rowAt (N : Nat) (apps : List (Rule × Nat)) :
    roster N apps = (List.range (2 * N)).filterMap (fun i => rowAt (1 / ((N + 1 : Nat) : Rat)) apps (i + 1)) := by
  rfl

theorem rowAt_v {δ : Rat} {apps : List (Rule × Nat)} {v : Nat} {r : Runner}
    (h : rowAt δ apps v = some r) : r.v = v := by
  unfold rowAt at h
  split at h
  · cases h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

theorem filterMap_v_sublist (δ : Rat) (apps : List (Rule × Nat)) :
    ∀ (l : List Nat), ((l.filterMap (rowAt δ apps)).map Runner.v).Sublist l
  | [] => List.Sublist.slnil
  | v :: vs => by
    simp only [List.filterMap_cons]
    cases h : rowAt δ apps v with
    | none =>
      exact List.Sublist.cons _ (filterMap_v_sublist δ apps vs)
    | some r =>
      simp only [List.map_cons]
      rw [rowAt_v h]
      exact List.Sublist.cons_cons _ (filterMap_v_sublist δ apps vs)

theorem range_succ_eq (m : Nat) :
    (List.range m).map (· + 1) = (List.range' 1 m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, ih, List.range'_concat]
    simp [Nat.add_comm]

theorem roster_nodup (N : Nat) (apps : List (Rule × Nat)) :
    ((roster N apps).map Runner.v).Nodup := by
  rw [roster_eq_rowAt]
  have hfm : (List.range (2 * N)).filterMap (fun i => rowAt (1 / ((N + 1 : Nat) : Rat)) apps (i + 1))
      = ((List.range (2 * N)).map (· + 1)).filterMap (rowAt (1 / ((N + 1 : Nat) : Rat)) apps) := by
    rw [List.filterMap_map]; rfl
  rw [hfm]
  have hsub := filterMap_v_sublist (1 / ((N + 1 : Nat) : Rat)) apps ((List.range (2 * N)).map (· + 1))
  have hnd : ((List.range (2 * N)).map (· + 1)).Nodup := by
    rw [range_succ_eq]
    exact List.nodup_range'
  exact hsub.nodup hnd

theorem roster_pos_le (N : Nat) (apps : List (Rule × Nat)) :
    ∀ r ∈ roster N apps, 0 < r.v ∧ r.v ≤ 2 * N := by
  intro r hr
  rw [roster_eq_rowAt, List.mem_filterMap] at hr
  obtain ⟨i, hi, hrow⟩ := hr
  rw [List.mem_range] at hi
  have hv := rowAt_v hrow
  omega

theorem actOn_isSome_iff (δ : Rat) (r : Rule) (s v : Nat) :
    (actOn δ r s v).isSome = true ↔ v ∈ velSet (r, s) := by
  unfold actOn velSet
  simp only [List.mem_map, List.mem_append]
  by_cases hR : (r.R.any fun x => x * s == v) = true
  · simp only [hR, ↓reduceIte, Option.isSome_some, true_iff]
    rw [List.any_eq_true] at hR
    obtain ⟨x, hx, heq⟩ := hR
    have hxv : x * s = v := by simpa using heq
    exact ⟨x, Or.inl (Or.inl hx), hxv⟩
  · have hR' : (r.R.any fun x => x * s == v) = false := by
      cases h : (r.R.any fun x => x * s == v) <;> simp_all
    simp only [hR', Bool.false_eq_true, ↓reduceIte]
    cases hS : r.S.find? (fun y => y.x * s == v) with
    | some y =>
      simp only [Option.isSome_some, true_iff]
      have hy := List.mem_of_find?_eq_some hS
      have hpred := List.find?_some hS
      have hyv : y.x * s = v := by simpa using hpred
      exact ⟨y.x, Or.inl (Or.inr ⟨y, hy, rfl⟩), hyv⟩
    | none =>
      cases hA : r.A.find? (fun y => y.x * s == v) with
      | some y =>
        simp only [Option.isSome_some, true_iff]
        have hy := List.mem_of_find?_eq_some hA
        have hpred := List.find?_some hA
        have hyv : y.x * s = v := by simpa using hpred
        exact ⟨y.x, Or.inr ⟨y, hy, rfl⟩, hyv⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨x, hx, hxv⟩
        rcases hx with (hxR | ⟨y, hyS, rfl⟩) | ⟨y, hyA, rfl⟩
        · have : (r.R.any fun x => x * s == v) = true := by
            rw [List.any_eq_true]; exact ⟨x, hxR, by simpa using hxv⟩
          simp [this] at hR'
        · have hnone := List.find?_eq_none.mp hS y hyS
          simp [hxv] at hnone
        · have hnone := List.find?_eq_none.mp hA y hyA
          simp [hxv] at hnone

theorem actOn_eq_none_iff (δ : Rat) (r : Rule) (s v : Nat) :
    actOn δ r s v = none ↔ v ∉ velSet (r, s) := by
  have h := actOn_isSome_iff δ r s v
  cases hact : actOn δ r s v <;> simp_all

theorem findSome_actOn_eq (δ : Rat) (apps : List (Rule × Nat)) (a : Rule × Nat) (v : Nat)
    (hpair : apps.Pairwise fun x y => ∀ w ∈ velSet x, w ∉ velSet y)
    (ha : a ∈ apps) (hv : v ∈ velSet a) :
    apps.findSome? (fun b => actOn δ b.1 b.2 v) = actOn δ a.1 a.2 v := by
  induction apps with
  | nil => cases ha
  | cons b rest ih =>
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [List.findSome?_cons]
      have his : (actOn δ a.1 a.2 v).isSome = true := (actOn_isSome_iff δ a.1 a.2 v).mpr hv
      cases hact : actOn δ a.1 a.2 v with
      | none => simp [hact] at his
      | some val => rfl
    · have hnotin : v ∉ velSet b := fun hvb => hpair.1 a hmem v hvb hv
      have hnone : actOn δ b.1 b.2 v = none := (actOn_eq_none_iff δ b.1 b.2 v).mpr hnotin
      simp only [List.findSome?_cons, hnone]
      exact ih hpair.2 hmem

theorem find?_unique_x {l : List RR} {s : Nat} {y : RR}
    (hs : 0 < s) (hnodup : (l.map RR.x).Nodup) (hy : y ∈ l) :
    l.find? (fun z => z.x * s == y.x * s) = some y := by
  induction l with
  | nil => cases hy
  | cons z zs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hy with rfl | hmem
    · simp
    · have hne_x : z.x ≠ y.x := by
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map_of_mem (f := RR.x) hmem
      have hne_mul : (z.x * s == y.x * s) = false :=
        beq_false_of_ne (fun hmul => hne_x (Nat.eq_of_mul_eq_mul_right hs hmul))
      simp [hne_mul, ih hnodup.2 hmem]

theorem actOn_of_mem_SA (δ : Rat) (r : Rule) (s : Nat) (y : RR)
    (hwf : RuleWF r) (hs_odd : s % 2 = 1) (hy : y ∈ r.S ++ r.A) :
    actOn δ r s (y.x * s) = some (some (y.α + y.β * δ)) := by
  have hs_pos : 0 < s := by omega
  have ⟨hqs_nd, hA_nd, hqs_ev, hA_odd, _⟩ := hwf
  rw [Rule.qs, List.nodup_append] at hqs_nd
  obtain ⟨_, hS_nd, hRS_disj⟩ := hqs_nd
  rcases List.mem_append.mp hy with hyS | hyA
  · have hnoR : (r.R.any fun x => x * s == y.x * s) = false := by
      apply Bool.eq_false_iff.mpr
      intro hany
      rw [List.any_eq_true] at hany
      obtain ⟨x, hxR, hmul⟩ := hany
      have hmul' : x * s = y.x * s := by simpa using hmul
      have hxe : x = y.x := Nat.eq_of_mul_eq_mul_right hs_pos hmul'
      exact hRS_disj x hxR y.x (List.mem_map_of_mem (f := RR.x) hyS) hxe
    have hfindS : r.S.find? (fun z => z.x * s == y.x * s) = some y :=
      find?_unique_x hs_pos hS_nd hyS
    unfold actOn
    simp [hnoR, hfindS]
  · have hy_odd : y.x % 2 = 1 := (hA_odd y hyA).1
    have hnoR : (r.R.any fun x => x * s == y.x * s) = false := by
      apply Bool.eq_false_iff.mpr
      intro hany
      rw [List.any_eq_true] at hany
      obtain ⟨x, hxR, hmul⟩ := hany
      have hmul' : x * s = y.x * s := by simpa using hmul
      have hxe : x = y.x := Nat.eq_of_mul_eq_mul_right hs_pos hmul'
      have hx_ev : x % 2 = 0 := (hqs_ev x (List.mem_append_left _ hxR)).2.1
      omega
    have hnoS : r.S.find? (fun z => z.x * s == y.x * s) = none := by
      rw [List.find?_eq_none]
      intro z hzS
      simp only [beq_iff_eq]
      intro hmul
      have hze : z.x = y.x := Nat.eq_of_mul_eq_mul_right hs_pos hmul
      have hz_ev : z.x % 2 = 0 :=
        (hqs_ev z.x (List.mem_append_right _ (List.mem_map_of_mem (f := RR.x) hzS))).2.1
      omega
    have hfindA : r.A.find? (fun z => z.x * s == y.x * s) = some y :=
      find?_unique_x hs_pos hA_nd hyA
    unfold actOn
    simp [hnoR, hnoS, hfindA]

theorem actOn_of_mem_R (δ : Rat) (r : Rule) (s x : Nat) (hx : x ∈ r.R) :
    actOn δ r s (x * s) = some none := by
  unfold actOn
  have hany : (r.R.any fun z => z * s == x * s) = true := by
    rw [List.any_eq_true]
    exact ⟨x, hx, by simp⟩
  simp [hany]

theorem roster_mem_base (N : Nat) (apps : List (Rule × Nat)) (j : Nat)
    (hj1 : 1 ≤ j) (hj2 : j ≤ N) (hnone : ∀ a ∈ apps, 2 * j ∉ velSet a) :
    ⟨2 * j, 0⟩ ∈ roster N apps := by
  rw [roster_eq_rowAt, List.mem_filterMap]
  refine ⟨2 * j - 1, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have h1 : 2 * j - 1 + 1 = 2 * j := by omega
    rw [h1]
    unfold rowAt
    have hfs : apps.findSome? (fun a => actOn (1 / ((N + 1 : Nat) : Rat)) a.1 a.2 (2 * j)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro a ha
      exact (actOn_eq_none_iff _ a.1 a.2 (2 * j)).mpr (hnone a ha)
    have hev : (2 * j) % 2 = 0 := by omega
    rw [hfs]
    simp [hev]

theorem roster_mem_rule (N : Nat) (apps : List (Rule × Nat)) (a : Rule × Nat) (y : RR)
    (hComb : CombHyp N apps) (hWF : ∀ b ∈ apps, RuleWF b.1)
    (ha : a ∈ apps) (hy : y ∈ a.1.S ++ a.1.A) :
    ⟨y.x * a.2, fract (y.α + y.β * (1 / ((N + 1 : Nat) : Rat)))⟩ ∈ roster N apps := by
  have ⟨hall, hpair⟩ := hComb
  have ha_hyp := hall a ha
  have hwf_a := hWF a ha
  have hs_odd : a.2 % 2 = 1 := ha_hyp.2.1
  have hLs : a.1.L * a.2 ≤ 2 * N := ha_hyp.2.2
  have hy_bounds : 0 < y.x ∧ y.x ≤ a.1.L := by
    rcases List.mem_append.mp hy with hyS | hyA
    · have hq := hwf_a.2.2.1 y.x (List.mem_append_right _ (List.mem_map_of_mem (f := RR.x) hyS))
      exact ⟨hq.1, hq.2.2⟩
    · have hodd := hwf_a.2.2.2.1 y hyA
      exact ⟨by omega, hodd.2⟩
  have hv_pos : 1 ≤ y.x * a.2 := by
    have : 1 * 1 ≤ y.x * a.2 := Nat.mul_le_mul hy_bounds.1 (by omega)
    omega
  have hv_le : y.x * a.2 ≤ 2 * N :=
    Nat.le_trans (Nat.mul_le_mul_right a.2 hy_bounds.2) hLs
  have hv_mem : y.x * a.2 ∈ velSet a := by
    unfold velSet
    rw [List.mem_map]
    refine ⟨y.x, ?_, rfl⟩
    simp only [List.mem_append]
    rcases List.mem_append.mp hy with hyS | hyA
    · exact Or.inl (Or.inr (List.mem_map_of_mem (f := RR.x) hyS))
    · exact Or.inr (List.mem_map_of_mem (f := RR.x) hyA)
  rw [roster_eq_rowAt, List.mem_filterMap]
  refine ⟨y.x * a.2 - 1, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have h1 : y.x * a.2 - 1 + 1 = y.x * a.2 := by omega
    rw [h1]
    unfold rowAt
    rw [findSome_actOn_eq _ apps a (y.x * a.2) hpair ha hv_mem]
    rw [actOn_of_mem_SA _ a.1 a.2 y hwf_a hs_odd hy]

/-! ### Exact roster cardinality (`N - gainSum apps`) -/

def evenKeep (i : Nat) : Option Runner :=
  if (i + 1) % 2 == 0 then some ⟨i + 1, 0⟩ else none

theorem countP_even_range : ∀ (n : Nat),
    ((List.range (2 * n)).filterMap evenKeep).length = n
  | 0 => rfl
  | n + 1 => by
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.filterMap_append, List.filterMap_append]
    rw [List.length_append, List.length_append, countP_even_range n]
    have h1 : evenKeep (2 * n) = none := by
      unfold evenKeep
      have : (2 * n + 1) % 2 = 1 := by omega
      simp [this]
    have h2' : evenKeep (2 * n + 1) = some ⟨2 * n + 2, 0⟩ := by
      unfold evenKeep
      have : (2 * n + 1 + 1) % 2 = 0 := by omega
      simp [this]
    simp [h1, h2']

theorem filterMap_isSome_length {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length = l.countP (fun x => (f x).isSome) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.countP_cons]
    cases h : f x <;> simp [ih]

theorem countP_congr_on {l : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.countP_cons]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem countP_flip_one (l : List Nat) (a : Nat) (p : Nat → Bool)
    (hl : l.Nodup) (ha : a ∈ l) (hpa : p a = false) :
    l.countP (fun x => if x == a then true else p x) = l.countP p + 1 := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp ha with hya | hmem
    · subst hya
      simp only [List.countP_cons]
      have hself : ((a == a) = true) := by simp
      have hpa_f : (p a = true) = False := by simp [hpa]
      have htail : ys.countP (fun x => if x == a then true else p x) = ys.countP p := by
        apply countP_congr_on
        intro x hx
        have hxa : x ≠ a := fun h => hl.1 (h ▸ hx)
        simp [hxa]
      rw [htail]
      simp [hpa]
    · simp only [List.countP_cons]
      have hya : y ≠ a := fun h => hl.1 (h ▸ hmem)
      have hsame : (if y == a then true else p y) = p y := by simp [hya]
      rw [hsame, ih hl.2 hmem]
      omega

theorem countP_change_on_subset (l sub : List Nat) (p q : Nat → Bool)
    (hl : l.Nodup) (hsub_nd : sub.Nodup) (hsub : ∀ x ∈ sub, x ∈ l)
    (hsame : ∀ x ∈ l, x ∉ sub → p x = q x)
    (hp : ∀ x ∈ sub, p x = false) (hq : ∀ x ∈ sub, q x = true) :
    l.countP q = l.countP p + sub.length := by
  induction sub generalizing p with
  | nil =>
    simp only [List.length_nil, Nat.add_zero]
    exact countP_congr_on (fun x hx => (hsame x hx (by simp)).symm)
  | cons a rest ih =>
    rw [List.nodup_cons] at hsub_nd
    let p' : Nat → Bool := fun x => if x == a then true else p x
    have hstep1 : l.countP p' = l.countP p + 1 :=
      countP_flip_one l a p hl (hsub a List.mem_cons_self) (hp a List.mem_cons_self)
    have hstep2 : l.countP q = l.countP p' + rest.length := by
      apply ih p' hsub_nd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      · intro x hxl hxrest
        by_cases hxa : x = a
        · subst hxa
          dsimp [p']
          simp [hq x List.mem_cons_self]
        · dsimp [p']
          have : (if x == a then true else p x) = p x := by simp [hxa]
          rw [this]
          exact hsame x hxl (by simp [hxa, hxrest])
      · intro x hxrest
        have hxa : x ≠ a := fun h => hsub_nd.1 (h ▸ hxrest)
        dsimp [p']
        have : (if x == a then true else p x) = p x := by simp [hxa]
        rw [this]
        exact hp x (List.mem_cons_of_mem _ hxrest)
      · intro x hxrest
        exact hq x (List.mem_cons_of_mem _ hxrest)
    simp only [List.length_cons]
    omega

theorem nodup_mul_right {l : List Nat} {s : Nat} (hs : 0 < s) (h : l.Nodup) :
    (l.map (· * s)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h.2⟩
    rintro ⟨y, hy, hmul⟩
    exact h.1 (Nat.eq_of_mul_eq_mul_right hs hmul ▸ hy)

theorem even_mul_right {x s : Nat} (hx : x % 2 = 0) : (x * s) % 2 = 0 := by
  rw [Nat.mul_mod, hx]; simp

theorem odd_mul_odd {x s : Nat} (hx : x % 2 = 1) (hs : s % 2 = 1) : (x * s) % 2 = 1 := by
  rw [Nat.mul_mod, hx, hs]

theorem roster_length_aux (N : Nat) (apps : List (Rule × Nat))
    (hComb : CombHyp N apps) (hWF : ∀ a ∈ apps, RuleWF a.1) :
    (roster N apps).length + (apps.map fun a => a.1.R.length).sum =
      N + (apps.map fun a => a.1.A.length).sum := by
  let δ : Rat := 1 / ((N + 1 : Nat) : Rat)
  let dom : List Nat := (List.range (2 * N)).map (· + 1)
  have hdom_nd : dom.Nodup := by dsimp [dom]; rw [range_succ_eq]; exact List.nodup_range'
  have hdom_mem : ∀ v, v ∈ dom ↔ 1 ≤ v ∧ v ≤ 2 * N := by
    intro v; dsimp [dom]; rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
    · intro ⟨h1, h2⟩; refine ⟨v - 1, ?_, by omega⟩; rw [List.mem_range]; omega
  have hlen_eq : ∀ as : List (Rule × Nat),
      (roster N as).length = dom.countP (fun v => (rowAt δ as v).isSome) := by
    intro as
    rw [roster_eq_rowAt]
    have hfm : ((List.range (2 * N)).filterMap fun i => rowAt δ as (i + 1)) =
        dom.filterMap (rowAt δ as) := by
      dsimp [dom]; rw [List.filterMap_map]; rfl
    rw [hfm, filterMap_isSome_length]
  rw [hlen_eq apps]
  induction apps with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    rw [← hlen_eq []]
    have hbase : roster N [] = (List.range (2 * N)).filterMap evenKeep := rfl
    rw [hbase, countP_even_range N]
  | cons a rest ih =>
    have ⟨hall, hpair⟩ := hComb
    rw [List.pairwise_cons] at hpair
    have hComb_rest : CombHyp N rest := ⟨fun b hb => hall b (List.mem_cons_of_mem _ hb), hpair.2⟩
    have hWF_rest : ∀ b ∈ rest, RuleWF b.1 := fun b hb => hWF b (List.mem_cons_of_mem _ hb)
    have ih_val := ih hComb_rest hWF_rest
    have ha_hyp := hall a List.mem_cons_self
    have hwf_a := hWF a List.mem_cons_self
    have hs_odd : a.2 % 2 = 1 := ha_hyp.2.1
    have hs_pos : 0 < a.2 := by omega
    have hLs : a.1.L * a.2 ≤ 2 * N := ha_hyp.2.2
    have ⟨hqs_nd, hA_nd, hqs_ev, hA_odd, _⟩ := hwf_a
    have ⟨hR_nd, _, hRS_disj⟩ := List.nodup_append.mp hqs_nd
    let Rset := a.1.R.map (· * a.2)
    let Aset := (a.1.A.map RR.x).map (· * a.2)
    let p_new : Nat → Bool := fun v => (rowAt δ (a :: rest) v).isSome
    let p_old : Nat → Bool := fun v => (rowAt δ rest v).isSome
    let p_mid : Nat → Bool := fun v => if Rset.elem v then false else p_old v
    have hrest_none : ∀ v ∈ velSet a, rest.findSome? (fun b => actOn δ b.1 b.2 v) = none := by
      intro v hv
      rw [List.findSome?_eq_none_iff]
      intro b hb
      exact (actOn_eq_none_iff δ b.1 b.2 v).mpr (fun hvb => hpair.1 b hb v hv hvb)
    have hR_sub : ∀ v ∈ Rset, v ∈ dom := by
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      have hxb := hqs_ev x (List.mem_append_left _ hx)
      rw [hdom_mem]
      refine ⟨?_, Nat.le_trans (Nat.mul_le_mul_right a.2 hxb.2.2) hLs⟩
      have : 1 * 1 ≤ x * a.2 := Nat.mul_le_mul hxb.1 hs_pos
      omega
    have hA_sub : ∀ v ∈ Aset, v ∈ dom := by
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hyb := hA_odd y hy
      rw [hdom_mem]
      refine ⟨?_, Nat.le_trans (Nat.mul_le_mul_right a.2 hyb.2) hLs⟩
      have : 1 * 1 ≤ y.x * a.2 := Nat.mul_le_mul (by omega) hs_pos
      omega
    have hcount1 : dom.countP p_old = dom.countP p_mid + Rset.length := by
      apply countP_change_on_subset dom Rset p_mid p_old hdom_nd (nodup_mul_right hs_pos hR_nd) hR_sub
      · intro v _ hnot
        have hel : Rset.elem v = false := by
          cases h : Rset.elem v with
          | false => rfl
          | true => exact absurd (List.mem_of_elem_eq_true h) hnot
        dsimp [p_mid]; rw [hel]; rfl
      · intro v hv
        have hel : Rset.elem v = true := List.elem_eq_true_of_mem hv
        dsimp [p_mid]; rw [hel]; rfl
      · intro v hv
        have hv_vel : v ∈ velSet a := by
          unfold velSet; simp only [List.map_append]
          exact List.mem_append_left _ (List.mem_append_left _ hv)
        have hfn := hrest_none v hv_vel
        rw [List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        have hxev : (x * a.2) % 2 = 0 :=
          even_mul_right (hqs_ev x (List.mem_append_left _ hx)).2.1
        dsimp [p_old, rowAt]
        rw [hfn]
        simp [hxev]
    have hcount2 : dom.countP p_new = dom.countP p_mid + Aset.length := by
      apply countP_change_on_subset dom Aset p_mid p_new hdom_nd (nodup_mul_right hs_pos hA_nd) hA_sub
      · intro v _ hnotA
        by_cases hvel : v ∈ velSet a
        · unfold velSet at hvel
          simp only [List.map_append, List.mem_append] at hvel
          rcases hvel with (hR | hS) | hA
          · have hel : Rset.elem v = true := List.elem_eq_true_of_mem hR
            rw [List.mem_map] at hR
            obtain ⟨x, hx, rfl⟩ := hR
            dsimp [p_new, p_mid, rowAt]
            rw [hel, List.findSome?_cons, actOn_of_mem_R δ a.1 a.2 x hx]
            rfl
          · have hnotR : Rset.elem v = false := by
              cases h : Rset.elem v with
              | false => rfl
              | true =>
                have hmR := List.mem_of_elem_eq_true h
                rw [List.mem_map] at hmR hS
                obtain ⟨x1, hx1, he1⟩ := hmR
                obtain ⟨x2, hx2, he2⟩ := hS
                have hxeq : x1 = x2 := Nat.eq_of_mul_eq_mul_right hs_pos (he1.trans he2.symm)
                exact (hRS_disj x1 hx1 x2 hx2 hxeq).elim
            have hfn := hrest_none v (by
              unfold velSet; simp only [List.map_append, List.mem_append]; exact Or.inl (Or.inr hS))
            rw [List.mem_map] at hS
            obtain ⟨x, hx, rfl⟩ := hS
            rw [List.mem_map] at hx
            obtain ⟨y, hy, rfl⟩ := hx
            have hyev : (y.x * a.2) % 2 = 0 :=
              even_mul_right (hqs_ev y.x (List.mem_append_right _ (List.mem_map_of_mem (f := RR.x) hy))).2.1
            dsimp [p_new, p_mid, p_old, rowAt]
            rw [hnotR, hfn, List.findSome?_cons,
              actOn_of_mem_SA δ a.1 a.2 y hwf_a hs_odd (List.mem_append_left _ hy)]
            simp [hyev]
          · exact absurd hA hnotA
        · have hnotR : Rset.elem v = false := by
            cases h : Rset.elem v with
            | false => rfl
            | true =>
              have hmR := List.mem_of_elem_eq_true h
              refine absurd ?_ hvel
              unfold velSet; simp only [List.map_append, List.mem_append]; exact Or.inl (Or.inl hmR)
          have hact_none : actOn δ a.1 a.2 v = none := (actOn_eq_none_iff δ a.1 a.2 v).mpr hvel
          dsimp [p_new, p_mid, p_old, rowAt]
          rw [hnotR, List.findSome?_cons, hact_none]
          rfl
      · intro v hvA
        have hnotR : Rset.elem v = false := by
          cases h : Rset.elem v with
          | false => rfl
          | true =>
            have hmR := List.mem_of_elem_eq_true h
            rw [List.mem_map] at hmR hvA
            obtain ⟨x1, hx1, he1⟩ := hmR
            obtain ⟨x2, hx2, he2⟩ := hvA
            rw [List.mem_map] at hx2
            obtain ⟨y, hy, rfl⟩ := hx2
            have h1 : (x1 * a.2) % 2 = 0 :=
              even_mul_right (hqs_ev x1 (List.mem_append_left _ hx1)).2.1
            have h2 : (y.x * a.2) % 2 = 1 :=
              odd_mul_odd (hA_odd y hy).1 hs_odd
            rw [he1, ← he2] at h1
            omega
        have hfn := hrest_none v (by
          unfold velSet; simp only [List.map_append, List.mem_append]; exact Or.inr hvA)
        rw [List.mem_map] at hvA
        obtain ⟨x, hx, rfl⟩ := hvA
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hyodd : (y.x * a.2) % 2 = 1 := odd_mul_odd (hA_odd y hy).1 hs_odd
        dsimp [p_mid, p_old, rowAt]
        rw [hnotR, hfn]
        simp [hyodd]
      · intro v hvA
        rw [List.mem_map] at hvA
        obtain ⟨x, hx, rfl⟩ := hvA
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        dsimp [p_new, rowAt]
        rw [List.findSome?_cons, actOn_of_mem_SA δ a.1 a.2 y hwf_a hs_odd (List.mem_append_right _ hy)]
        rfl
    have hRlen : Rset.length = a.1.R.length := List.length_map _
    have hAlen : Aset.length = a.1.A.length := by dsimp [Aset]; simp
    simp only [List.map_cons, List.sum_cons]
    dsimp [p_new, p_old] at hcount1 hcount2
    omega

theorem sum_sub_eq (apps : List (Rule × Nat)) (hWF : ∀ a ∈ apps, RuleWF a.1) :
    (apps.map fun a => a.1.R.length).sum =
      (apps.map fun a => a.1.A.length).sum + gainSum apps := by
  unfold gainSum gain
  induction apps with
  | nil => rfl
  | cons a rest ih =>
    have ha := (hWF a List.mem_cons_self).2.2.2.2
    have hrest := ih (fun b hb => hWF b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem roster_length (N : Nat) (apps : List (Rule × Nat))
    (hComb : CombHyp N apps) (hWF : ∀ a ∈ apps, RuleWF a.1) :
    (roster N apps).length = N - gainSum apps ∧ gainSum apps ≤ N := by
  have h1 := roster_length_aux N apps hComb hWF
  have h2 := sum_sub_eq apps hWF
  omega

/-! ## 3. The general-`N` combination theorem over `Rat` -/

theorem gcd_mod_half (k : Int) (q : Nat) (hq_pos : 0 < q) (hq_ev : q % 2 = 0)
    (hg : Nat.gcd k.natAbs (q / 2) = 1) :
    Nat.gcd (k % (q : Int)).toNat (q / 2) = 1 := by
  let k0 : Nat := (k % (q : Int)).toNat
  let g := Nat.gcd k0 (q / 2)
  have hk0_nonneg : 0 ≤ k % (q : Int) := Int.emod_nonneg k (by omega)
  have hk0_cast : (k0 : Int) = k % (q : Int) := Int.toNat_of_nonneg hk0_nonneg
  have hdiv_eq : (q : Int) * (k / (q : Int)) + (k0 : Int) = k := by
    rw [hk0_cast]
    exact Int.mul_ediv_add_emod k (q : Int)
  have hg_k0 : g ∣ k0 := Nat.gcd_dvd_left k0 (q / 2)
  have hg_q2 : g ∣ (q / 2) := Nat.gcd_dvd_right k0 (q / 2)
  have hg_q : g ∣ q := by
    obtain ⟨c, hc⟩ := hg_q2
    refine ⟨2 * c, ?_⟩
    have hq2 : 2 * (q / 2) = q := by omega
    rw [← hq2, hc, ← Nat.mul_assoc, Nat.mul_comm 2 g, Nat.mul_assoc]
  have hgZ_k0 : (g : Int) ∣ (k0 : Int) := Int.natAbs_dvd_natAbs.mp (by simpa using hg_k0)
  have hgZ_q : (g : Int) ∣ (q : Int) := Int.natAbs_dvd_natAbs.mp (by simpa using hg_q)
  have hgZ_k : (g : Int) ∣ k := by
    obtain ⟨c1, hc1⟩ := hgZ_q
    obtain ⟨c2, hc2⟩ := hgZ_k0
    let q0 : Int := k / (q : Int)
    have hdiv' : (q : Int) * q0 + (k0 : Int) = k := hdiv_eq
    refine ⟨c1 * q0 + c2, ?_⟩
    calc
      k = (q : Int) * q0 + (k0 : Int) := hdiv'.symm
      _ = ((g : Int) * c1) * q0 + (g : Int) * c2 := by rw [hc1, hc2]
      _ = (g : Int) * (c1 * q0 + c2) := by rw [Int.mul_assoc, ← Int.mul_add]
  have hg_k : g ∣ k.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hgZ_k
    simpa using this
  have hg_1 : g ∣ 1 := hg ▸ Nat.dvd_gcd hg_k hg_q2
  exact Nat.eq_one_of_dvd_one hg_1

theorem combination_cover (N : Nat) (hN : 1 ≤ N) (apps : List (Rule × Nat))
    (hComb : CombHyp N apps) (hWF : ∀ a ∈ apps, RuleWF a.1) (hFC : ∀ a ∈ apps, FC a.1) :
    QCover (roster N apps) (1 / ((N + 1 : Nat) : Rat)) := by
  intro t
  let δ : Rat := 1 / ((N + 1 : Nat) : Rat)
  have hMpos : (0 : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hδ_pos : (0 : Rat) < δ := by
    dsimp [δ]
    rw [← Rat.not_le]
    intro hle
    have h2 := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hMpos)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hMpos), Rat.zero_mul] at h2
    have h10 : ¬ ((1 : Rat) ≤ 0) := by decide +kernel
    exact h10 h2
  have hδ_nonneg : (0 : Rat) ≤ δ := Rat.le_of_lt hδ_pos
  obtain ⟨j0, hj01, hj02, hj0nd⟩ := dirichlet_even_cover N hN t
  let P : Nat → Prop := fun j => 1 ≤ j ∧ j ≤ N ∧ nd (((2 * j : Nat) : Rat) * t) ≤ δ
  obtain ⟨j, _, ⟨hj1, hj2, hjnd⟩, hjmin⟩ := exists_min_nat (P := P) j0 ⟨hj01, hj02, hj0nd⟩
  have hmin' : ∀ j' : Nat, 1 ≤ j' → j' < j → ¬ nd (((2 * j' : Nat) : Rat) * t) ≤ δ := by
    intro j' hj'1 hj'lt hnd'
    exact hjmin j' hj'lt ⟨hj'1, by omega, hnd'⟩
  by_cases hhit : ∃ a ∈ apps, 2 * j ∈ velSet a
  · obtain ⟨a, ha, hv_mem⟩ := hhit
    have ⟨hall, _⟩ := hComb
    have ha_hyp := hall a ha
    have hwf_a := hWF a ha
    have hs_odd : a.2 % 2 = 1 := ha_hyp.2.1
    have hs_pos : 0 < a.2 := by omega
    have hq_ex : ∃ q ∈ a.1.qs, q * a.2 = 2 * j := by
      unfold velSet at hv_mem
      rw [List.mem_map] at hv_mem
      obtain ⟨x, hx, hmul⟩ := hv_mem
      rw [List.mem_append] at hx
      rcases hx with hqs | hA
      · exact ⟨x, hqs, hmul⟩
      · rw [List.mem_map] at hA
        obtain ⟨y, hy, rfl⟩ := hA
        have hodd_mul : (y.x * a.2) % 2 = 1 := odd_mul_odd (hwf_a.2.2.2.1 y hy).1 hs_odd
        rw [hmul] at hodd_mul
        omega
    obtain ⟨q, hq_mem, hq_mul⟩ := hq_ex
    have hq_props := hwf_a.2.2.1 q hq_mem
    have hq_pos : 0 < q := hq_props.1
    have hq_ev : q % 2 = 0 := hq_props.2.1
    obtain ⟨k, hk⟩ := (nd_le_iff (((2 * j : Nat) : Rat) * t) δ).mp hjnd
    have hcop_j : Nat.gcd k.natAbs j = 1 := min_hit_coprime j t δ k hj1 hδ_nonneg hk hmin'
    have hq2_dvd_j : (q / 2) ∣ j := by
      refine ⟨a.2, ?_⟩
      have hq2 : 2 * (q / 2) = q := by omega
      have h2j : 2 * ((q / 2) * a.2) = 2 * j := by
        rw [← Nat.mul_assoc, hq2, hq_mul]
      omega
    have hcop_q2 : Nat.gcd k.natAbs (q / 2) = 1 := by
      let g := Nat.gcd k.natAbs (q / 2)
      have hg1 : g ∣ k.natAbs := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ j := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hq2_dvd_j
      exact Nat.eq_one_of_dvd_one (hcop_j ▸ Nat.dvd_gcd hg1 hg2)
    let k0 : Nat := (k % (q : Int)).toNat
    have hk0_nonneg : 0 ≤ k % (q : Int) := Int.emod_nonneg k (by omega)
    have hk0_ltZ : k % (q : Int) < (q : Int) := Int.emod_lt_of_pos k (by omega)
    have hk0_lt : k0 < q := by dsimp [k0]; omega
    have hk0_gcd : Nat.gcd k0 (q / 2) = 1 := gcd_mod_half k q hq_pos hq_ev hcop_q2
    let z : Rat := (((2 * j : Nat) : Rat) * t - (k : Rat)) / δ
    rw [abs_le_iff] at hk
    have hz_lo : -1 ≤ z := by
      dsimp [z]
      exact le_div_of_mul_le hδ_pos (by grind)
    have hz_hi : z ≤ 1 := by
      dsimp [z]
      exact div_le_of_le_mul hδ_pos (by grind)
    obtain ⟨y, hy_mem, halign, hz1, hz2⟩ := hFC a ha q hq_mem k0 hk0_lt hk0_gcd z hz_lo hz_hi
    refine ⟨⟨y.x * a.2, fract (y.α + y.β * δ)⟩,
      roster_mem_rule N apps a y hComb hWF ha hy_mem, ?_⟩
    obtain ⟨m1, hm1⟩ := halign
    let m0 : Int := k / (q : Int)
    have hk_decomp : (q : Int) * m0 + (k0 : Int) = k := by
      have hcast : (k0 : Int) = k % (q : Int) := Int.toNat_of_nonneg hk0_nonneg
      dsimp [m0]; rw [hcast]
      exact Int.mul_ediv_add_emod k (q : Int)
    have hk_rat : (k : Rat) = (q : Rat) * (m0 : Rat) + (k0 : Rat) := by
      have hc : (((q : Int) * m0 + (k0 : Int) : Int) : Rat) = (k : Rat) := by rw [hk_decomp]
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast] at hc
      exact hc.symm
    have hyx_pos : 0 < y.x := by
      rcases List.mem_append.mp hy_mem with hyS | hyA
      · exact (hwf_a.2.2.1 y.x (List.mem_append_right _ (List.mem_map_of_mem (f := RR.x) hyS))).1
      · have := (hwf_a.2.2.2.1 y hyA).1; omega
    have hyxR_pos : (0 : Rat) < (y.x : Rat) := Rat.natCast_pos.mpr hyx_pos
    have hqR_pos : (0 : Rat) < (q : Rat) := Rat.natCast_pos.mpr hq_pos
    have hwt : ((q : Rat) * (a.2 : Rat)) * t = (k : Rat) + δ * z := by
      have hcast_mul : ((2 * j : Nat) : Rat) = (q : Rat) * (a.2 : Rat) := by
        rw [← hq_mul, Rat.natCast_mul]
      rw [← hcast_mul]
      dsimp [z]
      grind
    let fl : Int := (y.α + y.β * δ).floor
    let J : Int := (y.x : Int) * m0 + m1 + fl
    rw [nd_le_iff]
    refine ⟨J, ?_⟩
    have hJ_rat : (J : Rat) = (y.x : Rat) * (m0 : Rat) + (m1 : Rat) + (fl : Rat) := by
      dsimp [J]
      rw [Rat.intCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
    have hm1' : (m1 : Rat) = (y.x : Rat) * (k0 : Rat) / (q : Rat) - y.α := by
      rw [← hm1, Rat.natCast_mul]
    have halg : ((y.x * a.2 : Nat) : Rat) * t - fract (y.α + y.β * δ) - (J : Rat) =
        δ * ((y.x : Rat) * z / (q : Rat) - y.β) := by
      unfold fract
      dsimp [fl] at hJ_rat
      rw [Rat.natCast_mul, Rat.mul_assoc ((y.x : Rat)) ((a.2 : Rat)) t, hJ_rat, hm1']
      have hst : (a.2 : Rat) * t = ((k : Rat) + δ * z) / (q : Rat) := by grind
      rw [hst, hk_rat]
      grind
    rw [halg]
    unfold zlo at hz1
    unfold zhi at hz2
    have hlo_b : y.β - 1 ≤ (y.x : Rat) * z / (q : Rat) := by
      have h1 := LNCover.le_mul_of_div_le hyxR_pos hz1
      have h2 : (y.β - 1) * (q : Rat) ≤ ((y.x : Rat) * z) := by grind
      exact le_div_of_mul_le hqR_pos h2
    have hhi_b : (y.x : Rat) * z / (q : Rat) ≤ y.β + 1 := by
      have h1 := LNCover.mul_le_of_le_div hyxR_pos hz2
      have h2 : ((y.x : Rat) * z) ≤ (y.β + 1) * (q : Rat) := by grind
      exact div_le_of_le_mul hqR_pos h2
    apply LNCover.abs_le_of
    · have h1 : (-1 : Rat) ≤ (y.x : Rat) * z / (q : Rat) - y.β := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hδ_nonneg
      grind
    · have h1 : (y.x : Rat) * z / (q : Rat) - y.β ≤ 1 := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hδ_nonneg
      grind
  · have hnone : ∀ a ∈ apps, 2 * j ∉ velSet a := fun a ha hmem => hhit ⟨a, ha, hmem⟩
    refine ⟨⟨2 * j, 0⟩, roster_mem_base N apps j hj1 hj2 hnone, ?_⟩
    have hsub0 : (((2 * j : Nat) : Rat) * t - 0) = ((2 * j : Nat) : Rat) * t := by grind
    rw [hsub0]
    exact hjnd

/-- **Master general-`N` Combination Theorem.** -/
theorem combination_theorem (N : Nat) (hN : 1 ≤ N) (apps : List (Rule × Nat))
    (hComb : CombHyp N apps) (hWF : ∀ a ∈ apps, RuleWF a.1) (hFC : ∀ a ∈ apps, FC a.1) :
    (roster N apps).length = N - gainSum apps ∧
    gainSum apps ≤ N ∧
    ((roster N apps).map Runner.v).Nodup ∧
    (∀ r ∈ roster N apps, 0 < r.v ∧ r.v ≤ 2 * N) ∧
    QCover (roster N apps) (1 / ((N + 1 : Nat) : Rat)) := by
  have hlen := roster_length N apps hComb hWF
  exact ⟨hlen.1, hlen.2, roster_nodup N apps, roster_pos_le N apps,
    combination_cover N hN apps hComb hWF hFC⟩

/-! ## 4. General-`N` padding theorem (`GainQ n (N - n)` for all `n ≥ N - gainSum apps`) -/

def padRunners (start count : Nat) : List Runner :=
  (List.range count).map fun i => ⟨start + 1 + i, 0⟩

theorem padRunners_length (start count : Nat) : (padRunners start count).length = count := by
  unfold padRunners; simp

theorem padRunners_v (start count : Nat) :
    (padRunners start count).map Runner.v = (List.range count).map (fun i => start + 1 + i) := by
  unfold padRunners; rw [List.map_map]; rfl

theorem padRunners_nodup (start count : Nat) : ((padRunners start count).map Runner.v).Nodup := by
  rw [padRunners_v]
  have heq : (List.range count).map (fun i => start + 1 + i) = List.range' (start + 1) count := by
    induction count with
    | zero => rfl
    | succ c ih =>
      rw [List.range_succ, List.map_append, ih, List.range'_concat]
      simp [Nat.add_assoc]
  rw [heq]
  exact List.nodup_range'

theorem padRunners_gt (start count : Nat) :
    ∀ r ∈ padRunners start count, start < r.v := by
  intro r hr
  unfold padRunners at hr
  rw [List.mem_map] at hr
  obtain ⟨i, _, rfl⟩ := hr
  dsimp
  omega

theorem combination_pad_gain (N n : Nat) (hN : 1 ≤ N) (apps : List (Rule × Nat))
    (hComb : CombHyp N apps) (hWF : ∀ a ∈ apps, RuleWF a.1) (hFC : ∀ a ∈ apps, FC a.1)
    (hn : N - gainSum apps ≤ n) :
    GainQ n ((N : Rat) - (n : Rat)) := by
  obtain ⟨hlen, _, hnd, hbounds, hcov⟩ := combination_theorem N hN apps hComb hWF hFC
  let k := n - (N - gainSum apps)
  let sys := roster N apps ++ padRunners (2 * N) k
  refine ⟨sys, ?_, ?_, ?_, ?_⟩
  · dsimp [sys]
    rw [List.length_append, hlen, padRunners_length]
    omega
  · dsimp [sys]
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, padRunners_nodup (2 * N) k, ?_⟩
    intro v1 hv1 v2 hv2 hv_eq
    subst hv_eq
    rw [List.mem_map] at hv1
    rw [List.mem_map] at hv2
    obtain ⟨r1, hr1, rfl⟩ := hv1
    obtain ⟨r2, hr2, heq⟩ := hv2
    have hle := (hbounds r1 hr1).2
    have hgt := padRunners_gt (2 * N) k r2 hr2
    rw [heq] at hgt
    omega
  · intro r hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · exact (hbounds r hr1).1
    · have hgt := padRunners_gt (2 * N) k r hr2
      omega
  · have hrad : (1 : Rat) / ((n : Rat) + 1 + ((N : Rat) - (n : Rat))) =
        1 / ((N + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]
      grind
    rw [hrad]
    exact qcover_pad hcov (padRunners (2 * N) k)

/-! ## 5. Unconditional all-`N` scale disjointness for `scheme N` and `scheme81 N` -/

def stripCount (p : Nat) : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n ≠ 0 && n % p == 0 then
      let res := stripCount p fuel (n / p)
      (res.1 + 1, res.2)
    else
      (0, n)

theorem stripPow_fuel_irrel (p : Nat) (hp : 1 < p) :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → stripPow p f1 n = stripPow p f2 n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | _ + 1, 0, n, _, h2 => by
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | f1 + 1, f2 + 1, n, h1, h2 => by
    unfold stripPow
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hmod : n % p = 0
      · have hdiv : n / p < n := Nat.div_lt_self (by omega) hp
        simp only [hn0, ne_eq, not_false_eq_true, decide_true, hmod, beq_self_eq_true,
          Bool.and_self, ↓reduceIte]
        exact stripPow_fuel_irrel p hp f1 f2 (n / p) (by omega) (by omega)
      · simp [hn0, hmod]

theorem stripCount_spec (p : Nat) (hp : 1 < p) :
    ∀ (fuel n : Nat), 0 < n → n ≤ fuel →
      let r := stripCount p fuel n
      n = (p ^ r.1) * r.2 ∧ 0 < r.2 ∧ r.2 % p ≠ 0 ∧ r.2 = stripPow p fuel n
  | 0, n, hn, hle => by omega
  | fuel + 1, n, hn, hle => by
    dsimp only
    unfold stripCount stripPow
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    by_cases hdiv : n % p = 0
    · simp only [hn0, ne_eq, not_false_eq_true, decide_true, hdiv, beq_self_eq_true,
        Bool.and_self, ↓reduceIte]
      have hq_lt : n / p < n := Nat.div_lt_self hn hp
      have hq_pos : 0 < n / p := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdiv
        have hk_pos : 0 < k := by
          by_cases hk0 : k = 0
          · subst hk0; omega
          · omega
        have : n / p = k := by rw [hk, Nat.mul_div_right k (by omega)]
        omega
      have ih := stripCount_spec p hp fuel (n / p) hq_pos (by omega)
      dsimp only at ih
      refine ⟨?_, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      have hmul : (n / p) * p = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
      calc
        n = p * (n / p) := by rw [Nat.mul_comm, hmul]
        _ = p * (p ^ (stripCount p fuel (n / p)).1 * (stripCount p fuel (n / p)).2) := by
          rw [← ih.1]
        _ = (p ^ (stripCount p fuel (n / p)).1 * p) * (stripCount p fuel (n / p)).2 := by
          simp [Nat.mul_comm, Nat.mul_left_comm]
        _ = p ^ ((stripCount p fuel (n / p)).1 + 1) * (stripCount p fuel (n / p)).2 := by
          rw [← Nat.pow_succ]
    · simp only [hn0, ne_eq, not_false_eq_true, decide_true, Bool.true_and, beq_iff_eq, hdiv,
        ↓reduceIte, Nat.pow_zero, Nat.one_mul]
      exact ⟨trivial, hn, trivial, trivial⟩

theorem stripCount_mul_pow (p : Nat) (hp : 1 < p) :
    ∀ (e b : Nat), 0 < b → b % p ≠ 0 →
      ∀ fuel, (p ^ e) * b ≤ fuel → stripCount p fuel ((p ^ e) * b) = (e, b)
  | 0, b, hb, hmod, fuel, hle => by
    cases fuel with
    | zero => simp [Nat.pow_zero] at hle; omega
    | succ f =>
      unfold stripCount
      simp only [Nat.pow_zero, Nat.one_mul]
      have hb0 : b ≠ 0 := Nat.ne_of_gt hb
      simp [hb0, hmod]
  | e + 1, b, hb, hmod, fuel, hle => by
    have hpe_pos : 0 < p ^ (e + 1) := Nat.pow_pos (by omega)
    have hn_pos : 0 < p ^ (e + 1) * b := Nat.mul_pos hpe_pos hb
    have hn0 : p ^ (e + 1) * b ≠ 0 := Nat.ne_of_gt hn_pos
    cases fuel with
    | zero => omega
    | succ f =>
      unfold stripCount
      have hdiv0 : (p ^ (e + 1) * b) % p = 0 := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc]
        exact Nat.mul_mod_right p _
      simp only [hn0, ne_eq, not_false_eq_true, decide_true, hdiv0, beq_self_eq_true,
        Bool.and_self, ↓reduceIte]
      have hquot : p ^ (e + 1) * b / p = p ^ e * b := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc]
        exact Nat.mul_div_right _ (by omega)
      rw [hquot]
      have hlt : p ^ e * b < p ^ (e + 1) * b := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc]
        have h1 : 1 * (p ^ e * b) < p * (p ^ e * b) :=
          Nat.mul_lt_mul_of_pos_right hp (Nat.mul_pos (Nat.pow_pos (by omega)) hb)
        simpa using h1
      rw [stripCount_mul_pow p hp e b hb hmod f (by omega)]

def decodeScale243 (v : Nat) : Nat :=
  let (_, n1) := stripCount 2 v v
  let (e3, n2) := stripCount 3 n1 n1
  let (e5, b) := stripCount 5 n2 n2
  (243 ^ (e3 / 5)) * (25 ^ (e5 / 2)) * b

def decodeScale81 (v : Nat) : Nat :=
  let (e2, n1) := stripCount 2 v v
  let (e3, n2) := stripCount 3 n1 n1
  let (e5, b) := stripCount 5 n2 n2
  let i := if e2 == 0 && e5 % 2 == 0 && e3 % 4 == 0 && decide (4 ≤ e3) then (e3 - 4) / 4 else e3 / 4
  (81 ^ i) * (25 ^ (e5 / 2)) * b

def isScale81 (s : Nat) : Bool :=
  s % 2 == 1 && Nat.gcd (stripPow 25 s (stripPow 81 s s)) 30 == 1

def schemeApps81 (r3 r2 r1 : Rule) (N : Nat) : List (Rule × Nat) :=
  ((List.range (2 * N / 192 + 1)).filter isScale81).filterMap fun s =>
    if 432 * s ≤ 2 * N then some (r3, s)
    else if 240 * s ≤ 2 * N then some (r2, s)
    else if 192 * s ≤ 2 * N then some (r1, s)
    else none

def scheme81 (N : Nat) : List (Rule × Nat) := schemeApps81 t2421 t1917 sec3 N
def G81 (N : Nat) : Nat := gainSum (scheme81 N)

def U33 : List Nat :=
  [3, 4, 5, 8, 9, 12, 15, 16, 20, 24, 27, 32, 36, 40, 45, 48, 60,
   64, 72, 80, 81, 96, 108, 120, 128, 135, 144, 180, 192, 216, 240, 384, 432]

theorem sub_U33 :
    (∀ x ∈ (t2421.qs ++ t2421.A.map RR.x), x ∈ U33) ∧
    (∀ x ∈ (t1917.qs ++ t1917.A.map RR.x), x ∈ U33) ∧
    (∀ x ∈ (sec3.qs ++ sec3.A.map RR.x), x ∈ U33) := by
  decide +kernel

def expOf (x : Nat) : Nat × Nat × Nat :=
  let (a, n1) := stripCount 2 x x
  let (c, n2) := stripCount 3 n1 n1
  let (d, _) := stripCount 5 n2 n2
  (a, c, d)

theorem U33_factor_check :
    U33.all (fun x =>
      let (a, c, d) := expOf x
      decide (x = (2 ^ a) * (3 ^ c) * (5 ^ d) ∧ c ≤ 4 ∧ d ≤ 1 ∧
        (c = 4 → a = 0 ∧ d = 0) ∧ (c = 0 → 0 < a ∨ d = 1))) = true := by
  decide +kernel

theorem isScale_decomp {s : Nat} (hs : isScale s = true) :
    ∃ i j b : Nat, s = (243 ^ i) * (25 ^ j) * b ∧ 0 < b ∧ b % 2 ≠ 0 ∧ b % 3 ≠ 0 ∧ b % 5 ≠ 0 := by
  unfold isScale at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨hs_odd, hgcd⟩ := hs
  have hs_pos : 0 < s := by omega
  let r1 := stripCount 243 s s
  have h1 := stripCount_spec 243 (by decide) s s hs_pos (Nat.le_refl s)
  dsimp only at h1
  let r2 := stripCount 25 r1.2 r1.2
  have h2 := stripCount_spec 25 (by decide) r1.2 r1.2 h1.2.1 (Nat.le_refl _)
  dsimp only at h2
  have hr1_le : r1.2 ≤ s := by
    have hp : 1 ≤ 243 ^ r1.1 := Nat.pow_pos (by decide)
    have hmul : 1 * r1.2 ≤ 243 ^ r1.1 * r1.2 := Nat.mul_le_mul_right r1.2 hp
    rw [← h1.1] at hmul
    simpa using hmul
  have hb_eq : r2.2 = stripPow 25 s (stripPow 243 s s) := by
    rw [← h1.2.2.2]
    exact h2.2.2.2.trans (stripPow_fuel_irrel 25 (by decide) r1.2 s r1.2 (Nat.le_refl _) hr1_le)
  rw [← hb_eq] at hgcd
  refine ⟨r1.1, r2.1, r2.2, ?_, h2.2.1, ?_, ?_, ?_⟩
  · rw [h1.1, h2.1, Nat.mul_assoc]
  · intro h2m
    have h2d : 2 ∣ Nat.gcd r2.2 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2m) (by decide)
    rw [hgcd] at h2d
    exact absurd (Nat.eq_one_of_dvd_one h2d) (by decide)
  · intro h3m
    have h3d : 3 ∣ Nat.gcd r2.2 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3m) (by decide)
    rw [hgcd] at h3d
    exact absurd (Nat.eq_one_of_dvd_one h3d) (by decide)
  · intro h5m
    have h5d : 5 ∣ Nat.gcd r2.2 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h5m) (by decide)
    rw [hgcd] at h5d
    exact absurd (Nat.eq_one_of_dvd_one h5d) (by decide)

theorem isScale81_decomp {s : Nat} (hs : isScale81 s = true) :
    ∃ i j b : Nat, s = (81 ^ i) * (25 ^ j) * b ∧ 0 < b ∧ b % 2 ≠ 0 ∧ b % 3 ≠ 0 ∧ b % 5 ≠ 0 := by
  unfold isScale81 at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨hs_odd, hgcd⟩ := hs
  have hs_pos : 0 < s := by omega
  let r1 := stripCount 81 s s
  have h1 := stripCount_spec 81 (by decide) s s hs_pos (Nat.le_refl s)
  dsimp only at h1
  let r2 := stripCount 25 r1.2 r1.2
  have h2 := stripCount_spec 25 (by decide) r1.2 r1.2 h1.2.1 (Nat.le_refl _)
  dsimp only at h2
  have hr1_le : r1.2 ≤ s := by
    have hp : 1 ≤ 81 ^ r1.1 := Nat.pow_pos (by decide)
    have hmul : 1 * r1.2 ≤ 81 ^ r1.1 * r1.2 := Nat.mul_le_mul_right r1.2 hp
    rw [← h1.1] at hmul
    simpa using hmul
  have hb_eq : r2.2 = stripPow 25 s (stripPow 81 s s) := by
    rw [← h1.2.2.2]
    exact h2.2.2.2.trans (stripPow_fuel_irrel 25 (by decide) r1.2 s r1.2 (Nat.le_refl _) hr1_le)
  rw [← hb_eq] at hgcd
  refine ⟨r1.1, r2.1, r2.2, ?_, h2.2.1, ?_, ?_, ?_⟩
  · rw [h1.1, h2.1, Nat.mul_assoc]
  · intro h2m
    have h2d : 2 ∣ Nat.gcd r2.2 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2m) (by decide)
    rw [hgcd] at h2d
    exact absurd (Nat.eq_one_of_dvd_one h2d) (by decide)
  · intro h3m
    have h3d : 3 ∣ Nat.gcd r2.2 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3m) (by decide)
    rw [hgcd] at h3d
    exact absurd (Nat.eq_one_of_dvd_one h3d) (by decide)
  · intro h5m
    have h5d : 5 ∣ Nat.gcd r2.2 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h5m) (by decide)
    rw [hgcd] at h5d
    exact absurd (Nat.eq_one_of_dvd_one h5d) (by decide)

theorem pow_243_eq (i : Nat) : 243 ^ i = 3 ^ (5 * i) := by
  have h : (243 : Nat) = 3 ^ 5 := by decide
  rw [h, ← Nat.pow_mul]

theorem pow_81_eq (i : Nat) : 81 ^ i = 3 ^ (4 * i) := by
  have h : (81 : Nat) = 3 ^ 4 := by decide
  rw [h, ← Nat.pow_mul]

theorem pow_25_eq (j : Nat) : 25 ^ j = 5 ^ (2 * j) := by
  have h : (25 : Nat) = 5 ^ 2 := by decide
  rw [h, ← Nat.pow_mul]

theorem mod_not_zero_mul {p x y : Nat} (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hx : x % p ≠ 0) (hy : y % p ≠ 0) : (x * y) % p ≠ 0 := by
  rw [Nat.mul_mod]
  rcases hp with rfl | rfl | rfl
  · have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    rw [hx1, hy1]; decide
  · have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hx3 with h1 | h1 <;> rcases hy3 with h2 | h2 <;> rw [h1, h2] <;> decide
  · have hx5 : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hy5 : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
    rcases hx5 with h1 | h1 | h1 | h1 <;>
      rcases hy5 with h2 | h2 | h2 | h2 <;> rw [h1, h2] <;> decide

theorem mod_not_zero_pow {p q : Nat} (hp : p = 2 ∨ p = 3 ∨ p = 5) (hq : q % p ≠ 0) :
    ∀ k : Nat, (q ^ k) % p ≠ 0
  | 0 => by simp; rcases hp with rfl | rfl | rfl <;> decide
  | k + 1 => by
    rw [Nat.pow_succ]
    exact mod_not_zero_mul hp (mod_not_zero_pow hp hq k) hq

theorem decodeScale243_eq {s x : Nat} (hs : isScale s = true) (hx : x ∈ U33) :
    decodeScale243 (x * s) = s := by
  obtain ⟨i, j, b, rfl, hb_pos, hb2, hb3, hb5⟩ := isScale_decomp hs
  have hU := U33_factor_check
  rw [List.all_eq_true] at hU
  have hx_prop := hU x hx
  revert hx_prop
  generalize expOf x = t
  rcases t with ⟨a, c, d⟩
  intro hx_prop
  simp only [decide_eq_true_eq] at hx_prop
  obtain ⟨hxfac, hc4, hd1, _, _⟩ := hx_prop
  let n2 := (5 ^ (2 * j + d)) * b
  let n1 := (3 ^ (5 * i + c)) * n2
  have hn2_pos : 0 < n2 := Nat.mul_pos (Nat.pow_pos (by decide)) hb_pos
  have hn1_pos : 0 < n1 := Nat.mul_pos (Nat.pow_pos (by decide)) hn2_pos
  have hv_eq : x * (243 ^ i * 25 ^ j * b) = (2 ^ a) * n1 := by
    dsimp [n1, n2]
    rw [hxfac, pow_243_eq, pow_25_eq]
    have h3 : (3 ^ c) * (3 ^ (5 * i)) = 3 ^ (5 * i + c) := by
      rw [Nat.add_comm, Nat.pow_add]
    have h5 : (5 ^ d) * (5 ^ (2 * j)) = 5 ^ (2 * j + d) := by
      rw [Nat.add_comm, Nat.pow_add]
    calc
      2 ^ a * 3 ^ c * 5 ^ d * (3 ^ (5 * i) * 5 ^ (2 * j) * b)
          = 2 ^ a * ((3 ^ c * 3 ^ (5 * i)) * ((5 ^ d * 5 ^ (2 * j)) * b)) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 2 ^ a * (3 ^ (5 * i + c) * (5 ^ (2 * j + d) * b)) := by rw [h3, h5]
  have hn2_odd : n2 % 2 ≠ 0 :=
    mod_not_zero_mul (Or.inl rfl) (mod_not_zero_pow (Or.inl rfl) (by decide) _) hb2
  have hn1_odd : n1 % 2 ≠ 0 :=
    mod_not_zero_mul (Or.inl rfl) (mod_not_zero_pow (Or.inl rfl) (by decide) _) hn2_odd
  have hn2_no3 : n2 % 3 ≠ 0 :=
    mod_not_zero_mul (Or.inr (Or.inl rfl)) (mod_not_zero_pow (Or.inr (Or.inl rfl)) (by decide) _) hb3
  unfold decodeScale243
  rw [hv_eq]
  rw [stripCount_mul_pow 2 (by decide) a n1 hn1_pos hn1_odd _ (Nat.le_refl _)]
  dsimp only
  rw [stripCount_mul_pow 3 (by decide) (5 * i + c) n2 hn2_pos hn2_no3 _ (Nat.le_refl _)]
  dsimp only
  rw [stripCount_mul_pow 5 (by decide) (2 * j + d) b hb_pos hb5 _ (Nat.le_refl _)]
  dsimp only
  have hi_div : (5 * i + c) / 5 = i := by omega
  have hj_div : (2 * j + d) / 2 = j := by omega
  rw [hi_div, hj_div]

theorem decodeScale81_eq {s x : Nat} (hs : isScale81 s = true) (hx : x ∈ U33) :
    decodeScale81 (x * s) = s := by
  obtain ⟨i, j, b, rfl, hb_pos, hb2, hb3, hb5⟩ := isScale81_decomp hs
  have hU := U33_factor_check
  rw [List.all_eq_true] at hU
  have hx_prop := hU x hx
  revert hx_prop
  generalize expOf x = t
  rcases t with ⟨a, c, d⟩
  intro hx_prop
  simp only [decide_eq_true_eq] at hx_prop
  obtain ⟨hxfac, hc4, hd1, hc4_imp, hc0_imp⟩ := hx_prop
  let n2 := (5 ^ (2 * j + d)) * b
  let n1 := (3 ^ (4 * i + c)) * n2
  have hn2_pos : 0 < n2 := Nat.mul_pos (Nat.pow_pos (by decide)) hb_pos
  have hn1_pos : 0 < n1 := Nat.mul_pos (Nat.pow_pos (by decide)) hn2_pos
  have hv_eq : x * (81 ^ i * 25 ^ j * b) = (2 ^ a) * n1 := by
    dsimp [n1, n2]
    rw [hxfac, pow_81_eq, pow_25_eq]
    have h3 : (3 ^ c) * (3 ^ (4 * i)) = 3 ^ (4 * i + c) := by
      rw [Nat.add_comm, Nat.pow_add]
    have h5 : (5 ^ d) * (5 ^ (2 * j)) = 5 ^ (2 * j + d) := by
      rw [Nat.add_comm, Nat.pow_add]
    calc
      2 ^ a * 3 ^ c * 5 ^ d * (3 ^ (4 * i) * 5 ^ (2 * j) * b)
          = 2 ^ a * ((3 ^ c * 3 ^ (4 * i)) * ((5 ^ d * 5 ^ (2 * j)) * b)) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 2 ^ a * (3 ^ (4 * i + c) * (5 ^ (2 * j + d) * b)) := by rw [h3, h5]
  have hn2_odd : n2 % 2 ≠ 0 :=
    mod_not_zero_mul (Or.inl rfl) (mod_not_zero_pow (Or.inl rfl) (by decide) _) hb2
  have hn1_odd : n1 % 2 ≠ 0 :=
    mod_not_zero_mul (Or.inl rfl) (mod_not_zero_pow (Or.inl rfl) (by decide) _) hn2_odd
  have hn2_no3 : n2 % 3 ≠ 0 :=
    mod_not_zero_mul (Or.inr (Or.inl rfl)) (mod_not_zero_pow (Or.inr (Or.inl rfl)) (by decide) _) hb3
  unfold decodeScale81
  rw [hv_eq]
  rw [stripCount_mul_pow 2 (by decide) a n1 hn1_pos hn1_odd _ (Nat.le_refl _)]
  dsimp only
  rw [stripCount_mul_pow 3 (by decide) (4 * i + c) n2 hn2_pos hn2_no3 _ (Nat.le_refl _)]
  dsimp only
  rw [stripCount_mul_pow 5 (by decide) (2 * j + d) b hb_pos hb5 _ (Nat.le_refl _)]
  dsimp only
  have hj_div : (2 * j + d) / 2 = j := by omega
  have hi_rec : (if (a == 0 && (2 * j + d) % 2 == 0 && (4 * i + c) % 4 == 0 &&
      decide (4 ≤ 4 * i + c)) then (4 * i + c - 4) / 4 else (4 * i + c) / 4) = i := by
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      by_cases hc_eq0 : c = 0
      · rcases hc0_imp hc_eq0 with ha_pos | hd_eq1 <;> omega
      · omega
    · rename_i hcond
      by_cases hc_eq4 : c = 4
      · obtain ⟨ha0, hd0⟩ := hc4_imp hc_eq4
        subst hc_eq4 ha0 hd0
        exfalso
        apply hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨trivial, by omega⟩, by omega⟩, by omega⟩
      · omega
  rw [hi_rec, hj_div]

theorem pairwise_filterMap_scales (dec : Nat → Nat) (f : Nat → Option (Rule × Nat)) (l : List Nat)
    (hnd : l.Nodup)
    (hscale : ∀ s ∈ l, ∀ a, f s = some a → a.2 = s ∧ ∀ v ∈ velSet a, ∃ x ∈ U33, v = x * s)
    (hdec : ∀ s ∈ l, ∀ x ∈ U33, dec (x * s) = s) :
    (l.filterMap f).Pairwise fun a b => ∀ v ∈ velSet a, v ∉ velSet b := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons s ss ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    have ih_ss := ih hnd.2
      (fun s' hs' a ha => hscale s' (List.mem_cons_of_mem _ hs') a ha)
      (fun s' hs' x hx => hdec s' (List.mem_cons_of_mem _ hs') x hx)
    cases hfs : f s with
    | none => exact ih_ss
    | some a =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih_ss⟩
      intro b hb v hva hvb
      rw [List.mem_filterMap] at hb
      obtain ⟨s', hs', hfs'⟩ := hb
      obtain ⟨_, hx1⟩ := hscale s List.mem_cons_self a hfs
      obtain ⟨_, hx2⟩ := hscale s' (List.mem_cons_of_mem _ hs') b hfs'
      obtain ⟨x1, hx1U, hv1⟩ := hx1 v hva
      obtain ⟨x2, hx2U, hv2⟩ := hx2 v hvb
      have hd1 : dec v = s := hv1 ▸ hdec s List.mem_cons_self x1 hx1U
      have hd2 : dec v = s' := hv2 ▸ hdec s' (List.mem_cons_of_mem _ hs') x2 hx2U
      have hss' : s = s' := hd1.symm.trans hd2
      exact hnd.1 (hss' ▸ hs')

theorem scheme_rule_props (N : Nat) :
    ∀ a ∈ scheme N, RuleWF a.1 ∧ ((∀ q ∈ a.1.qs, q % 2 = 0) ∧ ∀ y ∈ a.1.A, y.x % 2 = 1) ∧
      a.2 % 2 = 1 ∧ a.1.L * a.2 ≤ 2 * N := by
  intro a ha
  unfold scheme schemeApps at ha
  rw [List.mem_filterMap] at ha
  obtain ⟨s, hs, hpick⟩ := ha
  rw [List.mem_filter] at hs
  obtain ⟨_, hsc⟩ := hs
  have hs_odd : s % 2 = 1 := by
    unfold isScale at hsc; simp only [Bool.and_eq_true, beq_iff_eq] at hsc; exact hsc.1
  have hL2421 : t2421.L = 432 := by decide +kernel
  have hL1917 : t1917.L = 240 := by decide +kernel
  have hLsec3 : sec3.L = 192 := by decide +kernel
  split at hpick
  · cases hpick
    exact ⟨wf_t2421, ⟨fun q hq => (wf_t2421.2.2.1 q hq).2.1, fun y hy => (wf_t2421.2.2.2.1 y hy).1⟩,
      hs_odd, by simpa [hL2421]⟩
  · split at hpick
    · cases hpick
      exact ⟨wf_t1917, ⟨fun q hq => (wf_t1917.2.2.1 q hq).2.1, fun y hy => (wf_t1917.2.2.2.1 y hy).1⟩,
        hs_odd, by simpa [hL1917]⟩
    · split at hpick
      · cases hpick
        exact ⟨wf_sec3, ⟨fun q hq => (wf_sec3.2.2.1 q hq).2.1, fun y hy => (wf_sec3.2.2.2.1 y hy).1⟩,
          hs_odd, by simpa [hLsec3]⟩
      · cases hpick

theorem scheme_combHyp (N : Nat) : CombHyp N (scheme N) := by
  refine ⟨fun a ha => (scheme_rule_props N a ha).2, ?_⟩
  unfold scheme schemeApps
  apply pairwise_filterMap_scales decodeScale243 _ _ (List.filter_sublist.nodup List.nodup_range)
  · intro s _ a hpick
    split at hpick
    · cases hpick
      refine ⟨rfl, fun v hv => ?_⟩
      unfold velSet at hv; rw [List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨x, sub_U33.1 x hx, rfl⟩
    · split at hpick
      · cases hpick
        refine ⟨rfl, fun v hv => ?_⟩
        unfold velSet at hv; rw [List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        exact ⟨x, sub_U33.2.1 x hx, rfl⟩
      · split at hpick
        · cases hpick
          refine ⟨rfl, fun v hv => ?_⟩
          unfold velSet at hv; rw [List.mem_map] at hv
          obtain ⟨x, hx, rfl⟩ := hv
          exact ⟨x, sub_U33.2.2 x hx, rfl⟩
        · cases hpick
  · intro s hs x hx
    rw [List.mem_filter] at hs
    exact decodeScale243_eq hs.2 hx

theorem scheme81_rule_props (N : Nat) :
    ∀ a ∈ scheme81 N, RuleWF a.1 ∧ ((∀ q ∈ a.1.qs, q % 2 = 0) ∧ ∀ y ∈ a.1.A, y.x % 2 = 1) ∧
      a.2 % 2 = 1 ∧ a.1.L * a.2 ≤ 2 * N := by
  intro a ha
  unfold scheme81 schemeApps81 at ha
  rw [List.mem_filterMap] at ha
  obtain ⟨s, hs, hpick⟩ := ha
  rw [List.mem_filter] at hs
  obtain ⟨_, hsc⟩ := hs
  have hs_odd : s % 2 = 1 := by
    unfold isScale81 at hsc; simp only [Bool.and_eq_true, beq_iff_eq] at hsc; exact hsc.1
  have hL2421 : t2421.L = 432 := by decide +kernel
  have hL1917 : t1917.L = 240 := by decide +kernel
  have hLsec3 : sec3.L = 192 := by decide +kernel
  split at hpick
  · cases hpick
    exact ⟨wf_t2421, ⟨fun q hq => (wf_t2421.2.2.1 q hq).2.1, fun y hy => (wf_t2421.2.2.2.1 y hy).1⟩,
      hs_odd, by simpa [hL2421]⟩
  · split at hpick
    · cases hpick
      exact ⟨wf_t1917, ⟨fun q hq => (wf_t1917.2.2.1 q hq).2.1, fun y hy => (wf_t1917.2.2.2.1 y hy).1⟩,
        hs_odd, by simpa [hL1917]⟩
    · split at hpick
      · cases hpick
        exact ⟨wf_sec3, ⟨fun q hq => (wf_sec3.2.2.1 q hq).2.1, fun y hy => (wf_sec3.2.2.2.1 y hy).1⟩,
          hs_odd, by simpa [hLsec3]⟩
      · cases hpick

theorem scheme81_combHyp (N : Nat) : CombHyp N (scheme81 N) := by
  refine ⟨fun a ha => (scheme81_rule_props N a ha).2, ?_⟩
  unfold scheme81 schemeApps81
  apply pairwise_filterMap_scales decodeScale81 _ _ (List.filter_sublist.nodup List.nodup_range)
  · intro s _ a hpick
    split at hpick
    · cases hpick
      refine ⟨rfl, fun v hv => ?_⟩
      unfold velSet at hv; rw [List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨x, sub_U33.1 x hx, rfl⟩
    · split at hpick
      · cases hpick
        refine ⟨rfl, fun v hv => ?_⟩
        unfold velSet at hv; rw [List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        exact ⟨x, sub_U33.2.1 x hx, rfl⟩
      · split at hpick
        · cases hpick
          refine ⟨rfl, fun v hv => ?_⟩
          unfold velSet at hv; rw [List.mem_map] at hv
          obtain ⟨x, hx, rfl⟩ := hv
          exact ⟨x, sub_U33.2.2 x hx, rfl⟩
        · cases hpick
  · intro s hs x hx
    rw [List.mem_filter] at hs
    exact decodeScale81_eq hs.2 hx

/-- **All-`N`, all-`n` rational-time gain theorem for PH's layered scheme (`243^i * 25^j * b`).** -/
theorem scheme_all_n_gain
    (h2421 : FC t2421) (h1917 : FC t1917) (hsec3 : FC sec3)
    (N n : Nat) (hN : 1 ≤ N) (hn : N - G N ≤ n) :
    GainQ n ((N : Rat) - (n : Rat)) := by
  apply combination_pad_gain N n hN (scheme N) (scheme_combHyp N)
    (fun a ha => (scheme_rule_props N a ha).1) _ hn
  intro a ha
  unfold scheme schemeApps at ha
  rw [List.mem_filterMap] at ha
  obtain ⟨s, _, hpick⟩ := ha
  split at hpick
  · cases hpick; exact h2421
  · split at hpick
    · cases hpick; exact h1917
    · split at hpick
      · cases hpick; exact hsec3
      · cases hpick

/-- **All-`N`, all-`n` rational-time gain theorem for the refined `81^i * 25^j * b` scheme.** -/
theorem scheme81_all_n_gain
    (h2421 : FC t2421) (h1917 : FC t1917) (hsec3 : FC sec3)
    (N n : Nat) (hN : 1 ≤ N) (hn : N - G81 N ≤ n) :
    GainQ n ((N : Rat) - (n : Rat)) := by
  apply combination_pad_gain N n hN (scheme81 N) (scheme81_combHyp N)
    (fun a ha => (scheme81_rule_props N a ha).1) _ hn
  intro a ha
  unfold scheme81 schemeApps81 at ha
  rw [List.mem_filterMap] at ha
  obtain ⟨s, _, hpick⟩ := ha
  split at hpick
  · cases hpick; exact h2421
  · split at hpick
    · cases hpick; exact h1917
    · split at hpick
      · cases hpick; exact hsec3
      · cases hpick

end PHCombo

#print axioms PHCombo.combination_theorem
#print axioms PHCombo.combination_pad_gain
#print axioms PHCombo.scheme_combHyp
#print axioms PHCombo.scheme_all_n_gain
#print axioms PHCombo.scheme81_combHyp
#print axioms PHCombo.scheme81_all_n_gain
