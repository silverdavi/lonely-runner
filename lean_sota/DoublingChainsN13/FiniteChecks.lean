import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace DoublingChainsN13.FiniteChecks

/-! ## 1. Exact rational margins for the N/13 doubling bound (kernel-checked) -/

/-- Exact endpoint margins of `(b - c - 1/625)^2 - (b + c)(b^2 + 3c/4)` for `c = 1/13`
    at `b = 42/100` and `b = 1/2`, matching `prime_layers.txt`. -/
theorem doubling_endpoint_margins :
    let c : ℚ := 1 / 13
    let lo : ℚ := 42 / 100
    let hi : ℚ := 1 / 2
    ((lo - c - 1 / 625) ^ 2 - (lo + c) * (lo ^ 2 + 3 * c / 4) = 74101 / 264062500) ∧
    ((hi - c - 1 / 625) ^ 2 - (hi + c) * (hi ^ 2 + 3 * c / 4) = 33801 / 264062500) := by
  norm_num

/-! ## 2. Exact finite projection checker for all 830 test cases (`decide +kernel`) -/

def valuationAux (fuel n p acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if p ≤ 1 then acc
    else if n % p == 0 then valuationAux fuel' (n / p) p (acc + 1)
    else acc

def valuation (n p : Nat) : Nat :=
  valuationAux 20 n p 0

def isMarkedFor (vs : List Nat) (p v : Nat) : Bool :=
  (List.range (p - 1)).any fun idx =>
    let j := idx + 1
    (v * j) % p == 0 && vs.contains ((v * j) / p)

def combinations (r : Nat) : List Nat → List (List Nat)
  | [] => if r == 0 then [[]] else []
  | x :: xs =>
    if r == 0 then [[]]
    else (combinations (r - 1) xs).map (x :: ·) ++ combinations r xs

def gcdAux (fuel a b : Nat) : Nat :=
  match fuel with
  | 0 => a
  | fuel' + 1 => if b == 0 then a else gcdAux fuel' b (a % b)

def fastLcm (a b : Nat) : Nat :=
  let g := gcdAux 50 a b
  if g == 0 then 0 else (a / g) * b

def lcmList : List Nat → Nat
  | [] => 1
  | x :: xs => fastLcm x (lcmList xs)

/-- Structurally recursive insertion sort on `(Int × Int)` by first coordinate
    (zero well-founded recursion, so it reduces directly in the Lean kernel). -/
def insertPair (x : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [x]
  | y :: ys =>
    if x.1 ≤ y.1 then x :: y :: ys
    else y :: insertPair x ys

def sortPairs : List (Int × Int) → List (Int × Int)
  | [] => []
  | x :: xs => insertPair x (sortPairs xs)

/-- Structurally recursive collapse of adjacent equal keys in a sorted list of `(pos, delta)` pairs. -/
def collapseAux (k v : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(k, v)]
  | (k2, v2) :: rest =>
    if k == k2 then collapseAux k (v + v2) rest
    else (k, v) :: collapseAux k2 v2 rest

def collapseSorted : List (Int × Int) → List (Int × Int)
  | [] => []
  | (k, v) :: rest => collapseAux k v rest

/-- Exact integer-scaled sweep over `[0, D]` for periodized weighted arcs `(c, r, w)`
    where center is `c / D`, radius is `r / D`, and weight is `w / W`.
    Returns `(first_num, second_num, zero_num)` where:
    - `first = first_num / (D * W)`
    - `second = second_num / (D * W * W)`
    - `zero = zero_num / D`. -/
def sweepScaled (D : Int) (arcs : List (Int × Int × Int)) : Int × Int × Int :=
  let events := arcs.foldl (fun acc (c, r, w) =>
    let len := 2 * r
    let wraps := len / D
    let acc1 := if wraps != 0 then (0, wraps * w) :: acc else acc
    if len == wraps * D then acc1
    else
      let l := ((c - r) % D + D) % D
      let rr := ((c + r) % D + D) % D
      let acc2 := (l, w) :: (rr, -w) :: acc1
      if l > rr then (0, w) :: acc2 else acc2
  ) [(D, 0)]
  let sorted := collapseSorted (sortPairs events)
  let (_, _, first, second, zero) := sorted.foldl (fun (last, y, f, s, z) (t, dw) =>
    let dt := t - last
    let f' := f + dt * y
    let s' := s + dt * y * y
    let z' := if y == 0 then z + dt else z
    (t, y + dw, f', s', z')
  ) (0, 0, 0, 0, 0)
  (first, second, zero)

/-- Insert or update max value in an association list keyed by `(Nat × Nat)`. -/
def upsertMax (k : Nat × Nat) (val : Nat) : List ((Nat × Nat) × Nat) → List ((Nat × Nat) × Nat)
  | [] => [(k, val)]
  | (k', v') :: rest =>
    if k == k' then (k', max v' val) :: rest
    else (k', v') :: upsertMax k val rest

/-- Add value to an association list keyed by `Nat`. -/
def addAt (k : Nat) (val : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, val)]
  | (k', v') :: rest =>
    if k == k' then (k', v' + val) :: rest
    else (k', v') :: addAt k val rest

/-- Exact verification of one finite projection test case `(vs, p, L, a, d)`:
    - Computes exact raw level masses `raw[i]` and omitted `tail` (scaled by `S = L * p^4 * 6`),
    - Checks total mass identity `∑ raw[i] + tail = 2 * |vs| / L - 2 * |marked| / (p * L)`,
    - Merges projected centers `(i, k/u)` keeping maximum radius `p^a / (L * v)` with exact weight
      `(p - 1) * p^(i - 1) / p^a`,
    - Computes exact first and second moments of `Y` via `sweepScaled`,
    - Verifies:
      (1) `first == 2 * ∑_{i ≤ a - d} merged_lower_mass`,
      (2) `second ≤ b^2 + ((p + 1) / (p - 1)) * diagonal`,
      (3) `b^2 + ((p + 1) / (p - 1)) * diagonal ≤ b^2 + ((p + 1) / ((p - 1) * p^d)) * m`. -/
def checkProjectionCase (vs : List Nat) (p L a d : Nat) : Bool :=
  let pa := p ^ a
  let pd := p ^ d
  let V := lcmList vs
  -- Common denominator for all radii and centers: D = L * V
  let D : Nat := L * V
  let DI : Int := Int.ofNat D
  -- Mark speeds
  let markedCount := (vs.filter (isMarkedFor vs p)).length
  -- Compute raw masses scaled by D (so 2 * rad = 2 * (V / v) in units of 1/D)
  -- and build merged projected centers keyed by (i, c_scaled) where c_scaled = (k * D) / u
  let (rawList, tailScaled, merged) := vs.foldl (fun (rawAcc, tailAcc, mAcc) v =>
    let e := valuation v p
    let u := v / (p ^ e)
    let isM := isMarkedFor vs p v
    let stepV := V / v  -- so 1 / (L * v) = stepV / D
    -- Level 0 (omitted) mass: if unmarked, u centers each of length 2 * stepV
    let tailAcc' := if isM then tailAcc else tailAcc + u * (2 * stepV)
    -- Active levels i: [e] if marked, else [1 .. e]
    let levels := if isM then [e] else (List.range e).map (· + 1)
    let (rawAcc', mAcc') := levels.foldl (fun (rA, mA) i =>
      -- Number of retained centers on row v at level i is (p - 1) * p^(i - 1) * u
      let cnt := (p - 1) * (p ^ (i - 1)) * u
      let rA' := addAt i (cnt * (2 * stepV)) rA
      let mA' :=
        if i + d ≤ a then
          let projRad := pa * stepV -- radius p^a / (L * v) in units of 1 / D
          (List.range u).foldl (fun acc k =>
            let cScaled := (k * D) / u
            upsertMax (i, cScaled) projRad acc
          ) mA
        else mA
      (rA', mA')
    ) (rawAcc, mAcc)
    (rawAcc', tailAcc', mAcc')
  ) ([], 0, [])
  -- Check 1: total raw mass identity
  -- sum(raw) + tail == 2 * len(vs) / L - 2 * markedCount / (p * L)
  -- Scaled by D * p: (sum(raw) + tail) * p == (2 * len(vs) * p - 2 * markedCount) * V
  let rawSum := rawList.foldl (fun acc (_, w) => acc + w) 0
  let okTotal := (rawSum + tailScaled) * p == (2 * vs.length * p - 2 * markedCount) * V
  -- Build projected arcs with weight (p - 1) * p^(i - 1) in units of 1 / pa
  let projArcs : List (Int × Int × Int) := merged.map fun ((i, cScaled), radScaled) =>
    (Int.ofNat cScaled, Int.ofNat radScaled, Int.ofNat ((p - 1) * (p ^ (i - 1))))
  let (firstNum, secondNum, _) := sweepScaled DI projArcs
  -- Expected first moment: ∑ (2 * radScaled) * ((p - 1) * p^(i - 1)) in units of 1 / (D * pa)
  let expectedFirst : Int := merged.foldl (fun acc ((i, _), radScaled) =>
    acc + Int.ofNat (2 * radScaled * (p - 1) * (p ^ (i - 1)))
  ) 0
  let okFirst := firstNum == expectedFirst
  -- Compute b, m, diagonal (all scaled by D)
  let bScaled : Nat := rawList.foldl (fun acc (i, w) => if i + d ≤ a then acc + w else acc) 0
  let mScaled : Nat := rawList.foldl (fun acc (_, w) => max acc w) 0
  -- diagonal = ∑_{i ≤ a - d} ((p - 1) * p^(i - 1) / pa) * (w / D)
  -- diagNum = ∑_{i ≤ a - d} (p - 1) * p^(i - 1) * w   (in units of 1 / (pa * D))
  let diagNum : Nat := rawList.foldl (fun acc (i, w) =>
    if i + d ≤ a then acc + (p - 1) * (p ^ (i - 1)) * w else acc
  ) 0
  -- Check 2: second ≤ b^2 + ((p + 1) / (p - 1)) * diagonal
  -- Multiply by D^2 * pa^2 * (p - 1):
  --   second = secondNum / (D * pa^2)  -->  secondNum * D * (p - 1)
  --   b^2 = bScaled^2 / D^2            -->  bScaled^2 * pa^2 * (p - 1)
  --   ((p+1)/(p-1)) * diagNum / (pa*D) -->  (p + 1) * diagNum * D * pa
  let pm1 : Int := Int.ofNat (p - 1)
  let pp1 : Int := Int.ofNat (p + 1)
  let paI : Int := Int.ofNat pa
  let pdI : Int := Int.ofNat pd
  let bI : Int := Int.ofNat bScaled
  let mI : Int := Int.ofNat mScaled
  let diagI : Int := Int.ofNat diagNum
  let lhs2 := secondNum * DI * pm1
  let mid2 := bI * bI * paI * paI * pm1 + pp1 * diagI * DI * paI
  -- Check 3: ((p + 1) / (p - 1)) * diagonal ≤ ((p + 1) / ((p - 1) * p^d)) * m
  -- i.e. diagNum * pd ≤ pa * mScaled
  let okSecond1 := lhs2 ≤ mid2
  let okSecond2 := diagI * pdI ≤ paI * mI
  okTotal && okFirst && okSecond1 && okSecond2

def baseList (p : Nat) : List Nat :=
  match p with
  | 2 => [2, 4, 6, 8, 16]
  | 3 => [3, 6, 9, 18, 27, 81]
  | 5 => [5, 10, 15, 25, 50, 125, 625]
  | _ => []

def adPairs : List (Nat × Nat) := [(1, 0), (2, 1), (3, 1), (3, 2), (6, 1)]

def casesForPrime (p : Nat) : List (List Nat × Nat × Nat × Nat × Nat) :=
  let base := baseList p
  ([2, 3, 4].flatMap fun r =>
    (combinations r base).flatMap fun vs =>
      adPairs.map fun (a, d) => (vs, p, max 3 (r + 1), a, d))

def allCases : List (List Nat × Nat × Nat × Nat × Nat) :=
  casesForPrime 2 ++ casesForPrime 3 ++ casesForPrime 5

set_option maxRecDepth 2000 in
theorem count_allCases : allCases.length = 830 := by decide +kernel

theorem check_prime_2 :
    (casesForPrime 2).all (fun (vs, p, L, a, d) => checkProjectionCase vs p L a d) = true := by
  decide +kernel

theorem check_prime_3 :
    (casesForPrime 3).all (fun (vs, p, L, a, d) => checkProjectionCase vs p L a d) = true := by
  decide +kernel

theorem check_prime_5 :
    (casesForPrime 5).all (fun (vs, p, L, a, d) => checkProjectionCase vs p L a d) = true := by
  decide +kernel

/-- All 830 finite projection checks (`p ∈ {2, 3, 5}`, `r ∈ {2, 3, 4}`,
    `(a, d) ∈ [(1,0), (2,1), (3,1), (3,2), (6,1)]`) verified in the Lean kernel (`decide +kernel`). -/
theorem check_all_830_projections :
    allCases.all (fun (vs, p, L, a, d) => checkProjectionCase vs p L a d) = true := by
  unfold allCases
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨check_prime_2, check_prime_3⟩, check_prime_5⟩

end DoublingChainsN13.FiniteChecks
