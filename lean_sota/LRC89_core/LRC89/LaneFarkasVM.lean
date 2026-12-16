module

@[expose] public section

/-!
# Zero-Mathlib Pure-Kernel 8-Bit Lane-Packed Farkas + Inline Dyadic VM (`LaneFarkasVM.lean`)

Depends ONLY on Lean 4 `Init` (zero `Mathlib` imports) so per-prime certificate shard modules
(`LRC89.LRC8.P*`, `LRC89.LRC9.P*`) load in `< 0.2s` and verify purely inside Lean's kernel via
`decide +kernel` (`0 sorry`, `0 axiom`, `0 native_decide`).

Includes:
- Strict Call-By-Value `Nat` / `List Nat` forcing (`letNat`, `letList`) at frame and dyadic
  boundaries to prevent unreduced AST re-evaluation inside Lean's call-by-name `whnf` reducer.
- Chunk-boundary stack segment verification (`verifySegment`, `ChainSegments`,
  `SegmentedPrimeGate`) so large prime certificates split into independent `≤ 16,000`-record
  theorems verified in parallel across all CPU cores by `lean -j`.

Mathematical soundness is proved in `LRC89.LaneFarkasBridge`.
-/

namespace LonelyRunner

namespace LaneFarkasVM

@[inline] def letNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

def letList {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: xs, k =>
    letNat x (fun vx => letList xs (fun vxs => k (vx :: vxs)))

def foldedMod (q a : Nat) : Nat :=
  let r := a % q
  if r ≤ q - r then r else q - r

/-- Modular inverse `x^(q - 2) mod q` by binary exponentiation (`q` prime). -/
def powMod (base exp q : Nat) : Nat :=
  let rec go (fuel b e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if e == 0 then acc
      else go f ((b * b) % q) (e >>> 1) (if (e &&& 1) == 1 then (acc * b) % q else acc)
  go 16 (base % q) exp 1

def expectedTables (K q nt : Nat) : Nat × Nat × Nat :=
  let N := K + 1
  let rec loopT (t spAcc : Nat) : Nat :=
    match t with
    | 0 => spAcc
    | t' + 1 =>
      let curT := t' + 1
      let rec loopX (x rowSp : Nat) : Nat :=
        match x with
        | 0 => rowSp
        | x' + 1 =>
          let curX := x' + 1
          loopX x' (if N * foldedMod q (curT * curX) < q then rowSp ||| (1 <<< (8 * x')) else rowSp)
      loopT t' (spAcc ||| (loopX nt 0 <<< (8 * nt * t')))
  let rec loopXI (x covAcc invAcc : Nat) : Nat × Nat :=
    match x with
    | 0 => (covAcc, invAcc)
    | x' + 1 =>
      let curX := x' + 1
      let rec loopTc (t cMask : Nat) : Nat :=
        match t with
        | 0 => cMask
        | t' + 1 =>
          let curT := t' + 1
          loopTc t' (if N * foldedMod q (curT * curX) < q then cMask ||| (1 <<< t') else cMask)
      let fInv := foldedMod q (powMod curX (q - 2) q)
      loopXI x' (covAcc ||| (loopTc nt 0 <<< (nt * x'))) (invAcc ||| (fInv <<< (16 * x')))
  match loopXI nt 0 0 with
  | (cT, iT) => (loopT nt 0, cT, iT)

/-- `O(K)` block-shift cylinder masks on `2^K` parity lifts (`patO[j]` has bit `δ` set iff bit `j` of `δ` is `1`). -/
def dBlockMask (L v : Nat) : Nat :=
  ((1 <<< L) - 1) <<< (v * L)

def dRepMask : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, L, mask => mask ||| (dRepMask k L mask <<< L)

def dFastPat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, a, v =>
    if a < m then dRepMask 2 (1 <<< m) (dFastPat m a v)
    else if a == m then dBlockMask (1 <<< m) v
    else 0

def mkPatO (K : Nat) : List Nat :=
  let rec go (rem j : Nat) : List Nat :=
    match rem with
    | 0 => []
    | r + 1 => dFastPat K j 1 :: go r (j + 1)
  go K 0

@[inline] def getSp (spT nt rowMask t : Nat) : Nat :=
  (spT >>> (8 * nt * (t - 1))) &&& rowMask

@[inline] def getCov (covT nt fullTime x : Nat) : Nat :=
  (covT >>> (nt * (x - 1))) &&& fullTime

@[inline] def getInv (invT x : Nat) : Nat :=
  (invT >>> (16 * (x - 1))) &&& 65535

@[inline] def lagrangianExcess (gAcc active maskEven tau : Nat) : Nat :=
  let d := (gAcc &&& (127 * active)) + (128 - tau) * active
  let hb := (d >>> 7) &&& active
  let e := d &&& (hb * 127)
  let e1 := (e &&& maskEven) + ((e >>> 8) &&& maskEven)
  e1 % 65535

@[inline] def addPlane (nt uncov spT rowMask p g wTot : Nat) : Bool × Nat × Nat :=
  let w := (p >>> 9) &&& 15
  if w == 0 then (true, g, wTot)
  else
    let t := p &&& 511
    if 1 ≤ t && t ≤ nt && (((uncov >>> (t - 1)) &&& 1) == 1) then
      let wTot' := wTot + w
      if wTot' ≤ 63 then (true, g + w * getSp spT nt rowMask t, wTot')
      else (false, 0, 0)
    else (false, 0, 0)

@[inline] def add3Planes (nt uncov spT rowMask p1 p2 p3 g wTot : Nat) : Bool × Nat × Nat :=
  match addPlane nt uncov spT rowMask p1 g wTot with
  | (false, _, _) => (false, 0, 0)
  | (true, g1, w1) =>
    match addPlane nt uncov spT rowMask p2 g1 w1 with
    | (false, _, _) => (false, 0, 0)
    | (true, g2, w2) => addPlane nt uncov spT rowMask p3 g2 w2

/-- Popcount-bounded set-bit iteration via kernel-accelerated `Nat.log2`. -/
def symKillSpread (q nt x invT : Nat) (rootExcl : Nat) : Nat :=
  let rec go (fuel m acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if m == 0 then acc
      else
        let b := Nat.log2 m
        let z := foldedMod q (x * getInv invT (b + 1))
        go f (m ^^^ (1 <<< b)) (acc ||| (1 <<< (8 * (z - 1))))
  go nt rootExcl 0

def mapMaskByUnit (q K u sel : Nat) : Nat :=
  let rec go (fuel m acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if m == 0 then acc
      else
        let b := Nat.log2 m
        let z := foldedMod q (u * (b + 1))
        go f (m ^^^ (1 <<< b)) (acc ||| (1 <<< (z - 1)))
  go (K + 2) sel 0

/-- Extract selected classes `x ∈ [1, nt]` from 0-indexed bitmask `sel` in ascending order. -/
def bitsToClasses (sel : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, x =>
    let rest := bitsToClasses sel rem (x + 1)
    if ((sel >>> (x - 1)) &&& 1) == 1 then x :: rest else rest

/-- Bitmask `< 2^(2^K)` of lifts `δ < 2^K` of `w` (`|w| = K`, mod `N`) killed at time `T` on `M2 = 2 * N`. -/
def dKillMaskAux (K M2 N full2K T : Nat) : List Nat → List Nat → Nat → Nat
  | [], [], acc => acc
  | a :: ws, p :: ps, acc =>
    let b0 := (K + 1) * foldedMod M2 (T * a) < M2
    let b1 := (K + 1) * foldedMod M2 (T * (a + N)) < M2
    let m0 := if b0 then 0 else full2K ^^^ p
    let m1 := if b1 then 0 else p
    let cur := m0 ||| m1
    if cur == 0 then 0
    else letNat (acc &&& cur) (fun acc' => dKillMaskAux K M2 N full2K T ws ps acc')
  | _, _, _ => 0

@[inline] def addDWit (K M2 N full2K : Nat) (w patO : List Nat) (T cov : Nat) : Nat :=
  if T == 0 then cov
  else cov ||| dKillMaskAux K M2 N full2K T w patO full2K

@[inline] def add4DWits (K M2 N full2K : Nat) (w patO : List Nat) (t1 t2 t3 t4 cov : Nat) : Nat :=
  letNat (addDWit K M2 N full2K w patO t1 cov) fun c1 =>
  letNat (addDWit K M2 N full2K w patO t2 c1) fun c2 =>
  letNat (addDWit K M2 N full2K w patO t3 c2) fun c3 =>
  addDWit K M2 N full2K w patO t4 c3

/-- Lift index `δ_ev < 2^K` whose bit `j` equals `w[j] % 2` (making `w[j] + q * δ_j` even for odd `q`). -/
def parityBits : List Nat → Nat → Nat
  | [], _ => 0
  | a :: ws, j => (if a % 2 == 1 then 1 <<< j else 0) ||| parityBits ws (j + 1)

def odd1Neighbors (δev : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, j => (1 <<< (δev ^^^ (1 <<< j))) ||| odd1Neighbors δev r (j + 1)

@[inline] def freeEvenOdd1Mask (K e : Nat) (w : List Nat) : Nat :=
  if e == 0 then
    let δev := parityBits w 0
    (1 <<< δev) ||| odd1Neighbors δev K 0
  else 0

def childOf (N δ : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | a :: ws, j => (a + N * (if ((δ >>> j) &&& 1) == 1 then 1 else 0)) :: childOf N δ ws (j + 1)

structure Frame where
  slots    : Nat
  active   : Nat
  uncov    : Nat
  sel      : Nat
  rootExcl : Nat
  onSpine  : Bool

def frameEq (a b : Frame) : Bool :=
  a.slots == b.slots && a.active == b.active && a.uncov == b.uncov &&
  a.sel == b.sel && a.rootExcl == b.rootExcl && a.onSpine == b.onSpine

def stackEq : List Frame → List Frame → Bool
  | [], [] => true
  | a :: as, b :: bs => frameEq a b && stackEq as bs
  | _, _ => false

def checkDisjointSelAct (sel active : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, j =>
    (!((((sel >>> j) &&& 1) == 1) && (((active >>> (8 * j)) &&& 1) == 1))) &&
      checkDisjointSelAct sel active r (j + 1)

def checkUncovSel (nt covT fullTime uncov sel : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, x =>
    (if ((sel >>> (x - 1)) &&& 1) == 1 then
      (uncov &&& getCov covT nt fullTime x) == 0
    else true) && checkUncovSel nt covT fullTime uncov sel r (x + 1)

def checkFrameWF (nt covT fullTime fullSpread : Nat) (F : Frame) : Bool :=
  ((F.active &&& fullSpread) == F.active) &&
  ((F.sel >>> nt) == 0) &&
  checkDisjointSelAct F.sel F.active nt 0 &&
  ((F.rootExcl >>> nt) == 0) &&
  checkUncovSel nt covT fullTime F.uncov F.sel nt 1

def checkStackWF (nt covT fullTime fullSpread : Nat) : List Frame → Bool
  | [] => true
  | F :: fs =>
    checkFrameWF nt covT fullTime fullSpread F &&
      checkStackWF nt covT fullTime fullSpread fs

structure DFrame where
  e : Nat
  w : List Nat

def pushRemChildren (e1 N : Nat) (w : List Nat) : Nat → Nat → List DFrame → Option (List DFrame)
  | 0, rem, acc => if rem == 0 then some acc else none
  | fuel + 1, rem, acc =>
    if rem == 0 then some acc
    else
      letNat (Nat.log2 rem) fun δ =>
      letNat (rem ^^^ (1 <<< δ)) fun rem' =>
      letList (childOf N δ w 0) fun cw =>
      pushRemChildren e1 N w fuel rem' (⟨e1, cw⟩ :: acc)

def pushCandDFrames (baseW : List Nat) (sel active : Nat) : Nat → Nat → List DFrame → List DFrame
  | 0, _, acc => acc
  | rem + 1, x, acc =>
    let inSel := ((sel >>> (x - 1)) &&& 1) == 1
    let inAct := ((active >>> (8 * (x - 1))) &&& 1) == 1
    let acc' := if inSel || inAct then letList (baseW ++ [x]) (fun wx => ⟨0, wx⟩ :: acc) else acc
    pushCandDFrames baseW sel active rem (x + 1) acc'

@[inline] def stepDyadicRecord
    (K q full2K : Nat) (patO : List Nat)
    (e : Nat) (w : List Nat) (dRest : List DFrame)
    (rec64 dCov : Nat) : Option (Nat × List DFrame) :=
  let hasMore := ((rec64 >>> 3) &&& 1) == 1
  let t1 := (rec64 >>> 4) &&& 16383
  let t2 := (rec64 >>> 18) &&& 16383
  let t3 := (rec64 >>> 32) &&& 16383
  let t4 := (rec64 >>> 46) &&& 16383
  let N := (1 <<< e) * q
  let M2 := 2 * N
  letNat (add4DWits K M2 N full2K w patO t1 t2 t3 t4 dCov) fun dCov' =>
  if hasMore then
    some (dCov', ⟨e, w⟩ :: dRest)
  else
    let freeM := freeEvenOdd1Mask K e w
    letNat (full2K &&& (full2K ^^^ (dCov' ||| freeM))) fun rem =>
    if rem == 0 then
      some (0, dRest)
    else if e < 13 then
      match pushRemChildren (e + 1) N w 32 rem dRest with
      | none => none
      | some dStack' => some (0, dStack')
    else none

def runStream
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (outStack : List Frame)
    (fuel : Nat) (buf rem : Nat) (chunks : List Nat) (gAcc wAcc dCov : Nat)
    (dStack : List DFrame) (stack : List Frame) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match dStack with
    | ⟨e, w⟩ :: dRest =>
      if rem == 0 then
        match chunks with
        | [] => false
        | c :: cs =>
          runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
            fuel' c 8 cs gAcc wAcc dCov dStack stack
      else
        let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF
        letNat (buf >>> 64) fun buf' =>
        let rem' := rem - 1
        if (rec64 &&& 7) == 6 then
          match stepDyadicRecord K q full2K patO e w dRest rec64 dCov with
          | none => false
          | some (dCov', dStack') =>
            runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
              fuel' buf' rem' chunks gAcc wAcc dCov' dStack' stack
        else false
    | [] =>
      match stack with
      | [] => stackEq [] outStack && buf == 0 && chunks.isEmpty && gAcc == 0 && wAcc == 0 && dCov == 0
      | ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack =>
        if rem == 0 then
          match chunks with
          | [] =>
            stackEq (⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack) outStack &&
              buf == 0 && gAcc == 0 && wAcc == 0 && dCov == 0
          | c :: cs =>
            runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
              fuel' c 8 cs gAcc wAcc 0 [] stack
        else
          let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF
          letNat (buf >>> 64) fun buf' =>
          let rem' := rem - 1
          let op := rec64 &&& 7
          if op == 0 then
            let u := (rec64 >>> 3) &&& 1023
            if gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0 && 1 ≤ u && u ≤ nt then
              if (bitsToClasses sel nt 1).length == K &&
                 mapMaskByUnit q K u sel == (1 <<< K) - 1 then
                runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 [] restStack
              else false
            else false
          else if op == 1 then
            let t := rec64 >>> 3
            if gAcc == 0 && wAcc == 0 && 1 ≤ t && t ≤ nt && (((uncov >>> (t - 1)) &&& 1) == 1) then
              if slots == 0 || ((getSp spT nt rowMask t &&& active) == 0) then
                runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 [] restStack
              else false
            else false
          else if op == 4 then
            let p1 := (rec64 >>> 3) &&& 8191
            let p2 := (rec64 >>> 16) &&& 8191
            let p3 := (rec64 >>> 29) &&& 8191
            let p4 := (rec64 >>> 42) &&& 8191
            match add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with
            | (false, _, _) => false
            | (true, g3, w3) =>
              match addPlane nt uncov spT rowMask p4 g3 w3 with
              | (false, _, _) => false
              | (true, g4, w4) =>
                letNat g4 fun vg4 => letNat w4 fun vw4 =>
                runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                  fuel' buf' rem' chunks vg4 vw4 0 [] stack
          else if op == 2 then
            let tau := (rec64 >>> 3) &&& 127
            let p1  := (rec64 >>> 10) &&& 8191
            let p2  := (rec64 >>> 23) &&& 8191
            let p3  := (rec64 >>> 36) &&& 8191
            match add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with
            | (false, _, _) => false
            | (true, gTot, wTot) =>
              if 1 ≤ wTot && wTot ≤ 63 && tau ≤ 64 then
                let ex := lagrangianExcess gTot active maskEven tau
                if slots * tau + ex < wTot then
                  runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                    fuel' buf' rem' chunks 0 0 0 [] restStack
                else false
              else false
          else if op == 5 then
            let tau1 := (rec64 >>> 3) &&& 127
            let req  := (rec64 >>> 10) &&& 127
            let p1   := (rec64 >>> 17) &&& 8191
            let p2   := (rec64 >>> 30) &&& 8191
            let p3   := (rec64 >>> 43) &&& 8191
            match add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with
            | (false, _, _) => false
            | (true, gTot, wTot) =>
              if 1 ≤ slots && 1 ≤ wTot && wTot ≤ 63 && tau1 ≤ 64 && 1 ≤ req && req ≤ 64 then
                let ex1 := lagrangianExcess gTot active maskEven tau1
                if (slots - 1) * tau1 + ex1 + req ≤ wTot then
                  let dReq := (gTot &&& (127 * active)) + (128 - req) * active
                  letNat ((dReq >>> 7) &&& active) fun act' =>
                  runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                    fuel' buf' rem' chunks 0 0 0 []
                    (⟨slots, act', uncov, sel, rootExcl, onSpine⟩ :: restStack)
                else false
              else false
          else if op == 3 then
            let x := rec64 >>> 3
            if gAcc == 0 && wAcc == 0 && 1 ≤ slots && 2 ≤ x && x ≤ nt then
              let laneBit := 1 <<< (8 * (x - 1))
              if (active &&& laneBit) == laneBit then
                let actBase := active ^^^ laneBit
                let killInc := if rootExcl == 0 then 0 else symKillSpread q nt x invT rootExcl
                let actInc := actBase &&& (fullSpread ^^^ killInc)
                let uncInc := uncov &&& (fullTime ^^^ getCov covT nt fullTime x)
                let selInc := sel ||| (1 <<< (x - 1))
                let (actExc, rExclExc) :=
                  if onSpine then
                    let invX := getInv invT x
                    let invBit := 1 <<< (8 * (invX - 1))
                    (actBase &&& (fullSpread ^^^ invBit), rootExcl ||| (1 <<< (x - 1)))
                  else
                    (actBase, rootExcl)
                letNat (slots - 1) fun sInc =>
                letNat actInc fun vActInc =>
                letNat uncInc fun vUncInc =>
                letNat selInc fun vSelInc =>
                letNat actExc fun vActExc =>
                letNat rExclExc fun vRExclExc =>
                runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 []
                  (⟨sInc, vActInc, vUncInc, vSelInc, rootExcl, false⟩ ::
                   ⟨slots, vActExc, uncov, sel, vRExclExc, onSpine⟩ :: restStack)
              else false
            else false
          else if op == 6 then
            if gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0 then
              letList (bitsToClasses sel nt 1) fun w =>
              if w.length == K then
                match stepDyadicRecord K q full2K patO 0 w [] rec64 0 with
                | none => false
                | some (dCov', dStack') =>
                  runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                    fuel' buf' rem' chunks 0 0 dCov' dStack' restStack
              else false
            else false
          else if op == 7 then
            if gAcc == 0 && wAcc == 0 && slots == 1 && uncov == 0 then
              letList (bitsToClasses sel nt 1) fun baseW =>
              if baseW.length == K - 1 then
                let dStack' := pushCandDFrames baseW sel active nt 1 []
                runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 dStack' restStack
              else false
            else false
          else false

def mkSpread : Nat → Nat → Nat
  | 0, acc => acc
  | j' + 1, acc => mkSpread j' (acc ||| (1 <<< (8 * j')))

def mkEven : Nat → Nat → Nat
  | 0, acc => acc
  | m' + 1, acc => mkEven m' (acc ||| (255 <<< (16 * m')))

def verifyGateHeader
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) : Bool :=
  let (eSp, eCov, eInv) := expectedTables K q nt
  nt == (q - 1) / 2 && nt ≥ 2 && nt < 255 &&
  spT == eSp && covT == eCov && invT == eInv &&
  rowMask == (1 <<< (8 * nt)) - 1 && fullTime == (1 <<< nt) - 1 &&
  fullSpread == mkSpread nt 0 && maskEven == mkEven ((nt + 1) / 2) 0 &&
  full2K == (1 <<< (1 <<< K)) - 1 && patO == mkPatO K &&
  initUncov == (fullTime &&& (fullTime ^^^ getCov covT nt fullTime 1)) &&
  initAct == (fullSpread ^^^ 1)

def verifyPrimeGate
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) (nRecords : Nat) (chunks : List Nat) : Bool :=
  if verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
       initUncov initAct patO then
    let root : Frame := ⟨K - 1, initAct, initUncov, 1, 0, true⟩
    letList patO fun vPatO =>
    runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K vPatO []
      (nRecords + chunks.length + 16) 0 0 chunks 0 0 0 [] [root]
  else false

def verifySegment
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (inStack outStack : List Frame)
    (nRecords : Nat) (chunks : List Nat) : Bool :=
  if checkStackWF nt covT fullTime fullSpread inStack then
    letList patO fun vPatO =>
    runStream K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K vPatO outStack
      (nRecords + chunks.length + 16) 0 0 chunks 0 0 0 [] inStack
  else false

inductive ChainSegments
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) : List Frame → Prop where
  | done : ChainSegments K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO []
  | step {inStack outStack : List Frame} {nRecs : Nat} {chunks : List Nat} :
      verifySegment K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
        patO inStack outStack nRecs chunks = true →
      ChainSegments K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack →
      ChainSegments K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO inStack

def SegmentedPrimeGate
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) : Prop :=
  verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
    initUncov initAct patO = true ∧
  ChainSegments K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO
    [⟨K - 1, initAct, initUncov, 1, 0, true⟩]

end LaneFarkasVM

end LonelyRunner
