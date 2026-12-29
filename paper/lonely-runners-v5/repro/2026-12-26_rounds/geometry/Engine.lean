import Core
/-!
# Finite proof checker

Each board encodes its determinant bound, row count cap, available points
and an optional exceptional support. Integer fields are little-endian.
The kth 64-bit word in a is a support claimed to be forbidden. Each
instruction z proves one such claim. Tags 1, 2, 3 signal an incompatible
pair, too many rows, or the already identified exception. Tag 0 invokes
a singleton cut, with fields for the pivot, direction, order of points
and backward references. Sound.lean proves the rule for arbitrary inputs.
-/

namespace Gale
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
structure Board where
  D : ℕ
  cap : ℕ
  n : ℕ
  points : ℕ
  exc : ℕ

def Board.p (B : Board) (i : ℕ) : Pt :=
  let z := B.points >>> (12*i)
  (↑(z % 64), (↑((z >>> 6) % 64) : ℤ) - 24)

def Board.f (B : Board) (h : Pt) (i : ℕ) := proj h (B.p i)

def head (t : ℕ) := ((t >>> 2) % 64)
def other (t : ℕ) := ((t >>> 8) % 64)
def normal (t : ℕ) : Pt :=
  ((↑((t >>> 14) % 128) : ℤ) - 48, (↑((t >>> 21) % 128) : ℤ) - 48)
def claim (a k : ℕ) := (a >>> (64*k)) % (2^64)
def fits (m b : ℕ) := (m &&& b) == m

def checkRefs (a k m e : ℕ) : List ℕ → ℕ → Bool
| [], _ => true
| t::ts, r =>
  if e = t then checkRefs a k m e ts r
  else
    let q := r % 2048
    decide (q < k) && fits (claim a q) (m ||| t) && checkRefs a k m e ts (r >>> 11)

def pop (m : ℕ) := ((Finset.range 64).filter fun i => m.testBit i).card

def step (B : Board) (a k z : ℕ) : Bool :=
  let m := claim a k
  let i := head z
  let j := other z
  let e := pair i j
  match z % 4 with
  | 1 => fits e m && decide (B.D * B.D < proj (B.p i) (B.p j))
  | 2 => decide (B.cap < pop m)
  | 3 => fits B.exc m && decide (B.exc ≠ 0)
  | _ =>
    let h := normal z
    let f := B.f h
    let xs := readIds B.n (z >>> 28)
    (mask xs == 2^B.n - 1) && sorted f xs && decide (h ≠ (0,0)) &&
      decide (Hit f i j) && fits e m &&
      checkRefs a k m e (events f xs) (z >>> (28 + 6*B.n))

def steps (B : Board) (a : ℕ) : ℕ → List ℕ → Bool
| _, [] => true
| k, z::zs => step B a k z && steps B a (k+1) zs

def check (B : Board) (a : ℕ) (zs : List ℕ) : Bool :=
  decide (0 < zs.length) && fits (claim a (zs.length-1)) 3 && steps B a 0 zs

end Gale
