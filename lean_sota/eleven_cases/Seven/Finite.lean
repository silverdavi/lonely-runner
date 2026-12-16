import Seven.Long

/-!
Finite arithmetic for the seven exceptional directions. A probe is a possible
left contact and a proposed outgoing speed. Any safe interval of the proposed
length gives a lower bound for the maximum. The width test uses only that bound.
-/
namespace Eleven.Seven

def Exceptional (a b : ℕ) : Prop :=
  (a=1 ∧ b=2) ∨ (a=4 ∧ b=7) ∨ (a=6 ∧ b=31) ∨ (a=7 ∧ b=10) ∨
  (a=7 ∧ b=25) ∨ (a=9 ∧ b=34) ∨ (a=47 ∧ b=106)

instance (a b : ℕ) : Decidable (Exceptional a b) := by unfold Exceptional; infer_instance

structure Probe where
  p : ℕ
  v : ℕ
  out : ℕ

/-- Given the determinant K=b*i-a*j, recover the lower contact
(p/v) modulo eight for the form u*a+v*b at the wall 8*index+1. -/
def probe (a b u v index out : ℕ) (K : ℤ) : Probe :=
  let speed := u*a+v*b
  let i := (index:ℤ)+((u:ℤ)*a.gcdB b-(v:ℤ)*a.gcdA b)*K
  ⟨8*(i%↑speed).toNat+1,speed,out⟩

def leftIndex (a b x y : ℕ) : ℤ := -(((x:ℤ)*b-y*a)/32)
def rightIndex (a b x y : ℕ) : ℤ := ((y:ℤ)*a-x*b)/32

def probes (a b : ℕ) : List Probe :=
  let E := 3*a+2*b
  let D := 2*a+2*b
  [probe a b 4 2 2 E (leftIndex a b 15 4),
   probe a b 0 1 0 E (rightIndex a b 15 4),
   probe a b 3 1 2 E (leftIndex a b 17 17),
   probe a b 2 2 2 E (rightIndex a b 17 17),
   probe a b 4 2 3 D (leftIndex a b 23 4),
   probe a b 0 1 0 D (rightIndex a b 23 4)]

structure Offer where
  l : ℕ
  m : ℕ
  d : ℕ

def offer (a b : ℕ) (p : Probe) : Offer :=
  let l := p.p*p.out
  let m := 7*p.v-res p.out p.p p.v
  let d := p.v*p.out
  if allStrips a b l m d then ⟨l,m,d⟩ else ⟨0,0,1⟩

def bestOffer (a b : ℕ) : Offer :=
  (probes a b).foldl (fun old p =>
    let new := offer a b p
    if old.m*new.d<new.m*old.d then new else old) ⟨0,0,1⟩

def Quick (a b : ℕ) : Prop :=
  let H := 4*a+2*b
  let E := 3*a+2*b
  let D := 2*a+2*b
  8*H*E+2*(H+1)*offset a b ≤ 7*(H+1)*H ∨
  (2*a ≤ b ∧ 6*H*E+2*D*offset a b < 7*D*H)

instance (a b : ℕ) : Decidable (Quick a b) := by unfold Quick; dsimp; infer_instance

def visit (a b w m d : ℕ) : Bool :=
  if 4*a+2*b<256 then inspectContacts a b w m d
  else (probes a b).all fun p => inspectStart a b w (p.p*d) (p.v*m) (p.v*d)

def finiteTest (a b : ℕ) : Bool :=
  let H := 4*a+2*b
  let D := 2*a+2*b
  let c := bestOffer a b
  decide (0<c.d ∧ 0<c.m) &&
    allStrips a b c.l c.m c.d &&
    (decide (2*a≤b ∧ 3*c.d<2*D*c.m) ||
      (List.range (2*c.d/c.m-H)).all fun i =>
        let w := H+1+i
        decide (2*c.d ≤ w*c.m) || visit a b w c.m c.d)

def runRow (a : ℕ) : Bool :=
  (List.range 61).all fun j =>
    let b := 2*a+j-30
    decide (b=0 ∨ 8192≤4*a+2*b ∨ ¬a.Coprime b ∨ Exceptional a b ∨ Quick a b) ||
      finiteTest a b

def batch (index : ℕ) : Bool :=
  (List.range 16).all fun j => runRow (16*index+j+1)

end Eleven.Seven
