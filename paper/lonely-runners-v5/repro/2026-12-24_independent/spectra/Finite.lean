import Mathlib.Tactic
namespace FixedCore.Example

def lo (v k : ℕ) := max (470*v) (2448*k+744)
def hi (v k : ℕ) := min (519*v) (2448*k+1704)
def idx (v w k : ℕ) := (w*lo v k + 744*v)/(2448*v)
def Block (v w k : ℕ) := w*hi v k + 1704*v ≤ 2448*v*(idx v w k + 1)
def Contact (v w k : ℕ) :=
  (w*lo v k + 744*v) % (2448*v) = 0 ∨ (w*hi v k + 1704*v) % (2448*v) = 0

def run (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && run f n

theorem run_ok {f : ℕ → Bool} {n : ℕ} (h : run f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def cap (v k : ℕ) := if 70 ≤ v then 31*v/20 else 1488*v/(hi v k-lo v k)

def safe (v w : ℕ) : Bool :=
  run (fun k => decide (hi v k ≤ lo v k) || decide (w*hi v k + 1704*v ≤ 2448*v*(idx v w k + 1))) 54

def scan (v k : ℕ) : Bool :=
  let a := lo v k
  let b := hi v k
  let q := 2448*v
  if b < a then true else
  decide (a < b) && run (fun i =>
    let w := v+1+i
    ((w*a+744*v)%q != 0 && (w*b+1704*v)%q != 0) || !safe v w) (cap v k - v)

def check (n : ℕ) := run (fun k => scan (n+1) k) 54
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked : run check 249 = true := by decide +kernel
#print axioms checked
