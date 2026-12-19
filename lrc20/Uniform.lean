import LRC89
import LonelyRunner.NearestPlane
import LonelyRunner.ProductionRoutes
import LonelyRunner.Glue
import LonelyRunner.ForcedDivisors

/- All remaining mathematical inputs appear as explicit hypotheses below.
   Generated table includes the strict ceilings and each gate modulus. -/
open LonelyRunner

namespace UniformLRC

/-- The one-coordinate log-determinant minimum forces the prescribed leverage.
    Here z is the leverage from the rank-one determinant identity. -/
theorem leverage {z b : ℝ} (h : IsLocalMin
    (fun s : ℝ => Real.log (1 + (Real.exp s - 1) * z) - s * b) 0) : z = b := by
  have hd := (((((Real.hasDerivAt_exp (0 : ℝ)).sub_const 1).mul_const z).const_add 1).log
      (by simp)).sub ((hasDerivAt_id' (0 : ℝ)).mul_const b)
  have hz := h.hasDerivAt_eq_zero hd
  simpa [sub_eq_zero] using hz

/-- Both integer variations at a quadratic minimum exclude every translate
    of the original closed arc. -/
theorem avoid_arc {w b width r : ℝ} (hw : 0 < w) (hs : width < b)
    (minimum : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      0 ≤ σ^2*w*b - 2*w*σ*(r+σ*b) + w*σ^2) (n : ℤ) :
    width / 2 < |r + 1/2 - (n : ℝ)| := by
  have upper : 0 ≤ 1 - b - 2*r := by
    by_contra! hx
    nlinarith [mul_neg_of_pos_of_neg hw hx, minimum 1 (Or.inl rfl)]
  have lower : 0 ≤ 1 - b + 2*r := by
    by_contra! hx
    nlinarith [mul_neg_of_pos_of_neg hw hx, minimum (-1) (Or.inr rfl)]
  by_cases hn : n ≤ 0
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    linarith [le_abs_self (r + 1/2 - (n : ℝ))]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [neg_le_abs (r + 1/2 - (n : ℝ))]

/-- Reverse rounding for a quadratic cost. R i y means y can be the residual
    after i directions. Both neighbouring integers must be legal at every step.
    The fractional part and the cross term may depend on the previous choices. -/
theorem reverse_rounding {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : E → ℝ) (f : ℕ → E) (R : ℕ → E → Prop) (n : ℕ)
    (hz : Q 0 = 0) (start : R 0 0)
    (step : ∀ i < n, ∀ y, R i y →
      ∃ θ c : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ Q (f i) ∧
        R (i+1) (y + θ • f i) ∧ R (i+1) (y + (θ-1) • f i) ∧
        ∀ u : ℝ, Q (y + u • f i) = Q y + 2*u*c + u^2*Q (f i)) :
    ∃ y, R n y ∧ 4*Q y ≤ ∑ i ∈ Finset.range n, Q (f i) := by
  induction n with
  | zero => exact ⟨0, start, by simp [hz]⟩
  | succ n ih =>
    obtain ⟨y, hy, cost⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨θ, c, h0, h1, hf, rl, rh, quad⟩ := step n (by omega) y hy
    let L := Q (y + θ • f n)
    let H := Q (y + (θ-1) • f n)
    have avg : (1-θ)*L + θ*H = Q y + θ*(1-θ)*Q (f n) := by
      unfold L H
      rw [quad θ, quad (θ-1)]
      ring
    have bound : 4*((1-θ)*L + θ*H) ≤ ∑ i ∈ Finset.range (n+1), Q (f i) := by
      rw [avg, Finset.sum_range_succ]
      nlinarith [mul_nonneg (sq_nonneg (2*θ-1)) hf]
    rcases le_total L H with h | h
    · exact ⟨_, rl, le_trans (show 4*L ≤ 4*((1-θ)*L + θ*H) by
         nlinarith [mul_le_mul_of_nonneg_left h h0]) bound⟩
    · exact ⟨_, rh, le_trans (show 4*H ≤ 4*((1-θ)*L + θ*H) by
         nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1)]) bound⟩

theorem pooled_norm_cap {m M B : ℕ} (t d : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hd : ∀ i, 0 < d i)
    (hkz : ∀ (i : Fin m) (h : i.val + 1 < m), 3*t i ≤ 4*t ⟨i.val+1,h⟩)
    (hinc : ∀ (i : Fin m) (h : i.val + 1 < m), 4*d i ≤ 3*d ⟨i.val+1,h⟩)
    (pref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i)
    (vol : (M : ℝ) * ∏ i, t i = 1)
    (floor : 1 < ((B : ℝ)+1) * ∏ i, d i) : M ≤ B := by
  by_contra! h
  have hle : (B : ℝ)+1 ≤ M := by exact_mod_cast (show B+1 ≤ M by omega)
  have hprod := kz_prod_ge_of_pooled t d ht hd hkz hinc pref
  have bad := floor.trans_le (mul_le_mul hle hprod
      (Finset.prod_nonneg (fun i _ => (hd i).le)) (by positivity))
  exact (lt_irrefl 1) (bad.trans_eq vol)

#print axioms leverage
#print axioms avoid_arc
#print axioms reverse_rounding
#print axioms pooled_norm_cap

theorem lower (k : ℕ) (h : k ≤ 9) : LRC k :=
  hypH_ten k (by omega)

def base : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (n+1) (base n)

theorem base_dvd {k : ℕ} {v : Fin k → ℕ} (hv : IsCounterexample v)
    (n : ℕ) (h : n ≤ k+1) : base n ∣ Finset.univ.lcm v := by
  induction n with
  | zero => exact one_dvd _
  | succ n ih =>
    apply Nat.lcm_dvd _ (ih (by omega))
    by_cases hn : n = 0
    · subst n
      exact one_dvd _
    obtain ⟨i, hi⟩ := exists_dvd_of_counterexample hv (by omega) h
    exact dvd_trans hi (Finset.dvd_lcm (Finset.mem_univ i))

structure Plan where
  extra : ℕ
  limit : ℕ
  gates : List ℕ

def height {k : ℕ} (v : Fin k → ℕ) (p : Plan) :=
  Nat.lcm p.extra (Finset.univ.lcm v)

def sufficient (k : ℕ) (p : Plan) : Prop :=
  0 < p.extra ∧ p.limit ≤ p.gates.foldl Nat.lcm (Nat.lcm p.extra (base (k+1)))

theorem fold_dvd (M b : ℕ) (qs : List ℕ) (hb : b ∣ M)
    (h : ∀ q ∈ qs, q ∣ M) : qs.foldl Nat.lcm b ∣ M := by
  induction qs generalizing b with
  | nil => exact hb
  | cons a qs ih =>
    exact ih _ (Nat.lcm_dvd hb (h a (by simp))) (fun q hq => h q (by simp [hq]))

def Upper (k : ℕ) (p : Plan) : Prop :=
  HypH k → ∀ v : Fin k → ℕ, IsCounterexample v → IsPrimitive v →
    Function.Injective v → height v p < p.limit

def Gates (k : ℕ) (p : Plan) : Prop :=
  HypH k → ∀ v : Fin k → ℕ, IsCounterexample v → IsPrimitive v →
    Function.Injective v → ∀ q ∈ p.gates, ∃ i, q ∣ v i

/-- The conclusion shared by the external gate routes. -/
def Receipt (k q : ℕ) : Prop :=
  q.Prime ∧ (HypH k → ∀ v : Fin k → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i)

theorem gates_of_receipts {k : ℕ} {p : Plan} (receipts : ∀ q ∈ p.gates, Receipt k q) :
    Gates k p := by
  intro prior v hv hp _ q hq
  obtain ⟨prime, dvd⟩ := receipts q hq
  obtain ⟨i, _, hi⟩ := (prime.prime.dvd_finsetProd_iff v).mp (dvd prior v hv hp)
  exact ⟨i, hi⟩

theorem receipt_of_fold {k q Q : ℕ} (hq : q.Prime) (hk : k + 1 < q)
    (ht : Tight k Q) (R : Set (Multiset ℕ))
    (covers : ∀ c : Fin k → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree k q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ R)
    (lifts : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin k → ℤ,
      WitnessFree k (2 ^ e * q) w → foldClasses q w = r → Alt k q Q e w) :
    Receipt k q :=
  ⟨hq, fun prior => criterion_fold hq hk prior Q ht R covers lifts⟩

theorem receipt_of_census {k q Q : ℕ} (hq : q.Prime) (hk : k + 1 < q)
    (ht : ∀ m ≥ Q, HypTightH k m) (L : Set (Finset ℕ))
    (covers : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes k q) C →
      C ⊆ foldedUniv q → C.card ≤ k →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    (lifts : ∀ C ∈ L, C ⊆ foldedUniv q → C.card ≤ k →
      ∀ F : Multiset ℕ, F.card = k - C.card → (∀ y ∈ F, y ∈ foldedUniv q) →
        ∃ t : DyadicGateTree k,
          checkDyadicGate k q Q false 0 (vecOfMultiset k (C.val + F)) t = true) :
    Receipt k q :=
  ⟨hq, fun prior => prime_dvd_of_census_route hq hk prior ht L covers lifts⟩

theorem advance (k : ℕ) (p : Plan) (hn : sufficient k p)
    (hu : Upper k p) (hg : Gates k p) (prior : HypH k) : LRC k := by
  apply lrc_of_no_primitive_counterexample
  intro v hv hp
  have hi := injective_of_counterexample prior hv
  have hpos : 0 < height v p :=
    Nat.lcm_pos hn.1 (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
      (fun i _ => (hv.1 i).ne')))
  have hbase : Nat.lcm p.extra (base (k+1)) ∣ height v p :=
    Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (dvd_trans (base_dvd hv _ le_rfl) (Nat.dvd_lcm_right _ _))
  have hd := fold_dvd (height v p) _ p.gates hbase (by
    intro q hq
    obtain ⟨i, hd⟩ := hg prior v hv hp hi q hq
    exact dvd_trans hd (dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) (Nat.dvd_lcm_right _ _)))
  exact (not_lt_of_ge (le_trans hn.2 (Nat.le_of_dvd hpos hd))) (hu prior v hv hp hi)

theorem chain (K : ℕ) (plan : ℕ → Plan)
    (ok : ∀ k, 10 ≤ k → k ≤ K → sufficient k (plan k))
    (upper : ∀ k, 10 ≤ k → k ≤ K → Upper k (plan k))
    (gates : ∀ k, 10 ≤ k → k ≤ K → Gates k (plan k)) :
    ∀ k, k ≤ K → LRC k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hs : k ≤ 9
    · exact lower k hs
    have h10 : 10 ≤ k := by omega
    exact advance k _ (ok k h10 hk) (upper k h10 hk)
      (gates k h10 hk) (fun i hi => ih i hi (by omega))

structure Caps where
  large : ℕ
  middle : ℕ
  small : ℕ

def fits (k : ℕ) (p : Plan) (c : Caps) : Prop :=
  4*k^2*c.large^k < (k^2+1)^2*(k^k*p.limit^2) ∧
  c.middle^k < 2^128*(k^k*p.limit^2) ∧
  c.small^k < 2^256*(k^k*p.limit^2)

/-- Write Y = k^k * height^2 / M^k. Each cap bounds M in one range of Y. -/
def ThreeCells (k : ℕ) (p : Plan) (c : Caps) : Prop :=
  HypH k → ∀ v : Fin k → ℕ, IsCounterexample v → IsPrimitive v →
    Function.Injective v →
    let M := ∑ i, (v i)^2
    let A := k^k * (height v p)^2
    (k^2+1)^2*A ≤ 4*k^2*M^k ∧
    (M^k ≤ 2^128*A → M ≤ c.large) ∧
    (M^k ≤ 2^256*A → M ≤ c.middle) ∧ M ≤ c.small

theorem upper_of_cells {k : ℕ} {p : Plan} {c : Caps}
    (ok : fits k p c) (geo : ThreeCells k p c) : Upper k p := by
  intro prior v hv hp hi
  let M := ∑ i, (v i)^2
  let A := k^k * (height v p)^2
  obtain ⟨shape, large, middle, small⟩ := geo prior v hv hp hi
  by_contra! h
  have bigger : k^k * p.limit^2 ≤ A :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
  by_cases l : M^k ≤ 2^128*A
  · exact (not_lt_of_ge (Nat.mul_le_mul_left ((k^2+1)^2) bigger))
      (lt_of_le_of_lt (shape.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (large l) k))) ok.1)
  by_cases m : M^k ≤ 2^256*A
  · exact l ((Nat.pow_le_pow_left (middle m) k).trans
      (ok.2.1.le.trans (Nat.mul_le_mul_left _ bigger)))
  exact m ((Nat.pow_le_pow_left small k).trans
    (ok.2.2.le.trans (Nat.mul_le_mul_left _ bigger)))

/-- Geometric data sufficient for one norm cap. All real inequalities are
    explicit, including the direction of the last integer comparison. -/
def PrefixData (m M B : ℕ) : Prop :=
  ∃ t d : Fin m → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 0 < d i) ∧
    (∀ (i : Fin m) (h : i.val + 1 < m), 3*t i ≤ 4*t ⟨i.val+1,h⟩) ∧
    (∀ (i : Fin m) (h : i.val + 1 < m), 4*d i ≤ 3*d ⟨i.val+1,h⟩) ∧
    (∀ j : Fin m, (∑ i ∈ Finset.Iic j, d i) ≤ ∑ i ∈ Finset.Iic j, t i) ∧
    (M : ℝ) * (∏ i, t i) = 1 ∧ 1 < ((B : ℝ)+1) * ∏ i, d i

theorem PrefixData.cap {m M B : ℕ} (w : PrefixData m M B) : M ≤ B := by
  obtain ⟨t,d,ht,hd,hkz,hi,hp,hv,hf⟩ := w
  exact pooled_norm_cap t d ht hd hkz hi hp hv hf

def FlagBounds (k : ℕ) (p : Plan) (c : Caps) : Prop :=
  HypH k → ∀ v : Fin k → ℕ, IsCounterexample v → IsPrimitive v →
    Function.Injective v →
    let M := ∑ i, (v i)^2
    let A := k^k * (height v p)^2
    (k^2+1)^2*A ≤ 4*k^2*M^k ∧
    (M^k ≤ 2^128*A → PrefixData (k-1) M c.large) ∧
    (M^k ≤ 2^256*A → PrefixData (k-1) M c.middle) ∧ PrefixData (k-1) M c.small

theorem cells_of_flag {k : ℕ} {p : Plan} {c : Caps} (flag : FlagBounds k p c) :
    ThreeCells k p c := by
  intro prior v hv hp hi
  obtain ⟨shape, large, middle, small⟩ := flag prior v hv hp hi
  exact ⟨shape, fun h => (large h).cap, fun h => (middle h).cap, small.cap⟩

/-- With P = G*H*R the second candidate for X is exactly 8*H*R. -/
theorem enlarged_height {P H G R : ℕ} (h16 : 16 ∣ H) (h128 : 128 ∣ P)
    (fac : P = G*(H*R)) (pos : 0 < P) : Nat.lcm 128 H ≤ min P (8*(H*R)) := by
  obtain ⟨a, ha⟩ := h16
  have divH : H ∣ P := ⟨G*R, by rw [fac]; ring⟩
  have pos' : 0 < 8*(H*R) := by
    have h : 0 < G*(H*R) := fac ▸ pos
    have hr : 0 < H*R := Nat.pos_of_ne_zero (by intro eq; simp [eq] at h)
    exact Nat.mul_pos (by decide) hr
  apply le_min
  · exact Nat.le_of_dvd pos (Nat.lcm_dvd h128 divH)
  · apply Nat.le_of_dvd pos' (Nat.lcm_dvd _ _)
    · exact ⟨a*R, by rw [ha]; ring⟩
    · exact ⟨8*R, by ring⟩

/-- An integer leaf comparison, even when the scalar endpoint is attained. -/
theorem window_cap {A X M C p i : ℕ}
    (hAX : A ≤ X) (scalar : 20^i * (19^19 * X^2) ≤ 19^i * M^19)
    (volume : M*p ≤ 10^270)
    (accepted : 19^i * (10^270)^19 < 20^i * (19*p)^19 * C^2) : A < C := by
  by_contra! h
  have bad : 20^i * (19*p)^19 * C^2 ≤ 19^i * (10^270)^19 := by
    calc
      _ ≤ 20^i * (19*p)^19 * X^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.trans hAX) 2)
      _ = (20^i * (19^19 * X^2))*p^19 := by rw [mul_pow]; ring
      _ ≤ (19^i * M^19)*p^19 := Nat.mul_le_mul_right _ scalar
      _ = 19^i * (M*p)^19 := by rw [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left volume 19)
  exact (not_lt_of_ge bad) accepted

def WindowData (c : ℕ) : Prop :=
  HypH 19 → ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
    Function.Injective v →
    let M := ∑ i, (v i)^2
    let H := Finset.univ.lcm v
    let P := ∏ i, v i
    128 ∣ P ∧ ∃ G R p i : ℕ, P = G*(H*R) ∧
      20^i * (19^19 * (min P (8*(H*R)))^2) ≤ 19^i * M^19 ∧
      M*p ≤ 10^270 ∧ 19^i * (10^270)^19 < 20^i * (19*p)^19 * c^2

theorem upper_of_window (p : Plan) (he : p.extra = 128) (w : WindowData p.limit) :
    Upper 19 p := by
  intro prior v hv hp hi
  obtain ⟨h128,G,R,d,i,fac,s,b,l⟩ := w prior v hv hp hi
  obtain ⟨a, ha⟩ := exists_dvd_of_counterexample hv (show 2 ≤ 16 by decide)
    (show 16 ≤ 19+1 by decide)
  have h16 : 16 ∣ Finset.univ.lcm v :=
    dvd_trans ha (Finset.dvd_lcm (Finset.mem_univ a))
  have pos : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv.1 i)
  unfold height
  rw [he]
  exact window_cap (enlarged_height h16 h128 fac pos) s b l

def plan : ℕ → Plan
  | 10 => ⟨1, 434902513381773575361803140020594511278181018148300284589968005211, [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]⟩
  | 11 => ⟨1, 3665590413816321776369791765194322534856293528952204009461666126278281273027512285, [191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401]⟩
  | 12 => ⟨1, 214035251404213863964106722182379177969733162478957707308366482119399719384277712866556184307634971889, [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443]⟩
  | 13 => ⟨1, 2176437658409250593742961069766488019481601242174162524422789323005253545037429538043246919388378837956435154528360983721145, [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457]⟩
  | 14 => ⟨1, 23992622624541873062340079314839517547714832935739020704893831962361512667026482820626034756976818255833388415366002109172897489673535869435881423, [139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587]⟩
  | 15 => ⟨1, 1446022891655930071938730732098860945437180167362637345877196941121924224648163225174044902552635656331435060223774373969068986975673297822549488940910798153689390433028544, [181, 191, 211, 223, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653]⟩
  | 16 => ⟨1, 55025279846403237566799942943259818724736772081039894123979605336685506156547173113946010749065392062424449175478487829360532791760111754223398103136661290767157878042817879039580411187946556175862881, [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]⟩
  | 17 => ⟨1, 3839114956932131834750983280406300271087383371001330107197784193622492449240110561209885344166841431911062729042272768602915326040600867987921413505608342740718678100338395915828567624560808514380279661908838151974864643706309235769, [31, 53, 71, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]⟩
  | 18 => ⟨1, 266045419327775044647586743977186484834649182400868697326030961340016626130429148854239218956526285258803778861159827326215841387110956690415540235279195818719331479004672501107890537885628958561462948460864476929100857904466949271709302355152000031293020240376960482, [31, 37, 53, 71, 73, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]⟩
  | 19 => ⟨128, 20813266488013202011799172658015985064924853029491265057387290349143488906674651977458033204006802214032563909550017476504613411933050999600173806765383919108284983883414303286605194973523634325875802024464745592311057007535897022513386620, [29, 31, 37, 59, 67, 71, 73, 79, 89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]⟩
  | _ => ⟨1, 1, []⟩

def caps : ℕ → Caps
  | 10 => ⟨185496901278313, 308838343100040, 308838343100040⟩
  | 11 => ⟨10150754799837706, 52775435095817661, 52775435095817661⟩
  | 12 => ⟨1252530347949344247, 10946366779780355876, 10946366779780355876⟩
  | 13 => ⟨163847196439701828872, 1547209102534924478696, 2720534144771553428064⟩
  | 14 => ⟨10858118959277636554267, 95703118709410142318570, 801072809939918240401961⟩
  | 15 => ⟨1301306421073862839570118, 11874464168959379874489514, 277104800603177318866723846⟩
  | 16 => ⟨192658492743546632321836146, 1921467069092764653179828731, 111447207075584480925081774224⟩
  | 17 => ⟨38474454766674916588671545150, 474503716563921359605142225659, 53477236518615590647002925542553⟩
  | 18 => ⟨9209181265477818377578733774874, 180974905776925070269460793720548, 29401553605950488254223337310921217⟩
  | _ => ⟨0, 0, 0⟩

theorem comparison (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 18) : fits k (plan k) (caps k) := by
  interval_cases k <;> unfold fits <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem arithmetic (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 19) : sufficient k (plan k) := by
  interval_cases k <;> unfold sufficient <;> decide +kernel

theorem induction_with_inputs (K : ℕ) (hK : K ≤ 19)
    (upper : ∀ k, 10 ≤ k → k ≤ K → Upper k (plan k))
    (gates : ∀ k, 10 ≤ k → k ≤ K → Gates k (plan k)) :
    ∀ k, k ≤ K → LRC k :=
  chain K plan (fun k lo hi => arithmetic k lo (hi.trans hK)) upper gates

theorem certified_chain (K : ℕ) (hK : K ≤ 19)
    (upper : ∀ k, 10 ≤ k → k ≤ K → Upper k (plan k))
    (certs : ∀ k, 10 ≤ k → k ≤ K → ∀ q ∈ (plan k).gates, Receipt k q) :
    ∀ k, k ≤ K → LRC k :=
  induction_with_inputs K hK upper (fun k lo hi => gates_of_receipts (certs k lo hi))

theorem reuse_through_eighteen
    (geo : ∀ k, 10 ≤ k → k ≤ 18 → ThreeCells k (plan k) (caps k))
    (certs : ∀ k, 10 ≤ k → k ≤ 18 → ∀ q ∈ (plan k).gates, Receipt k q) :
    HypH 19 :=
  fun k hk => certified_chain 18 (by decide)
    (fun i lo hi => upper_of_cells (comparison i lo hi) (geo i lo hi)) certs k (by omega)

theorem extend_to_nineteen (prior : HypH 19) (bound : Upper 19 (plan 19))
    (certs : ∀ q ∈ (plan 19).gates, Receipt 19 q) : LRC 19 :=
  advance 19 _ (arithmetic 19 (by decide) (by decide)) bound (gates_of_receipts certs) prior

theorem reuse_all
    (geo : ∀ k, 10 ≤ k → k ≤ 18 → ThreeCells k (plan k) (caps k))
    (bound : Upper 19 (plan 19))
    (certs : ∀ k, 10 ≤ k → k ≤ 19 → ∀ q ∈ (plan k).gates, Receipt k q) :
    ∀ k, k ≤ 19 → LRC k := by
  have prior := reuse_through_eighteen geo (fun k lo hi => certs k lo (by omega))
  intro k hk
  rcases hk.eq_or_lt with h | h
  · subst k
    exact extend_to_nineteen prior bound (certs 19 (by decide) (by decide))
  exact prior k h

theorem reuse_from_geometry
    (flags : ∀ k, 10 ≤ k → k ≤ 18 → FlagBounds k (plan k) (caps k))
    (window : WindowData (plan 19).limit)
    (certs : ∀ k, 10 ≤ k → k ≤ 19 → ∀ q ∈ (plan k).gates, Receipt k q) :
    ∀ k, k ≤ 19 → LRC k :=
  reuse_all (fun k lo hi => cells_of_flag (flags k lo hi))
    (upper_of_window _ rfl window) certs

#print axioms enlarged_height
#print axioms window_cap
#print axioms reuse_from_geometry
#print axioms lower
#print axioms comparison
#print axioms reuse_through_eighteen
#print axioms reuse_all
#print axioms receipt_of_fold
#print axioms receipt_of_census
#print axioms certified_chain
#print axioms chain
#print axioms arithmetic
#print axioms induction_with_inputs
end UniformLRC
