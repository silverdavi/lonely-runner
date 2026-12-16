module

public import Mathlib

@[expose] public section

/-!
# Exact rational checks for the all-count uniform clearance theorem

This module formalizes the exact rational constants and comparisons from
`campaigns/2026-12-13_uniform_clearance/verify_all_counts.py` and `ALL_COUNTS.md`.

All inequalities here are exact statements over `ℚ` proved by `norm_num` / `decide +kernel`
(kernel-checked; no `native_decide`), with zero `sorry`s and no custom axioms.
-/

namespace UniformClearance

/-! ### 1. Core rational constants -/

def D_const : ℚ := 1 / 100
def A0 : ℚ := 361 / 352
def Y_const : ℚ := 165 / 16
def G_const : ℚ := 181 / 16
def alpha_const : ℚ := 16 / 85
def beta_const : ℚ := 16 / 53
def C_const : ℚ := 227 / 200
def cap_const : ℚ := 52 / 100
def n_norm : ℚ := 23 / 100
def star_norm : ℚ := 48 / 100
def threshold_const : ℚ := 1 / 25
def H_const : ℚ := 101 / 100
def tau_const : ℚ := 4 / 5
def pop_const : ℚ := 45 / 1000
def K0_const : ℚ := (10 : ℚ) ^ 11
def rate_const : ℚ := 635 / 10000
def slope_const : ℚ := 12 / 5
def x_tan : ℚ := 81 / 100
def c_const : ℚ := 65 / 2 - slope_const * G_const

/-! ### 2. Potential and residual functions (`ALL_COUNTS.md` §3) -/

/-- One-term signed potential `P(v, t) = (7/2) * ((t - 3v/8)_+ - (-t - 3v/8)_+)`. -/
def pot (x y : ℚ) : ℚ :=
  (7 / 2) * (max 0 (y - 3 * x / 8) - max 0 (-y - 3 * x / 8))

/-- Crossing residual `q(v, z) = 1 - Y z - P(v, 1 - 2v - z) + P(1 - v, 1 - 2v + z)`. -/
def res (v z : ℚ) : ℚ :=
  let w := 1 - 2 * v
  1 - Y_const * z - pot v (w - z) + pot (1 - v) (w + z)

/-! ### 3. Geometry and angular comparisons (`verify_all_counts.py: geometry`) -/

theorem geom_Y_eq : 2 + 2 * (7 / 2 : ℚ) + 21 / 16 = Y_const := by
  unfold Y_const; norm_num

theorem geom_G_eq : 1 / alpha_const - 1 + 7 = G_const := by
  unfold alpha_const G_const; norm_num

theorem geom_beta_eq : 1 / beta_const = Y_const - 7 := by
  unfold beta_const Y_const; norm_num

theorem geom_res_knots_zero :
    ∀ v ∈ ([0, 1 / 2, 1 / 5, 5 / 13, 8 / 19, 8 / 19, 8 / 13, 5 / 13] : List ℚ),
      v ≤ 1 / 2 → res v 0 ≤ 4 * A0 * v * (1 - v) := by
  intro v hv _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold res pot Y_const A0; norm_num)

theorem geom_res_knots_eighth :
    ∀ v ∈ ([0, 1 / 2, 1 / 5, 5 / 13, 8 / 19, 7 / 19, 6 / 13] : List ℚ),
      res v (1 / 8) * (1 + 1 / 8) ≤ 4 * A0 * v * (1 - v) / 3 := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold res pot Y_const A0; norm_num)

theorem geom_tent_sum : (1 / 5 : ℚ) + (alpha_const + beta_const) / 4 < 1 / 3 := by
  unfold alpha_const beta_const; norm_num

theorem geom_disjoint_labels : 3 / (1 - alpha_const) < 5 / (1 + beta_const) := by
  unfold alpha_const beta_const; norm_num

theorem geom_lower_v_bound : (17 / 80 : ℚ) < 4 * A0 * (1 / 5) * (4 / 5) / 3 := by
  unfold A0; norm_num

theorem geom_v_plus_alpha : (1 / 5 : ℚ) + (4 / 5) * alpha_const ≤ 5 / 13 := by
  unfold alpha_const; norm_num

theorem geom_limit_bound :
    let lim := 1 / C_const - 1
    (1 + lim) * (1 + lim / alpha_const) < 1 / 3 := by
  unfold C_const alpha_const; norm_num

theorem geom_size_restrictions :
    (2 / 5 : ℚ) / (1 + D_const) > 39 / 100 ∧
    (16 / 9 : ℚ) / (1 + D_const) > 176 / 100 ∧
    1 + (2 * C_const - 176 / 100) / (39 / 100) < 24 / 10 ∧
    (160 / 39 : ℚ) < 42 / 10 := by
  unfold D_const C_const; norm_num

theorem geom_b2_bounds :
    A0 * (2 - 11 / 1000) ≥ 2 ∧
    (G_const - 2) / (1 - 22 / 1000) + 2 * G_const < 65 / 2 := by
  unfold A0 G_const; norm_num

/-! ### 4. Valuation and price comparisons (`verify_all_counts.py: phase_caps`) -/

theorem phase_caps_quadratics :
    let z := (103 / 100 : ℚ) * D_const
    z - 2 * z ^ 2 > D_const ∧
    (48 / 100 : ℚ) - 2 * (48 / 100) ^ 2 > D_const ∧
    (48 / 100 : ℚ) / 2 - (17 / 20) * (48 / 100) ^ 2 > D_const ∧
    (56 / 100 : ℚ) / 2 - (17 / 20) * (56 / 100) ^ 2 > D_const ∧
    1 + D_const - 56 / 100 = 45 / 100 ∧
    (5 / 100 : ℚ) * (1 / 2 - 5 / 100) / 2 > D_const ∧
    (45 / 100 : ℚ) * (1 / 2 - 45 / 100) / 2 > D_const ∧
    (2 / 3 : ℚ) - z > (1 + D_const) / 2 ∧
    2 * z < 21 / 1000 ∧
    ((1 / 2 : ℚ) - 5 / 100) / 2 > rate_const := by
  unfold D_const rate_const; norm_num

/-! ### 5. Exact prime lists and prime-sum helpers -/

def primesThrough13 : List ℕ := [2, 3, 5, 7, 11, 13]

def primesIn14_43 : List ℕ := [17, 19, 23, 29, 31, 37, 41, 43]

def primesIn44_80 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79]

def primesIn81_199 : List ℕ :=
  [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199]

def primesIn201_500 : List ℕ :=
  [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
   379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
   461, 463, 467, 479, 487, 491, 499]

def primesIn14_80 : List ℕ := primesIn14_43 ++ primesIn44_80
def primesIn14_200 : List ℕ := primesIn14_80 ++ primesIn81_199
def primesIn44_500 : List ℕ := primesIn44_80 ++ primesIn81_199 ++ primesIn201_500
def primesIn14_500 : List ℕ := primesIn14_43 ++ primesIn44_500
def primesThrough199 : List ℕ := primesThrough13 ++ primesIn14_200

theorem harmonic_through_13 :
    (1 : ℚ) + (primesThrough13.map (fun p => (1 : ℚ) / p)).sum < 235 / 100 := by
  decide +kernel

theorem harmonic_through_199 :
    (1 : ℚ) + (primesThrough199.map (fun p => (1 : ℚ) / p)).sum < 295 / 100 := by
  decide +kernel

theorem price_lower_bounds_3_13 :
    ∀ p ∈ ([3, 5, 7, 11, 13] : List ℕ),
      (1 - (2 : ℚ) / p - (203 / 100) * D_const) / p > rate_const := by
  decide +kernel

theorem price_lower_bounds_17_199 :
    ∀ p ∈ primesIn14_200,
      (1 - (2 : ℚ) / p - (203 / 100) * D_const) > 86 / 100 := by
  decide +kernel

/-! ### 6. Concentration and graph-score rational checks (`verify_all_counts.py`) -/

theorem concentration_algebra :
    let X : ℚ := 2884 / 1000000
    let b : ℚ := 233 / 1000
    let a : ℚ := 277 / 1000
    let l : ℚ := 45 / 100
    let r : ℚ := 117 / 100
    let u : ℚ := 3 * 2 * a / (4 * (13 / 10))
    let poly : ℚ → ℚ := fun t => 2 * a - (3 / 2) * t + H_const * t ^ 3 - (3 / 10) * t ^ 5
    (500 : ℚ) ^ 16 * X ^ 17 > 1 ∧
    X < (24 / 100 : ℚ) ^ 4 ∧
    b ^ 4 > X / (1 - X) ∧
    a ^ 4 > 2 * X / (1 - X) ∧
    (124 / 76 : ℚ) ^ 2 * (35 / 100) < 1 ∧
    l ^ 4 < threshold_const / (1 - threshold_const) ∧
    threshold_const / (1 - threshold_const) < (46 / 100 : ℚ) ^ 4 ∧
    (65 / 35 : ℚ) < r ^ 4 ∧
    H_const * (3 / 2 - (46 / 100) ^ 2) > 13 / 10 ∧
    1 + 2 * a * u ^ 3 - (13 / 10) * u ^ 4 < H_const ∧
    (17 / 10 : ℚ) ^ 2 > 100 / 35 ∧
    ((17 / 10 : ℚ) + 1 / 2) / ((17 / 10) + 1) ^ 2 > 3 / 10 ∧
    poly l < 0 ∧
    poly 1 + (3 / 100) * r * r * (r - 1) < 0 := by
  unfold H_const threshold_const; norm_num

theorem graph_score_checks :
    (8 / 5 : ℚ) * K0_const < (200 : ℚ) ^ 5 ∧
    (1 / 10 : ℚ) ^ 9 < (1 - tau_const) ^ 8 ∧
    (9 / 8 : ℚ) * (1 / 10) > (17 / 8) * pop_const ∧
    (1 : ℚ) / (1 - pop_const) < 105 / 100 ∧
    C_const ^ 16 < K0_const * cap_const ^ 34 := by
  unfold K0_const tau_const pop_const C_const cap_const; norm_num

theorem graph_score_block_norms :
    (∀ p ∈ ([(1, 10), (11, 1000), (1001, (10 : ℚ) ^ 11)] : List (ℚ × ℚ)),
      let m := p.1
      let stop := p.2
      let nrm := min star_norm (n_norm + (star_norm ^ 2 - n_norm ^ 2) / (m * n_norm))
      ((105 / 100 : ℚ) * nrm) ^ 32 * stop < K0_const * cap_const ^ 68) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    (unfold star_norm n_norm K0_const cap_const; norm_num)

/-! ### 7. The ten final rational inequalities (`ALL_COUNTS.md` §4) -/

/-- Prime sum `B_y` over a given list of primes. -/
def primeSum (ps : List ℕ) (y : ℚ) : ℚ :=
  (ps.map (fun p : ℕ => ((1 : ℚ) / (p : ℚ) + (203 / 100) * D_const - (2812 / 1000) * y) ^ 2)).sum

def massStar (y : ℚ) : ℚ :=
  (2 * D_const + 1 / 1000 + (374 / 100) * y) / (979 / 1000)

def uStart (y : ℚ) : ℚ :=
  1 - massStar y - (D_const - (5 / 100) * y) / rate_const

def B_upper (y : ℚ) : ℚ :=
  let L := 1 + D_const - slope_const * y
  (G_const * D_const + c_const * y + A0 * L ^ 2 - 1) / ((2 / 3) * A0 * L ^ 2)

def T2_tan (u : ℚ) : ℚ :=
  2 * x_tan * u - x_tan ^ 2

def T3_tan (u : ℚ) : ℚ :=
  x_tan ^ 2 - cap_const * x_tan * (9 / 10) +
    (2 * x_tan - (3 / 2) * cap_const * (9 / 10)) * (u - x_tan)

theorem final_aux_checks :
    c_const > 0 ∧
    c_const * (1 + D_const) + 2 * slope_const * (G_const * D_const - 1) > 0 ∧
    n_norm + 2 / 50 + 5 * (1 / 200 + (203 / 100) * D_const) < 2 / 5 ∧
    x_tan = (9 / 10 : ℚ) ^ 2 ∧
    2 * x_tan - (3 / 2) * cap_const * (9 / 10) > 0 ∧
    uStart 0 > 80 / 100 ∧
    uStart (D_const / slope_const) > 80 / 100 := by
  unfold uStart massStar c_const slope_const G_const D_const n_norm x_tan cap_const rate_const
  norm_num

/-! #### Endpoints at `y = 0` (5 strict margins) -/

theorem margin_y0_small_k :
    T2_tan (uStart 0) - star_norm * uStart 0 - primeSum primesIn14_80 0 - B_upper 0 >
      132 / 10000 := by
  decide +kernel

theorem margin_y0_mid_k :
    T2_tan (uStart 0) - (2 / 5) * uStart 0 - primeSum primesIn14_200 0 - B_upper 0 >
      603 / 10000 := by
  decide +kernel

theorem margin_y0_large_k_Q43_z0 :
    T3_tan (uStart 0) - primeSum primesIn44_500 0 - B_upper 0 >
      28 / 10000 := by
  decide +kernel

theorem margin_y0_large_k_Q43_z03 :
    T3_tan (uStart 0 + 3 / 100) - primeSum primesIn44_500 0 -
      ((43 : ℚ) * (rate_const * (3 / 100)) / (86 / 100)) ^ 2 - B_upper 0 >
      212 / 10000 := by
  decide +kernel

theorem margin_y0_large_k_Q0_z03 :
    T3_tan (uStart 0 + 3 / 100) - primeSum primesIn14_500 0 - B_upper 0 >
      28 / 10000 := by
  decide +kernel

/-! #### Endpoints at `y = 1/240` (5 strict margins) -/

theorem margin_yStar_small_k :
    let y := D_const / slope_const
    T2_tan (uStart y) - star_norm * uStart y - primeSum primesIn14_80 y - B_upper y >
      72 / 10000 := by
  decide +kernel

theorem margin_yStar_mid_k :
    let y := D_const / slope_const
    T2_tan (uStart y) - (2 / 5) * uStart y - primeSum primesIn14_200 y - B_upper y >
      655 / 10000 := by
  decide +kernel

theorem margin_yStar_large_k_Q43_z0 :
    let y := D_const / slope_const
    T3_tan (uStart y) - primeSum primesIn44_500 y -
      ((43 : ℚ) * ((60 / 100) * y) / (86 / 100)) ^ 2 - B_upper y >
      66 / 10000 := by
  decide +kernel

theorem margin_yStar_large_k_Q43_z03 :
    let y := D_const / slope_const
    T3_tan (uStart y + 3 / 100) - primeSum primesIn44_500 y -
      ((43 : ℚ) * ((60 / 100) * y + rate_const * (3 / 100)) / (86 / 100)) ^ 2 - B_upper y >
      12 / 10000 := by
  decide +kernel

theorem margin_yStar_large_k_Q0_z03 :
    let y := D_const / slope_const
    T3_tan (uStart y + 3 / 100) - primeSum primesIn14_500 y - B_upper y >
      319 / 10000 := by
  decide +kernel

end UniformClearance
