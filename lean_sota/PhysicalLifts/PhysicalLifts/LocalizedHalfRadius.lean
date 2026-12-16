module

public import Mathlib
public import PhysicalLifts.Fibers
public import PhysicalLifts.OppositeTransitions

@[expose] public section

/-!
# §5  Localized Half-Radius Clearance and Complete Lower Hosts (Theorem 1.2)

Formalizes Companion Theorem 1 (`Theorem 1.2` of the manuscript):

1. **External Published Input (`HypGreenWalkerBox`):**
   Explicit representation of Proposition 2.2 (`\cref{prop:gw_box}`, deduced from Green and Walker,
   *Combinatorics, Probability and Computing* 30(6), 2021, Theorem 1.1 and Lemma 2.1).
2. **Unconditional single-sheet lower-host clearance (`single_sheet_clears_whole_host`):**
   For any `B ≥ 1` (`h = ⌊B⌋₊`), any `x ∈ (1 / (h + 1), 1 / B)` with margin `δ ≥ 0` satisfying
   `(1 + δ) ≤ (h + 1) * x` and `B * x ≤ 1 - (1 + δ) / N` (`x * (h + 1) > 1 + δ` and
   `B * x < 1 - (1 + δ) / N`), the zero-sheet physical lift `t = x / N` satisfies
   `dist1 (v * t) > (1 + δ) / N` for *every* `v ∈ Finset.Icc (h + 1) ⌊B * N⌋₊`, while every upper
   multiple `N * w` has `dist1 ((N * w) * t) = dist1 (w * x)`.
3. **Unconditional million-runner whole-host witness (`million_runner_whole_host_witness`):**
   At `N = 1_000_000` and `t = 1 / 2_500_000`, every speed `v ∈ [3, 2_000_000]` clears strictly
   above `1 / 1_000_000` (`dist1 ≥ 3 / 2_500_000`), and every upper multiple `1_000_000 * w` with
   `¬ (5 ∣ w)` satisfies `dist1 ≥ 1 / 5 > 1 / 1_000_000`.
4. **Unconditional sharp necessity of `⌊B⌋₊` initial omissions
   (`no_common_time_below_floor_omissions`, Theorem 1.2(b) converse):**
   For every real `B ≥ 1` (`h = ⌊B⌋₊`), every `h' < h`, and every `N > h`, *no* real time `t : ℝ`
   achieves `1 / N ≤ dist1 (v * t)` across `Finset.Icc (h' + 1) ⌊B * N⌋₊`. Proved unconditionally
   inside the Lean 4 kernel via Dirichlet pigeonhole on `1..N`, minimal denominator reduction,
   first retained multiple `m * q`, and arithmetic-progression hitting near `N / y`.
5. **Manuscript Theorem 1.2(a) & 1.2(b) (`LocalizedHalfRadiusProp`,
   `whole_host_with_uppers_of_localized`):**
   Deduces Theorem 1.2(b) inside the kernel from the localized half-radius interval measure
   and `single_sheet_clears_whole_host`.
-/

namespace PhysicalLifts

open LonelyRunner MeasureTheory

/-! ## §5.1  Explicit published input: Green–Walker rational-box extraction -/

/-- Reduced ratio height `max(u, v) / gcd(u, v)` of two positive integers `u, v`. -/
def reducedRatioHeight (u v : ℕ) : ℕ :=
  max u v / Nat.gcd u v

open Classical in
/-- **External Input `HypGreenWalkerBox` (Proposition 2.2 / Green–Walker 2021):**
Retained-density rational-box extraction derived in Appendix A from B. Green and A. Walker,
"Extremal problems for GCDs", *Combin. Probab. Comput.* **30** (2021), no. 6, 922–929,
Theorem 1.1 and Lemma 2.1 (`doi:10.1017/S0963548321000092`). -/
def HypGreenWalkerBox : Prop :=
  ∀ (A : ℝ) (_ : 1 ≤ A) (ρ : ℝ) (_ : 0 < ρ) (_ : ρ ≤ 1),
    ∃ (γ C : ℝ), 0 < γ ∧ 1 ≤ C ∧
      ∀ (U : Finset ℕ), 2 ≤ U.card → (∀ u ∈ U, 0 < u) →
        ρ * (U.card : ℝ) ^ 2 ≤
          (((U ×ˢ U).filter (fun p => p.1 ≠ p.2 ∧
            (reducedRatioHeight p.1 p.2 : ℝ) ≤ A * (U.card : ℝ))).card : ℝ) →
        ∃ (qNum qDen A₁ A₂ : ℕ), 0 < qNum ∧ 0 < qDen ∧ 1 ≤ A₁ ∧ 1 ≤ A₂ ∧
          (A₁ : ℝ) * (A₂ : ℝ) ≤ C * (U.card : ℝ) ∧
          γ * (U.card : ℝ) ≤
            ((U.filter (fun u => ∃ a₁ ∈ Finset.Icc 1 A₁, ∃ a₂ ∈ Finset.Icc 1 A₂,
              u * qDen * a₂ = qNum * a₁)).card : ℝ)

/-! ## §5.2  Unconditional single-sheet whole-host clearance and million-runner witness -/

/-- **Single-sheet physical lift on `[h + 1, ⌊B * N⌋₊]` (Section 5, core of Theorem 1.2(b)).**
Let `B ≥ 1`, `h = ⌊B⌋₊`, `N ≥ 1`, `δ ≥ 0`, and `x ∈ ℝ` satisfy `1 + δ < (h + 1) * x` and
`B * x < 1 - (1 + δ) / N`. Then at physical time `t = x / N`, *every* integer speed
`v ∈ Finset.Icc (h + 1) ⌊B * N⌋₊` satisfies `(1 + δ) / N < dist1 (v * t)`, while every upper
multiple `N * w` satisfies `dist1 ((N * w) * t) = dist1 (w * x)`. -/
theorem single_sheet_clears_whole_host {B x δ : ℝ} {N : ℕ}
    (hB : 1 ≤ B) (hN : 1 ≤ N) (hδ : 0 ≤ δ)
    (hx_lo : 1 + δ < ((⌊B⌋₊ + 1 : ℕ) : ℝ) * x)
    (hx_hi : B * x < 1 - (1 + δ) / (N : ℝ)) :
    (∀ v ∈ Finset.Icc (⌊B⌋₊ + 1) ⌊B * (N : ℝ)⌋₊,
      (1 + δ) / (N : ℝ) < dist1 ((v : ℝ) * (x / (N : ℝ)))) ∧
    (∀ w : ℕ, dist1 (((N * w : ℕ) : ℝ) * (x / (N : ℝ))) = dist1 ((w : ℝ) * x)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx_pos : 0 < x := by
    have hh1 : (0 : ℝ) < ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  constructor
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have hv_lo_r : ((⌊B⌋₊ + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
    have hBN_nn : 0 ≤ B * (N : ℝ) := by positivity
    have hv_hi_r : (v : ℝ) ≤ B * (N : ℝ) :=
      (by exact_mod_cast hv.2 : (v : ℝ) ≤ (⌊B * (N : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le hBN_nn)
    apply dist1_gt_of_mem_Ioo (by positivity)
    · have h1 : 1 + δ < (v : ℝ) * x := lt_of_lt_of_le hx_lo (mul_le_mul_of_nonneg_right hv_lo_r hx_pos.le)
      have hrew : (v : ℝ) * (x / (N : ℝ)) = ((v : ℝ) * x) / (N : ℝ) := by ring
      rw [hrew]
      exact div_lt_div_of_pos_right h1 hNpos
    · have h2 : ((v : ℝ) * x) / (N : ℝ) ≤ B * x := by
        rw [div_le_iff₀ hNpos]
        nlinarith
      have hrew : (v : ℝ) * (x / (N : ℝ)) = ((v : ℝ) * x) / (N : ℝ) := by ring
      linarith
  · intro w
    have hl : x / (N : ℝ) = liftTime N x 0 := by unfold liftTime; simp
    rw [hl]
    simpa using dist1_upper_lift (by omega : 0 < N) x 0 (w := w) (j := 0)

/-- **Unconditional Million-Runner Whole-Host Certificate (Section 5 & Table 1):**
At `N = 1_000_000` and `t = 1 / 2_500_000` (`x = 2 / 5`), every lower speed `v ∈ [3, 2_000_000]`
clears strictly above `1 / 1_000_000` (achieving `≥ 3 / 2_500_000`), and every upper multiple
`1_000_000 * w` with `¬ (5 ∣ w)` achieves `dist1 ≥ 1 / 5 > 1 / 1_000_000`. -/
theorem million_runner_whole_host_witness :
    (∀ v ∈ Finset.Icc (3 : ℕ) 2000000,
      (3 : ℝ) / 2500000 ≤ dist1 ((v : ℝ) * ((1 : ℝ) / 2500000)) ∧
      (1 : ℝ) / 1000000 < dist1 ((v : ℝ) * ((1 : ℝ) / 2500000))) ∧
    (∀ w : ℕ, ¬ (5 ∣ w) →
      (1 : ℝ) / 5 ≤ dist1 (((1000000 * w : ℕ) : ℝ) * ((1 : ℝ) / 2500000))) := by
  constructor
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have hv_lo : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
    have hv_hi : (v : ℝ) ≤ 2000000 := by exact_mod_cast hv.2
    have hge : (3 : ℝ) / 2500000 ≤ dist1 ((v : ℝ) * ((1 : ℝ) / 2500000)) := by
      apply dist1_ge_of_mem_Icc (by norm_num)
      · linarith
      · linarith
    exact ⟨hge, by linarith⟩
  · intro w hw
    have hrew : ((1000000 * w : ℕ) : ℝ) * ((1 : ℝ) / 2500000) = ((2 * w : ℕ) : ℝ) / 5 := by
      push_cast; ring
    rw [hrew]
    set rem := (2 * w) % 5
    have hrem_lt : rem < 5 := Nat.mod_lt _ (by omega)
    have hrem_ne0 : rem ≠ 0 := by
      intro h0
      have hdvd : 5 ∣ 2 * w := Nat.dvd_of_mod_eq_zero h0
      have hcop : Nat.Coprime 5 2 := by decide
      exact hw (hcop.dvd_of_dvd_mul_left hdvd)
    have hdiv : 2 * w = 5 * ((2 * w) / 5) + rem := (Nat.div_add_mod (2 * w) 5).symm
    have hsplit : ((2 * w : ℕ) : ℝ) / 5 =
        (rem : ℝ) / 5 + ((((2 * w) / 5 : ℕ) : ℤ) : ℝ) := by
      have hc : ((2 * w : ℕ) : ℝ) = 5 * (((2 * w) / 5 : ℕ) : ℝ) + (rem : ℝ) := by
        exact_mod_cast hdiv
      rw [hc, Int.cast_natCast]
      ring
    rw [hsplit, dist1_add_int]
    have hrem1 : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast (by omega : 1 ≤ rem)
    have hrem4 : (rem : ℝ) ≤ 4 := by exact_mod_cast (by omega : rem ≤ 4)
    exact dist1_ge_of_mem_Icc (by norm_num) (by linarith) (by linarith)

/-! ## §5.3  Unconditional sharp necessity of `⌊B⌋₊` initial omissions (Theorem 1.2(b) converse) -/

/-- Dirichlet's approximation theorem on `{1, …, N}`: for every `N ≥ 1` and `t : ℝ`, some
`q ∈ Finset.Icc 1 N` satisfies `dist1 (q * t) ≤ 1 / (N + 1) < 1 / N`. -/
theorem exists_mem_Icc_dist1_lt_one_div {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ∃ q ∈ Finset.Icc 1 N, dist1 ((q : ℝ) * t) < 1 / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hstrict : 1 / ((N + 1 : ℕ) : ℝ) < 1 / (N : ℝ) :=
    one_div_lt_one_div_of_lt hNpos (by exact_mod_cast (Nat.lt_succ_self N))
  suffices hle : ∃ q ∈ Finset.Icc 1 N, dist1 ((q : ℝ) * t) ≤ 1 / ((N + 1 : ℕ) : ℝ) by
    obtain ⟨q, hq, hd⟩ := hle
    exact ⟨q, hq, hd.trans_lt hstrict⟩
  set r := N + 1
  have hr2 : 2 ≤ r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_cases h_end : ∃ k ∈ Finset.Icc 1 N,
      Int.fract ((k : ℝ) * t) < 1 / (r : ℝ) ∨ 1 - 1 / (r : ℝ) ≤ Int.fract ((k : ℝ) * t)
  · obtain ⟨k, hk, hside⟩ := h_end
    refine ⟨k, hk, ?_⟩
    rcases hside with hlo | hhi
    · exact (dist1_le_fract _).trans hlo.le
    · exact (dist1_le_one_sub_fract _).trans (by linarith)
  · push Not at h_end
    rcases eq_or_lt_of_le hN with rfl | hN2
    · obtain ⟨hlo, hhi⟩ := h_end 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      dsimp [r] at hlo hhi
      norm_num at hlo hhi
      linarith
    · let bin : ℕ → ℕ := fun k => ⌊(r : ℝ) * Int.fract ((k : ℝ) * t)⌋.toNat
      have hmaps : ∀ k ∈ Finset.Icc 1 N, bin k ∈ Finset.Icc 1 (N - 1) := by
        intro k hk
        obtain ⟨hlo, hhi⟩ := h_end k hk
        have hmul_lo : (1 : ℝ) ≤ (r : ℝ) * Int.fract ((k : ℝ) * t) := by
          have := mul_le_mul_of_nonneg_left hlo hrpos.le
          rwa [mul_one_div_cancel hrpos.ne'] at this
        have hmul_hi : (r : ℝ) * Int.fract ((k : ℝ) * t) < (N : ℝ) := by
          have := mul_lt_mul_of_pos_left hhi hrpos
          have hrew : (r : ℝ) * (1 - 1 / (r : ℝ)) = (N : ℝ) := by
            dsimp [r]; push_cast; field_simp; ring
          rwa [hrew] at this
        set z : ℤ := ⌊(r : ℝ) * Int.fract ((k : ℝ) * t)⌋
        have hz_lo : (1 : ℤ) ≤ z := Int.le_floor.mpr (by exact_mod_cast hmul_lo)
        have hz_lt : z < (N : ℤ) := by
          by_contra hge
          push Not at hge
          have hle_r : (N : ℝ) ≤ (z : ℝ) := by exact_mod_cast hge
          have hfl : (z : ℝ) ≤ (r : ℝ) * Int.fract ((k : ℝ) * t) := Int.floor_le _
          linarith
        rw [Finset.mem_Icc]
        dsimp [bin]
        omega
      have hcard_lt : (Finset.Icc 1 (N - 1)).card < (Finset.Icc 1 N).card := by
        rw [Nat.card_Icc, Nat.card_Icc]; omega
      obtain ⟨k₁, hk₁, k₂, hk₂, hne, hbin_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ hk₂ k₁ hk₁ hne.symm hbin_eq.symm (by omega)
      rw [Finset.mem_Icc] at hk₁ hk₂
      refine ⟨k₂ - k₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      set b : ℕ := bin k₁
      have hfl1_eq : ⌊(r : ℝ) * Int.fract ((k₁ : ℝ) * t)⌋ = (b : ℤ) := by
        have hnn : (0 : ℤ) ≤ ⌊(r : ℝ) * Int.fract ((k₁ : ℝ) * t)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hrpos.le (Int.fract_nonneg _))
        exact (Int.toNat_of_nonneg hnn).symm
      have hfl2_eq : ⌊(r : ℝ) * Int.fract ((k₂ : ℝ) * t)⌋ = (b : ℤ) := by
        have hnn : (0 : ℤ) ≤ ⌊(r : ℝ) * Int.fract ((k₂ : ℝ) * t)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hrpos.le (Int.fract_nonneg _))
        have h2 : (bin k₂ : ℤ) = ⌊(r : ℝ) * Int.fract ((k₂ : ℝ) * t)⌋ := Int.toNat_of_nonneg hnn
        rw [← hbin_eq] at h2
        exact h2.symm
      have h1_lo : (b : ℝ) ≤ (r : ℝ) * Int.fract ((k₁ : ℝ) * t) := by
        have := Int.floor_le ((r : ℝ) * Int.fract ((k₁ : ℝ) * t))
        rwa [hfl1_eq, Int.cast_natCast] at this
      have h1_hi : (r : ℝ) * Int.fract ((k₁ : ℝ) * t) < (b : ℝ) + 1 := by
        have := Int.lt_floor_add_one ((r : ℝ) * Int.fract ((k₁ : ℝ) * t))
        rwa [hfl1_eq, Int.cast_natCast] at this
      have h2_lo : (b : ℝ) ≤ (r : ℝ) * Int.fract ((k₂ : ℝ) * t) := by
        have := Int.floor_le ((r : ℝ) * Int.fract ((k₂ : ℝ) * t))
        rwa [hfl2_eq, Int.cast_natCast] at this
      have h2_hi : (r : ℝ) * Int.fract ((k₂ : ℝ) * t) < (b : ℝ) + 1 := by
        have := Int.lt_floor_add_one ((r : ℝ) * Int.fract ((k₂ : ℝ) * t))
        rwa [hfl2_eq, Int.cast_natCast] at this
      have habs_mul : |(r : ℝ) * Int.fract ((k₂ : ℝ) * t) - (r : ℝ) * Int.fract ((k₁ : ℝ) * t)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have habs_fract : |Int.fract ((k₂ : ℝ) * t) - Int.fract ((k₁ : ℝ) * t)| ≤ 1 / (r : ℝ) := by
        rw [le_div_iff₀ hrpos]
        by_cases hcmp : Int.fract ((k₁ : ℝ) * t) ≤ Int.fract ((k₂ : ℝ) * t)
        · rw [abs_of_nonneg (by linarith)]; nlinarith
        · rw [abs_of_nonpos (by linarith)]; nlinarith
      have hsub_t : ((k₂ - k₁ : ℕ) : ℝ) * t = (k₂ : ℝ) * t - (k₁ : ℝ) * t := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [hsub_t]
      have hdiff_le : dist1 ((k₂ : ℝ) * t - (k₁ : ℝ) * t) ≤
          |Int.fract ((k₂ : ℝ) * t) - Int.fract ((k₁ : ℝ) * t)| := by
        have h := dist1_le_abs_sub_int ((k₂ : ℝ) * t - (k₁ : ℝ) * t)
          (⌊(k₂ : ℝ) * t⌋ - ⌊(k₁ : ℝ) * t⌋)
        have hrew : ((k₂ : ℝ) * t - (k₁ : ℝ) * t) -
            ((⌊(k₂ : ℝ) * t⌋ - ⌊(k₁ : ℝ) * t⌋ : ℤ) : ℝ) =
            Int.fract ((k₂ : ℝ) * t) - Int.fract ((k₁ : ℝ) * t) := by
          change _ - _ = ((k₂ : ℝ) * t - (⌊(k₂ : ℝ) * t⌋ : ℝ)) -
            ((k₁ : ℝ) * t - (⌊(k₁ : ℝ) * t⌋ : ℝ))
          push_cast; ring
        rwa [hrew] at h
      exact hdiff_le.trans habs_fract

/-- Helper: given `Nat.Coprime jNat q` (`q ≥ 1`), any `ε ∈ {-1, 1}`, and any real `x_* > q`,
there exists a positive integer `n₀` with `x_* - q < n₀ ≤ x_*` and `(q : ℤ) ∣ (j * n₀ + ε)`. -/
private theorem exists_int_in_window_congr {q : ℕ} {j ε : ℤ} {xStar : ℝ}
    (hq : 1 ≤ q) (hcop : Int.gcd j (q : ℤ) = 1) (hx : (q : ℝ) < xStar) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ xStar - (q : ℝ) < (n₀ : ℝ) ∧ (n₀ : ℝ) ≤ xStar ∧
      (q : ℤ) ∣ (j * (n₀ : ℤ) + ε) := by
  by_cases hq1 : q = 1
  · subst hq1
    set m : ℤ := ⌊xStar⌋
    have hm_pos : (1 : ℤ) < m + 1 := by
      have : (1 : ℝ) < xStar := by simpa using hx
      have hlt : (1 : ℝ) < (m : ℝ) + 1 := lt_of_lt_of_le this (Int.lt_floor_add_one xStar).le
      exact_mod_cast hlt
    have hm_ge1 : (1 : ℤ) ≤ m := by omega
    refine ⟨m.toNat, by omega, ?_, ?_, one_dvd _⟩
    · have hc : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hlt : xStar < (m : ℝ) + 1 := Int.lt_floor_add_one xStar
      push_cast
      linarith
    · have hc : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hle : (m : ℝ) ≤ xStar := Int.floor_le xStar
      linarith
  · -- Bezout inverse for `j` modulo `q`: `Int.gcd j q = 1` gives `j * gcdA + q * gcdB = 1`
    have hbez : (1 : ℤ) = j * Int.gcdA j (q : ℤ) + (q : ℤ) * Int.gcdB j (q : ℤ) := by
      have h := Int.gcd_eq_gcd_ab j (q : ℤ)
      rw [hcop] at h
      exact_mod_cast h
    set r₀ : ℤ := (-ε * Int.gcdA j (q : ℤ)) % (q : ℤ)
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg _ hq_pos.ne'
    have hr₀_lt : r₀ < (q : ℤ) := Int.emod_lt_of_pos _ hq_pos
    -- Choose `k = ⌊(xStar - r₀) / q⌋`, `z = q * k + r₀ ≤ xStar` and `z > xStar - q`
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    set k : ℤ := ⌊(xStar - (r₀ : ℝ)) / (q : ℝ)⌋
    set z : ℤ := (q : ℤ) * k + r₀
    have hz_le : (z : ℝ) ≤ xStar := by
      have h1 : (k : ℝ) ≤ (xStar - (r₀ : ℝ)) / (q : ℝ) := Int.floor_le _
      have h2 := mul_le_mul_of_nonneg_left h1 hq_rpos.le
      rw [mul_div_cancel₀ _ hq_rpos.ne'] at h2
      have hzr : (z : ℝ) = (q : ℝ) * (k : ℝ) + (r₀ : ℝ) := by dsimp [z]; push_cast; ring
      linarith
    have hz_gt : xStar - (q : ℝ) < (z : ℝ) := by
      have h1 : (xStar - (r₀ : ℝ)) / (q : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := mul_lt_mul_of_pos_left h1 hq_rpos
      rw [mul_div_cancel₀ _ hq_rpos.ne'] at h2
      have hzr : (z : ℝ) = (q : ℝ) * (k : ℝ) + (r₀ : ℝ) := by dsimp [z]; push_cast; ring
      linarith
    have hz_pos_r : (0 : ℝ) < (z : ℝ) := by linarith
    have hz_pos : 0 < z := by exact_mod_cast hz_pos_r
    refine ⟨z.toNat, by omega, ?_, ?_, ?_⟩
    · have hc : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_pos.le
      linarith
    · have hc : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_pos.le
      linarith
    · rw [Int.toNat_of_nonneg hz_pos.le]
      have hdiv : (q : ℤ) * ((-ε * Int.gcdA j (q : ℤ)) / (q : ℤ)) + r₀ =
          -ε * Int.gcdA j (q : ℤ) :=
        Int.mul_ediv_add_emod (-ε * Int.gcdA j (q : ℤ)) (q : ℤ)
      have hr_eq : r₀ = -ε * Int.gcdA j (q : ℤ) -
          (q : ℤ) * ((-ε * Int.gcdA j (q : ℤ)) / (q : ℤ)) := by linarith
      have hj_eq : j * Int.gcdA j (q : ℤ) = 1 - (q : ℤ) * Int.gcdB j (q : ℤ) := by linarith
      refine ⟨j * k + ε * Int.gcdB j (q : ℤ) -
          j * ((-ε * Int.gcdA j (q : ℤ)) / (q : ℤ)), ?_⟩
      dsimp [z]
      calc j * ((q : ℤ) * k + r₀) + ε
          = (q : ℤ) * (j * k) + j * r₀ + ε := by ring
        _ = (q : ℤ) * (j * k) +
            j * (-ε * Int.gcdA j (q : ℤ) - (q : ℤ) * ((-ε * Int.gcdA j (q : ℤ)) / (q : ℤ))) + ε := by
              rw [hr_eq]
        _ = (q : ℤ) * (j * k - j * ((-ε * Int.gcdA j (q : ℤ)) / (q : ℤ))) -
            ε * (j * Int.gcdA j (q : ℤ)) + ε := by ring
        _ = (q : ℤ) * (j * k - j * ((-ε * Int.gcdA j (q : ℤ)) / (q : ℤ))) -
            ε * (1 - (q : ℤ) * Int.gcdB j (q : ℤ)) + ε := by rw [hj_eq]
        _ = (q : ℤ) * (j * k + ε * Int.gcdB j (q : ℤ) -
            j * ((-ε * Int.gcdA j (q : ℤ)) / (q : ℤ))) := by ring

/-- **Theorem 1.2(b) Sharp Converse (`no_common_time_below_floor_omissions`) — Unconditional:**
For every real `B ≥ 1`, `h = ⌊B⌋₊`, every integer `h' < h`, and every `N > h`, *no* real time
`t : ℝ` satisfies `1 / N ≤ dist1 (v * t)` simultaneously for all `v ∈ Finset.Icc (h' + 1) ⌊B * N⌋₊`. -/
theorem no_common_time_below_floor_omissions {B : ℝ} {h' N : ℕ}
    (hB : 1 ≤ B) (hh' : h' < ⌊B⌋₊) (hN : ⌊B⌋₊ < N) :
    ¬ ∃ t : ℝ, ∀ v ∈ Finset.Icc (h' + 1) ⌊B * (N : ℝ)⌋₊,
      1 / (N : ℝ) ≤ dist1 ((v : ℝ) * t) := by
  classical
  rintro ⟨t, ht⟩
  set h := ⌊B⌋₊
  have hh_ge1 : 1 ≤ h := Nat.floor_pos.mpr hB
  have hN_ge2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hhN_le_BN : h * N ≤ ⌊B * (N : ℝ)⌋₊ := by
    apply Nat.le_floor
    have hh_le_B : (h : ℝ) ≤ B := Nat.floor_le (by positivity)
    push_cast
    exact mul_le_mul_of_nonneg_right hh_le_B hNpos.le
  -- Step 1: Take the *least* `q ∈ [1, N]` with `dist1 (q * t) < 1 / N` (exists by Dirichlet).
  have hex_q : ∃ q, q ∈ Finset.Icc 1 N ∧ dist1 ((q : ℝ) * t) < 1 / (N : ℝ) :=
    exists_mem_Icc_dist1_lt_one_div (by omega) t
  set q := Nat.find hex_q
  obtain ⟨hq_mem, hq_lt⟩ := Nat.find_spec hex_q
  rw [Finset.mem_Icc] at hq_mem
  have hq_min : ∀ q' : ℕ, 1 ≤ q' → q' < q → 1 / (N : ℝ) ≤ dist1 ((q' : ℝ) * t) := by
    intro q' hq'1 hq'lt
    by_contra hnot
    push Not at hnot
    exact Nat.find_min hex_q hq'lt ⟨Finset.mem_Icc.mpr ⟨hq'1, by omega⟩, hnot⟩
  -- Since every `v ∈ [h' + 1, ⌊B * N⌋₊]` has `dist1 ≥ 1 / N`, `q` must satisfy `q ≤ h'`.
  have hq_le_h' : q ≤ h' := by
    by_contra hgt
    have hq_host : q ∈ Finset.Icc (h' + 1) ⌊B * (N : ℝ)⌋₊ := by
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have : q ≤ h * N := by nlinarith
      omega
    linarith [ht q hq_host]
  -- Note `1 ≤ q ≤ h' < h` already forces `h ≥ 2` (rules out `B ∈ [1, 2)` immediately!).
  have hh_ge2 : 2 ≤ h := by omega
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_mem.1
  -- Step 2: Write `q * t = j + δ` with `j = round (q * t)` and `|δ| < 1 / N`.
  set j : ℤ := round ((q : ℝ) * t)
  set δ : ℝ := (q : ℝ) * t - (j : ℝ)
  have hδ_abs : |δ| < 1 / (N : ℝ) := hq_lt
  -- Minimality of `q` forces `Int.gcd j q = 1`.
  have hcop_jq : Int.gcd j (q : ℤ) = 1 := by
    set d := Int.gcd j (q : ℤ)
    by_contra hd_ne1
    have hd_dvd_q : d ∣ q := by
      have : (d : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right j (q : ℤ)
      exact Int.ofNat_dvd.mp this
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdp
      · have hq0 : q = 0 := by
          rw [hd0] at hd_dvd_q
          exact zero_dvd_iff.mp hd_dvd_q
        omega
      · exact hdp
    have hd_ge2 : 2 ≤ d := by omega
    set q' := q / d
    have hq_eq : d * q' = q := Nat.mul_div_cancel' hd_dvd_q
    have hq'_pos : 1 ≤ q' := by
      rcases Nat.eq_zero_or_pos q' with h0 | hp
      · rw [h0, mul_zero] at hq_eq; omega
      · exact hp
    have hq'_lt : q' < q := by nlinarith
    obtain ⟨j', hj'⟩ : (d : ℤ) ∣ j := Int.gcd_dvd_left j (q : ℤ)
    have hdr : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd_ge2
    have hdpos_r : (0 : ℝ) < (d : ℝ) := by positivity
    have hq't : |(q' : ℝ) * t - (j' : ℝ)| < 1 / (N : ℝ) := by
      have hrel : (d : ℝ) * ((q' : ℝ) * t - (j' : ℝ)) = δ := by
        dsimp [δ]
        have hqc : (q : ℝ) = (d : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq.symm
        have hjc : (j : ℝ) = (d : ℝ) * (j' : ℝ) := by exact_mod_cast hj'
        rw [hqc, hjc]; ring
      have habs : (d : ℝ) * |(q' : ℝ) * t - (j' : ℝ)| = |δ| := by
        rw [← abs_of_pos hdpos_r, ← abs_mul, hrel]
      have h1 : |(q' : ℝ) * t - (j' : ℝ)| ≤ (d : ℝ) * |(q' : ℝ) * t - (j' : ℝ)| := by
        nlinarith [abs_nonneg ((q' : ℝ) * t - (j' : ℝ))]
      linarith
    have hdist_lt : dist1 ((q' : ℝ) * t) < 1 / (N : ℝ) :=
      (dist1_lt_iff_exists_int _ _).mpr ⟨j', hq't⟩
    linarith [hq_min q' hq'_pos hq'_lt]
  -- Step 3: Put `m = h' / q + 1`. Then `v₀ = m * q ∈ [h' + 1, h * N]` and `m ≤ h`, forcing `1 / h ≤ y < 1`.
  set m := h' / q + 1
  have hm_le_h : m ≤ h := by
    have : h' / q ≤ h' := Nat.div_le_self h' q
    omega
  have hmq_lo : h' + 1 ≤ m * q := by
    have hdiv := Nat.div_add_mod h' q
    have hlt := Nat.mod_lt h' hq_mem.1
    dsimp [m]
    nlinarith
  have hmq_hi : m * q ≤ h * N :=
    Nat.mul_le_mul hm_le_h (by omega : q ≤ N)
  have hmq_mem : m * q ∈ Finset.Icc (h' + 1) ⌊B * (N : ℝ)⌋₊ :=
    Finset.mem_Icc.mpr ⟨hmq_lo, hmq_hi.trans hhN_le_BN⟩
  set y : ℝ := (N : ℝ) * |δ|
  have hy_nn : 0 ≤ y := by positivity
  have hy_lt1 : y < 1 := by
    dsimp [y]
    have := mul_lt_mul_of_pos_left hδ_abs hNpos
    rwa [mul_one_div_cancel hNpos.ne'] at this
  have hy_ge_invh : 1 / (h : ℝ) ≤ y := by
    by_contra hy_lt
    push Not at hy_lt
    have hh_rpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_ge1
    have hmy_lt : (m : ℝ) * |δ| < 1 / (N : ℝ) := by
      have hm_le_r : (m : ℝ) ≤ (h : ℝ) := by exact_mod_cast hm_le_h
      have h1 : (m : ℝ) * y ≤ (h : ℝ) * y := mul_le_mul_of_nonneg_right hm_le_r hy_nn
      have h2 : (h : ℝ) * y < 1 := by
        have := mul_lt_mul_of_pos_left hy_lt hh_rpos
        rwa [mul_one_div_cancel hh_rpos.ne'] at this
      have h3 : (m : ℝ) * y = (N : ℝ) * ((m : ℝ) * |δ|) := by dsimp [y]; ring
      rw [lt_div_iff₀ hNpos]
      linarith
    have hmq_dist : dist1 (((m * q : ℕ) : ℝ) * t) < 1 / (N : ℝ) := by
      rw [dist1_lt_iff_exists_int]
      refine ⟨(m : ℤ) * j, ?_⟩
      have hrew : ((m * q : ℕ) : ℝ) * t - (((m : ℤ) * j : ℤ) : ℝ) = (m : ℝ) * δ := by
        dsimp [δ]; push_cast; ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))]
      exact hmy_lt
    exact absurd hmq_dist (not_lt.mpr (ht (m * q) hmq_mem))
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge_invh
  -- Step 4: Let `xStar = N / y ∈ (N, h * N]`, orient `δ = ε * y / N` with `ε ∈ {1, -1}`,
  -- and pick `n₀ ∈ (xStar - q, xStar]` with `q ∣ (j * n₀ + ε)` (adjusting to `n₀ + q` if `n₀ ≤ h'`,
  -- though in fact `xStar - q > N - q ≥ h + 1 - q > h' + 1 - q`, wait: `N ≥ h + 1` and `h' ≤ h - 1`,
  -- if `q ≥ 2` then `N - q` could be `< h'` ONLY if `N - q < h - 1`, so adding `q` handles all `q`!).
  set ε : ℤ := if 0 ≤ δ then 1 else -1
  have hδ_eq : δ = (ε : ℝ) * (y / (N : ℝ)) := by
    dsimp [ε, y]
    by_cases hδ0 : 0 ≤ δ
    · simp only [hδ0, ↓reduceIte, abs_of_nonneg hδ0]; push_cast; field_simp
    · simp only [hδ0, ↓reduceIte, abs_of_neg (not_le.mp hδ0)]; push_cast; field_simp
  have hε_abs : |(ε : ℝ)| = 1 := by
    dsimp [ε]; split_ifs <;> norm_num
  set xStar : ℝ := (N : ℝ) / y
  have hxStar_gt_N : (N : ℝ) < xStar := by
    dsimp [xStar]
    rw [lt_div_iff₀ hy_pos]
    nlinarith
  have hxStar_le_hN : xStar ≤ (h : ℝ) * (N : ℝ) := by
    dsimp [xStar]
    rw [div_le_iff₀ hy_pos]
    have hh_rpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_ge1
    have h1 := mul_le_mul_of_nonneg_left hy_ge_invh hh_rpos.le
    rw [mul_one_div_cancel hh_rpos.ne'] at h1
    nlinarith
  obtain ⟨n₀, hn₀_pos, hn₀_gt, hn₀_le, hdvd₀⟩ :=
    exists_int_in_window_congr hq_mem.1 hcop_jq (by
      have : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq_mem.2
      linarith) (ε := -ε)
  -- wait: let's check sign! `q * t = j + ε * (y / N)`, so `n * t = (j * n + ε + ε * (n * y / N - 1)) / q`!
  -- We want `q ∣ (j * n + ε)`, i.e. parameter `ε` in `exists_int_in_window_congr`! Let's pick `ε` directly!
  clear hn₀_pos hn₀_gt hn₀_le hdvd₀
  obtain ⟨n₀, hn₀_pos, hn₀_gt, hn₀_le, hdvd₀⟩ :=
    exists_int_in_window_congr hq_mem.1 hcop_jq (xStar := xStar) (ε := ε) (by
      have : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq_mem.2
      linarith)
  set n : ℕ := if h' < n₀ then n₀ else n₀ + q
  have hn_mem : n ∈ Finset.Icc (h' + 1) ⌊B * (N : ℝ)⌋₊ := by
    rw [Finset.mem_Icc]
    dsimp [n]
    split_ifs with hlt
    · refine ⟨by omega, ?_⟩
      have hn₀_le_hN : n₀ ≤ h * N := by
        have : (n₀ : ℝ) ≤ ((h * N : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact hn₀_le_hN.trans hhN_le_BN
    · have hn₀_gt_Nq : (N : ℝ) - (q : ℝ) < (n₀ : ℝ) := by linarith
      have hn₀_add_gt : (N : ℝ) < ((n₀ + q : ℕ) : ℝ) := by push_cast; linarith
      have hn₀_add_gt_nat : N < n₀ + q := by exact_mod_cast hn₀_add_gt
      have hhi : n₀ + q ≤ h * N := by
        -- Since `n₀ ≤ h' ≤ h - 1` and `q ≤ h' ≤ h - 1` with `h ≥ 2` and `N ≥ h + 1`:
        -- `n₀ + q ≤ 2 * h - 2 < h * (h + 1) ≤ h * N`!
        nlinarith
      exact ⟨by omega, hhi.trans hhN_le_BN⟩
  have hn_diff : |(n : ℝ) - xStar| < (q : ℝ) := by
    dsimp [n]
    split_ifs with hlt
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have hn₀_le_r : (n₀ : ℝ) ≤ (h' : ℝ) := by exact_mod_cast (not_lt.mp hlt)
      have hh'_lt_N : (h' : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : h' < N)
      push_cast
      rw [abs_of_pos (by linarith)]
      linarith
  have hn_dvd : (q : ℤ) ∣ (j * (n : ℤ) + ε) := by
    dsimp [n]
    split_ifs with hlt
    · exact hdvd₀
    · obtain ⟨k₀, hk₀⟩ := hdvd₀
      refine ⟨k₀ + j, ?_⟩
      push_cast
      linear_combination hk₀
  obtain ⟨k_int, hk_int⟩ := hn_dvd
  have hnt_lt : dist1 ((n : ℝ) * t) < 1 / (N : ℝ) := by
    rw [dist1_lt_iff_exists_int]
    refine ⟨k_int, ?_⟩
    have hqt : (q : ℝ) * t = (j : ℝ) + (ε : ℝ) * (y / (N : ℝ)) := by
      have : (q : ℝ) * t = (j : ℝ) + δ := by dsimp [δ]; ring
      rw [this, hδ_eq]
    have hkc : (j : ℝ) * (n : ℝ) + (ε : ℝ) = (q : ℝ) * (k_int : ℝ) := by
      have hc : (((j * (n : ℤ) + ε : ℤ)) : ℝ) = (((q : ℤ) * k_int : ℤ) : ℝ) :=
        congrArg Int.cast hk_int
      push_cast at hc
      exact hc
    have hxStar_mul : xStar * (y / (N : ℝ)) = 1 := by
      dsimp [xStar]; field_simp
    have hident : (n : ℝ) * t - (k_int : ℝ) =
        (ε : ℝ) * (((n : ℝ) - xStar) * y / ((q : ℝ) * (N : ℝ))) := by
      have hmulq : ((n : ℝ) * t - (k_int : ℝ)) * (q : ℝ) =
          (ε : ℝ) * (((n : ℝ) - xStar) * y) / (N : ℝ) := by
        calc ((n : ℝ) * t - (k_int : ℝ)) * (q : ℝ)
            = (n : ℝ) * ((q : ℝ) * t) - (q : ℝ) * (k_int : ℝ) := by ring
          _ = (n : ℝ) * ((j : ℝ) + (ε : ℝ) * (y / (N : ℝ))) - ((j : ℝ) * (n : ℝ) + (ε : ℝ)) := by
              rw [hqt, ← hkc]
          _ = (ε : ℝ) * ((n : ℝ) * (y / (N : ℝ)) - 1) := by ring
          _ = (ε : ℝ) * ((n : ℝ) * (y / (N : ℝ)) - xStar * (y / (N : ℝ))) := by rw [hxStar_mul]
          _ = (ε : ℝ) * (((n : ℝ) - xStar) * y) / (N : ℝ) := by ring
      rw [eq_div_iff hq_pos_r.ne' |>.mpr hmulq]
      ring
    rw [hident, abs_mul, hε_abs, one_mul, abs_div, abs_mul,
      abs_of_pos hy_pos, abs_of_pos (mul_pos hq_pos_r hNpos)]
    have hprod_lt : |(n : ℝ) - xStar| * y < (q : ℝ) := by
      have h1 : |(n : ℝ) - xStar| * y ≤ |(n : ℝ) - xStar| * 1 :=
        mul_le_mul_of_nonneg_left hy_lt1.le (abs_nonneg _)
      nlinarith
    rw [div_lt_div_iff₀ (mul_pos hq_pos_r hNpos) hNpos]
    nlinarith
  exact absurd hnt_lt (not_lt.mpr (ht n hn_mem))

/-! ## §5.4  Manuscript Theorem 1.2(a) & 1.2(b) -/

/-- Interval-union complexity predicate: `E ⊆ [0, 1)` has measure `≥ L` and is a union of at most
`J` half-open intervals `Set.Ico a b ∩ [0, 1)` in `[0, 1)`. -/
def IsIntervalMask (E : Set ℝ) (L : ℝ) (J : ℕ) : Prop :=
  MeasurableSet E ∧ E ⊆ Set.Ico 0 1 ∧ ENNReal.ofReal L ≤ volume E ∧
    ∃ (I : Fin J → ℝ × ℝ), E = ⋃ i : Fin J, (Set.Ico (I i).1 (I i).2 ∩ Set.Ico 0 1)

/-- Statement of Manuscript Theorem 1.2(a) (Localized half-radius clearance on interval masks). -/
def LocalizedHalfRadiusProp : Prop :=
  ∀ (L : ℝ), 0 < L → L ≤ 1 →
    ∃ (c_L η_L δ_L μ_L : ℝ) (N₀ : ℕ),
      0 < c_L ∧ 0 < η_L ∧ 0 < δ_L ∧ 0 < μ_L ∧ 4 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (W₀ : Finset ℕ), (∀ w ∈ W₀, 0 < w) →
          (W₀.card : ℝ) ≤ (1 / 2 + η_L) * (N : ℝ) →
          ∀ (J : ℕ) (E : Set ℝ), (J : ℝ) ≤ c_L * (N : ℝ) → IsIntervalMask E L J →
            ENNReal.ofReal μ_L ≤
              volume {x ∈ E | ∀ w ∈ W₀, (1 + δ_L) / (N : ℝ) < dist1 ((w : ℝ) * x)}

/-- **Deduction of Manuscript Theorem 1.2(b) (`whole_host_with_uppers_of_localized`) — Kernel-Proved:**
Combines Theorem 1.2(a) on a compact subinterval `I = [a, b] ⊂ (1 / (h + 1), 1 / B)` with the
unconditional zero-sheet lemma `single_sheet_clears_whole_host` to produce a single physical time
`t = x / N` clearing `{⌊B⌋₊ + 1, …, ⌊B * N⌋₊} ∪ W` strictly above `(1 + δ_B) / N` for any set `W`
of at most `N / 2` positive multiples of `N`. -/
theorem whole_host_with_uppers_of_localized (hloc : LocalizedHalfRadiusProp)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ (δ_B : ℝ) (N₁ : ℕ), 0 < δ_B ∧ ⌊B⌋₊ < N₁ ∧
      ∀ (N : ℕ), N₁ ≤ N →
        ∀ (W_cof : Finset ℕ), (∀ w ∈ W_cof, 0 < w) → W_cof.card ≤ N / 2 →
          ∃ x ∈ Set.Ioo (1 / ((⌊B⌋₊ + 1 : ℕ) : ℝ)) (1 / B),
            (∀ v ∈ Finset.Icc (⌊B⌋₊ + 1) ⌊B * (N : ℝ)⌋₊,
              (1 + δ_B) / (N : ℝ) < dist1 ((v : ℝ) * (x / (N : ℝ)))) ∧
            (∀ w ∈ W_cof,
              (1 + δ_B) / (N : ℝ) < dist1 (((N * w : ℕ) : ℝ) * (x / (N : ℝ)))) := by
  set h := ⌊B⌋₊
  have hh1_pos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  have hB_pos : (0 : ℝ) < B := by linarith
  have hgap_lt : 1 / ((h + 1 : ℕ) : ℝ) < 1 / B := by
    apply one_div_lt_one_div_of_lt hB_pos
    have : B < (h : ℝ) + 1 := Nat.lt_floor_add_one B
    push_cast; exact this
  -- Choose the middle half `[a, b]` of `(1 / (h + 1), 1 / B)` of positive length `L ≤ 1`
  set Δ : ℝ := 1 / B - 1 / ((h + 1 : ℕ) : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  set a : ℝ := 1 / ((h + 1 : ℕ) : ℝ) + Δ / 4
  set b : ℝ := 1 / B - Δ / 4
  set L : ℝ := Δ / 2
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_le1 : L ≤ 1 := by
    have h1B : 1 / B ≤ 1 := div_le_one_of_le₀ hB hB_pos.le
    have h1h : 0 ≤ 1 / ((h + 1 : ℕ) : ℝ) := by positivity
    dsimp [L, Δ]; linarith
  obtain ⟨c_L, η_L, δ_L, μ_L, N₀, hc_L, hη_L, hδ_L, hμ_L, hN₀, hloc_spec⟩ :=
    hloc L hL_pos hL_le1
  -- Choose `δ_B = min (δ_L) (((h + 1) * Δ) / 8)` and `N₁` large enough that
  -- `1 ≤ c_L * N` and `(1 + δ_B) / N < B * Δ / 8`
  set δ_B : ℝ := min δ_L (((h + 1 : ℕ) : ℝ) * Δ / 8)
  have hδ_B_pos : 0 < δ_B := lt_min hδ_L (by positivity)
  set N₁ : ℕ := max (max N₀ (h + 1)) (max (⌈1 / c_L⌉₊ + 1) (⌈8 * (1 + δ_B) / (B * Δ)⌉₊ + 1))
  refine ⟨δ_B, N₁, hδ_B_pos, lt_of_lt_of_le (Nat.lt_succ_self h) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro N hN W_cof hWcof_pos hWcof_card
  have hN_ge_N₀ : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_gt_cL : ⌈1 / c_L⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_gt_hi : ⌈8 * (1 + δ_B) / (B * Δ)⌉₊ + 1 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Verify `W_cof.card ≤ (1 / 2 + η_L) * N` and `1 ≤ c_L * N`
  have hW_le : (W_cof.card : ℝ) ≤ (1 / 2 + η_L) * (N : ℝ) := by
    have hdiv2 : (W_cof.card : ℝ) ≤ (N : ℝ) / 2 := by
      have h2 : 2 * W_cof.card ≤ N := by omega
      have h2r : 2 * (W_cof.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      linarith
    nlinarith
  have h1_le_cLN : (1 : ℝ) ≤ c_L * (N : ℝ) := by
    have h1 : 1 / c_L ≤ (⌈1 / c_L⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / c_L⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_cL
    have h3 : 1 / c_L < (N : ℝ) := lt_of_le_of_lt h1 h2
    have h4 := mul_lt_mul_of_pos_left h3 hc_L
    rw [mul_one_div_cancel hc_L.ne'] at h4
    linarith
  -- Apply `hloc_spec` to the single interval `E = Set.Ico a b` (`J = 1`)
  set E : Set ℝ := Set.Ico a b
  have hab_len : b - a = L := by dsimp [a, b, L, Δ]; ring
  have hb_le1 : b ≤ 1 := by
    have h1B : 1 / B ≤ 1 := div_le_one_of_le₀ hB hB_pos.le
    dsimp [b]; linarith
  have ha_ge0 : 0 ≤ a := by dsimp [a]; positivity
  have hmask : IsIntervalMask E L 1 := by
    refine ⟨measurableSet_Ico, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨le_trans ha_ge0 hx.1, lt_of_lt_of_le hx.2 hb_le1⟩
    · rw [Real.volume_Ico, hab_len]
    · refine ⟨fun _ => (a, b), ?_⟩
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico, Fin.exists_fin_one]
      constructor
      · intro hx
        exact ⟨hx, le_trans ha_ge0 hx.1, lt_of_lt_of_le hx.2 hb_le1⟩
      · rintro ⟨hx, _⟩; exact hx
  have hvol := hloc_spec N hN_ge_N₀ W_cof hWcof_pos hW_le 1 E (by simpa using h1_le_cLN) hmask
  -- Positive measure `ENNReal.ofReal μ_L ≤ volume GoodSet` implies `GoodSet` is nonempty!
  have hpos_vol : 0 < volume {x ∈ E | ∀ w ∈ W_cof, (1 + δ_L) / (N : ℝ) < dist1 ((w : ℝ) * x)} :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hμ_L) hvol
  have hne : ({x ∈ E | ∀ w ∈ W_cof, (1 + δ_L) / (N : ℝ) < dist1 ((w : ℝ) * x)}).Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero hpos_vol.ne'
  obtain ⟨x, hxE, hxW⟩ := hne
  rw [Set.mem_Ico] at hxE
  have hx_in_open : x ∈ Set.Ioo (1 / ((h + 1 : ℕ) : ℝ)) (1 / B) := by
    refine ⟨?_, ?_⟩
    · dsimp [a] at hxE; linarith
    · dsimp [b] at hxE; linarith
  -- Verify the margins of `single_sheet_clears_whole_host` for `x ∈ [a, b)`
  have hx_lo_margin : 1 + δ_B < ((h + 1 : ℕ) : ℝ) * x := by
    have hδ_le : δ_B ≤ ((h + 1 : ℕ) : ℝ) * Δ / 8 := min_le_right _ _
    have hax : ((h + 1 : ℕ) : ℝ) * a ≤ ((h + 1 : ℕ) : ℝ) * x :=
      mul_le_mul_of_nonneg_left hxE.1 hh1_pos.le
    have ha_expand : ((h + 1 : ℕ) : ℝ) * a = 1 + ((h + 1 : ℕ) : ℝ) * Δ / 4 := by
      dsimp [a]
      rw [mul_add, mul_one_div_cancel hh1_pos.ne']
      ring
    linarith
  have hx_hi_margin : B * x < 1 - (1 + δ_B) / (N : ℝ) := by
    have hbx : B * x < B * b := mul_lt_mul_of_pos_left hxE.2 hB_pos
    have hb_expand : B * b = 1 - B * Δ / 4 := by
      dsimp [b]
      rw [mul_sub, mul_one_div_cancel hB_pos.ne']
      ring
    have hN_ineq : (1 + δ_B) / (N : ℝ) < B * Δ / 8 := by
      have h1 : 8 * (1 + δ_B) / (B * Δ) ≤ (⌈8 * (1 + δ_B) / (B * Δ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈8 * (1 + δ_B) / (B * Δ)⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_hi
      have h3 : 8 * (1 + δ_B) / (B * Δ) < (N : ℝ) := lt_of_le_of_lt h1 h2
      have hBΔ_pos : 0 < B * Δ := mul_pos hB_pos hΔ_pos
      rw [div_lt_iff₀ hBΔ_pos] at h3
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hbx_hi : B * x < 1 - B * Δ / 4 := lt_of_lt_of_le hbx hb_expand.le
    have hBΔ_half : B * Δ / 8 < B * Δ / 4 := by
      have : 0 < B * Δ := mul_pos hB_pos hΔ_pos
      linarith
    have hrN_lt : (1 + δ_B) / (N : ℝ) < B * Δ / 4 := lt_trans hN_ineq hBΔ_half
    exact lt_trans hbx_hi (sub_lt_sub_left hrN_lt 1)
  obtain ⟨hhost, hupper_eq⟩ :=
    single_sheet_clears_whole_host hB (by omega : 1 ≤ N) hδ_B_pos.le hx_lo_margin hx_hi_margin
  refine ⟨x, hx_in_open, hhost, ?_⟩
  intro w hw
  rw [hupper_eq w]
  have hδ_le : δ_B ≤ δ_L := min_le_left _ _
  have hle_div : (1 + δ_B) / (N : ℝ) ≤ (1 + δ_L) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hNpos.le
  exact lt_of_le_of_lt hle_div (hxW w hw)

end PhysicalLifts
