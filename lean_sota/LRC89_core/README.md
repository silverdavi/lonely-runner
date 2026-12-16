# `LRC89` — Pure-Kernel Zero-Trust Lean 4 Proofs of `LRC(8)` and `LRC(9)`

Self-contained, pure-kernel Lean 4 (`leanprover/lean4:v4.36.0`) formalization of the Lonely Runner Conjecture for **9 runners (`k = 8`, `LonelyRunner.lrc_eight`)** and **10 runners (`k = 9`, `LonelyRunner.lrc_nine`)**, together with unconditional Korkine–Zolotarev flag covolume bounds for **`4 ≤ k ≤ 16` (`LonelyRunner.hypFlagCovolume_4_to_16`)**:

- **Zero `sorry`**
- **Zero custom `axiom`** (`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`)
- **Zero `native_decide`** (`Lean.ofReduceBool` completely absent; all finite certificates verified inside Lean's kernel via `decide +kernel`)
- **Zero external certificate files** (all certificates embedded as pure Lean `Nat` / `List Nat` literals)
- **Palomar `v0.4` module-ready** (`module` + `@[expose] public section` headers throughout)

---

## Exported Top-Level Theorems (`namespace LonelyRunner`)

| Theorem | Type | Module |
| :--- | :--- | :--- |
| `LonelyRunner.hypFlagCovolume_4_to_16` | `∀ (n : ℕ), 4 ≤ n → n ≤ 16 → HypFlagCovolume n` | `LRC89/KZBasis.lean` |
| `LonelyRunner.hypFlagCovolume_8` | `HypFlagCovolume 8` | `LRC89/KZBasis.lean` |
| `LonelyRunner.hypFlagCovolume_9` | `HypFlagCovolume 9` | `LRC89/KZBasis.lean` |
| `LonelyRunner.lrc_eight` | `LRC 8` | `LRC89/LRC8.lean` |
| `LonelyRunner.hypH_nine` | `HypH 9` | `LRC89/LRC8.lean` |
| `LonelyRunner.lrc_nine` | `LRC 9` | `LRC89/LRC9.lean` |
| `LonelyRunner.hypH_ten` | `HypH 10` | `LRC89/LRC9.lean` |

---

## Architecture

1. **`LRC89/KZBasis.lean` — Unconditional KZ Projected-Lattice Flag Covolume (`4 ≤ k ≤ 16`):**
   Proves unimodular integer row completion, Korkine–Zolotarev projected-lattice basis existence (with Hermite's $3/4$ ratio), and Allikvere's calculus-free rational level-set collision prefix bound `flagBRat_lt_prefix_sum`, discharging `HypFlagCovolume n` for all $4 \le n \le 16$.
2. **`LRC89/Tight89.lean` — Composite-$N$ Tight-Orbit Refutation (`P8` and `P9`):**
   Refutes `IsTightLift 8 q` ($N = 9 = 3^2$, 19 primes $q \in P_8$) and `IsTightLift 9 q` ($N = 10 = 2 \cdot 5$, 25 primes $q \in P_9$) via $O(m \cdot d)$ block-shift cylinder masks in GMP `Nat` arithmetic (`decide +kernel`), handling non-diagonal composite fibres via primitivity and `HypH K` weighted shift.
3. **`LRC89/LaneFarkasVM.lean` — Zero-Mathlib (`Init`-Only) Segmented 8-Bit Lane-Packed Farkas + Inline Dyadic Bytecode Verifier:**
   Evaluates weighted dual Farkas planes in parallel across all $(q - 1)/2$ folded residue classes in 8-bit `Nat` lanes (`lagrangianExcess` via $2^{16} \equiv 1 \pmod{65535}$), root-spine unit-orbit symmetry pruning (`symKillSpread`), and inline $2^K$-lift dyadic trees (`stepDyadicRecord`) with Strict-CBV `letNat`/`letList` literal forcing and parallel chunk-boundary segment verification (`SegmentedPrimeGate`).
4. **`LRC89/LaneFarkasBridge.lean` — Complete Soundness Bridge (`0 sorry`):**
   Proves `prime_dvd_of_verifyPrimeGate`, `prime_dvd_of_segmentedPrimeGate`, `prime_dvd_P8_of_segGate`, and `prime_dvd_P9_of_segGate`.
5. **`LRC89/LRC8/P*.lean` + `LRC89/LRC8/Segs/P*.lean` (19 primes, `168` parallel segment modules, `549,916` records) & `LRC89/LRC8.lean`:**
   `Init`-only kernel-checked prime shards for $P_8 = \{67, \dots, 157\}$ assembled via `FlagNumerics.lrc8_of_sieve` ($D_8 = \mathrm{lcm}(2..9) = 2520$).
6. **`LRC89/LRC9/P*.lean` + `LRC89/LRC9/Segs/P*.lean` (25 primes, `956` parallel segment modules, `5,569,541` records) & `LRC89/LRC9.lean`:**
   `Init`-only kernel-checked prime shards for $P_9 = \{83, \dots, 211\}$ assembled via `FlagNumerics.lrc9_of_sieve` ($D_9 = \mathrm{lcm}(2..10) = 2520$).

---

## Reproducible Verification

```sh
cd lean/LRC89
./check_lean.sh          # Incremental build + source hygiene scan + #print axioms audit
./check_lean.sh --clean  # Full clean rebuild from scratch
```

To regenerate the 44 prime shards from scratch (optional; shards are already committed in `LRC89/LRC8/` and `LRC89/LRC9/`):

```sh
clang++ -O3 -std=c++17 lean/LRC89/scripts/gen_lrc89_shards.cpp -o /tmp/gen_lrc89
/tmp/gen_lrc89 lean/LRC89/LRC89
rm -f /tmp/gen_lrc89
```
