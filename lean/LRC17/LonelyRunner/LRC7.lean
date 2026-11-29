module

public import Mathlib
public import LonelyRunner.LRC7.Common
public import LonelyRunner.LRC7.P13
public import LonelyRunner.LRC7.P23
public import LonelyRunner.LRC7.P29
public import LonelyRunner.LRC7.P31
public import LonelyRunner.LRC7.P37
public import LonelyRunner.LRC7.P41
public import LonelyRunner.LRC7.P43
public import LonelyRunner.LRC7.P47
public import LonelyRunner.LRC7.P53
public import LonelyRunner.LRC7.P59
public import LonelyRunner.LRC7.P61
public import LonelyRunner.LRC7.P67
public import LonelyRunner.LRC7.P71
public import LonelyRunner.LRC7.P73
public import LonelyRunner.LRC7.P79
public import LonelyRunner.LRC7.P83
public import LonelyRunner.LRC7.P89
public import LonelyRunner.LRC7.P97
public import LonelyRunner.LRC7.P101
public import LonelyRunner.LRC7.P103
public import LonelyRunner.LRC7.P107
public import LonelyRunner.LRC7.P109
public import LonelyRunner.LRC7.P113
public import LonelyRunner.LRC7.P127
public import LonelyRunner.LRC7.P131
public import LonelyRunner.LRC7.P137
public import LonelyRunner.LRC7.P139
public import LonelyRunner.LRC7.P149
public import LonelyRunner.LRC7.P151
public import LonelyRunner.LRC7.P157
public import LonelyRunner.LRC7.P163

@[expose] public section

/-!
# Unconditional `LRC 7` (8 runners) and `HypH 8`

Kernel-checked proof of `lrc_seven : LRC 7` and `hypH_eight : HypH 8` from `hypH_seven`
(`LRC6.lean`), with no hypotheses, no `sorry`, no `native_decide`.

Same route as `LRC5.lean` / `LRC6.lean`:

1. coordinate bound `v_i ≤ 28^6 = 481890304` (`LRC567.coord_le_of_counterexample`, `HypH 7`);
2. forced divisor `lcm(2..8) = 840`;
3. prime sieve over `PL7 = [13, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]` (31 primes).  At `K = 7` every leaf of the covering search is
   closed by a dyadic lifting tree (`DT`, `dchk_sound`), so the orbit list is empty (`horb7`).
   Each prime has its own module `LRC7/P<q>.lean`; its certificate is split along the search tree
   into separately kernel-checked pieces (`decide +kernel`) and reassembled with the unfolding
   lemmas of `LRC7/Common.lean` (`dfs_b_intro`, `loopX_append`, `loopX_single`, `checkPrime_of`);
   soundness is `prime_dvd_of_checkPrime` (`LRC5.lean`) unchanged;
4. glue: `840 · ∏ PL7 > 481890304 ^ 7`.

Certificates: `gen_lrc567/lrc7_split/gen_split.py q 100000` (search of `gen_lrc567/gen_sieve.py`).
-/

namespace LonelyRunner

namespace Sieve567

def PL7 : List ℕ := [13, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

theorem PL7_dvd (v : Fin 7 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ PL7, q ∣ ∏ i, v i := by
  intro q hq
  simp only [PL7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd7_13 v hv hprim
  · exact dvd7_23 v hv hprim
  · exact dvd7_29 v hv hprim
  · exact dvd7_31 v hv hprim
  · exact dvd7_37 v hv hprim
  · exact dvd7_41 v hv hprim
  · exact dvd7_43 v hv hprim
  · exact dvd7_47 v hv hprim
  · exact dvd7_53 v hv hprim
  · exact dvd7_59 v hv hprim
  · exact dvd7_61 v hv hprim
  · exact dvd7_67 v hv hprim
  · exact dvd7_71 v hv hprim
  · exact dvd7_73 v hv hprim
  · exact dvd7_79 v hv hprim
  · exact dvd7_83 v hv hprim
  · exact dvd7_89 v hv hprim
  · exact dvd7_97 v hv hprim
  · exact dvd7_101 v hv hprim
  · exact dvd7_103 v hv hprim
  · exact dvd7_107 v hv hprim
  · exact dvd7_109 v hv hprim
  · exact dvd7_113 v hv hprim
  · exact dvd7_127 v hv hprim
  · exact dvd7_131 v hv hprim
  · exact dvd7_137 v hv hprim
  · exact dvd7_139 v hv hprim
  · exact dvd7_149 v hv hprim
  · exact dvd7_151 v hv hprim
  · exact dvd7_157 v hv hprim
  · exact dvd7_163 v hv hprim

theorem lcm_Icc_2_8 : (Finset.Icc 2 (7 + 1)).lcm id = 840 := by decide

end Sieve567

open Sieve567 in
/-- **`LRC 7` (eight lonely runners), unconditional.** -/
theorem lrc_seven : LRC 7 := by
  refine lrc_of_sieve PL7 481890304 ?_ ?_ ?_ (by decide) ?_ PL7_dvd
  · intro v hv hprim i
    have := LRC567.coord_le_of_counterexample hypH_seven hv hprim i
    simpa using this
  · intro q hq
    simp only [PL7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    rw [lcm_Icc_2_8]
    simp only [PL7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [lcm_Icc_2_8]; decide

/-- `HypH 8`: `LRC m` for every `m < 8`. -/
theorem hypH_eight : HypH 8 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_seven m h
  · subst h; exact lrc_seven

end LonelyRunner
