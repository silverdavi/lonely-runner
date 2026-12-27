import Basic
import Periodized
import Projection
import DoublingInt
import DoublingReal
import FiniteChecks

/-!
# DoublingChainsN13

Self-contained Lean 4 formalization of the elementary `N / 13` Doubling Chains theorem:
1. **Integer speeds** (`DoublingChainsN13.doubling_chains_int_measure`,
   `DoublingChainsN13.doubling_chains_int_exists`): any set of `k = N - 1` distinct positive
   integer speeds partitioned into at most `⌊N / 13⌋` doubling chains clears strictly above `1 / N`
   on a set of times modulo 1 of Lebesgue measure `> 1 / 625`.
2. **Arbitrary positive real speeds** (`DoublingChainsN13.doubling_chains_real_exists`):
   elementary pigeonhole extension giving strict clearance `> 1 / N`.
3. **Finite projection checks** (`DoublingChainsN13.FiniteChecks.check_all_830_projections`,
   `DoublingChainsN13.FiniteChecks.count_allCases`,
   `DoublingChainsN13.FiniteChecks.doubling_endpoint_margins`):
   all 830 finite projection checks (`p ∈ {2, 3, 5}`) and exact rational endpoint margins
   verified inside the Lean kernel (`decide +kernel`, `norm_num`).
-/

#print axioms DoublingChainsN13.projection_inequality
#print axioms DoublingChainsN13.doubling_chains_int_measure
#print axioms DoublingChainsN13.doubling_chains_int_exists
#print axioms DoublingChainsN13.doubling_chains_real_exists
#print axioms DoublingChainsN13.FiniteChecks.doubling_endpoint_margins
#print axioms DoublingChainsN13.FiniteChecks.count_allCases
#print axioms DoublingChainsN13.FiniteChecks.check_all_830_projections
