module

import LonelyRunnerK18

open LonelyRunner

/-!
# Axiom & Signature Audit (`AxiomAuditK18.lean`)

Verifies exact types (`#check`) and transitive axiom dependencies (`#print axioms`) for every
headline theorem and key lemma in Table 3 (`\label{tab:crosswalk}`) of the manuscript.
Every declaration below must depend solely on subsets of Lean 4's three standard classical axioms
`{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero custom `axiom`, and zero
`Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`).
-/

section CrosswalkAudit

/-! ## 1. `K18Numerics.lean` — Theorem 1.1(a) & Exact `K = 18` Logarithmic Certificates -/
#check @LonelyRunner.lcm_Icc_2_19
#print axioms LonelyRunner.lcm_Icc_2_19

#check @LonelyRunner.forced_lcm_dvd_prod_18
#print axioms LonelyRunner.forced_lcm_dvd_prod_18

#check @LonelyRunner.tight_18_325
#print axioms LonelyRunner.tight_18_325

#check @LonelyRunner.tight_18_343
#print axioms LonelyRunner.tight_18_343

#check @LonelyRunner.mem_P18_I_L5_iff
#print axioms LonelyRunner.mem_P18_I_L5_iff

#check @LonelyRunner.numeric18_I_L5
#print axioms LonelyRunner.numeric18_I_L5

#check @LonelyRunner.numeric18_I_L4b
#print axioms LonelyRunner.numeric18_I_L4b

#check @LonelyRunner.numeric18_II_L1
#print axioms LonelyRunner.numeric18_II_L1

/-! ## 2. `K18Sieve.lean` — Lemma 3.1 & Theorem 1.1(b)–(c) (`K = 18` Prime-Sieve Spine) -/
#check @LonelyRunner.pdd_exponent_bound
#print axioms LonelyRunner.pdd_exponent_bound

#check @LonelyRunner.prime_dvd_of_hybrid_route_18
#print axioms LonelyRunner.prime_dvd_of_hybrid_route_18

#check @LonelyRunner.prime_dvd_of_hybrid_route_18_s17
#print axioms LonelyRunner.prime_dvd_of_hybrid_route_18_s17

#check @LonelyRunner.prime_dvd_of_pure_tree_route_18
#print axioms LonelyRunner.prime_dvd_of_pure_tree_route_18

#check @LonelyRunner.lrc18_of_sieve_and_routes
#print axioms LonelyRunner.lrc18_of_sieve_and_routes

/-! ## 3. `DyadicHorn.lean` — Proposition 2.5 (Dyadic Horn Rule & `q = 37` Traces/Orbits) -/
#check @LonelyRunner.dyadic_horn_iff
#print axioms LonelyRunner.dyadic_horn_iff

#check @LonelyRunner.dyadic_horn_not_all_pure_even
#print axioms LonelyRunner.dyadic_horn_not_all_pure_even

#check @LonelyRunner.card_periodicHornWords_eq_trace
#print axioms LonelyRunner.card_periodicHornWords_eq_trace

#check @LonelyRunner.q37_horn_traces
#print axioms LonelyRunner.q37_horn_traces

/-! ## 4. `PrimeTwoLayer.lean` — Lemma 4.1, Lemma 4.2, and Theorem 1.3(a) -/
#check @LonelyRunner.killSet_card_le_two
#print axioms LonelyRunner.killSet_card_le_two

#check @LonelyRunner.descent_light_layer
#print axioms LonelyRunner.descent_light_layer

#check @LonelyRunner.lrc_pred_prime_iff_heavyPairs
#print axioms LonelyRunner.lrc_pred_prime_iff_heavyPairs

/-! ## 5. `DyadicCriticalSplit.lean` — Lemmas 4.4–4.7 & Theorem 1.3(b)–(c) -/
#check @LonelyRunner.dyadic_partition_of_no_witness
#print axioms LonelyRunner.dyadic_partition_of_no_witness

#check @LonelyRunner.parity_obstruction_dyadic
#print axioms LonelyRunner.parity_obstruction_dyadic

#check @LonelyRunner.vandermonde_odd_moment
#print axioms LonelyRunner.vandermonde_odd_moment

#check @LonelyRunner.exists_odd_nonres_lt_H
#print axioms LonelyRunner.exists_odd_nonres_lt_H

#check @LonelyRunner.exists_odd_nonres_lt_half_H
#print axioms LonelyRunner.exists_odd_nonres_lt_half_H

#check @LonelyRunner.checkOddMomentsPrime_of_prime_le_5000
#print axioms LonelyRunner.checkOddMomentsPrime_of_prime_le_5000

#check @LonelyRunner.dyadic_critical_odd_mod4_eq_3
#print axioms LonelyRunner.dyadic_critical_odd_mod4_eq_3

#check @LonelyRunner.dyadic_critical_odd_of_moments
#print axioms LonelyRunner.dyadic_critical_odd_of_moments

#check @LonelyRunner.dyadic_critical_odd_le_5000
#print axioms LonelyRunner.dyadic_critical_odd_le_5000

#check @LonelyRunner.dyadic_critical_mixed_ge_19
#print axioms LonelyRunner.dyadic_critical_mixed_ge_19

#check @LonelyRunner.p7_grid_blocked
#print axioms LonelyRunner.p7_grid_blocked

#check @LonelyRunner.p11_grid_blocked
#print axioms LonelyRunner.p11_grid_blocked

/-! ## 6. `BoundedBeyond2K.lean` — Lemmas 5.1–5.2 & Theorem 1.4(a)–(c) -/
#check @LonelyRunner.bad_perturbed_iff
#print axioms LonelyRunner.bad_perturbed_iff

#check @LonelyRunner.bad_singleton_shift
#print axioms LonelyRunner.bad_singleton_shift

#check @LonelyRunner.hasLR_of_prime_offset_explicit
#print axioms LonelyRunner.hasLR_of_prime_offset_explicit

#check @LonelyRunner.hasLR_of_prime_offset
#print axioms LonelyRunner.hasLR_of_prime_offset

#check @LonelyRunner.hasLR_of_two_mul_add_three_prime
#print axioms LonelyRunner.hasLR_of_two_mul_add_three_prime

#check @LonelyRunner.hasLR_punctured_triple_box
#print axioms LonelyRunner.hasLR_punctured_triple_box

end CrosswalkAudit
