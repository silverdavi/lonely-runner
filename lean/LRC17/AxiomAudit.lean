module

public import LonelyRunner
public import LonelyRunner.UpTo15.TightPrime
public import LonelyRunner.UpTo15.Level1Bridge
public import LonelyRunner.UpTo15.FlagNumerics
public import LonelyRunner.UpTo15.InductionLadder

@[expose] public section

/-!
# Independent Axiom Audit for `LRC17` (All 70 Modules)

Runs `#print axioms` on every major theorem across all core `LonelyRunner` modules,
`LonelyRunner/LRC7/*`, `LonelyRunner.lean`, and all 4 `LonelyRunner/UpTo15` modules.
-/

open LonelyRunner

-- 1. Defs.lean
#print axioms dist1_nonneg
#print axioms dist1_le_abs_sub_int
#print axioms dist1_add_int
#print axioms dist1_neg

-- 2. Glue.lean
#print axioms glue
#print axioms exists_primitive_counterexample
#print axioms lrc_of_no_primitive_counterexample
#print axioms lrc_of_glue

-- 3. GlueNumerics.lean
#print axioms sum_log_list
#print axioms log_bound_of_cert
#print axioms D16_eq
#print axioms P16_prime
#print axioms mem_P16_iff
#print axioms N16_eq
#print axioms numeric16
#print axioms lrc16_of_arrows
#print axioms D17_eq
#print axioms P17_prime
#print axioms mem_P17_iff
#print axioms N17_eq
#print axioms numeric17
#print axioms lrc17_of_arrows

-- 4. Shift.lean
#print axioms card_le_cost_of_bad
#print axioms card_badShifts_le
#print axioms weighted_shift
#print axioms weighted_shift_16
#print axioms weighted_shift_17

-- 5. Search.lean
#print axioms Search.Run.sound_complete
#print axioms Search.no_candidate
#print axioms Search.no_slot
#print axioms Search.bound_B
#print axioms Search.bound_E
#print axioms Search.prune_B
#print axioms Search.prune_E
#print axioms Search.orbit_representatives_complete

-- 6. TopSum.lean
#print axioms Search.isTop_topSum
#print axioms Search.prune_B_topSum
#print axioms Search.prune_E_topSum

-- 7. Criterion.lean
#print axioms witnessFree_of_counterexample
#print axioms WitnessFree.smul
#print axioms witnessFree_smul_iff
#print axioms WitnessFree.signs
#print axioms WitnessFree.perm
#print axioms even_times_bad
#print axioms WitnessFree.of_double
#print axioms Alt.lift
#print axioms coprime_two_pow_mul_of_prime
#print axioms criterion
#print axioms criterion_fold

-- 8. Waste.lean
#print axioms waste
#print axioms waste_log

-- 9. Rounding.lean
#print axioms rounding_core
#print axioms proj_norm_le

-- 10. Budget.lean
#print axioms Budget.sqrt_budget_iff
#print axioms Budget.sqrt2_iff
#print axioms Budget.withinQ_iff
#print axioms Budget.AllOK_iff

-- 11. BudgetTables.lean
#print axioms Budget.tableA_pass
#print axioms Budget.tableA_max
#print axioms Budget.tableA_none_fails
#print axioms Budget.tableB_pass
#print axioms Budget.tableB_max
#print axioms Budget.tableB_none_fails
#print axioms Budget.example_16_14_0

-- 12. Staged.lean
#print axioms staged_closure
#print axioms staged_closure_best

-- 13. Tight.lean
#print axioms witnessFreeLift_of_not_hasLR
#print axioms witnessFreeLift_of_dvd
#print axioms floor_const_of_no_breakpoint
#print axioms interval_model
#print axioms tight_orbit_grid_of_H
#print axioms tight_orbit_of_H
#print axioms tight_lift_hasLR_of_H
#print axioms lemma10_core
#print axioms lemma10_of_residues
#print axioms tight16_of_lemma11

-- 14. ForcedDivisors.lean
#print axioms exists_dvd_of_counterexample
#print axioms dvd_prod_of_counterexample
#print axioms prime_pow_dvd_prod_of_counterexample
#print axioms lcm_dvd_prod_of_counterexample
#print axioms forced_lcm_dvd_prod_16
#print axioms forced_lcm_dvd_prod_17
#print axioms injective_of_counterexample
#print axioms sum_cost_ge_of_counterexample
#print axioms card_not_dvd_ge_of_prime
#print axioms D16_dvd_of_two_three
#print axioms D17_dvd_of_two_three

-- 15. SmallLRC.lean
#print axioms lrc_zero
#print axioms lrc_one
#print axioms lrc_two
#print axioms hypH_three
#print axioms lrc_three
#print axioms hypH_four
#print axioms hypH_of_ge4

-- 16. ProductBound.lean
#print axioms wInner_eq_inner
#print axioms wNormSq_eq_norm_sq
#print axioms wProjOff_mem_inf
#print axioms leverageScore_bounds
#print axioms sum_leverageScore
#print axioms sum_leverageScore_subset_le
#print axioms sum_leverageScore_subset_le_of_le
#print axioms coord_rounding_bound
#print axioms coord_rounding_bound_projOff
#print axioms prod_leverageScore_le
#print axioms prod_leverageScore_subset_le
#print axioms prod_abs_coord_sq_le
#print axioms prod_abs_coord_le
#print axioms log_prod_le_of_rounding

-- 17. Lemma11.lean
#print axioms lemma11_16_zmod
#print axioms lemma11_16_bounded
#print axioms lemma11_16
#print axioms tight_16_257
#print axioms tight_16_of_ge
#print axioms criterion_16
#print axioms criterion_fold_16

-- 18. FlagBound.lean
#print axioms speedWeight_bounds
#print axioms sq_div_speedWeight_le_half
#print axioms sum_sqrt_cost_le
#print axioms margin_sum_le_of_withinBudget
#print axioms margin_with_coloops_sum_le
#print axioms theorem_G_T1_at_point
#print axioms theorem_G_T1
#print axioms theorem_G_T1_lt_R
#print axioms theorem_G_T1_four_sq_lt
#print axioms theorem_G_T1_tSum_gt
#print axioms theorem_G_T3w
#print axioms lemma_X2_sum_sq_le
#print axioms lemma_X2_shape
#print axioms classWeightShare_bounds
#print axioms lemma_X2_log_prod_le

-- 19. CertCheckers.lean
#print axioms not_witnessFreeLift_of_checkIntervalWitness
#print axioms diagLift_of_checkNonDiagRefuted
#print axioms hypTightH_of_cert
#print axioms hypTightH_17_of_certs
#print axioms hasLR_tightLift17_of_certs
#print axioms diagLift_of_checkTightCertTree
#print axioms hypTightH_17_of_trees
#print axioms hasLR_tightLift17_of_trees
#print axioms exampleTightCert_K2_valid
#print axioms hypTightH_2_of_ge7
#print axioms hasLR_of_isGridWitnessAt
#print axioms prime_pow_dvd_prod_of_checkLiftTree
#print axioms D16_dvd_of_trees
#print axioms D17_dvd_of_trees
#print axioms exampleLiftTree_K2_two_valid
#print axioms exampleLiftTree_K3_four_valid
#print axioms alt_of_checkDyadicGate
#print axioms altTightH_of_checkDyadicGate
#print axioms alt_of_checkDyadicGate_fold
#print axioms altTightH_of_checkDyadicGate_fold
#print axioms criterion_tightH
#print axioms criterion_fold_tightH
#print axioms exampleDyadicGate_K2_q5_valid
#print axioms exampleDyadicGate_K2_q5_alt

-- 20. BoundedLRC.lean
#print axioms hasLR_of_Icc_le_mul
#print axioms hasLR_of_two_le_le_two_mul
#print axioms hasLR_of_weighted_mustHit
#print axioms hasLR_of_disjoint_mustHit
#print axioms exists_dvd_of_not_hasLR_finset
#print axioms mem_or_mem_of_coprime_sum
#print axioms hasLR_of_packing_criterion
#print axioms hasLR_of_prime_reflection
#print axioms hasLR_of_two_mul_add_one_prime
#print axioms hasLR_four_of_le_eight
#print axioms hasLR_vec_of_prime_reflection
#print axioms hasLR_vec_of_two_mul_add_one_prime
#print axioms hasLR_vec_of_two_le_le_two_mul

-- 21. TorusPoints.lean
#print axioms torus_margin_of_shortest_proj
#print axioms torus_point_of_shortest_proj
#print axioms exists_minimal_proj_of_rational
#print axioms torus_point_of_positive_weights
#print axioms hasTorusMargins_of_positive_weights
#print axioms hasTorusMargins_of_tendsto
#print axioms submodular_subspace_rank
#print axioms exists_base_polytope_superset
#print axioms base_polytope_mem_convexHull_bases
#print axioms indep_polytope_le_convex_bases
#print axioms hasTorusMargins_of_matroid_base
#print axioms matroidRank_contractSubspace
#print axioms lemma_L3_plus_in_subspace
#print axioms lemma_L3_plus
#print axioms theorem_G_T3w_of_L3_plus

-- 22. NearestPlane.lean
#print axioms babai_nearest_plane
#print axioms nearest_plane_weighted
#print axioms theorem_G_T1_of_gs
#print axioms theorem_G_T1_tSum_gt_of_gs
#print axioms prod_ge_of_prefix_sum_ratio
#print axioms kz_prod_ge_of_pooled
#print axioms section_bound_R2
#print axioms lemma_X1_mass
#print axioms lemma_X3_log_prod
#print axioms lemma_X3_log_prod_of_X1
#print axioms U_sub_PD_strictMono
#print axioms U_sub_PD_mono
#print axioms heavy_class_closed_PD

-- 23. StagedBounds.lean
#print axioms flagFdelta_zero
#print axioms theorem_G_T1_flagFdelta_lt
#print axioms flagTau_16_4
#print axioms flagK_16
#print axioms flagK_17
#print axioms checkPool_iff
#print axioms checkPool_16_4_7
#print axioms gammaFromPool_16_4_7
#print axioms half_mul_log_lt_of_rat_cert
#print axioms thmR_16_log_bound
#print axioms half_mul_log_lt_of_checkRatLogCert
#print axioms log_prod_lt_of_checkCellFinal
#print axioms staged_cells_log_prod_lt
#print axioms staged_cells_nat_log_prod_lt
#print axioms checkCellFinal_16_4_7

-- 24. Level1Cover.lean
#print axioms witnessFree_iff_isCover_folded
#print axioms exists_minCover_subset
#print axioms multiset_mem_extensions
#print axioms isMinCover_image_fold_mul
#print axioms exists_unit_contains_one
#print axioms mem_emittedCovers_iff_inE
#print axioms inE_subset_emittedCovers
#print axioms exists_unit_mem_kExtensions_of_coverTree
#print axioms prime_dvd_prod_of_certs
#print axioms prime_dvd_prod_tightH_of_certs
#print axioms prime_dvd_prod_16_of_certs
#print axioms prime_dvd_prod_17_of_certs
#print axioms prime_dvd_prod_17_of_all_certs
#print axioms exampleElimTree_K2_q5_slot1_valid
#print axioms examplePruneB_multiR_valid
#print axioms exampleCoverTree_K2_q5_valid
#print axioms examplePrimeGate_K2_q5_valid
#print axioms examplePrimeGate_K2_q5_coprime_valid
#print axioms prime_dvd_prod_K2_q5_smoke

-- 25. Master.lean
#print axioms P17_gt_18
#print axioms lrc16_master
#print axioms lrc17_master
#print axioms lrc16_and_17_master

-- 26. UpTo15/TightPrime.lean
#print axioms lemma11_zmod_prime
#print axioms lemma10_of_residues_gen
#print axioms tight_of_succ_prime
#print axioms tight_of_succ_prime_ge
#print axioms tight_2_5
#print axioms tight_4_17
#print axioms tight_6_37
#print axioms tight_10_101
#print axioms tight_12_145
#print axioms tight_16_257_from_gen

-- 27. UpTo15/Level1Bridge.lean
#print axioms badAt_imp_isBadClassAt
#print axioms exists_unit_smul_mem_one
#print axioms foldClasses_eq_ofList_of_subset
#print axioms exists_mkrows_ext_of_subset
#print axioms exists_orbit_of_checkLevel1Tree
#print axioms hR_of_checkLevel1Root_clean
#print axioms hR_of_checkLevel1Root_mkrows
#print axioms exampleLevel1_K2_q5_valid
#print axioms exampleLevel1_K2_q17_valid
#print axioms level1_orbit_K2_q17

-- 28. UpTo15/FlagNumerics.lean
#print axioms kzRatios_4_to_16
#print axioms speedWeight_pow_ge_alphaShape
#print axioms prod_sq_lt_of_hypFlagCovolume
#print axioms lrc_of_flag_sieve
#print axioms lrc_of_checkFlagSieveParams
#print axioms P4_prime
#print axioms P5_prime
#print axioms P6_prime
#print axioms P7_prime
#print axioms P8_prime
#print axioms P9_prime
#print axioms P10_prime
#print axioms P11_prime
#print axioms P12_prime
#print axioms P13_prime
#print axioms P14_prime
#print axioms P15_prime
#print axioms params4_ok
#print axioms params5_ok
#print axioms params6_ok
#print axioms params7_ok
#print axioms params8_ok
#print axioms params9_ok
#print axioms params10_ok
#print axioms params11_ok
#print axioms params12_ok
#print axioms params13_ok
#print axioms params14_ok
#print axioms params15_ok
#print axioms lrc4_of_sieve
#print axioms lrc5_of_sieve
#print axioms lrc6_of_sieve
#print axioms lrc7_of_sieve
#print axioms lrc8_of_sieve
#print axioms lrc9_of_sieve
#print axioms lrc10_of_sieve
#print axioms lrc11_of_sieve
#print axioms lrc12_of_sieve
#print axioms lrc13_of_sieve
#print axioms lrc14_of_sieve
#print axioms lrc15_of_sieve

-- 29. UpTo15/InductionLadder.lean
#print axioms foldClasses_vecOfOrbitList
#print axioms prime_dvd_of_checkCleanPrimeGate_primeSucc
#print axioms prime_dvd_of_checkCleanPrimeGate_tightH
#print axioms exampleFullGate_K2_q5_valid
#print axioms five_dvd_prod_K2
#print axioms hypH_succ
#print axioms hypH_succ_iff_forall_le
#print axioms hypH_16_of_sieves
#print axioms hypH_16_of_sieves_from7
#print axioms hypH_16_of_sieves_from8
#print axioms lrc_up_to_17_of_optionB
#print axioms hasLR_finset_of_card_le_15

-- 30. LRC4.lean, LRC5.lean, LRC6.lean, LRC7.lean (unconditional K = 4..7)
#print axioms lrc_four
#print axioms hypH_five
#print axioms LRC567.coord_le_of_counterexample
#print axioms lrc_five
#print axioms hypH_six
#print axioms lrc_six
#print axioms hypH_seven
#print axioms lrc_seven
#print axioms hypH_eight

-- 31. ProductionNumerics.lean, ProductionRoutes.lean, RppBound.lean, FlagGeometry.lean
#print axioms numeric16_prod
#print axioms numeric17_prod
