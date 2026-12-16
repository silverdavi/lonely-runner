import PhysicalLifts

/-!
# Axiom Audit for `PhysicalLifts` (`Lean 4 v4.36.0`)

Prints foundational axioms for every manuscript-facing declaration in `PhysicalLifts`.
Every declaration must depend solely on a subset of Lean's three standard classical axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero custom axioms, and
zero `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`).
-/

-- §2 Physical Fiber Disintegration (`PhysicalLifts/Fibers.lean`)
#print axioms PhysicalLifts.dist1_upper_lift
#print axioms PhysicalLifts.integral_fiber_sum
#print axioms PhysicalLifts.fiber_bad_closed_card_le_three
#print axioms PhysicalLifts.fiber_bad_open_card_eq_two

-- §3 Two-Time Opposite Transitions (`PhysicalLifts/OppositeTransitions.lean`)
#print axioms PhysicalLifts.badCount_sub_eq_leaving_sub_entering
#print axioms PhysicalLifts.nat_le_abs_sub_add_mul
#print axioms PhysicalLifts.leaving_mul_entering_eq_one_iff
#print axioms PhysicalLifts.shared_root_opposite_transition_impossible
#print axioms PhysicalLifts.shared_root_leaving_mul_entering_eq_zero
#print axioms PhysicalLifts.symm_antitone_grid_sum_le
#print axioms PhysicalLifts.opposite_transition_gcd_cancellation
#print axioms PhysicalLifts.sq_integral_le_mul_integral_sq
#print axioms PhysicalLifts.opposite_transition_contradiction

-- §4 Near-Half Layers & Headline Theorem 1.1 (`PhysicalLifts/NearHalfLayers.lean`)
#print axioms PhysicalLifts.unit_pool_fiber_bad_sum_eq_two_card
#print axioms PhysicalLifts.bounded_ratio_partners_card_le
#print axioms PhysicalLifts.volume_annulus_le_two_sub
#print axioms PhysicalLifts.physical_clearance_of_fiber_quantile_and_upper_base
#print axioms PhysicalLifts.unrestricted_near_half_unit_counts_of_quantile_and_base
#print axioms PhysicalLifts.critical_split_large_prime_of_quantile_and_base
#print axioms PhysicalLifts.unrestricted_near_half_composite_of_quantile_and_base
#print axioms PhysicalLifts.gcd_le_pow_one_sub_of_minFac_ge

-- §5 Localized Half-Radius & Whole Lower Hosts, Theorem 1.2 (`PhysicalLifts/LocalizedHalfRadius.lean`)
#print axioms PhysicalLifts.single_sheet_clears_whole_host
#print axioms PhysicalLifts.million_runner_whole_host_witness
#print axioms PhysicalLifts.exists_mem_Icc_dist1_lt_one_div
#print axioms PhysicalLifts.no_common_time_below_floor_omissions
#print axioms PhysicalLifts.whole_host_with_uppers_of_localized

-- §6 Predetermined Single Deletions, Theorem 1.3 (`PhysicalLifts/EligibleDeletions.lean`)
#print axioms PhysicalLifts.volume_closed_bad_arc_le_two_mul
#print axioms PhysicalLifts.volume_closed_bad_arc_origin_ge_two_mul
#print axioms PhysicalLifts.mul_volume_le_mul_projected_base
#print axioms PhysicalLifts.singleton_blocker_projected_base_ge
#print axioms PhysicalLifts.eligible_deletion_from_owner
#print axioms PhysicalLifts.triple_simultaneous_bad
#print axioms PhysicalLifts.triple_pool_low_multiplicity_bound
#print axioms PhysicalLifts.eligible_deletions_triple_pool
#print axioms PhysicalLifts.million_runner_triple_pool_corollary
#print axioms PhysicalLifts.eligible_deletions_general_pool_conditional
