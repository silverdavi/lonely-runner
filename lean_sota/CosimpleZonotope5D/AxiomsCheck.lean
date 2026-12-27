import CosimpleZonotope5D.InductionSpine

/-!
# Axiom audit for `CosimpleZonotope5D`

Prints the exact axioms used by every exported theorem in the package.
Every theorem must depend only on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero `Lean.ofReduceBool`.
-/

#print axioms CosimpleZonotope5D.exists_translate_zonotope_of_centered
#print axioms CosimpleZonotope5D.exists_minor5_ne_zero_of_spanning
#print axioms CosimpleZonotope5D.normVol_pos_of_spanning
#print axioms CosimpleZonotope5D.six_column_strong
#print axioms CosimpleZonotope5D.six_column_unit_containment
#print axioms CosimpleZonotope5D.deleteCol_centered_subset
#print axioms CosimpleZonotope5D.deleteCol_inLatSpan
#print axioms CosimpleZonotope5D.deleteCol_normVol_le
#print axioms CosimpleZonotope5D.groupCol_centered_subset
#print axioms CosimpleZonotope5D.groupCol_inLatSpan
#print axioms CosimpleZonotope5D.groupCol_normVol_le
#print axioms CosimpleZonotope5D.exists_galeRows
#print axioms CosimpleZonotope5D.clean_of_cosimple
#print axioms CosimpleZonotope5D.validReduction_of_singleton
#print axioms CosimpleZonotope5D.exists_singleton_of_gt_dim
#print axioms CosimpleZonotope5D.validReduction_of_ge_11
#print axioms CosimpleZonotope5D.strong_lift_from_short_vector
#print axioms CosimpleZonotope5D.large_volume_dilation_le_four_thirds
#print axioms CosimpleZonotope5D.large_volume_four_thirds
#print axioms CosimpleZonotope5D.card_ge_6_of_spanning_cosimple
#print axioms CosimpleZonotope5D.reduce_to_le_10
#print axioms CosimpleZonotope5D.reduce_to_le_7_of_le_7775
#print axioms CosimpleZonotope5D.unit_containment_le_511
#print axioms CosimpleZonotope5D.four_thirds_dilation_all_n
