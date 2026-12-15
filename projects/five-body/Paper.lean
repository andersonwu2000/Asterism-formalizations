/-
Finiteness of Planar Central Configurations for Five Positive Masses, version five-body-v2.
Each numbered result of main.tex, in order, is marked
  [exact]   the Lean declarations imply it as printed, up to notation and specialization;
  [variant] the Lean declarations state it with the difference given;
  [text]    it is proved in the paper only, for the reason given.
Bodies are `Fin 5`; local results use Chang's labels, with Chang's diagram k = `fiveBodySourceDiagram (k-1)`, AK's Dd = `akDiagram (d-1)`, and `D5.akD5Diagram` is D5 labelled so that its collapsing triple is `0, 1, 2`.
For `q : ZWSystem`, R = ‖q.zVector‖ = `q.inverseScale`⁻¹ and ε = `q.epsilon`; balanced is ‖q.zVector‖ = ‖q.wVector‖.
-/
import CentralConfigurations

/-! ## Axioms of the main theorems -/

/--
info: 'CentralConfigurations.FiveBody.finite_physical_classes_of_five_positive_masses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CentralConfigurations.FiveBody.finite_physical_classes_of_five_positive_masses

/-! ## Theorem 1.1 [exact] -/
#check @CentralConfigurations.FiveBody.finite_physical_classes_of_five_positive_masses

/-! ## Lemma 2.1 [exact] -/
#check @CentralConfigurations.PhysicalCentralConfiguration.multiplier_pos
#check @CentralConfigurations.PhysicalCentralConfiguration.centerX_is_mass_center
#check @CentralConfigurations.PhysicalCentralConfiguration.centerY_is_mass_center
#check @CentralConfigurations.PhysicalCentralConfiguration.exists_gauged_normalization

/-! ## Lemma 2.2 [exact] -/
#check @CentralConfigurations.NormalizedSystem.physicalPotentialLevel
#check @CentralConfigurations.PhysicalPotentialLevel
#check @CentralConfigurations.weighted_inverse_cubic

/-! ## Lemma 3.1 [exact] -/
#check @CentralConfigurations.NormalizedSystem.finite_potential_values

/-! ## Remark 3.2 [text] it describes Roberts' signed continuum, which the proof does not use -/

/-! ## Lemma 4.1 [exact] -/
#check @CentralConfigurations.finite_gauged_five_body_subset_of_finite_four_products
#check @CentralConfigurations.five_body_four_product_recovery

/-! ## Proposition 5.1 [exact] -/
#check @CentralConfigurations.finite_affine_set_of_two_selections

/-! ## Definition 6.1 [variant] balanced and singular appear as the hypotheses ‖zVector‖ = ‖wVector‖ and inverseScale → 0; R is ‖zVector‖ = N_z, which equals (N_z N_w)^{1/2} on balanced sequences -/
#check @CentralConfigurations.ZWSystem.zVector
#check @CentralConfigurations.ZWSystem.wVector
#check @CentralConfigurations.ZWSystem.inverseScale

/-! ## Theorem 6.2 [exact] -/
#check @CentralConfigurations.exists_extractedZWLimit
#check @CentralConfigurations.ScaledZWLimit.five_body_surviving_source_realization
#check @CentralConfigurations.FiveBody.Ordinary.chang_indices_exact_survivors
#check @CentralConfigurations.FiveBody.Ordinary.ak_to_chang_identity

/-! ## Definition 6.3 [variant] circles and strokes are defined by nonzero limits of the R-scaled quantities; `z_circle_order_iff`, `z_stroke_order_iff`, `z_separation_order_iff` give the ≍ R reading; 'double' has no separate definition -/
#check @CentralConfigurations.OneColorLimit.matrix
#check @CentralConfigurations.ScaledZWLimit.z_circle_order_iff
#check @CentralConfigurations.ScaledZWLimit.z_stroke_order_iff
#check @CentralConfigurations.ScaledZWLimit.z_close_iff
#check @CentralConfigurations.ScaledZWLimit.z_separation_order_iff

/-! ## Lemma 6.4 [variant] for one edge (`PairEstimateData`): (1) with ε = O(|r|); in (3) ε ≲ |z_i - z_j| and |w_i - w_j| ≲ ε in place of the two ≍ formulas; (6) is not stated, and for a simple z-edge ε ≪ |z_i - z_j| and |w_i - w_j| ≪ ε are -/
#check @CentralConfigurations.ZWSystem.pairEstimateData
#check @CentralConfigurations.PairEstimateData.estimate_one
#check @CentralConfigurations.PairEstimateData.estimate_two
#check @CentralConfigurations.PairEstimateData.single_z_separations

/-! ## Lemma 6.5 [variant] for the leading limits (coordinates and forces divided by R): an isolated set has weighted leading center zero, and its nonzero leading positions do not all coincide if it carries a circle; `z_close_iff` and `z_circle_order_iff` translate limits into orders -/
#check @CentralConfigurations.OneColorLimit.matrix_isolated_force
#check @CentralConfigurations.OneColorLimit.component_balance
#check @CentralConfigurations.OneColorLimit.coincident_component_circles_zero

/-! ## Lemma 6.6 [exact] -/
#check @CentralConfigurations.ScaledZWLimit.five_body_source3_reciprocal_mass_cases
#check @CentralConfigurations.ScaledZWLimit.five_body_source3_triangle_mass_polynomial

/-! ## Proposition 7.1 [exact] -/
#check @CentralConfigurations.FiveBody.RZero.completeR
#check @CentralConfigurations.FixedLevelFourProductDecay
#check @CentralConfigurations.FiveBody.Classification.fixed_level_decay_of_remaining_cases
#check @CentralConfigurations.FiveBody.provedRemainingAnalyticCases
#check @CentralConfigurations.FiveBody.d2_physicalSourceImpossible
-- the identities of Appendix A
#check @CentralConfigurations.FiveBody.D2.Exceptional.coefficient_elimination
#check @CentralConfigurations.FiveBody.D2.Exceptional.R10_shift
#check @CentralConfigurations.FiveBody.D2.Exceptional.coefficient_fiber_two
-- the identities of Appendix B, for the signs (1,1), (1,-1), (-1,1), (-1,-1)
#check @CentralConfigurations.FiveBody.D2.Exceptional.bezout0
#check @CentralConfigurations.FiveBody.D2.Exceptional.bezout1
#check @CentralConfigurations.FiveBody.D2.Exceptional.bezout2
#check @CentralConfigurations.FiveBody.D2.Exceptional.bezout3

/-! ## Proposition 7.2 [exact] -/
#check @CentralConfigurations.finite_physical_classes_of_fixed_level_decay

/-! ## Lemma 8.1 [exact] -/
#check @CentralConfigurations.FiveBody.RZero.completeR_card_le_six

/-! ## Lemma 9.1 [exact] -/
#check @CentralConfigurations.FiveBody.D5.norm_product_small
#check @CentralConfigurations.FiveBody.D5.metric_small_of_akD5

/-! ## Corollary 9.2 [variant] for a balanced singular sequence with diagram D5 on a physical level, where Lemma 6.6 gives Φ = 0; the product step from the orders of the four-products is `selectedProduct_tendsto_zero_of_d5_orders` -/
#check @CentralConfigurations.FiveBody.D5.completeRProduct_tendsto_zero_of_chang3
#check @CentralConfigurations.FiveBody.RZero.selectedProduct_tendsto_zero_of_d5_orders

/-! ## Proposition 13.1 [exact] -/
#check @CentralConfigurations.FiveBody.D6.false_of_chang19

/-! ## Lemma 13.2 [variant] A_z, A_w, B_z, B_w = O(R⁻¹) are not stated as such; the torque bound is stated for `fiveBodyCrossTorque`, which equals -c(z_5 A_w - w_5 A_z) -/
#check @CentralConfigurations.ScaledZWLimit.five_body_source19_small_center_and_forces
#check @CentralConfigurations.FiveBody.D6.short_positions
#check @CentralConfigurations.five_body_cross_torque_identity
#check @CentralConfigurations.five_body_cross_torque_bigO_square

/-! ## Lemma 13.3 [exact] -/
#check @CentralConfigurations.FiveBody.D6.pairGauge
#check @CentralConfigurations.FiveBody.D6.exists_chart_with_cross_orders
#check @CentralConfigurations.FiveBody.D6.wing_cube_orders
#check @CentralConfigurations.FiveBody.D6.actual_wing_static
#check @CentralConfigurations.FiveBody.D6.short_difference_orders

/-! ## Lemma 13.4 [variant] the formulas for p̂₀ and q̂₀ are not stated; they follow from `WingStatic.center_z`, `WingStatic.center_w` and `WingStatic.reciprocal_data` -/
#check @CentralConfigurations.FiveBody.D6.exists_chart_with_cross_orders
#check @CentralConfigurations.FiveBody.D6.all_translation_orders
#check @CentralConfigurations.FiveBody.D6.internal_force_orders
#check @CentralConfigurations.FiveBody.D6.WingStatic.reciprocal_data
