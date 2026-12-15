/-
Centered Cocircular Central Configurations for Homogeneous and Logarithmic Potentials, version acs12-v2.
Each numbered result of main.tex, in order, is marked
  [exact]   the Lean declarations imply it as printed, up to notation and specialization;
  [variant] the Lean declarations state it with the difference given;
  [text]    it is proved in the paper only, for the reason given.
The exponent α is `α` or `p`; a solution of (1.1) and (1.2) is `F : Configuration n α`, and the
normalized pair of Section 4.2 is a `NormalizedCircleChart`, with b = `C.source.mass C.source.neighbor`.
-/
import ACS12

/-! ## Axioms of the main theorems -/

/-- info: 'ACS12.centered_cocircular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACS12.centered_cocircular_iff

/-- info: 'ACS12.regular_forces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACS12.regular_forces

/-! ## Theorem 1.1 [exact] -/
#check @ACS12.centered_cocircular_iff
#check @ACS12.regular_forces
#check @ACS12.Configuration.rigidity_analytic

/-! ## Lemma 2.1 [variant] for α > 0; the critical configuration minimizes the angular energy among angles in the same cyclic order, with equality only if all half arcs agree -/
#check @ACS12.angularEnergy_minimum
#check @ACS12.cyclicCost_minimum

/-! ## Corollary 2.2 [exact] -/
#check @ACS12.Configuration.equal_mass_regular
#check @ACS12.regular_forces

/-! ## Proposition 2.3 [exact] -/
#check @ACS12.logarithmic

/-! ## Proposition 2.4 [exact] -/
#check @ACS12.Configuration.two_sites_regular
#check @ACS12.Configuration.three_sites_regular
#check @ACS12.Configuration.four_sites_regular
#check @ACS12.logarithmic

/-! ## Lemma 3.1 [variant] (3.1) for real z with |z| < π; positivity is `gammaDensity_pos` and normalization is z = 0 -/
#check @ACS12.GammaMeasure.gammaDensity_exp_moment
#check @ACS12.GammaMeasure.gammaDensity_cosh_moment
#check @ACS12.GammaMeasure.gammaDensity_pos
#check @ACS12.GammaMeasure.gamma_product_fourier

/-! ## Lemma 3.2 [text] the formal proof of Proposition 3.3 uses in its place Hölder's inequality and Jensen's inequality for the sine on each cyclic rank -/
#check @ACS12.Rank.root_bound
#check @ACS12.Rank.sine_sum_bound
#check @ACS12.Rank.halfArc_rank_sum

/-! ## Proposition 3.3 [exact] -/
#check @ACS12.NativeCells.rootRow_le_commonRow

/-! ## Lemma 3.4 [variant] the identity at each fixed ξ > 0 and the integrated inequality Δ_cell ≥ 0 for cells of widths w_i; the integrated identity (3.8) is not stated -/
#check @ACS12.NativeCells.cellEnergy_frequency_square
#check @ACS12.NativeCells.cellEnergy_frequency_le
#check @ACS12.NativeCells.cellEnergy_le

/-! ## Lemma 3.5 [variant] for trial masses with E_w log(v_i/m_i) = 0, where (3.9) reads MC ≤ Z; the general case is a rescaling of v -/
#check @ACS12.Configuration.joint_trial_energy_le
#check @ACS12.angularEnergy_joint_min

/-! ## Proposition 3.6 [exact] -/
#check @ACS12.NativeCells.commonRow_le_logRowMean
#check @ACS12.NativeCells.exists_balanced_trial

/-! ## Lemma 4.1 [variant] the value S = 2 log 2 / L at p = 1 is not stated -/
#check @ACS12.GammaMeasure.imagePotential_periodization
#check @ACS12.GammaMeasure.imagePotential_self_summable
#check @ACS12.GammaMeasure.imageSelf_pos
#check @ACS12.GammaMeasure.tendsto_line_sub_imagePotential_of_lt_two
#check @ACS12.GammaMeasure.imageDensity_one

/-! ## Lemma 4.2 [variant] (4.8) only; the representation (4.7) is not stated, and the formal proof uses the sine transform of (2 sinh(t/2))^(-p) and the Laplace transform of Y -/
#check @ACS12.GammaDeficit.normalizedCumulative_pos
#check @ACS12.GammaDeficit.sinhProfile_sine
#check @ACS12.GammaMixture.gammaTotal_laplace

/-! ## Lemma 4.3 [variant] w_{p,L}(s)/s is nonincreasing for 0 < p ≤ 2, not strictly decreasing for p < 2; H(T) > 0 for 0 < p < 1 and H(T) ≥ 0 at p = 1 -/
#check @ACS12.GammaMeasure.imageDensity_div_antitone
#check @ACS12.GammaMeasure.imageDensity_div_strictMono
#check @ACS12.GammaMeasure.imageDensity_two
#check @ACS12.GammaDeficit.cumulativeDeficit_pos
#check @ACS12.GammaDeficit.cumulativeDeficit_nonneg

/-! ## Lemma 4.4 [exact] -/
#check @ACS12.GammaDeficit.signedFirstDensity_test_nonneg
#check @ACS12.GammaDeficit.imageSlope_le_corrected

/-! ## Lemma 4.5 [variant] convexity of A - B/4 and B - A/4 as positivity of their second moments, and in place of the O(t⁻⁴) decay the sampling properties used in Lemma 4.6 -/
#check @ACS12.GammaMeasure.imageMoment_pos
#check @ACS12.GammaMeasure.imageMoment_a_lt_b
#check @ACS12.GammaMeasure.imageMoment_ratio_lower
#check @ACS12.GammaMeasure.imageLeftMoment_pos
#check @ACS12.GammaMeasure.imageRightMoment_pos
#check @ACS12.GammaMeasure.imageLeft_quadratureData
#check @ACS12.GammaMeasure.imageRight_quadratureData

/-! ## Lemma 4.6 [variant] for kernels with monotone head and tail sums (`QuadratureData`), which follow from convexity and cubic decay when K is also differentiable; the equality case as the vanishing of every local deficit, with strict head and tail monotonicity for Laplace kernels -/
#check @CenteredCircle.AllN.countable_source_quadrature
#check @CenteredCircle.AllN.convex_cubic_quadratureData
#check @CenteredCircle.AllN.zero_defects_of_hasSum
#check @CenteredCircle.AllN.strictMonoOn_samplingHead_laplace
#check @CenteredCircle.AllN.strictAntiOn_samplingTail_laplace

/-! ## Lemma 4.7 [variant] (4.16) for 0 < p ≤ 2 under the hypothesis U(1) ≤ p{k(1) + S}, which Lemma 4.4 gives for p ≤ 1; (4.17) for 0 < p ≤ 2 -/
#check @ACS12.Configuration.anchored_image_balances
#check @ACS12.Configuration.anchored_massPolynomial_pos
#check @ACS12.Configuration.circleDefect_nonneg

/-! ## Corollary 4.8 [exact] -/
#check @ACS12.Configuration.regular_of_anchor_mass_one

/-! ## Lemma 4.9 [exact] -/
#check @ACS12.GammaDeficit.circleDefect_le_line

/-! ## Lemma 4.10 [exact] -/
#check @ACS12.LowScalar.low_closed_lineValue_neg
#check @ACS12.LowScalar.low_lineScalar_two_thirds_closed
#check @ACS12.LowScalar.newtonian_mellin_neg

/-! ## Theorem 4.11 [exact] -/
#check @ACS12.Configuration.analytic_rigidity_low

/-! ## Lemma 5.1 [variant] for 1 ≤ p < 2 the ratio w_{p,L}/ρ_2 is nonincreasing, not strictly decreasing -/
#check @ACS12.GammaMeasure.imageDensity_div_lineDensity_strictMono
#check @ACS12.GammaMeasure.imageDensity_div_lineDensity_strictAnti
#check @ACS12.GammaMeasure.imageDensity_div_antitone
#check @ACS12.GammaMeasure.imageDensity_div_strictMono
#check @ACS12.GammaMeasure.imageDensity_two
#check @ACS12.GammaMeasure.imageDensity_lt_lineDensity

/-! ## Lemma 5.2 [exact] F_p(e^s) is `pressureLogCountRow p s` -/
#check @ACS12.Pressure.pressureLogCountRow_shape
#check @ACS12.Pressure.pressureLogCount_log_strictConcave
#check @ACS12.Pressure.pressureLogCountRow_pos

/-! ## Lemma 6.1 [variant] (6.1) only, the upper bound in the form 1 + 1/(e^x - 1) < 1/x + 1/2 + x/12; the bounds for h_0 and coth follow from it at x and at x = 2t and are not stated -/
#check @ACS12.Pressure.bose_lower_pade
#check @ACS12.GammaMeasure.bose_inverse_B2
#check @ACS12.GammaMeasure.bose_inverse_B4

/-! ## Lemma 6.2 [text] the formal proof argues directly for the case used in Lemma 6.4, with the exponential law -/
#check @ACS12.Pressure.incident_neighbor_gt_two_thirds

/-! ## Lemma 6.3 [exact] -/
#check @ACS12.GammaMeasure.incidentGammaCorrection_one_lt
#check @ACS12.GammaMeasure.incidentCorrection_one_fourth_lt

/-! ## Lemma 6.4 [exact] -/
#check @ACS12.Pressure.incident_neighbor_gt_two_thirds

/-! ## Lemma 7.1 [variant] for the circle density w_{p,L}; the properties of J_u are stated as those of Lemma 4.6 (`QuadratureData`), not as monotonicity and convexity -/
#check @ACS12.GammaMeasure.fixedLeft_quadratureData
#check @ACS12.GammaMeasure.rightClip_quadratureData

/-! ## Lemma 7.2 [variant] the first inequality of (7.6), for 2/3 ≤ u ≤ 1; B_u < 0 is not stated -/
#check @ACS12.Configuration.fixed_circle_receiver

/-! ## Lemma 7.3 [exact] -/
#check @ACS12.GammaMeasure.fixed_step
#check @ACS12.GammaMeasure.fixed_circle_motion
#check @ACS12.Configuration.fixed_circle_source
#check @ACS12.Configuration.exists_fixed_step

/-! ## Lemma 7.4 [exact] -/
#check @ACS12.Line.momentZ
#check @ACS12.Line.momentQ
#check @ACS12.Line.I_gt_kD
#check @ACS12.Line.D_sub_lt

/-! ## Lemma 7.5 [exact] -/
#check @ACS12.Line.trial_mem
#check @ACS12.Line.lineQ_trial_nonpos

/-! ## Lemma 7.6 [exact] -/
#check @ACS12.Line.line_head_M_bounds
#check @ACS12.Line.line_head_bound

/-! ## Lemma 7.7 [exact] -/
#check @ACS12.Line.kernel_change
#check @ACS12.Line.first_gain

/-! ## Lemma 7.8 [variant] for every step 0 < q ≤ 1 with B_* q > 1/5, the bound shown for q = τ at the end of the proof -/
#check @ACS12.Line.discard_sum

/-! ## Theorem 7.9 [exact] -/
#check @ACS12.Configuration.rigidity_middle_analytic
#check @ACS12.Line.line_trial_comparison

/-! ## Theorem 8.1 [exact] -/
#check @ACS12.Pressure.analytic_mass_floor_low
#check @ACS12.Pressure.analytic_mass_floor_high

/-! ## Lemma 9.1 [exact] -/
#check @ACS12.Analytic.rank_cosh_log
#check @ACS12.Analytic.eta_rank_strict

/-! ## Theorem 9.2 [exact] -/
#check @ACS12.Analytic.lower_weighted_range
#check @ACS12.Analytic.weighted_rank
#check @ACS12.Analytic.weighted_low

/-! ## Theorem 10.1 [exact] -/
#check @ACS12.NativeCells.boseRow_joint_all
#check @ACS12.NativeCells.nativeJoint_all_positive_moments
#check @ACS12.NativeCells.nativeJoint_all_negative_moments
#check @ACS12.NativeCells.nativeJoint_laplace_product

/-! ## Lemma 11.1 [exact] -/
#check @ACS12.Analytic.joint_mean_half

/-! ## Lemma 11.2 [variant] with Ȳ ≥ 1/2 as a hypothesis, which Lemma 11.1 gives for n ≥ 5 -/
#check @ACS12.Analytic.row_tangent

/-! ## Lemma 11.3 [variant] the pointwise bound H(u) ≥ 0 of the proof, applied to the uniform law on the u_i in `two_four_of_pointwise`; the lemma for an arbitrary finite probability space is not stated -/
#check @ACS12.Analytic.entropy_point
#check @ACS12.Analytic.entropy_endpoint
#check @ACS12.Analytic.two_four_of_pointwise

/-! ## Theorem 11.4 [exact] -/
#check @ACS12.Configuration.rigidity_two_four
#check @ACS12.Analytic.weighted_high
#check @ACS12.Analytic.average_cost_lt

/-! ## Theorem 12.1 [exact] -/
#check @ACS12.Configuration.quarticStart_mass_ratio_five

/-! ## Lemma 12.2 [exact] -/
#check @ACS12.Configuration.quarticStart_massTotal_div_mass_gt_four

/-! ## Proposition 13.1 [variant] with Z > 0 as a hypothesis; the equality B_root = V_trial at the uniform distribution is not stated -/
#check @ACS12.NativeCells.quartic_end_separation

/-! ## Theorem 13.2 [exact] -/
#check @ACS12.Configuration.analytic_rigidity_atLeastFour_of_five
#check @ACS12.Configuration.quarticStart_massWeight_bounds
