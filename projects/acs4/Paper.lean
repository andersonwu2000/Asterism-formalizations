import ACS4

/-! # Index of the paper's numbered statements

Each block names a numbered statement of the paper (with its LaTeX label) and `#check`s
the Lean declarations whose hypotheses and conclusions correspond to it.
Run `lake env lean Paper.lean` after building the project. -/

open ACS4 ACS4.Generic

-- Definition 2.1  [def:orbit]
#check @PositiveMass
#check @CollisionFree
#check @force
#check @energy
#check @angularMomentum
#check @NegOrbit

-- Definition 11.1  [def:formal-orbit]
#check @Orbit
#check @Orbit.toNeg
#check @Realizes
#check @WordRealizable
#check @UniversalWords

-- Definition 2.2  [def:area]
#check @area
#check @Middle

-- Definition 2.3  [def:breturn]
#check @Orbit.BWing
#check @three_ones_window_false_neg
#check @relField
#check @force_rel
#check @area_eq_relative
#check @area_recon
#check @relField_reflect
#check @contDiffAt_relField

-- Lemma 2.5  [lem:quadratic]
#check @angular_formula
#check @massForm_self_pos
#check @kinetic_jacobi
#check @energy_split
#check @jacobiPositions_angularMomentum
#check @P2D.angMom_cRS

-- Lemma 2.6  [lem:conservation]
#check @angularMomentum_hasDerivAt
#check @energy_hasDerivAt

-- Lemma 2.7  [lem:reconstruct]
#check @hasDerivAt_rel_of_newton
#check @relState_hasDerivAt_relField
#check @recon
#check @recon_relField_eq_force
#check @recon_position_deriv
#check @recon_velocity_deriv
#check @recon_collisionFree
#check @recon_centered
#check @recon_zeroMomentum
#check @recon_angularMomentum_const
#check @recon_energy_const
#check @NegOrbit.ofRel

-- Lemma 2.8  [lem:middle-rel]
#check @exists_real_smul_of_im_eq_zero
#check @middle_of_collinear
#check @middle_one_angle_gt_pi_div_two

-- Lemma 2.9  [lem:newton-similarity]
#check @newton_similarity
#check @NegOrbit.exists_normalized
#check @area_smul
#check @middle_smul_iff
#check @collisionFree_smul_iff
#check @Orbit.rotate
#check @Orbit.BWing.rotate

-- Lemma 2.11  [lem:relabel]
#check @force_perm_relabel
#check @energy_relabel
#check @angularMomentum_relabel
#check @area_perm
#check @middle_relabel
#check @Orbit.relabel
#check @Orbit.realizes_relabel
#check @wordRealizable_relabel

-- Lemma 2.12  [lem:orbitsym]
#check @Orbit.conj
#check @Orbit.reverse
#check @exch
#check @Orbit.flip
#check @Orbit.BWing.conj
#check @exch_wing
#check @exch_reverse_wing
#check @Orbit.reverse_flip_BWing
#check @area_flipState
#check @cState_conj
#check @cState_reverse
#check @exch_cState
#check @exch_area
#check @exch_middle
#check @relRS_exch
#check @swapSt
#check @flipMass_dominantMass

-- Remark 2.10  [rem:scaling]
#check @separationAngle_smul
#check @jacobiMagnitude_smul
#check @cross_smul
#check @outerMag_smul

-- Lemma 2.13  [lem:transverse]
#check @exists_real_frame
#check @real_aux
#check @Orbit.velocity_real_of_stationary
#check @Orbit.eq_of_eq_at
#check @Orbit.real_on_interval
#check @Orbit.area_zero_of_stationary
#check @Orbit.transversal_of_nonzero

-- Lemma 11.2  [lem:window]
#check @wordRealizable_of_neg_window

-- Lemma 3.1  [lem:cone-identities]
#check @relative_torque
#check @Orbit.relative_torque_derivative
#check @Orbit.relative_torque_rate_neg
#check @Orbit.innerAngular_deriv_nonpos
#check @angular_translation_identity
#check @heliocentric_angular_constraint
#check @scaledJacobi_angular_constraint
#check @mixed_cross_identity
#check @equal_radius_angular_identity
#check @switch_coefficients_positive

-- Lemma 3.2  [lem:envelope]
#check @angleEnvelope
#check @angleEnvelope_strictMonoOn
#check @angleEnvelope_parameter_mono
#check @angleEnvelope_zero_parameter
#check @physical_angle_le_envelope
#check @launch_envelope_lt_pi_div_four
#check @jacobi_angle_eq_envelope
#check @nearest_angle_guards
#check @separationAngle_le_jacobiMagnitude
#check @equal_radius_jacobiMagnitude
#check @Orbit.equal_radius_guards

-- Definition 3.3  [def:cone]
#check @Orbit.nearestAt
#check @Orbit.coneAt
#check @jacobiMagnitude
#check @Orbit.innerMagnitude
#check @Orbit.outerMagnitude

-- Remark 3.4  [rem:cone-flip]
#check @Orbit.flip
#check @Orbit.flip_nearestAt_A
#check @Orbit.flip_coneAt_A
#check @Orbit.flip_coneAt_C
#check @Orbit.flip_coneInv

-- Lemma 3.5  [lem:jacobi-angle]
#check @Orbit.jacobi_slope_deriv_pos
#check @Orbit.jacobiMagnitude_deriv_neg
#check @slope_numerator_identity

-- Lemma 3.6  [lem:cone-persist]
#check @Orbit.cone_persist_A
#check @Orbit.cone_persist_C
#check @Orbit.fixed_nearest_cone_invariance
#check @Orbit.propagate_fixed_side

-- Lemma 3.7  [lem:cone-transfer]
#check @Orbit.equal_radius_switch_to_second
#check @Orbit.equal_radius_envelope_transfer
#check @Orbit.inner_to_outer_rad
#check @Orbit.outer_to_inner_launch

-- Lemma 3.8  [lem:real-induction]
#check @real_induction_Ioc

-- Lemma 3.9  [lem:cone-extend]
#check @Orbit.coneInv_extend_A
#check @Orbit.coneInv_extend_C
#check @Orbit.both_cones_persist
#check @Orbit.strict_extend

-- Lemma 3.10  [lem:cone-closed]
#check @Orbit.coneInv_closed
#check @Orbit.limit_cones_A
#check @Orbit.limit_cones_C
#check @Orbit.strict_closed

-- Theorem 3.11  [thm:cone]
#check @Orbit.coneInv
#check @Orbit.coneInv_on_Ioc
#check @Orbit.cone_angle_bound
#check @Orbit.coneAt_angle_lt_pi_div_four
#check @Orbit.cone_excludes_middle_endpoint
#check @Orbit.not_middle_one_at_controlled_endpoint
#check @middle_one_angle_gt_pi_div_two
#check @Orbit.cone_launch_excludes_next_B

-- Lemma 3.12  [lem:tube]
#check @Generic.reference_all_solution_proximity
#check @Generic.reference_finite_continuation
#check @Generic.reference_all_solution_open_condition
#check @Generic.eqOn_Icc_of_solutions
#check @Generic.parameterized_finite_continuation
#check @Generic.parameterized_all_solution_proximity
#check @same_cont_shifted
#check @lc_joint_flow_time_derivative_control
#check @helio_comparison
#check @lcF_continuation_in_tube
#check @lcF_all_solution_proximity

-- Lemma 3.14  [lem:secant]
#check @Generic.tube_lipschitz
#check @exact_trajectory_secant_bound
#check @Generic.secant_estimate
#check @Generic.secant_uniform_approximation_all
#check @gronwall_small_uniform

-- Theorem 3.15  [thm:odd]
#check @Generic.odd_divided_approximation
#check @Generic.uniform_linearization
#check @Generic.reflect_hasDerivAt

-- Lemma 3.16  [lem:jacobi]
#check @force_jacobi_inner
#check @force_jacobi_outer
#check @jacobi_solution_newton
#check @jacobiPositions
#check @centeredRelativeState_recover

-- Definition 3.17  [def:lc]
#check @lcThreeBodyField
#check @lcAugmentedField
#check @LCAdmissible
#check @jacobiInnerPerturbation
#check @jacobiOuterAcceleration
#check @lcAugmentedReflect
#check @lcLaunchState
#check @lcAugmentedLaunch

-- Lemma 3.18  [lem:lc]
#check @contDiffAt_lcThreeBodyField
#check @contDiffAt_lcAugmentedField
#check @isOpen_lcAdmissible
#check @lc_constraint_hasDerivAt
#check @lc_constraint_rate
#check @lc_augmented_constraint_preserved
#check @lcThreeBodyField_reflect
#check @lcAugmentedField_reflect
#check @lc_augmented_reflected_solution
#check @lc_zero_scale_field
#check @lc_kepler_angular_preserved
#check @lc_launch_constraint
#check @lc_launch_reflect
#check @lc_launch_symmetric_secant
#check @lc_augmented_launch_secant_error
#check @lc_augmented_launch_secant_error_at
#check @lc_launch_angular_momentum

-- Lemma 3.20  [lem:aligned]
#check @lcAlignedReal
#check @lcAlignedImag
#check @lc_aligned_collinearity_factorization
#check @lc_aligned_real_contDiffAt
#check @lcAlignedRealCoordinate_reflect
#check @lcAlignedRealRate_reflect
#check @lc_aligned_zero_positive_ray
#check @lc_aligned_real_trajectory_derivative
#check @lc_aligned_imag_trajectory_derivative

-- Lemma 3.21  [lem:lc-physical]
#check @lc_velocity_hasDerivAt
#check @lc_physical_equations
#check @lc_common_clock_equations
#check @lcG_clock_equations
#check @lc_actual_launch_window_newton
#check @lcG_window_newton
#check @lc_actual_integral_clock_strictMono
#check @lc_actual_launch_physical_interval
#check @lcG_physical_interval
#check @lc_actual_physical_collisionFree
#check @lcG_collisionFree
#check @P2D.lc_constraint_mid
#check @lcPositions_area
#check @lcPositions_aligned_event
#check @lc_aligned_event_not_middle
#check @cross_lc_inner_velocity

-- Lemma 3.22  [lem:chart]
#check @lcChart
#check @lcChartZ_sq
#check @lcChart_velocity
#check @lcChart_constraint
#check @lcChart_reconstruct
#check @lcChart_reflect
#check @contDiffAt_lcChartJ
#check @lcChart_family
#check @lcChart_ref
#check @lcChart_deriv_ref
#check @lcChart_real_nonneg
#check @lc_launch_velocity
#check @lc_actual_launch_endpoint

-- Lemma 3.27  [lem:chartexclusion]
#check @newton_unique_of_right_limit
#check @ode_unique_right_limit

-- Proposition 3.23  [prop:firstcol]
#check @lcF_launch_first_event_general
#check @lcF_odd_nonlinear_divided_approximation
#check @lcG_first_event_general
#check @lcG_odd_divided
#check @LCFirstEvent
#check @LCFirstEvent.collinearity

-- Corollary 3.26  [cor:firstcol]
#check @radialNonpositive_first_event
#check @lc_reference_launch_first_event
#check @radialOscillator_first_event
#check @radialParabolic_first_event
#check @radial_reference_first_collision
#check @radialTransverse_full_variation
#check @radialOscillator_response_collar
#check @lc_reference_odd_divided_approximation
#check @initial_linear_bounds
#check @lc_reference_finite_continuation

-- Lemma 4.1  [lem:returns]
#check @Realizes.bbb_wings
#check @Orbit.transversal_of_nonzero
#check @Orbit.area_zero_of_stationary
#check @Orbit.realizes_three_ones
#check @NegOrbit.exists_normalized

-- Lemma 4.2  [lem:normalform]
#check @middle_one_normal_form
#check @Orbit.exists_rotate_real_differences
#check @normalize_wings

-- Definition 4.3  [def:normalized]
#check @bmq
#check @bmv
#check @cState
#check @cState_normal
#check @newton_similarity
#check @bm_energy_nonpos

-- Lemma 4.4  [lem:normalized]
#check @bm_newton
#check @bm_area
#check @bm_middle_iff
#check @bm_energy
#check @bm_wing_hypotheses
#check @bmA_conj
#check @bmP_conj
#check @bmB_conj
#check @bmA_reverse
#check @bmP_reverse
#check @bmB_reverse
#check @bwing_variant
#check @vdata_of_orig
#check @cState_conj
#check @cState_reverse
#check @exch_cState

-- Lemma 4.6  [lem:pnonzero]
#check @Orbit.area_hasDerivAt_formula
#check @Orbit.transverse_inner_velocity_im_ne
#check @bm_slope
#check @bmP_eq_zero_iff

-- Lemma 4.7  [lem:velbounds]
#check @inner_energy_bound
#check @dominant_inner_velocity_bound
#check @dominant_outer_velocity_bound
#check @bm_inner_bound

-- Lemma 4.8  [lem:compactness]
#check @compactness_principle
#check @compactness_principle_seq
#check @helioField
#check @force_rel_dominant
#check @relState_hasDerivAt
#check @bmS_hasDerivAt
#check @contDiffAt_helioField

-- Proposition 4.9  [prop:gaps]
#check @ComparableGapExclusion
#check @comparableGapExclusion_of_radial
#check @radial_seq
#check @cone_seq
#check @Fe_bound
#check @CFull.rev
#check @CGood.conj

-- Proposition 4.10  [prop:radial]
#check @ComparableRadialExclusion
#check @comparableRadialExclusion_of_simultaneous

-- Theorem A  [thm:heavyB]
#check @dominantMiddleExclusion_of_comparable
#check @dominantMiddleExclusion
#check @three_ones_window_false
#check @three_ones_window_false_neg
#check @not_universal_three

-- Theorem 5.1  [thm:unequal]
#check @singular_exclusion_A
#check @singular_exclusion_C
#check @singular_core
#check @Orbit.flip
#check @flipMass_dominantMass

-- Definition 5.2  [def:normal]
#check @bmSigma
#check @bmY
#check @bmA
#check @bmP
#check @bmB
#check @bmk

-- Lemma 5.3  [lem:launchstate]
#check @bm_position_data
#check @bm_velocity_data
#check @lcZeroAngularSlope
#check @jacobi_launch_angularMomentum
#check @slope_alg

-- Lemma 5.4  [lem:normal-data]
#check @inner_energy_bound
#check @exterior_energy_bound
#check @bm_inner_energy_bound
#check @bm_outer_bound
#check @bm_slope
#check @energy_alg
#check @Orbit.area_hasDerivAt_formula
#check @Orbit.transverse_inner_velocity_im_ne
#check @bmP_eq_zero_iff

-- Lemma 5.5  [lem:cone-algebra]
#check @nr_physical_algebra
#check @nr_alg_identities
#check @nr_tan_facts

-- Lemma 5.6  [lem:cone-entry]
#check @nonradial_data_exists
#check @nonradialOscillator_hit_data
#check @nonradialParabolic_hit_data
#check @nonradial_core_persistence
#check @isOpen_nr_nearest
#check @nonradial_actual_physical

-- Proposition 5.7  [prop:local]
#check @singular_one_index
#check @vdata_exclusion
#check @singular_radial_orbit
#check @singular_cone_orbit
#check @singular_radial_wing
#check @singular_nonradial_wing
#check @eq_at_right_endpoint
#check @Orbit.cross_neg_of_area_ne
#check @Orbit.cone_launch_excludes_next_B

-- Lemma 6.1  [lem:limitdata]
#check @Sf
#check @Kf
#check @Fe
#check @orbit_facts
#check @CFull.facts
#check @Sf_zero
#check @Fe_zero
#check @Sf_cont
#check @Fe_cont
#check @radial_seq

-- Lemma 6.2  [lem:alternatives]
#check @good_pick
#check @GoodC
#check @good_cplx

-- Lemma 6.3  [lem:keplersweep]
#check @kepler_reference_full
#check @kepler_reference_elliptic_bound
#check @kpe_body
#check @kpe_reach_ell
#check @kepler_angle_growth

-- Lemma 6.4  [lem:coneopen]
#check @coneGood
#check @coneGood_near
#check @separation_lt_of_cone
#check @arctan_lt_envelope_zero
#check @outerMag

-- Lemma 6.5  [lem:pairentry]
#check @kepler_pair_cone_entry
#check @kepler_pair_cone_entry_general_good
#check @kpe_polar
#check @kepler_angular_const

-- Lemma 6.6  [lem:nosyzygy]
#check @no_syzygy_near
#check @no_syzygy_near_start
#check @ccW
#check @ccR
#check @ccR_neg_of_opposite

-- Proposition 6.7  [prop:conegeneral]
#check @cone_orbit_core
#check @cone_orbit_general
#check @cone_exclusion_scaled
#check @Orbit.cross_neg_of_area_ne
#check @Orbit.cone_excludes_middle_endpoint

-- Theorem 6.8  [thm:comparable]
#check @comparable_cone_orbit

-- Lemma 7.1  [lem:radialkepler]
#check @RadialLC
#check @radialZeta
#check @radialZeta_lc
#check @radialClock
#check @radialCollisionTime
#check @radial_kepler_exists
#check @radial_forward_zero_exists
#check @radial_no_forward_collision
#check @radial_forward_collision_of_zero
#check @radial_kepler_exists_before_collision

-- Lemma 7.2  [lem:collisiontimes]
#check @radial_parabolic_collision_time
#check @radial_para_time
#check @radial_phase_zeta
#check @radial_phase_collision

-- Lemma 7.3  [lem:sametimes]
#check @radial_same_times
#check @two_theta_sin_inj
#check @radial_para_cmp

-- Lemma 7.4  [lem:radialcases]
#check @RadialSepAFwd'
#check @RadialSepABwd'
#check @RadialSepCFwd'
#check @RadialSepCBwd'
#check @RadialIdentical
#check @radial_wing_cases'

-- Lemma 7.5  [lem:sepreference]
#check @sepRefState
#check @sepVar
#check @sepRef_hasDerivAt
#check @sepVar_hasDerivAt
#check @sepRef_aligned
#check @sep_oscillator_collision'
#check @sep_parabolic_collision
#check @separated_first_event_core
#check @separated_first_event'
#check @sepFE_of_radial

-- Theorem 7.6  [thm:separated]
#check @separated_orbit_A
#check @separated_radial_wing
#check @separated_radial_orbit
#check @sep_launch_near
#check @sep_orbit_launch_eq
#check @newton_unique_of_right_limit

-- Corollary 7.7  [cor:separated]
#check @fullExcl_of_cases
#check @fullExcl_of_rev
#check @fullExcl_of_flip
#check @sepA_of_ABwd
#check @sepA_of_CFwd

-- Theorem 8.1  [thm:symmetric]
#check @simultaneousRadialExclusion

-- Definition 8.2  [def:mcgehee]
#check @rr
#check @nu1
#check @nu2
#check @ell1
#check @ell2
#check @Aq
#check @Cq
#check @Jq
#check @Dq
#check @antiAngle
#check @eKep1
#check @eKep2

-- Definition 8.3  [def:box]
#check @Geo
#check @GeoInt
#check @Strip
#check @Face

-- Lemma 8.4  [lem:boxgeom]
#check @strip_norms
#check @ell_rad_eq
#check @strip_slit
#check @strip_norm_sub
#check @geo_re_lower
#check @im_syzygy
#check @geo_of_limit
#check @geo_eventually_of_int

-- Lemma 8.5  [lem:identities]
#check @hasDerivAt_norm_u
#check @hasDerivAt_ell1
#check @hasDerivAt_ell2
#check @hasDerivAt_antiAngle
#check @hasDerivAt_eKep1
#check @hasDerivAt_eKep2
#check @hasDerivAt_rr
#check @hasDerivAt_Jq
#check @Jdot_eq
#check @angularMomentum_dominant_rel
#check @orbit_ell_balance'
#check @Balance

-- Remark 8.7  [lem:similarity]
#check @relRS_eq_rsc
#check @relScaled_hasDerivAt
#check @ccW_relScaled
#check @rr_rsc
#check @ratio_rsc
#check @nu1_rsc
#check @Aq_rsc
#check @Jq_rsc
#check @antiAngle_rsc
#check @rr_eKep1_rsc
#check @balance_rsc
#check @geo_rsc
#check @face_rsc

-- Lemma 8.8  [lem:cross]
#check @cross_raw
#check @cross_bound

-- Lemma 8.9  [lem:static]
#check @Dq_formula
#check @delta_estimate
#check @AC_abs_le
#check @delta_consequence
#check @cone_AC
#check @angle_rate_bounds

-- Proposition 8.10  [prop:barrier]
#check @torque_lower
#check @barrier_static
#check @cone_barrier

-- Lemma 8.11  [lem:energycontrol]
#check @energy_identity
#check @energy_controls
#check @energy_bound
#check @Bbd

-- Lemma 8.12  [lem:tidal]
#check @kern_sub_le
#check @norm_du_le
#check @tidal_work
#check @rDot_le
#check @tidal_work_flow

-- Lemma 8.13  [lem:realvar]
#check @abstract_cone
#check @abstract_energy

-- Lemma 8.14  [lem:persist]
#check @persistence
#check @persistence_core
#check @PersistConcl

-- Theorem 8.15  [thm:exit]
#check @first_exit

-- Lemma 8.16  [lem:reference]
#check @SimRef
#check @simRef_small
#check @sim_collision_exists
#check @simRef_rv_neg
#check @simNu_sq
#check @nu_ref_gt
#check @simRef_eq
#check @simGamma_hasDerivAt
#check @simGamma_reflect
#check @nu1_simGamma
#check @eKep1_simGamma

-- Lemma 8.17  [lem:variation]
#check @simW
#check @simW_hasDerivAt
#check @simW_wronskian
#check @simW_pos
#check @simVar
#check @simVar_hasDerivAt
#check @tVar_variational

-- Lemma 8.18  [lem:responses]
#check @simVar_fderiv_obsT
#check @simVar_fderiv_obsTRate_zero
#check @simVar_fderiv_antiAngle
#check @simVar_fderiv_obsJ
#check @fderiv_obsJ_ref
#check @simDelta_pos
#check @simJ_pos
#check @obsT_reflect
#check @obsTRate_reflect
#check @antiAngle_reflect
#check @obsJ_reflect

-- Remark 8.19  [rem:oddapp]
#check @helio_param_odd_divided
#check @simAugField
#check @simAugReflect

-- Lemma 8.20  [lem:ratio]
#check @Sf
#check @sf_small
#check @im_ratio_eq_Sf
#check @NearRef.vel

-- Lemma 8.21  [lem:initial]
#check @sim_initial_segment
#check @sim_phase1

-- Lemma 8.22  [lem:exitradius]
#check @sim_anti_bound
#check @margin_near
#check @sim_late

-- Proposition 8.23  [prop:exitdata]
#check @sim_exit_abstract
#check @energy_final
#check @sim_orbit_step
#check @core_of_exit

-- Definition 8.24  [def:exitseq]
#check @SimCoreSeq
#check @CoreProp

-- Theorem 8.25  [thm:pipeline]
#check @simCoreSeq_of_counterexample
#check @sim_seed

-- Lemma 8.26  [lem:sepref]
#check @sepInner_parabolic_linear
#check @sepVarG
#check @sepVarG_hasDerivAt
#check @sepRefG_aligned
#check @sep_wronskian_const
#check @sepG_q_hasDerivAt
#check @sepG_D_pos
#check @sepG_d_at_collision
#check @sep_parabolic_collision
#check @radial_para_cmp

-- Lemma 8.27  [lem:lcfirst]
#check @separated_general_first_event_core
#check @sepG_first_event_radial
#check @core_separated_wing
#check @lcG_orbit_not_middle
#check @lcG_next_syzygy_not_middle
#check @seq_wing

-- Lemma 8.29  [lem:corebounds]
#check @state_rr1
#check @im_u_bounds
#check @im_vel_bound
#check @vel_bound
#check @core_bounds

-- Lemma 8.30  [lem:corelimit]
#check @limit_basic

-- Theorem 8.31  [thm:core]
#check @sim_core_contradiction
#check @core_seq_false
#check @core_limit
#check @core_limit_pos
#check @core_limit_zero

-- Definition 9.1  [def:acs-notions]
#check @NegOrbit
#check @RealizesBiInfinite
#check @RealizesPeriodic
#check @RealizesFiniteOn
#check @EquilateralTotalCollisionAt
#check @EquilateralTotalCollisionAtLeft
#check @RealizesFiniteACS

-- Theorem 9.2  [thm:acs4-precise]
#check @acs4_bi_infinite_negative
#check @acs4_periodic_negative
#check @acs4_finite_negative
#check @acs4_finite_acs_negative
#check @acs4_negative_answer
#check @three_ones_window_false_neg
#check @NegOrbit.exists_normalized
#check @Orbit.area_zero_of_stationary
#check @Orbit.realizes_three_ones

-- Lemma 10.1  [lem:two-zeros]
#check @same_unique_zero_pos
#check @same_local_zero
#check @same_zero_structure

-- Definition 10.2  [def:euler]
#check @IsEulerCC
#check @EulerMid
#check @accU
#check @accV
#check @isEulerCC_relField

-- Lemma 10.3  [lem:virial]
#check @euler_virial
#check @massForm_self_pos

-- Lemma 10.4  [lem:euler-exists]
#check @eL1
#check @eL2
#check @euler_ivt
#check @eL_pos
#check @euler_exists
#check @euler_hasDerivAt_kern_line
#check @relField_line_hasDerivAt
#check @fderiv_relField_imag

-- Lemma 10.5  [lem:euler-transverse]
#check @kappa_abstract
#check @kappa_gt
#check @euler_eigen
#check @eulerNu
#check @eulerNv
#check @massForm_eulerN
#check @eulerN_ne_zero
#check @same_c_ne_zero

-- Lemma 10.6  [lem:hom-ref]
#check @IsHomRef
#check @cyc_exists
#check @IsHomRef.R_le
#check @IsHomRef.three_half_lip
#check @IsHomRef.endpoint_bound
#check @homothetic_solves
#check @homothetic_energy
#check @homothetic_energy_neg

-- Lemma 10.7  [lem:euler-variation]
#check @transverse_variation
#check @same_fderiv_φ1_hom
#check @same_fderiv_φ2_hom
#check @same_hasDerivAt_φ1
#check @sameφ1_odd
#check @sameφ2_odd
#check @same_reflect_hom
#check @same_reflect_imag
#check @angular_zero_euler

-- Lemma 10.8  [lem:sturm]
#check @P2Sturm.picone_deriv
#check @P2Sturm.picone_piece
#check @P2Sturm.ramp_bound
#check @P2Sturm.zero_in_core
#check @P2Sturm.first_zero
#check @P2Sturm.exists_consecutive_simple_zeros

-- Proposition 10.9  [prop:same]
#check @same_isOpen_midP
#check @same_midP_ref
#check @same_middle_of_midP
#check @same_odd_shifted
#check @same_energy_continuousAt
#check @same_core
#check @same_word
#check @Generic.odd_divided_approximation

-- Lemma 10.10  [lem:lc-data]
#check @P2D.w0
#check @P2D.Lam
#check @P2D.zdat
#check @P2D.zdat_constraint
#check @P2D.zdat_admissible
#check @P2D.zdat_aligned
#check @P2D.rate_at_ref
#check @P2D.expl_angular
#check @P2D.expl_energy

-- Lemma 10.11  [lem:lc-window]
#check @P2D.exists_window

-- Proposition 10.12  [prop:distinct]
#check @P2D.lc_zero_structure
#check @P2D.mid1_algebra
#check @P2D.middle_one_lc
#check @P2D.assembly
#check @P2D.word_01_of_pos
#check @ACS4.P2D.distinct_word_01
#check @lc_aligned_area_transverse
#check @P2D.area_transverse_real

-- Theorem C  [thm:p2]
#check @exists_perm_of_ne
#check @wordRealizable_relabel
#check @universal_two_of_cases
#check @distinct_word_10
#check @universal_two
