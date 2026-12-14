/-
A three-letter obstruction to syzygy realization in the three-body problem, version acs4-v1.
Each numbered result of main.tex, in order, is marked
  [exact]   the Lean declarations imply it as printed, up to notation and specialization;
  [variant] the Lean declarations state it with the difference given;
  [text]    it is proved in the paper only, for the reason given.
In Lean the bodies A, B, C are `0, 1, 2 : Fin 3`; in Section 3 the labels A, C are
`false, true : Bool`, and the state is `(u_A, u̇_A, u_C, u̇_C)`.
-/
import ACS4

/-! ## Axioms of the main theorems -/

/-- info: 'ACS4.Short.short_exclusion_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACS4.Short.short_exclusion_consecutive

/-- info: 'ACS4.Short.short_corollary_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACS4.Short.short_corollary_B

/-- info: 'ACS4.Two.universal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACS4.Two.universal_two

/-! ## Theorem A [variant] for negative energy; H = 0 is proved in the text only -/
#check @ACS4.Short.short_exclusion_consecutive
#check @ACS4.Short.short_exclusion_neg
#check @ACS4.Short.short_exclusion
#check @ACS4.Short.window_false_neg_of_orbit

/-! ## Corollary B [exact] -/
#check @ACS4.Short.short_corollary_B
#check @ACS4.Short.short_bi_infinite_no_BBB
#check @ACS4.Short.short_periodic_no_BBB
#check @ACS4.Short.short_finite_no_BBB
#check @ACS4.Short.short_finite_acs_no_BBB
#check @ACS4.Short.short_acs4_negative_answer

/-! ## Theorem C [exact] realized by solutions of energy -1 -/
#check @ACS4.Two.universal_two
#check @ACS4.Short.universal_two_and_not_three

/-! ## Theorem 1.1 [variant] for the relative-coordinate model `Traj` (Newton's equations (2), J = 0 as in (4), and inequality (5) in place of H ≤ 0), on a `BB` interval whose endpoint syzygies are assumed transverse and with the reflection of Section 3.1 built in; ḋ(0⁺) > 0 is stated as ṙ_i(0) > 0 for every label i with r_i(0) ≤ r_j(0) -/
#check @ACS4.Short.one_sided
#check @ACS4.Short.one_sided_end

/-! ## Definition 2.1 [variant] `Orbit` adds J = 0 and H = -1, `NegOrbit` adds J = 0 and H < 0, and `Traj` is the relative-coordinate model of Theorem 1.1; the domains are open sets -/
#check @ACS4.Orbit
#check @ACS4.Short.NegOrbit
#check @ACS4.Short.Traj

/-! ## Lemma 2.2 [variant] (i)–(iv) for `Traj`; for `Orbit`, time reversal and conjugation as `Orbit.reverse`, `Orbit.conj`, and the scaling (iii) through `newton_similarity`, `sh_energy_smul`, `sh_angularMomentum_smul` -/
#check @ACS4.Short.Traj.reverse
#check @ACS4.Short.Traj.conj
#check @ACS4.Short.Traj.affine
#check @ACS4.Short.Traj.shift
#check @ACS4.Orbit.reverse
#check @ACS4.Orbit.conj
#check @ACS4.newton_similarity
#check @ACS4.Short.sh_energy_smul
#check @ACS4.Short.sh_angularMomentum_smul
#check @ACS4.middle_smul_iff
#check @ACS4.middle_star_iff

/-! ## Lemma 2.3 [variant] the one-sided derivatives of d are those of a label nearer just after t (`Out`) and of a label nearer just before t (`Inc`); `out_le_inc` compares them -/
#check @ACS4.Short.exists_out
#check @ACS4.Short.exists_inc
#check @ACS4.Short.out_le_inc

/-! ## Lemma 2.4 [variant] (a) as existence near a reference solution and uniform closeness, without the constant 2^𝔫; (b) is proved in the text only and is not used by the formal proofs -/
#check @ACS4.Two.reference_finite_continuation
#check @ACS4.Two.reference_all_solution_proximity
#check @ACS4.Two.parameterized_finite_continuation

/-! ## Lemma 3.1 [variant] (a) as 0 ≤ θ_i ≤ φ, θ_i = φ = 0 at a B-syzygy, and Y_i ≠ 0; (c) uses the transversality of the endpoint syzygies assumed in `BB` -/
#check @ACS4.Short.theta_mem
#check @ACS4.Short.theta_zero_of_syz
#check @ACS4.Short.Yj_ne
#check @ACS4.Short.hasDerivAt_theta
#check @ACS4.Short.hasDerivAt_h
#check @ACS4.Short.h_pos_start
#check @ACS4.Short.h_neg_end

/-! ## Lemma 3.2 [variant] (b) only for y = α_i r_i/r_j and x = θ_i; F_i' is written `Fd` -/
#check @ACS4.Short.Fz_strictMono
#check @ACS4.Short.Fd_bounds
#check @ACS4.Short.phi_eq_theta_add
#check @ACS4.Short.phi_le_F_of_act
#check @ACS4.Short.F_le_phi_of_far
#check @ACS4.Short.Theta_eq_of_act
#check @ACS4.Short.F_eq_phi_of_tie

/-! ## Lemma 3.3 [variant] Θ ≤ 2π/3 on a `BB` interval; cos φ ≥ -1/2 follows (`cos_cond_of_Theta`), and the distance bounds are stated as ρ² ≥ (3/4)D² and ρ ≥ d/2 -/
#check @ACS4.Short.BB.Theta_le
#check @ACS4.Short.cos_cond_of_Theta
#check @ACS4.Short.rho_sq_ge

/-! ## Lemma 3.4 [variant] under the hypothesis cos φ ≥ -1/2; the kinetic bound is stated for each term m_i|u̇_i|² separately -/
#check @ACS4.Short.fpert_bound
#check @ACS4.Short.kinetic_bound

/-! ## Lemma 3.5 [text] the formal proof replaces the partition into pieces by real induction over the nearer label and does not use analyticity -/
#check @ACS4.Short.two_branch
#check @ACS4.Short.first_bad
#check @ACS4.Short.last_large

/-! ## Lemma 3.6 [variant] stated at a tie r_A = r_C without the partition: the label with the smaller ṙ has the larger P (`P_tie_rule`); the identity for P_C - P_A is `P_tie` -/
#check @ACS4.Short.P_tie
#check @ACS4.Short.P_tie_rule

/-! ## Lemma 3.7 [variant] P_i > 0 for every nearer label i on [0, T), and P_i(T) = 0 for every label nearer just before T; the statements on Θ and h are not stated separately -/
#check @ACS4.Short.first_zero

/-! ## Lemma 3.8 [variant] state-level bounds under explicit hypotheses (r_i ≤ r_j, P_i ≥ 0, F_i(θ_i) ≤ π), with the derivatives of F_i(θ_i), P_i and ṙ_i given by `hasDerivAt_Ftheta`, `hasDerivAt_P`, `hasDerivAt_rdot`; (c) is split into three bounds -/
#check @ACS4.Short.h_le_P
#check @ACS4.Short.Thetadot_bounds
#check @ACS4.Short.Pdot_ge
#check @ACS4.Short.Pdot_ge_inv
#check @ACS4.Short.Pdot_ge_Theta
#check @ACS4.Short.hasDerivAt_Ftheta
#check @ACS4.Short.hasDerivAt_P
#check @ACS4.Short.hasDerivAt_rdot

/-! ## Lemma 3.9 [variant] for g = d, the minimum of two functions, with the hypotheses on the label nearer just after each time (`clock'`, `clock_dS`); (b) is the time-reversed `clock_rev` -/
#check @ACS4.Short.clock'
#check @ACS4.Short.clock_dS
#check @ACS4.Short.clock_rev

/-! ## Proposition 3.10 [variant] with 16 in place of 63 (`radial_window`); the bound (4πm)⁻² ≥ 63 is `num_N3`; the normalized window (9), with 16, is `Window`, obtained by `window_of_radial` -/
#check @ACS4.Short.no_small
#check @ACS4.Short.excursion
#check @ACS4.Short.radial_window
#check @ACS4.Short.num_N3
#check @ACS4.Short.window_of_radial

/-! ## Lemma 3.11 [variant] on the normalized window `Window`, whose peak condition is max d ≥ 16 -/
#check @ACS4.Short.window_start

/-! ## Lemma 3.12 [variant] on `Window`; |Z - V| is bounded by the integral of |f| up to t -/
#check @ACS4.Short.impulse

/-! ## Lemma 3.13 [variant] on `Window`, with the conclusions of `impulse` as hypotheses -/
#check @ACS4.Short.speed

/-! ## Lemma 3.14 [variant] on `Window`, with the conclusions of `impulse` and `speed` as hypotheses -/
#check @ACS4.Short.linear_growth
#check @ACS4.Short.slow_other

/-! ## Lemma 4.1 [variant] for solutions of energy -1 (`Orbit`); collinearity on every open interval of the domain containing t∘ -/
#check @ACS4.Orbit.sh_area_zero_of_stationary
#check @ACS4.Orbit.sh_transversal_of_nonzero

/-! ## Definition 4.2 [exact] for `NegOrbit`, with I = (a, b) in (iii); `RealizesPeriodic` also asks q̇(t + ϖ) = 𝔯 q̇(t), which follows from q(t + ϖ) = 𝔯 q(t) by differentiation since the domain is ℝ, so the notions agree -/
#check @ACS4.Short.RealizesBiInfinite
#check @ACS4.Short.RealizesPeriodic
#check @ACS4.Short.RealizesFiniteOn
#check @ACS4.Short.EquilateralTotalCollisionAtLeft
#check @ACS4.Short.EquilateralTotalCollisionAt
#check @ACS4.Short.RealizesFiniteACS

/-! ## Theorem 4.3 [exact] -/
#check @ACS4.Short.short_corollary_B
#check @ACS4.Short.short_finite_no_BBB

/-! ## Lemma 5.1 [variant] for solutions of energy -1 with J = 0; the consequence for words of any length -/
#check @ACS4.Orbit.relabel
#check @ACS4.energy_relabel
#check @ACS4.angularMomentum_relabel
#check @ACS4.area_perm
#check @ACS4.middle_relabel
#check @ACS4.Orbit.realizes_relabel
#check @ACS4.wordRealizable_relabel

/-! ## Lemma 5.2 [variant] for curves solving (11) (`jf`), with sin ϑ, cos ϑ, 𝒜, Γ, Ξ as `fA`, `gA`, `hA`, `WA`, `DA`; the area as `area_jq`, transversality through `area_rate_at_zero` -/
#check @ACS4.Two.area_jq
#check @ACS4.Two.hasDerivAt_fA
#check @ACS4.Two.fdot_eq
#check @ACS4.Two.hasDerivAt_hA
#check @ACS4.Two.hasDerivAt_area
#check @ACS4.Two.area_rate_at_zero
#check @ACS4.Two.middle_one_jq
#check @ACS4.Two.middle_zero_jq

/-! ## Lemma 5.3 [variant] for the pair (sin ϑ, 𝒜) as abstract functions, with a constant lower bound for Ξ on [0, τ₁]; B in the middle is concluded in `bb_forward` -/
#check @ACS4.Two.cross_test
#check @ACS4.Two.bb_forward
