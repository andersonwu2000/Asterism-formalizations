import ACS12.Circle

/-! Angular comparison and the four-body case. -/

section PhysicalNormalization

namespace CenteredCircle.AllN

open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

namespace NormalizedCircleChart

variable {ι : Type*} [DecidableEq ι] {a m : ι → ℝ}
    (C : NormalizedCircleChart a m (2 * Real.pi))

theorem scale_mul_period : C.scale * C.source.period = 2 * Real.pi := by
  rw [C.period_eq]
  field_simp [ne_of_gt C.scale_pos]

theorem kernel_angle (t : ℝ) : 2 * Real.pi * t / C.source.period = C.scale * t := by
  rw [show 2 * Real.pi * t / C.source.period =
    (2 * Real.pi / C.source.period) * t by ring, C.angular_scale]

theorem root_pair_phase (j : ι) :
    unitRay (C.scale * C.source.coordinate j - C.scale * C.source.coordinate C.source.root) =
      unitRay (2 * Real.pi * C.source.coordinate j / C.source.period) := by
  rw [C.source.coordinate_root, mul_zero, sub_zero, C.kernel_angle]

theorem neighbor_pair_phase (j : ι) :
    unitRay (C.scale * C.source.coordinate j - C.scale * C.source.coordinate C.source.neighbor) =
      unitRay (2 * Real.pi * C.source.rightDistance j / C.source.period) := by
  rw [C.source.coordinate_neighbor, mul_one, C.kernel_angle]
  unfold AnchoredCircleSource.rightDistance
  split_ifs
  · rw [show C.scale * (C.source.coordinate j + C.source.period - 1) =
      (C.scale * C.source.coordinate j - C.scale) + 2 * Real.pi by
        nlinarith [C.scale_mul_period], unitRay_periodic]
  · congr 1
    ring

end NormalizedCircleChart

end CenteredCircle.AllN

end PhysicalNormalization

section ChartArc

namespace CenteredCircle.AllN.AnchoredCircleSource

variable {ι : Type*} [DecidableEq ι] (S : AnchoredCircleSource ι)

/-- The forward distance uses the first positive image at a repeated site. -/
noncomputable def forwardDistance (i j : ι) : ℝ :=
  if i = j then S.period else clockwiseArc S.period (S.coordinate i) (S.coordinate j)

@[simp] theorem forwardDistance_self (i : ι) : S.forwardDistance i i = S.period := by
  simp [forwardDistance]

theorem forwardDistance_eq_sub {i j : ι} (h : S.coordinate i < S.coordinate j) :
    S.forwardDistance i j = S.coordinate j - S.coordinate i := by
  have hne : i ≠ j := fun he => (lt_irrefl _) (he ▸ h)
  simp [forwardDistance, hne, clockwiseArc, h.le]

theorem forwardDistance_eq_wrap {i j : ι} (h : S.coordinate j < S.coordinate i) :
    S.forwardDistance i j = S.coordinate j - S.coordinate i + S.period := by
  have hne : i ≠ j := fun he => (lt_irrefl _) (he ▸ h)
  simp [forwardDistance, hne, clockwiseArc, not_le.mpr h]

theorem forwardDistance_pos (i j : ι) : 0 < S.forwardDistance i j := by
  by_cases hij : i = j
  · simpa only [hij, forwardDistance_self] using S.period_pos
  · rw [forwardDistance, if_neg hij]
    exact clockwiseArc_pos (S.coordinate_nonneg i) (S.coordinate_lt_period i)
      (S.coordinate_nonneg j) (S.coordinate_lt_period j) (S.coordinate_injective.ne hij)

theorem forwardDistance_lt_period {i j : ι} (hij : i ≠ j) :
    S.forwardDistance i j < S.period := by
  rw [forwardDistance, if_neg hij]
  exact (clockwiseArc_range (S.coordinate_nonneg i) (S.coordinate_lt_period i)
    (S.coordinate_nonneg j) (S.coordinate_lt_period j)).2

theorem forwardDistance_flip {i j : ι} (hij : i ≠ j) :
    S.forwardDistance j i = S.period - S.forwardDistance i j := by
  rcases lt_or_gt_of_ne (S.coordinate_injective.ne hij) with h | h
  · rw [S.forwardDistance_eq_wrap h, S.forwardDistance_eq_sub h]
    ring
  · rw [S.forwardDistance_eq_sub h, S.forwardDistance_eq_wrap h]
    ring

theorem forwardDistance_caps (hcaps : S.HasCircularMassCaps) {i j : ι} (hij : i ≠ j) :
    S.mass i ≤ S.forwardDistance i j ∧ S.mass j ≤ S.forwardDistance i j := by
  have hi := hcaps i j hij
  have hj := hcaps j i hij.symm
  rw [abs_sub_comm] at hj
  rcases lt_or_gt_of_ne (S.coordinate_injective.ne hij) with h | h
  · rw [S.forwardDistance_eq_sub h]
    rw [abs_of_pos (sub_pos.mpr h)] at hi hj
    exact ⟨hi.1, hj.1⟩
  · rw [S.forwardDistance_eq_wrap h]
    rw [abs_of_neg (sub_neg.mpr h)] at hi hj
    constructor <;> linarith [hi.2, hj.2]

theorem consecutive_distance_split {i j k : ι} (hij : S.coordinate i < S.coordinate j)
    (h : ∀ l, ¬(S.coordinate i < S.coordinate l ∧ S.coordinate l < S.coordinate j))
    (hki : k ≠ i) (hkj : k ≠ j) :
    S.forwardDistance i k = S.forwardDistance j k + S.forwardDistance i j ∧
      S.forwardDistance k j = S.forwardDistance k i + S.forwardDistance i j := by
  have hout : S.coordinate k < S.coordinate i ∨ S.coordinate j < S.coordinate k := by
    rcases lt_or_gt_of_ne (S.coordinate_injective.ne hki) with hk | hk
    · exact Or.inl hk
    · exact Or.inr (lt_of_le_of_ne (le_of_not_gt (fun hk' => h k ⟨hk, hk'⟩))
        (S.coordinate_injective.ne hkj.symm))
  rw [S.forwardDistance_eq_sub hij]
  rcases hout with hk | hk
  · rw [S.forwardDistance_eq_wrap hk, S.forwardDistance_eq_wrap (hk.trans hij),
      S.forwardDistance_eq_sub (hk.trans hij), S.forwardDistance_eq_sub hk]
    constructor <;> ring
  · rw [S.forwardDistance_eq_sub (hij.trans hk), S.forwardDistance_eq_sub hk,
      S.forwardDistance_eq_wrap hk, S.forwardDistance_eq_wrap (hij.trans hk)]
    constructor <;> ring

theorem forwardDistance_adjacent_split {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (h : S.forwardDistance i j < S.forwardDistance i k) :
    S.forwardDistance i k = S.forwardDistance j k + S.forwardDistance i j := by
  rcases lt_or_gt_of_ne (S.coordinate_injective.ne hij) with hI | hI <;>
    rcases lt_or_gt_of_ne (S.coordinate_injective.ne hik) with hK | hK
  · rw [S.forwardDistance_eq_sub hI,S.forwardDistance_eq_sub hK] at h ⊢
    have hJ : S.coordinate j < S.coordinate k := by linarith only [h]
    rw [S.forwardDistance_eq_sub hJ]
    ring
  · rw [S.forwardDistance_eq_sub hI,S.forwardDistance_eq_wrap hK,S.forwardDistance_eq_wrap (hK.trans hI)]
    ring
  · rw [S.forwardDistance_eq_wrap hI,S.forwardDistance_eq_sub hK] at h
    exfalso
    linarith only [h,S.coordinate_lt_period k,S.coordinate_nonneg j]
  · rw [S.forwardDistance_eq_wrap hI,S.forwardDistance_eq_wrap hK] at h ⊢
    have hJ : S.coordinate j < S.coordinate k := by linarith only [h]
    rw [S.forwardDistance_eq_sub hJ]
    ring

theorem forwardDistance_le_period (i j : ι) : S.forwardDistance i j ≤ S.period := by
  by_cases h : i = j
  · simp [h]
  · exact (S.forwardDistance_lt_period h).le

theorem forwardDistance_injective (i : ι) : Function.Injective (S.forwardDistance i) := by
  intro j k h
  by_cases hj : j = i
  · subst j
    by_contra hk
    rw [S.forwardDistance_self] at h
    exact (ne_of_lt (S.forwardDistance_lt_period hk)) h.symm
  by_cases hk : k = i
  · subst k
    rw [S.forwardDistance_self] at h
    exact ((ne_of_lt (S.forwardDistance_lt_period (Ne.symm hj))) h).elim
  rcases lt_or_gt_of_ne (S.coordinate_injective.ne (Ne.symm hj)) with hJ | hJ <;>
    rcases lt_or_gt_of_ne (S.coordinate_injective.ne (Ne.symm hk)) with hK | hK
  · rw [S.forwardDistance_eq_sub hJ,S.forwardDistance_eq_sub hK] at h
    exact S.coordinate_injective (by linarith only [h])
  · rw [S.forwardDistance_eq_sub hJ,S.forwardDistance_eq_wrap hK] at h
    exact (by linarith only [h,S.coordinate_lt_period j,S.coordinate_nonneg k] : False).elim
  · rw [S.forwardDistance_eq_wrap hJ,S.forwardDistance_eq_sub hK] at h
    exact (by linarith only [h,S.coordinate_lt_period k,S.coordinate_nonneg j] : False).elim
  · rw [S.forwardDistance_eq_wrap hJ,S.forwardDistance_eq_wrap hK] at h
    exact S.coordinate_injective (by linarith only [h])

theorem backwardDistance_injective (i : ι) : Function.Injective (fun j => S.forwardDistance j i) := by
  intro j k h
  change S.forwardDistance j i = S.forwardDistance k i at h
  by_cases hj : j = i
  · subst j
    by_contra hk
    rw [S.forwardDistance_self] at h
    exact (ne_of_lt (S.forwardDistance_lt_period (Ne.symm hk))) h.symm
  by_cases hk : k = i
  · subst k
    rw [S.forwardDistance_self] at h
    exact ((ne_of_lt (S.forwardDistance_lt_period hj)) h).elim
  apply S.forwardDistance_injective i
  rw [S.forwardDistance_flip hj,S.forwardDistance_flip hk,h]

end CenteredCircle.AllN.AnchoredCircleSource

namespace CenteredCircle.AllN.NormalizedCircleChart

variable {ι : Type*} [DecidableEq ι] {a m : ι → ℝ}
    (C : NormalizedCircleChart a m (2 * Real.pi))

theorem forward_pair_phase {i j : ι} (hij : i ≠ j) :
    unitRay (C.scale * C.source.coordinate j - C.scale * C.source.coordinate i) =
      unitRay (2 * Real.pi * C.source.forwardDistance i j / C.source.period) := by
  rw [C.kernel_angle]
  rcases lt_or_gt_of_ne (C.source.coordinate_injective.ne hij) with h | h
  · rw [C.source.forwardDistance_eq_sub h, mul_sub]
  · rw [C.source.forwardDistance_eq_wrap h, mul_add, mul_sub, C.scale_mul_period, unitRay_periodic]

end CenteredCircle.AllN.NormalizedCircleChart

end ChartArc

section Anchored

namespace ACS12

open scoped BigOperators
open CenteredCircle.AllN
set_option backward.isDefEq.respectTransparency false

noncomputable def circlePower (α L t : ℝ) : ℝ :=
  (Real.pi / L) ^ α / Real.sin (Real.pi * t / L) ^ α

noncomputable def circleTorque (α L t : ℝ) : ℝ :=
  angularKernel α (Real.pi * t / L)

theorem hasDerivAt_circlePower (α : ℝ) {L t : ℝ} (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    HasDerivAt (circlePower α L)
      (-α * (Real.pi / L) ^ (α + 1) * circleTorque α L t) t := by
  let k := Real.pi / L
  have hk : 0 < k := div_pos Real.pi_pos hL
  have hs := periodic_angle_sin_pos hL ht htL
  have hsk : 0 < Real.sin (k * t) := by
    simpa only [k, div_mul_eq_mul_div] using hs
  have ht' : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have h := (hasDerivAt_const t (k ^ α)).div
    (((Real.hasDerivAt_sin (k * t)).comp t ht').rpow_const (p := α) (Or.inl hsk.ne'))
    (Real.rpow_pos_of_pos hsk α).ne'
  simp only [Function.comp_apply] at h
  rw [Real.rpow_sub hsk, Real.rpow_one] at h
  have hp : Real.sin (k * t) ^ (α + 1) =
      Real.sin (k * t) ^ α * Real.sin (k * t) := by
    rw [Real.rpow_add hsk, Real.rpow_one]
  have hq : k ^ (α + 1) = k ^ α * k := by
    rw [Real.rpow_add hk, Real.rpow_one]
  have hfun : circlePower α L = fun x => k ^ α / Real.sin (k * x) ^ α := by
    funext x
    simp only [circlePower, k, div_mul_eq_mul_div]
  rw [hfun, circleTorque, angularKernel, ← div_mul_eq_mul_div]
  change HasDerivAt (fun x => k ^ α / Real.sin (k * x) ^ α)
    (-α * k ^ (α + 1) * (Real.cos (k * t) / Real.sin (k * t) ^ (α + 1))) t
  rw [hp, hq]
  convert h using 1
  field_simp [hsk.ne', (Real.rpow_pos_of_pos hsk α).ne']; ring

namespace Configuration

variable {n : ℕ} {α : ℝ} (F : Configuration n α)

theorem exists_normalized_chart (hn : 2 ≤ n) :
    Nonempty (NormalizedCircleChart F.phase F.mass (2 * Real.pi)) := by
  apply exists_normalized_circle_chart F.phase F.mass (fun i => (positiveAngle_range _).1)
    (fun i => (positiveAngle_range _).2) F.phase_injective F.mass_pos
  rw [Fintype.card_fin]; exact hn

variable (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))

private theorem phase_in_chart (i : Fin n) :
    F.position i = F.center + ((F.radius : ℂ) * unitRay (F.phase C.source.root)) *
      unitRay (orientedPhase C.forward (C.scale * C.source.coordinate i)) := by
  rw [F.phase_eq, C.phase_presentation]
  ring

private theorem chart_pair (i j : Fin n) {t : ℝ}
    (ht : 0 < t) (htL : t < C.source.period)
    (hphase : unitRay (C.scale * C.source.coordinate j - C.scale * C.source.coordinate i) =
      unitRay (2 * Real.pi * t / C.source.period)) :
    ‖F.position j - F.position i‖ = (2 * F.radius) * Real.sin (Real.pi * t / C.source.period) ∧
    ((F.position j - F.position i) * star (F.position i - F.center)).im =
      F.radius ^ 2 * orientationSign C.forward * Real.sin (2 * Real.pi * t / C.source.period) := by
  have hs := congrArg Complex.im hphase
  simp only [unitRay_im] at hs
  constructor
  · rw [F.phase_in_chart C j, F.phase_in_chart C i, rotated_pair_norm,
      regular_rotation_norm F.radius_pos, hphase, periodic_chord_length C.source.period_pos ht htL]
    ring
  · rw [F.phase_in_chart C j, F.phase_in_chart C i, rotated_pair_torque,
      regular_rotation_norm F.radius_pos, hs]

noncomputable def chartRadialScale : ℝ :=
  ((2 * F.radius) ^ α * (Real.pi / C.source.period) ^ α) / F.mass C.source.root

private noncomputable def chartTorqueScale : ℝ :=
  (2 * F.radius) ^ (α + 2) / (2 * F.radius ^ 2 * orientationSign C.forward * F.mass C.source.root)

private theorem chart_radial_term (i j : Fin n) {t : ℝ}
    (ht : 0 < t) (htL : t < C.source.period)
    (hphase : unitRay (C.scale * C.source.coordinate j - C.scale * C.source.coordinate i) =
      unitRay (2 * Real.pi * t / C.source.period)) :
    C.source.mass j * circlePower α C.source.period t =
      F.chartRadialScale C * (F.mass j / ‖F.position j - F.position i‖ ^ α) := by
  have hR := F.radius_pos
  have hs := periodic_angle_sin_pos C.source.period_pos ht htL
  rw [C.mass_eq, (F.chart_pair C i j ht htL hphase).1, circlePower, chartRadialScale,
    Real.mul_rpow (by positivity) hs.le]
  field_simp [(Real.rpow_pos_of_pos (show 0 < 2 * F.radius by positivity) α).ne']

private theorem chart_torque_term (i j : Fin n) {t : ℝ}
    (ht : 0 < t) (htL : t < C.source.period)
    (hphase : unitRay (C.scale * C.source.coordinate j - C.scale * C.source.coordinate i) =
      unitRay (2 * Real.pi * t / C.source.period)) :
    C.source.mass j * circleTorque α C.source.period t =
      F.chartTorqueScale C * ((F.mass j / ‖F.position j - F.position i‖ ^ (α + 2)) *
        ((F.position j - F.position i) * star (F.position i - F.center)).im) := by
  have hR := F.radius_pos
  have hs := periodic_angle_sin_pos C.source.period_pos ht htL
  have hpow : Real.sin (Real.pi * t / C.source.period) ^ (α + 2) =
      Real.sin (Real.pi * t / C.source.period) ^ (α + 1) *
        Real.sin (Real.pi * t / C.source.period) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
  obtain ⟨hd, him⟩ := F.chart_pair C i j ht htL hphase
  rw [C.mass_eq, hd, him, circleTorque, angularKernel, chartTorqueScale,
    Real.mul_rpow (by positivity) hs.le,
    show 2 * Real.pi * t / C.source.period = 2 * (Real.pi * t / C.source.period) by ring,
    Real.sin_two_mul, hpow]
  field_simp [hR.ne', hs.ne', (F.mass_pos C.source.root).ne', orientationSign_ne_zero,
    (Real.rpow_pos_of_pos hs (α + 1)).ne',
    (Real.rpow_pos_of_pos (show 0 < 2 * F.radius by positivity) (α + 2)).ne']

/-- The two actual anchored radial rows agree with the same csc-power kernel. -/
theorem anchored_radial_eq :
    (∑ j ∈ Finset.univ.erase C.source.root,
      C.source.mass j * circlePower α C.source.period (C.source.coordinate j)) =
    (∑ j ∈ Finset.univ.erase C.source.neighbor,
      C.source.mass j * circlePower α C.source.period (C.source.rightDistance j)) := by
  have hr : (∑ j ∈ Finset.univ.erase C.source.root,
      C.source.mass j * circlePower α C.source.period (C.source.coordinate j)) =
      F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) := by
    rw [← F.radial_row C.source.root, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      F.chart_radial_term C _ _ (C.source.coordinate_pos_of_ne_root (Finset.mem_erase.mp hj).1)
        (C.source.coordinate_lt_period j) (C.root_pair_phase j)
  have hb : (∑ j ∈ Finset.univ.erase C.source.neighbor,
      C.source.mass j * circlePower α C.source.period (C.source.rightDistance j)) =
      F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) := by
    rw [← F.radial_row C.source.neighbor, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      F.chart_radial_term C _ _ (C.source.rightDistance_pos j)
        (C.source.rightDistance_lt_period (Finset.mem_erase.mp hj).1) (C.neighbor_pair_phase j)
  exact hr.trans hb.symm

/-- Both actual anchored torque rows vanish, with their physical orientation. -/
theorem anchored_torque_eq_zero :
    (∑ j ∈ Finset.univ.erase C.source.root,
      C.source.mass j * circleTorque α C.source.period (C.source.coordinate j)) = 0 ∧
    (∑ j ∈ Finset.univ.erase C.source.neighbor,
      C.source.mass j * circleTorque α C.source.period (C.source.rightDistance j)) = 0 := by
  constructor
  · rw [← mul_zero (F.chartTorqueScale C), ← F.tangential_row C.source.root, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      F.chart_torque_term C _ _ (C.source.coordinate_pos_of_ne_root (Finset.mem_erase.mp hj).1)
        (C.source.coordinate_lt_period j) (C.root_pair_phase j)
  · rw [← mul_zero (F.chartTorqueScale C), ← F.tangential_row C.source.neighbor, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      F.chart_torque_term C _ _ (C.source.rightDistance_pos j)
        (C.source.rightDistance_lt_period (Finset.mem_erase.mp hj).1) (C.neighbor_pair_phase j)

/-- Every selected radial row has the same scaled physical level in the chart. -/
theorem chart_forward_radial_eq (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i,
      C.source.mass j * circlePower α C.source.period (C.source.forwardDistance i j)) =
      F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) := by
  rw [← F.radial_row i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hij := (Finset.mem_erase.mp hj).1.symm
  exact F.chart_radial_term C i j (C.source.forwardDistance_pos i j)
    (C.source.forwardDistance_lt_period hij) (C.forward_pair_phase hij)

/-- Every selected torque row vanishes in the same oriented chart. -/
theorem chart_forward_torque_eq_zero (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i,
      C.source.mass j * circleTorque α C.source.period (C.source.forwardDistance i j)) = 0 := by
  rw [← mul_zero (F.chartTorqueScale C), ← F.tangential_row i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hij := (Finset.mem_erase.mp hj).1.symm
  exact F.chart_torque_term C i j (C.source.forwardDistance_pos i j)
    (C.source.forwardDistance_lt_period hij) (C.forward_pair_phase hij)

end Configuration

end ACS12

end Anchored

section AngularEnergy

namespace ACS12

open scoped BigOperators
open Set
set_option backward.isDefEq.respectTransparency false

noncomputable def angularCost (α t : ℝ) : ℝ := 1 / Real.sin t ^ α

theorem hasDerivAt_angularCost (α : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    HasDerivAt (angularCost α) (-α * angularKernel α t) t := by
  have hfun : circlePower α Real.pi = angularCost α := by
    funext x
    rw [circlePower, angularCost, div_self Real.pi_pos.ne', Real.one_rpow,
      mul_div_cancel_left₀ _ Real.pi_pos.ne']
  have h := hasDerivAt_circlePower α Real.pi_pos ht.1 ht.2
  simpa only [hfun, circleTorque, div_self Real.pi_pos.ne', Real.one_rpow, mul_one,
    mul_div_cancel_left₀ _ Real.pi_pos.ne'] using h

theorem angularCost_tangent_strict {α x y : ℝ} (hα : 0 < α)
    (hx : x ∈ Ioo 0 Real.pi) (hy : y ∈ Ioo 0 Real.pi) (hxy : x ≠ y) :
    -α * angularKernel α x * (y - x) < angularCost α y - angularCost α x := by
  have hmv {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a < b) :
      ∃ c ∈ Ioo a b, -α * angularKernel α c = (angularCost α b - angularCost α a) / (b - a) := by
    have hcc : Icc a b ⊆ Ioo 0 Real.pi := fun _ hz => ⟨ha.1.trans_le hz.1, hz.2.trans_lt hb.2⟩
    obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope (angularCost α) hab
      (fun z hz => (hasDerivAt_angularCost α (hcc hz)).continuousAt.continuousWithinAt)
      (fun z hz => (hasDerivAt_angularCost α (hcc (Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt)
    exact ⟨c, hc, (hasDerivAt_angularCost α (hcc (Ioo_subset_Icc_self hc))).deriv.symm.trans h⟩
  have hmono : StrictMonoOn (fun t => -α * angularKernel α t) (Ioo 0 Real.pi) := by
    intro a ha b hb hab
    exact mul_lt_mul_of_neg_left (angularKernel_strictAnti α hα.le ha hb hab) (neg_lt_zero.mpr hα)
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨c, hc, hder⟩ := hmv hx hy h
    have hc' : c ∈ Ioo 0 Real.pi := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    exact (lt_div_iff₀ (sub_pos.mpr h)).mp ((hmono hx hc' hc.1).trans_eq hder)
  · obtain ⟨c, hc, hder⟩ := hmv hy hx h
    have hc' : c ∈ Ioo 0 Real.pi := ⟨hy.1.trans hc.1, hc.2.trans hx.2⟩
    have hlt := (div_lt_iff₀ (sub_pos.mpr h)).mp (hder.symm.trans_lt (hmono hc' hx hc.2))
    linarith

theorem halfArc_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : halfArc a i i = 0 := by
  simp [halfArc]

theorem halfArc_reverse {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    halfArc a j i = Real.pi - halfArc a i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [halfArc, if_pos h, if_neg (not_lt_of_gt h)]
    ring
  · simp only [halfArc, if_pos h, if_neg (not_lt_of_gt h)]
    ring

private theorem kernel_reverse {n : ℕ} {α : ℝ} (hα : 0 < α) (a : Fin n → ℝ) (i j : Fin n) :
    angularKernel α (halfArc a j i) = -angularKernel α (halfArc a i j) := by
  by_cases h : i = j
  · subst j
    rw [halfArc_self, angularKernel, Real.sin_zero, Real.zero_rpow (by linarith : α + 1 ≠ 0),
      div_zero, neg_zero]
  · rw [halfArc_reverse a h, angularKernel, Real.sin_pi_sub, Real.cos_pi_sub, neg_div]
    rfl

noncomputable def angularEnergy {n : ℕ} (α : ℝ) (m a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * m j * angularCost α (halfArc a i j)

theorem cyclicWork_zero {n : ℕ} (m d : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K j i = -K i j)
    (hrow : ∀ i, (∑ j, m j * K i j) = 0) :
    (∑ i, ∑ j, m i * m j * K i j * (d j - d i)) = 0 := by
  let w (i j : Fin n) := m i * m j * K i j
  have hw (i j : Fin n) : w j i = -w i j := by
    dsimp only [w]
    rw [hK i j]
    ring
  have hleft : (∑ i, ∑ j, w i j * d i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    calc
      _ = m i * d i * ∑ j, m j * K i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [w]
        ring
      _ = 0 := by rw [hrow, mul_zero]
  have hright : (∑ i, ∑ j, w i j * d j) = 0 := by
    have hs (i : Fin n) : (∑ j, w j i * d i) = -(∑ j, w i j * d i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hw i j, neg_mul])
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hs i), Finset.sum_neg_distrib, hleft, neg_zero]
  change (∑ i, ∑ j, w i j * (d j - d i)) = 0
  simp only [mul_sub, Finset.sum_sub_distrib, hleft, hright, sub_self]

theorem torque_work_zero {n : ℕ} {α : ℝ} (hα : 0 < α) (m a d : Fin n → ℝ)
    (hrow : ∀ i, (∑ j, m j * angularKernel α (halfArc a i j)) = 0) :
    (∑ i, ∑ j, m i * m j * angularKernel α (halfArc a i j) * (d j - d i)) = 0 :=
  cyclicWork_zero m d (fun i j => angularKernel α (halfArc a i j)) (kernel_reverse hα a) hrow

noncomputable def cyclicCostEnergy {n : ℕ} (K : ℝ → ℝ) (m a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * m j * K (halfArc a i j)

/-- A stationary cyclic word minimizes every strictly supported pair cost. -/
theorem cyclicCost_minimum {n : ℕ} (K D : ℝ → ℝ) (m a b : Fin n → ℝ)
    (hm : ∀ i, 0 < m i)
    (ha : ∀ i j, j ≠ i → halfArc a i j ∈ Ioo 0 Real.pi)
    (hb : ∀ i j, j ≠ i → halfArc b i j ∈ Ioo 0 Real.pi)
    (hD : ∀ i j, D (halfArc a j i) = -D (halfArc a i j))
    (hrow : ∀ i, (∑ j, m j * D (halfArc a i j)) = 0)
    (hTangent : ∀ {x y}, x ∈ Ioo 0 Real.pi → y ∈ Ioo 0 Real.pi → x ≠ y →
      D x * (y - x) < K y - K x) :
    cyclicCostEnergy K m a ≤ cyclicCostEnergy K m b ∧
      (cyclicCostEnergy K m a = cyclicCostEnergy K m b → ∀ i j, halfArc a i j = halfArc b i j) := by
  let d : Fin n → ℝ := fun i => b i - a i
  let w (i j : Fin n) : ℝ := m i * m j * D (halfArc a i j) * (d j - d i)
  have hw : (∑ i, ∑ j, w i j) = 0 := cyclicWork_zero m d (fun i j => D (halfArc a i j)) hD hrow
  let r (i j : Fin n) : ℝ := m i * m j *
    (K (halfArc b i j) - K (halfArc a i j)) - (1 / 2) * w i j
  have hdiff (i j : Fin n) :
      halfArc b i j - halfArc a i j = (d j - d i) / 2 := by
    dsimp only [halfArc, d]
    ring
  have hr_strict (i j : Fin n) (hneq : halfArc a i j ≠ halfArc b i j) : 0 < r i j := by
    have hij : j ≠ i := by
      intro h
      subst j
      exact hneq (by rw [halfArc_self, halfArc_self])
    have h := hTangent (ha i j hij) (hb i j hij) hneq
    rw [hdiff] at h
    have h' := mul_lt_mul_of_pos_left h (mul_pos (hm i) (hm j))
    dsimp only [r, w]
    linarith only [h']
  have hr (i j : Fin n) : 0 ≤ r i j := by
    by_cases he : halfArc a i j = halfArc b i j
    · have hd : d j - d i = 0 := by linarith only [hdiff i j, he]
      simp only [r, w, he, sub_self, hd, mul_zero, le_refl]
    · exact (hr_strict i j he).le
  have hsum : (∑ i, ∑ j, r i j) = cyclicCostEnergy K m b - cyclicCostEnergy K m a := by
    simp only [r, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hw, mul_zero, sub_zero, cyclicCostEnergy]
  refine ⟨sub_nonneg.mp (hsum ▸ Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hr i j),
    ?_⟩
  intro he i j
  by_contra hneq
  have hpos : 0 < (∑ i', ∑ j', r i' j') :=
    Finset.sum_pos' (fun i' _ => Finset.sum_nonneg fun j' _ => hr i' j') ⟨i, Finset.mem_univ _,
      Finset.sum_pos' (fun j' _ => hr i j') ⟨j, Finset.mem_univ _, hr_strict i j hneq⟩⟩
  rw [hsum, he, sub_self] at hpos
  exact (lt_irrefl 0) hpos

/-- The complete angular energy is minimized at a stationary cyclic word.
If one ordered arc changes, the inequality is strict. -/
theorem angularEnergy_minimum {n : ℕ} {α : ℝ} (hα : 0 < α) (m a b : Fin n → ℝ)
    (hm : ∀ i, 0 < m i)
    (ha : ∀ i j, j ≠ i → halfArc a i j ∈ Ioo 0 Real.pi)
    (hb : ∀ i j, j ≠ i → halfArc b i j ∈ Ioo 0 Real.pi)
    (hrow : ∀ i, (∑ j ∈ Finset.univ.erase i, m j * angularKernel α (halfArc a i j)) = 0) :
    angularEnergy α m a ≤ angularEnergy α m b ∧
      (angularEnergy α m a = angularEnergy α m b → ∀ i j, halfArc a i j = halfArc b i j) := by
  have hfull (i : Fin n) : (∑ j, m j * angularKernel α (halfArc a i j)) = 0 := by
    have h := hrow i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h
    simpa only [halfArc_self, angularKernel, Real.sin_zero, div_zero, mul_zero, sub_zero,
      Real.zero_rpow (by linarith : α + 1 ≠ 0)] using h

  apply cyclicCost_minimum (angularCost α) (fun t => -α * angularKernel α t) m a b hm ha hb
  · intro i j
    rw [kernel_reverse hα a i j]
    ring
  · intro i
    calc
      _ = -α * ∑ j, m j * angularKernel α (halfArc a i j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by rw [hfull,mul_zero]
  · exact angularCost_tangent_strict hα

end ACS12

end AngularEnergy

section AlternatingSquare

namespace ACS12
open Set CenteredCircle.AllN
set_option backward.isDefEq.respectTransparency false

theorem alternating_square_angles {p : ℝ} (hp : 0 < p) (m a : Fin 4 → ℝ)
    (hm : ∀ i, 0 < m i) (ha : StrictMono a) (ha₀ : ∀ i, 0 ≤ a i) (haU : ∀ i, a i < 2*Real.pi)
    (hRow : ∀ i, (∑ j ∈ Finset.univ.erase i, m j*angularKernel p (halfArc a i j))=0)
    (h02 : m 0=m 2) (h13 : m 1=m 3) :
    ∀ k, a k=a 0+(k.val:ℝ)*(Real.pi/2) := by
  let b (k : Fin 4) : ℝ := (k.val:ℝ)*(Real.pi/2)
  have hb : StrictMono b := by
    intro i j hij
    have hVal : i.val<j.val := hij
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hVal) (by positivity)
  have hb₀ (k : Fin 4) : 0 ≤ b k := by dsimp only [b]; positivity
  have hbU (k : Fin 4) : b k<2*Real.pi := by
    have hk : (k.val:ℝ)<4 := by exact_mod_cast k.isLt
    have h := mul_lt_mul_of_pos_right hk (show 0<Real.pi/2 by positivity)
    dsimp only [b]
    nlinarith only [h]
  have h01 : halfArc b 0 1=Real.pi/4 := by norm_num [b,halfArc,Fin.isValue,Fin.lt_def]; ring
  have h02A : halfArc b 0 2=Real.pi/2 := by norm_num [b,halfArc,Fin.isValue,Fin.lt_def]
  have h03 : halfArc b 0 3=3*Real.pi/4 := by norm_num [b,halfArc,Fin.isValue,Fin.lt_def]; ring
  have h12 : halfArc b 1 2=Real.pi/4 := by norm_num [b,halfArc,Fin.isValue,Fin.lt_def]; ring
  have h13A : halfArc b 1 3=Real.pi/2 := by norm_num [b,halfArc,Fin.isValue,Fin.lt_def]; ring
  have h23 : halfArc b 2 3=Real.pi/4 := by norm_num [b,halfArc,Fin.isValue,Fin.lt_def]; ring
  have hK₀ : angularKernel p 0=0 := by
    simp [angularKernel,Real.zero_rpow (show p+1≠0 by linarith only [hp])]
  have hK₂ : angularKernel p (Real.pi/2)=0 := by simp [angularKernel]
  have hK₃ : angularKernel p (3*Real.pi/4)=-angularKernel p (Real.pi/4) := by
    rw [show 3*Real.pi/4=Real.pi-Real.pi/4 by ring,angularKernel,Real.cos_pi_sub,Real.sin_pi_sub,neg_div]
    rfl
  have hRev (i j : Fin 4) :
      angularKernel p (halfArc b j i)=-angularKernel p (halfArc b i j) := by
    by_cases hij : i=j
    · subst j
      rw [halfArc_self,hK₀,neg_zero]
    · rw [halfArc_reverse b hij,angularKernel,Real.cos_pi_sub,Real.sin_pi_sub,neg_div]
      rfl
  have hSquare (i : Fin 4) : (∑ j, m j*angularKernel p (halfArc b i j))=0 := by
    rw [Fin.sum_univ_four]
    fin_cases i <;> dsimp only
    · change m 0*angularKernel p (halfArc b 0 0)+m 1*angularKernel p (halfArc b 0 1)+m 2*angularKernel p (halfArc b 0 2)+m 3*angularKernel p (halfArc b 0 3)=0
      rw [halfArc_self,h01,h02A,h03,hK₀,hK₂,hK₃,←h13]
      ring
    · change m 0*angularKernel p (halfArc b 1 0)+m 1*angularKernel p (halfArc b 1 1)+m 2*angularKernel p (halfArc b 1 2)+m 3*angularKernel p (halfArc b 1 3)=0
      rw [hRev 0 1,halfArc_self,h01,h12,h13A,hK₀,hK₂,←h02]
      ring
    · change m 0*angularKernel p (halfArc b 2 0)+m 1*angularKernel p (halfArc b 2 1)+m 2*angularKernel p (halfArc b 2 2)+m 3*angularKernel p (halfArc b 2 3)=0
      rw [hRev 0 2,hRev 1 2,halfArc_self,h02A,h12,h23,hK₀,hK₂,←h13]
      ring
    · change m 0*angularKernel p (halfArc b 3 0)+m 1*angularKernel p (halfArc b 3 1)+m 2*angularKernel p (halfArc b 3 2)+m 3*angularKernel p (halfArc b 3 3)=0
      rw [hRev 0 3,hRev 1 3,hRev 2 3,halfArc_self,h03,h13A,h23,hK₀,hK₂,hK₃,←h02]
      ring
  have hSquareErase (i : Fin 4) :
      (∑ j ∈ Finset.univ.erase i, m j*angularKernel p (halfArc b i j))=0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),hSquare,halfArc_self,hK₀,mul_zero,sub_zero]
  have hAB := angularEnergy_minimum hp m a b hm
    (fun i j h => halfArc_mem ha ha₀ haU h) (fun i j h => halfArc_mem hb hb₀ hbU h) hRow
  have hBA := angularEnergy_minimum hp m b a hm
    (fun i j h => halfArc_mem hb hb₀ hbU h) (fun i j h => halfArc_mem ha ha₀ haU h) hSquareErase
  have hArcs := hAB.2 (le_antisymm hAB.1 hBA.1)
  intro k
  have h := hArcs 0 k
  have hk : ¬k<(0:Fin 4) := by omega
  simp [halfArc,b,hk] at h
  nlinarith only [h]

end ACS12

end AlternatingSquare

section PhysicalAngularRows

namespace ACS12.Configuration
open Set
open CenteredCircle.AllN (unitRay)
variable {n : ℕ} {α : ℝ} (F : Configuration n α)

theorem weighted_radial_row (hα : 0 < α) (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (ha : StrictMono a) (ha0 : ∀ i, 0 ≤ a i) (ha2π : ∀ i, a i < 2 * Real.pi)
    (hphase : ∀ i, F.position (σ i) = F.center + (F.radius : ℂ) * unitRay (a i)) (i : Fin n) :
    (∑ j, F.mass (σ j) * angularCost α (halfArc a i j)) =
      (2 * F.radius) ^ α * (2 * F.coefficient * F.radius ^ 2) := by
  let g : Fin n → ℝ := fun j => F.mass j / ‖F.position j - F.position (σ i)‖ ^ α
  have hR := F.radius_pos
  have hterm (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      F.mass (σ j) * angularCost α (halfArc a i j) = (2 * F.radius) ^ α * g (σ j) := by
    have ht := halfArc_mem ha ha0 ha2π (Finset.mem_erase.mp hj).1
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    dsimp only [g]
    rw [F.chord_eq_halfArc a σ hphase ht, angularCost, Real.mul_rpow (by positivity) hs.le]
    field_simp [(Real.rpow_pos_of_pos (show 0 < 2 * F.radius by positivity) α).ne']
  have hsum : (∑ j ∈ Finset.univ.erase i, g (σ j)) = ∑ j ∈ Finset.univ.erase (σ i), g j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Equiv.sum_comp σ g,
      Finset.sum_erase_eq_sub (Finset.mem_univ (σ i))]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), halfArc_self, angularCost, Real.sin_zero,
    Real.zero_rpow hα.ne', div_zero, mul_zero, add_zero, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum]
  exact congrArg (fun x => (2 * F.radius) ^ α * x) (F.radial_row (σ i))

end ACS12.Configuration

end PhysicalAngularRows

section MassExchange

namespace ACS12
open Set

theorem mass_exchange_eq {n : ℕ} (K : Fin n → Fin n → ℝ) (m : Fin n → ℝ) {C : ℝ}
    {i j : Fin n} (hij : i ≠ j)
    (hSym : ∀ k l, K k l = K l k) (hSelf : ∀ k, K k k = 0)
    (hRow : ∀ k, (∑ l, m l * K k l) = C) :
    let m' := m ∘ Equiv.swap i j
    (∑ k, ∑ l, m' k * m' l * K k l) - (∑ k, ∑ l, m k * m l * K k l) =
      -2 * (m i - m j) ^ 2 * K i j := by
  classical
  let m' := m ∘ Equiv.swap i j
  let d := m j - m i
  let δ (k : Fin n) := d * ((if k = i then 1 else 0) - (if k = j then 1 else 0))
  have hΔ (k : Fin n) : m' k = m k + δ k := by
    by_cases hi : k = i
    · subst k
      simp only [m',Function.comp_apply,Equiv.swap_apply_left,δ,if_true,if_neg hij,sub_zero,mul_one,d]
      ring
    by_cases hj : k = j
    · subst k
      simp only [m',Function.comp_apply,Equiv.swap_apply_right,δ,if_true,if_neg (Ne.symm hij),
        zero_sub,mul_neg,mul_one,d]
      ring
    · simp only [m',Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj,δ,if_neg hi,if_neg hj,sub_self,mul_zero,add_zero]
  have hD (f : Fin n → ℝ) : (∑ k, δ k * f k) = d * (f i - f j) := by
    simp only [δ,mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hL (k : Fin n) : (∑ l, δ k * m l * K k l) = δ k * C := by
    simp only [mul_assoc,← Finset.mul_sum,hRow]
  have hLsum : (∑ k, ∑ l, δ k * m l * K k l) = 0 := by
    simp only [hL]
    rw [hD (fun _ => C),sub_self,mul_zero]
  have hRsum : (∑ k, ∑ l, m k * δ l * K k l) = 0 := by
    rw [Finset.sum_comm]
    have hE : (∑ k, ∑ l, m l * δ k * K l k) = ∑ k, ∑ l, δ k * m l * K k l := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [hSym l k,mul_comm (m l)]
    rwa [hE]
  have hQ (k : Fin n) : (∑ l, δ k * δ l * K k l) = δ k * (d * (K k i - K k j)) := by
    simp only [mul_assoc,← Finset.mul_sum,hD (K k)]
  have hQsum : (∑ k, ∑ l, δ k * δ l * K k l) = -2 * (m i - m j) ^ 2 * K i j := by
    simp only [hQ]
    rw [hD (fun k => d * (K k i - K k j)),hSelf i,hSelf j,hSym j i]
    dsimp only [d]
    ring
  have hPair (k l : Fin n) : m' k * m' l * K k l = m k * m l * K k l +
      δ k * m l * K k l + m k * δ l * K k l + δ k * δ l * K k l := by
    rw [hΔ k,hΔ l]
    ring
  change (∑ k, ∑ l, m' k * m' l * K k l) - _ = _
  simp only [hPair,Finset.sum_add_distrib,hLsum,hRsum,hQsum,add_zero]
  ring

theorem cyclicCost_swap_invariant {n : ℕ} (K : ℝ → ℝ) (m a b : Fin n → ℝ) (i j : Fin n)
    (hArc : ∀ k l, K (halfArc b k l) = K (halfArc a (Equiv.swap i j k) (Equiv.swap i j l))) :
    cyclicCostEnergy K m b = cyclicCostEnergy K (m ∘ Equiv.swap i j) a := by
  classical
  let τ := Equiv.swap i j
  let m' := m ∘ τ
  have hM (k : Fin n) : m' (τ k) = m k := by simp [m',τ]
  unfold cyclicCostEnergy
  have hInner (k : Fin n) : (∑ l, m k * m l * K (halfArc b k l)) =
      ∑ l, m' (τ k) * m' l * K (halfArc a (τ k) l) := by
    calc
      _ = ∑ l, m' (τ k) * m' (τ l) * K (halfArc a (τ k) (τ l)) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hArc,hM k,hM l]
      _ = _ := Equiv.sum_comp τ (fun l => m' (τ k) * m' l * K (halfArc a (τ k) l))
  simp only [hInner]
  exact Equiv.sum_comp τ (fun k => ∑ l, m' k * m' l * K (halfArc a k l))

theorem angularCost_self {p : ℝ} (hp : 0 < p) : angularCost p 0=0 := by
  simp [angularCost,Real.zero_rpow hp.ne']

theorem angularCost_symmetric {n : ℕ} (p : ℝ) (a : Fin n → ℝ) (i j : Fin n) :
    angularCost p (halfArc a i j)=angularCost p (halfArc a j i) := by
  by_cases h : i=j
  · subst j; rfl
  · rw [halfArc_reverse a h]
    simp only [angularCost,Real.sin_pi_sub]

end ACS12

end MassExchange

section FourSiteExchange

namespace ACS12.Configuration

open Set CenteredCircle.AllN

private theorem reflected_cost {n : ℕ} {p c : ℝ} {a b : Fin n → ℝ}
    {τ : Equiv.Perm (Fin n)} (ha : StrictMono a) (ha₀ : ∀ k, 0 ≤ a k) (haU : ∀ k, a k < 2 * Real.pi)
    (hb : StrictMono b) (hb₀ : ∀ k, 0 ≤ b k) (hbU : ∀ k, b k < 2 * Real.pi)
    (hR : ∀ k, unitRay (b k) = unitRay (c - a (τ k))) (k l : Fin n) :
    angularCost p (halfArc b k l) = angularCost p (halfArc a (τ k) (τ l)) := by
  by_cases h : l = k
  · simp only [h,halfArc_self]
  have h₁ := halfArc_mem ha ha₀ haU (τ.injective.ne h)
  have h₂ := halfArc_mem hb hb₀ hbU h
  have hPhase : unitRay (2 * halfArc b k l) = unitRay (-(2 * halfArc a (τ k) (τ l))) := by
    rw [halfArc_phase,unitRay_neg_congr (halfArc_phase a (τ k) (τ l)),
      sub_eq_add_neg (b l),unitRay_add,hR l,unitRay_neg_congr (hR k),← unitRay_add]
    congr 1
    ring
  have hNorm := congrArg (fun z : ℂ => ‖z - 1‖) hPhase
  rw [unitRay_neg_chord,unitRay_chord,unitRay_chord,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi h₂.1 h₂.2),
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi h₁.1 h₁.2)] at hNorm
  unfold angularCost
  rw [(mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hNorm)]

private theorem reflected_exchange {n : ℕ} {p c : ℝ} (F : Configuration n p)
    (hp : 0 < p) (σ : Equiv.Perm (Fin n)) {a b : Fin n → ℝ}
    (ha : StrictMono a) (ha₀ : ∀ k, 0 ≤ a k) (haU : ∀ k, a k < 2 * Real.pi)
    (hphase : ∀ k, F.position (σ k) = F.center + (F.radius : ℂ) * unitRay (a k))
    (hb : StrictMono b) (hb₀ : ∀ k, 0 ≤ b k) (hbU : ∀ k, b k < 2 * Real.pi)
    {i j : Fin n} (hij : i ≠ j)
    (hR : ∀ k, unitRay (b k) = unitRay (c - a (Equiv.swap i j k))) :
    F.mass (σ i) = F.mass (σ j) := by
  let m := F.mass ∘ σ
  let K (k l : Fin n) := angularCost p (halfArc a k l)
  let E := cyclicCostEnergy (angularCost p) m
  have hMin := (angularEnergy_minimum hp m a b (fun k => F.mass_pos (σ k))
    (fun k l h => halfArc_mem ha ha₀ haU h) (fun k l h => halfArc_mem hb hb₀ hbU h)
    (F.weighted_angular_row a σ ha ha₀ haU hphase)).1
  have hRrow := F.weighted_radial_row hp a σ ha ha₀ haU hphase
  have hE := mass_exchange_eq K m hij (angularCost_symmetric p a)
    (fun k => by dsimp only [K]; rw [halfArc_self,angularCost_self hp]) hRrow
  dsimp only at hE
  have hSwap := cyclicCost_swap_invariant (angularCost p) m a b i j
    (reflected_cost ha ha₀ haU hb hb₀ hbU hR)
  change E a ≤ E b at hMin
  have hEq : E b - E a = -2 * (m i - m j) ^ 2 * K i j := by
    dsimp only [E] at *
    rw [hSwap]
    exact hE
  have hK : 0 < K i j := by
    have h := halfArc_mem ha ha₀ haU hij.symm
    have hs := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
    dsimp only [K,angularCost]
    positivity
  have hMass : m i = m j := by
    by_contra h
    have hNeg : -2 * (m i - m j) ^ 2 * K i j < 0 := by
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) hK
    linarith only [hMin,hEq,hNeg]
  exact hMass

private noncomputable def reflected02 (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, a 2 - a 1, a 2 - a 0, a 2 - a 3 + 2 * Real.pi]

private noncomputable def reflected13 (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, a 0 - a 3 + 2 * Real.pi, a 0 - a 2 + 2 * Real.pi, a 0 - a 1 + 2 * Real.pi]

private theorem reflected02_ray (a : Fin 4 → ℝ) (k : Fin 4) :
    unitRay (reflected02 a k) = unitRay (a 2 - a (Equiv.swap 0 2 k)) := by
  fin_cases k <;>
    norm_num [reflected02,Equiv.swap_apply_def,Fin.isValue,Fin.ext_iff,unitRay_periodic]

private theorem reflected13_ray (a : Fin 4 → ℝ) (k : Fin 4) :
    unitRay (reflected13 a k) = unitRay (a 0 - a (Equiv.swap 1 3 k)) := by
  fin_cases k <;>
    norm_num [reflected13,Equiv.swap_apply_def,Fin.isValue,Fin.ext_iff,unitRay_periodic]

private theorem reflected_sorted {a : Fin 4 → ℝ} (ha : StrictMono a)
    (ha₀ : 0 ≤ a 0) (ha₃ : a 3 < 2 * Real.pi) :
    (StrictMono (reflected02 a) ∧ (∀ k, 0 ≤ reflected02 a k) ∧ (∀ k, reflected02 a k < 2 * Real.pi)) ∧
      (StrictMono (reflected13 a) ∧ (∀ k, 0 ≤ reflected13 a k) ∧ (∀ k, reflected13 a k < 2 * Real.pi)) := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have hp := Real.pi_pos
  constructor <;> refine ⟨?_,?_,?_⟩
  · intro k l h
    fin_cases k <;> fin_cases l <;> (try contradiction) <;>
      norm_num [reflected02,Fin.isValue] at * <;> linarith only [h01,h12,h23,ha₀,ha₃,hp]
  · intro k
    fin_cases k <;> norm_num [reflected02,Fin.isValue] <;> linarith only [h01,h12,h23,ha₀,ha₃,hp]
  · intro k
    fin_cases k <;> norm_num [reflected02,Fin.isValue] <;> linarith only [h01,h12,h23,ha₀,ha₃,hp]
  · intro k l h
    fin_cases k <;> fin_cases l <;> (try contradiction) <;>
      norm_num [reflected13,Fin.isValue] at * <;> linarith only [h01,h12,h23,ha₀,ha₃,hp]
  · intro k
    fin_cases k <;> norm_num [reflected13,Fin.isValue] <;> linarith only [h01,h12,h23,ha₀,ha₃,hp]
  · intro k
    fin_cases k <;> norm_num [reflected13,Fin.isValue] <;> linarith only [h01,h12,h23,ha₀,ha₃,hp]

theorem four_sites_regular {p : ℝ} (F : Configuration 4 p) (hp : 0 < p) : IsEqualMassRegular F := by
  let σ := Tuple.sort F.phase
  let a := F.phase ∘ σ
  let m := F.mass ∘ σ
  have ha : StrictMono a := (Tuple.monotone_sort F.phase).strictMono_of_injective
    (F.phase_injective.comp σ.injective)
  have ha₀ (k : Fin 4) : 0 ≤ a k := (positiveAngle_range _).1
  have haU (k : Fin 4) : a k < 2 * Real.pi := (positiveAngle_range _).2
  have hphase (k : Fin 4) : F.position (σ k) = F.center + (F.radius : ℂ) * unitRay (a k) :=
    F.phase_eq (σ k)
  obtain ⟨⟨hb₀,hb₁,hb₂⟩,⟨hc₀,hc₁,hc₂⟩⟩ := reflected_sorted ha (ha₀ 0) (haU 3)
  have hM02 := F.reflected_exchange hp σ ha ha₀ haU hphase hb₀ hb₁ hb₂
    (by decide : (0 : Fin 4) ≠ 2) (reflected02_ray a)
  have hM13 := F.reflected_exchange hp σ ha ha₀ haU hphase hc₀ hc₁ hc₂
    (by decide : (1 : Fin 4) ≠ 3) (reflected13_ray a)
  change m 0 = m 2 at hM02
  change m 1 = m 3 at hM13
  have hSq := alternating_square_angles hp m a (fun k => F.mass_pos (σ k))
    ha ha₀ haU (F.weighted_angular_row a σ ha ha₀ haU hphase) hM02 hM13
  have hRow := F.weighted_radial_row hp a σ ha ha₀ haU hphase
  have hRow01 := (hRow 0).trans (hRow 1).symm
  change (∑ j, m j * angularCost p (halfArc a 0 j)) =
    ∑ j, m j * angularCost p (halfArc a 1 j) at hRow01
  rw [Fin.sum_univ_four,Fin.sum_univ_four] at hRow01
  have hCost : angularCost p (Real.pi / 2) = 1 := by simp [angularCost]
  have hRev : angularCost p (3 * Real.pi / 4) = angularCost p (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,angularCost,Real.sin_pi_sub]
    rfl
  have hSelf : angularCost p 0 = 0 := by simp [angularCost,Real.zero_rpow hp.ne']
  have hArc (i j : Fin 4) : halfArc a i j =
      ((j.val : ℝ) * (Real.pi / 2) - (i.val : ℝ) * (Real.pi / 2) + if j < i then 2 * Real.pi else 0) / 2 := by
    unfold halfArc
    rw [hSq i,hSq j]
    ring
  have hA₀₁ : halfArc a 0 1 = Real.pi / 4 := by rw [hArc]; norm_num [Fin.lt_def]; ring
  have hA₀₂ : halfArc a 0 2 = Real.pi / 2 := by rw [hArc]; norm_num [Fin.lt_def]
  have hA₀₃ : halfArc a 0 3 = 3 * Real.pi / 4 := by rw [hArc]; norm_num [Fin.lt_def]; ring
  have hA₁₀ : halfArc a 1 0 = 3 * Real.pi / 4 := by rw [hArc]; norm_num [Fin.lt_def]; ring
  have hA₁₂ : halfArc a 1 2 = Real.pi / 4 := by rw [hArc]; norm_num [Fin.lt_def]; ring
  have hA₁₃ : halfArc a 1 3 = Real.pi / 2 := by rw [hArc]; norm_num [Fin.lt_def]; ring
  rw [halfArc_self,halfArc_self,hSelf,hA₀₁,hA₀₂,hA₀₃,hA₁₀,hA₁₂,hA₁₃,hCost,hRev,
    ← hM02,← hM13] at hRow01
  have hK : 1 < angularCost p (Real.pi / 4) := by
    have hSin₀ := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 4 by positivity)
      (show Real.pi / 4 < Real.pi by linarith only [Real.pi_pos])
    have hSin₁ : Real.sin (Real.pi / 4) < 1 := by
      rw [Real.sin_pi_div_four,div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      simpa using (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num : (2 : ℝ) < 2 ^ 2)
    have hPow := Real.rpow_lt_rpow hSin₀.le hSin₁ hp
    rw [Real.one_rpow] at hPow
    unfold angularCost
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hSin₀ _)).mpr (by simpa only [one_mul] using hPow)
  have hM01 : m 0 = m 1 := by
    have hE : (m 0 - m 1) * (2 * angularCost p (Real.pi / 4) - 1) = 0 := by
      linarith only [hRow01]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hE).resolve_right (by linarith only [hK]))
  apply F.equal_mass_regular (by decide) hp.le (F.mass_pos (σ 0))
  intro k
  obtain ⟨j,rfl⟩ := σ.surjective k
  change m j = m 0
  fin_cases j
  · rfl
  · exact hM01.symm
  · exact hM02.symm
  · exact hM13.symm.trans hM01.symm

end ACS12.Configuration

end FourSiteExchange
