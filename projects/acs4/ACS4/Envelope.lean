import ACS4.Jacobi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace ACS4

/-- The argument of `exp(i theta)-alpha` on its positive-real-part chart. -/
def angleEnvelope (α θ : ℝ) : ℝ := Real.arctan (Real.sin θ / (Real.cos θ-α))

theorem envelope_denominator_pos {α θ : ℝ} (ha : α ≤ 1/4)
    (ht : θ ∈ Set.Icc 0 (Real.pi/3)) : 0 < Real.cos θ-α := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi ht.1
    (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) ht.2
  rw [Real.cos_pi_div_three] at h
  linarith

theorem angleSlope_hasDerivAt (α θ : ℝ) (hd : Real.cos θ-α ≠ 0) :
    HasDerivAt (fun x => Real.sin x/(Real.cos x-α))
      ((1-α*Real.cos θ)/(Real.cos θ-α)^2) θ := by
  have h := (Real.hasDerivAt_sin θ).div ((Real.hasDerivAt_cos θ).sub_const α) hd
  convert h using 1
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem angleEnvelope_hasDerivAt (α θ : ℝ) (hd : Real.cos θ-α ≠ 0) :
    HasDerivAt (angleEnvelope α)
      ((1/(1+(Real.sin θ/(Real.cos θ-α))^2))*
        ((1-α*Real.cos θ)/(Real.cos θ-α)^2)) θ :=
  (Real.hasDerivAt_arctan _).comp θ (angleSlope_hasDerivAt α θ hd)

theorem angleEnvelope_deriv_pos {α θ : ℝ} (ha : 0 ≤ α) (ha1 : α < 1)
    (hd : Real.cos θ-α ≠ 0) : 0 < deriv (angleEnvelope α) θ := by
  rw [(angleEnvelope_hasDerivAt α θ hd).deriv]
  have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) ha
  have hn : 0 < 1-α*Real.cos θ := by linarith
  exact mul_pos (by positivity) (div_pos hn (sq_pos_of_ne_zero hd))

theorem angleEnvelope_strictMonoOn {α : ℝ} (ha : 0 ≤ α) (ha4 : α ≤ 1/4) :
    StrictMonoOn (angleEnvelope α) (Set.Icc 0 (Real.pi/3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro θ ht
    exact (angleEnvelope_hasDerivAt α θ (ne_of_gt (envelope_denominator_pos ha4 ht))).continuousAt.continuousWithinAt
  · intro θ ht
    exact angleEnvelope_deriv_pos ha (by linarith) (ne_of_gt (envelope_denominator_pos ha4 (interior_subset ht)))

theorem angleEnvelope_parameter_mono {α β θ : ℝ} (hab : α ≤ β)
    (hs : 0 ≤ Real.sin θ) (hd : 0 < Real.cos θ-β) :
    angleEnvelope α θ ≤ angleEnvelope β θ := by
  apply Real.arctan_mono
  exact div_le_div_of_nonneg_left hs hd (by linarith)

theorem angleEnvelope_zero (α : ℝ) : angleEnvelope α 0 = 0 := by
  simp [angleEnvelope]

/-- At equal radius the old envelope recovers the same physical angle cutoff,
so the envelope for the newly nearest pair can be used. -/
theorem angleEnvelope_transfer {α β θ η : ℝ}
    (ha : 0 ≤ α) (ha4 : α ≤ 1/4) (hb : 0 ≤ β) (hb4 : β ≤ 1/4)
    (ht : θ ∈ Set.Icc 0 (Real.pi/3)) (he : η ∈ Set.Icc 0 (Real.pi/3))
    (h : angleEnvelope α θ ≤ angleEnvelope α η) :
    angleEnvelope β θ ≤ angleEnvelope β η := by
  have hθ : θ ≤ η := by
    by_contra hn
    have hh := angleEnvelope_strictMonoOn ha ha4 he ht (lt_of_not_ge hn)
    linarith
  exact (angleEnvelope_strictMonoOn hb hb4).monotoneOn ht he hθ

theorem angleEnvelope_zero_parameter {θ : ℝ} (ht : θ ∈ Set.Icc 0 (Real.pi/3)) :
    angleEnvelope 0 θ = θ := by
  simp only [angleEnvelope, sub_zero, ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])

theorem physical_angle_le_envelope {α θ : ℝ} (ha : 0 ≤ α) (ha4 : α ≤ 1/4)
    (ht : θ ∈ Set.Icc 0 (Real.pi/3)) : θ ≤ angleEnvelope α θ := by
  calc
    θ = angleEnvelope 0 θ := (angleEnvelope_zero_parameter ht).symm
    _ ≤ angleEnvelope α θ := angleEnvelope_parameter_mono ha
      (Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
      (envelope_denominator_pos ha4 ht)

/-- The launch envelope is separated from the force-sign boundary by a
uniform margin, for every permitted mass ratio. -/
theorem launch_envelope_lt_pi_div_four {α : ℝ} (ha4 : α ≤ 1/4) :
    angleEnvelope α (Real.pi/12) < Real.pi/4 := by
  have hc6 : 3/4 < Real.cos (Real.pi/6) := by
    have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi/6)
      (show Real.pi/6 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.pi_pos])
    nlinarith [Real.sq_cos_pi_div_six]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi/12 by positivity)
    (show Real.pi/6 ≤ Real.pi by linarith [Real.pi_pos])
    (show Real.pi/12 ≤ Real.pi/6 by linarith [Real.pi_pos])
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi/12 by linarith [Real.pi_pos])
    (show Real.pi/6 ≤ Real.pi/2 by linarith [Real.pi_pos])
    (show Real.pi/12 ≤ Real.pi/6 by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_six] at hs
  have hd : 0 < Real.cos (Real.pi/12)-α := by linarith
  rw [angleEnvelope, ← Real.arctan_one, Real.arctan_lt_arctan_iff]
  apply (div_lt_iff₀ hd).mpr
  linarith

theorem launch_envelope_lt_pi_div_three {α : ℝ} (ha4 : α ≤ 1/4) :
    angleEnvelope α (Real.pi/12) < Real.pi/3 := by
  have h := launch_envelope_lt_pi_div_four ha4
  linarith [Real.pi_pos]

theorem jacobi_ratio_polar (α r s θ : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    (r*s*Real.sin θ)/(r*s*Real.cos θ-α*r^2) =
      Real.sin θ/(Real.cos θ-α*r/s) := by
  have heq : r*s*Real.cos θ-α*r^2 = (r*s)*(Real.cos θ-α*r/s) := by
    field_simp
  rw [heq, mul_div_mul_left _ _ (mul_ne_zero hr hs)]

/-- Cartesian data determine the same envelope used in the angle proof. -/
theorem jacobi_angle_eq_envelope (α r s θ : ℝ) (u v : Plane)
    (hr : r ≠ 0) (hs : s ≠ 0)
    (hu : squareLength u = r^2)
    (hd : dot u v = r*s*Real.cos θ)
    (hc : -cross u v = r*s*Real.sin θ) :
    Real.arctan (-cross u v/(dot u v-α*squareLength u)) = angleEnvelope (α*r/s) θ := by
  rw [hc, hd, hu, jacobi_ratio_polar α r s θ hr hs]
  rfl

theorem nearest_envelope_dot_guard {α r s θ : ℝ}
    (ha : 0 ≤ α) (ha4 : α ≤ 1/4) (hr : 0 < r) (hrs : r ≤ s)
    (ht : θ ∈ Set.Icc 0 (Real.pi/3))
    (hbound : angleEnvelope (α*r/s) θ ≤ angleEnvelope α (Real.pi/12)) :
    r^2 < 2*(r*s*Real.cos θ) := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have hb0 : 0 ≤ α*r/s := by positivity
  have hba : α*r/s ≤ α := (div_le_iff₀ hs).mpr (mul_le_mul_of_nonneg_left hrs ha)
  have hbt : α*r/s ≤ 1/4 := hba.trans ha4
  have hθ := (physical_angle_le_envelope hb0 hbt ht).trans hbound
  have hsmall : θ < Real.pi/3 := hθ.trans_lt (launch_envelope_lt_pi_div_three ha4)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1
    (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) hsmall
  rw [Real.cos_pi_div_three] at hcos
  have hprod : r^2 ≤ r*s := by nlinarith [mul_le_mul_of_nonneg_left hrs hr.le]
  have hstrict := mul_pos (mul_pos hr hs) (show 0 < 2*Real.cos θ-1 by linarith)
  nlinarith

theorem nearest_envelope_distance_guard {α θ : ℝ} (u v : ℂ)
    (ha : 0 ≤ α) (ha4 : α ≤ 1/4) (hu : u ≠ 0) (hn : ‖u‖ ≤ ‖v‖)
    (ht : θ ∈ Set.Icc 0 (Real.pi/3))
    (hd : dot (components u) (components v) = ‖u‖*‖v‖*Real.cos θ)
    (hc : -cross (components u) (components v) = ‖u‖*‖v‖*Real.sin θ)
    (hbound : Real.arctan (-cross (components u) (components v) /
      (dot (components u) (components v)-α*‖u‖^2)) ≤ angleEnvelope α (Real.pi/12)) :
    ‖v-u‖ < ‖v‖ := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : 0 < ‖v‖ := hr.trans_le hn
  have heq := jacobi_angle_eq_envelope α ‖u‖ ‖v‖ θ (components u) (components v)
    hr.ne' hs.ne' (squareLength_components u) hd hc
  rw [squareLength_components] at heq
  rw [heq] at hbound
  apply distance_lt_of_dot_guard
  rw [hd]
  exact nearest_envelope_dot_guard ha ha4 hr hn ht hbound

end ACS4
