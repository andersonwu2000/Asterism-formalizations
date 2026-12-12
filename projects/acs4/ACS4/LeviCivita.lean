import ACS4.Jacobi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace ACS4
open Filter Topology

/-- The perturbing acceleration F includes any spatial scaling factor.
This vector field is polynomial in the regularized state, including Z=0. -/
def lcAcceleration (Z : ℂ) (h : ℝ) (F : ℂ) : ℂ :=
  (h/2) • Z + (‖Z‖^2/2) • (star Z * F)

def lcEnergyRate (Z W F : ℂ) : ℝ := 2 * (star (Z*W) * F).re

theorem lc_constraint_rate (Z W F : ℂ) (h : ℝ) :
    4 * dot (components W) (components (lcAcceleration Z h F)) -
      lcEnergyRate Z W F * ‖Z‖^2 - 2*h*dot (components Z) (components W) = 0 := by
  simp only [lcAcceleration, lcEnergyRate, ← squareLength_components, dot, components,
    squareLength, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    smul_eq_mul]
  ring

/-- The regularized energy constraint has zero derivative along the full
perturbed equations, rather than only along the unperturbed Kepler orbit. -/
theorem lc_constraint_hasDerivAt (Z W : ℝ → ℂ) (h : ℝ → ℝ) (μ : ℝ)
    (t : ℝ) (F : ℂ)
    (hZ : HasDerivAt Z (W t) t)
    (hW : HasDerivAt W (lcAcceleration (Z t) (h t) F) t)
    (hh : HasDerivAt h (lcEnergyRate (Z t) (W t) F) t) :
    HasDerivAt (fun s => 2*‖W s‖^2-μ-h s*‖Z s‖^2) 0 t := by
  have hd := (((norm_sq_hasDerivAt W _ t hW).const_mul 2).sub_const μ).sub
    (hh.mul (norm_sq_hasDerivAt Z _ t hZ))
  convert hd using 1
  have hr := lc_constraint_rate (Z t) (W t) F (h t)
  nlinarith

/-- Numerator of the physical acceleration after X=Z^2 and ds/dλ=|Z|^2.
No division is used in this identity, so the algebra also holds at Z=0. -/
theorem lc_acceleration_numerator (Z W F : ℂ) (h μ : ℝ)
    (hc : 2*‖W‖^2-μ = h*‖Z‖^2) :
    ‖Z‖^2 • (2*W^2+2*Z*lcAcceleration Z h F) -
      (4*dot (components Z) (components W)) • (Z*W) =
      (-μ) • Z^2 + (‖Z‖^2)^3 • F := by
  rw [← squareLength_components Z, ← squareLength_components W] at hc
  simp only [squareLength, components] at hc
  simp only [lcAcceleration, ← squareLength_components]
  apply Complex.ext <;>
    simp only [dot, components, squareLength,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      pow_two,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
  · norm_num
    linear_combination -(Z.re^2-Z.im^2)*hc
  · norm_num
    linear_combination -(2*Z.re*Z.im)*hc

theorem real_div_complex_hasDerivAt (r : ℝ → ℝ) (x : ℝ → ℂ)
    (dr : ℝ) (dx : ℂ) (t : ℝ) (hr : HasDerivAt r dr t)
    (hx : HasDerivAt x dx t) (hne : r t ≠ 0) :
    HasDerivAt (fun s => (r s)⁻¹ • x s)
      ((r t ^ 2)⁻¹ • ((r t) • dx-dr • x t)) t := by
  convert (hr.inv hne).smul hx using 1
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Pi.inv_apply]
  all_goals field_simp; ring

/-- On the ordinary part of the regularized chart, the derivative of the
physical velocity is exactly the regularized Newton acceleration numerator.
The later time-change step divides this derivative by |Z|^2. -/
theorem lc_velocity_hasDerivAt (Z W : ℝ → ℂ) (h μ : ℝ) (t : ℝ) (F : ℂ)
    (hZ : HasDerivAt Z (W t) t)
    (hW : HasDerivAt W (lcAcceleration (Z t) h F) t)
    (hne : Z t ≠ 0) (hc : 2*‖W t‖^2-μ = h*‖Z t‖^2) :
    HasDerivAt (fun s => (‖Z s‖^2)⁻¹ • (2*Z s*W s))
      (((‖Z t‖^2)^2)⁻¹ • ((-μ) • (Z t)^2+(‖Z t‖^2)^3 • F)) t := by
  have hr := norm_sq_hasDerivAt Z _ t hZ
  have hx := (hZ.mul hW).const_mul (2 : ℂ)
  have hd := real_div_complex_hasDerivAt (fun s => ‖Z s‖^2)
    (fun s => 2*(Z s*W s)) _ _ t hr hx (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  have hid := lc_acceleration_numerator (Z t) (W t) F h μ hc
  have hnum : ‖Z t‖^2 • (2*(W t*W t+Z t*lcAcceleration (Z t) h F)) -
      (2*dot (components (Z t)) (components (W t))) • (2*(Z t*W t)) =
      (-μ) • (Z t)^2+(‖Z t‖^2)^3 • F := by
    convert hid using 1 <;> apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, pow_two, Complex.mul_re, Complex.mul_im] <;>
      norm_num <;> ring
  rw [hnum] at hd
  simpa only [mul_assoc] using hd

/-- An initial energy constraint propagates across the entire regularized
interval, including collision points. -/
theorem lc_constraint_preserved (Z W F : ℝ → ℂ) (h : ℝ → ℝ) (μ : ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hZ : ∀ t ∈ Set.Icc a b, HasDerivAt Z (W t) t)
    (hW : ∀ t ∈ Set.Icc a b, HasDerivAt W (lcAcceleration (Z t) (h t) (F t)) t)
    (hh : ∀ t ∈ Set.Icc a b, HasDerivAt h (lcEnergyRate (Z t) (W t) (F t)) t)
    (hinit : 2*‖W a‖^2-μ = h a*‖Z a‖^2) :
    ∀ t ∈ Set.Icc a b, 2*‖W t‖^2-μ = h t*‖Z t‖^2 := by
  intro t ht
  have hd : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun r => 2*‖W r‖^2-μ-h r*‖Z r‖^2) 0 (Set.Icc a b) s := by
    intro s hs
    exact (lc_constraint_hasDerivAt Z W h μ s (F s) (hZ s hs) (hW s hs) (hh s hs)).hasDerivWithinAt
  have hbnd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun s hs => (le_refl ‖(0 : ℝ)‖)) (show a ∈ Set.Icc a b from ⟨le_rfl,hab⟩) ht
  simp only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hbnd
  linarith

theorem lc_collision_speed (Z W : ℂ) (h μ : ℝ) (hμ : 0 < μ)
    (hc : 2*‖W‖^2-μ = h*‖Z‖^2) (hcollision : Z = 0) :
    ‖W‖^2 = μ/2 ∧ W ≠ 0 := by
  rw [hcollision] at hc
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hc
  constructor
  · linarith
  · intro hw
    rw [hw, norm_zero] at hc
    norm_num at hc
    linarith

theorem lc_angular_numerator (Z W : ℂ) :
    cross (components (Z^2)) (components (2*Z*W)) =
      2*‖Z‖^2*cross (components Z) (components W) := by
  rw [← squareLength_components]
  simp only [cross, components, squareLength, pow_two, Complex.mul_re, Complex.mul_im]
  norm_num
  ring

/-- Angular momentum in the physical clock, with the clock factor cancelled
only on the ordinary part Z≠0. -/
theorem lc_angular_momentum (Z W : ℂ) (hZ : Z ≠ 0) :
    cross (components (Z^2)) (components ((‖Z‖^2)⁻¹ • (2*Z*W))) =
      2*cross (components Z) (components W) := by
  have hscale : cross (components (Z^2)) (components ((‖Z‖^2)⁻¹ • (2*Z*W))) =
      (‖Z‖^2)⁻¹ * cross (components (Z^2)) (components (2*Z*W)) := by
    simp only [cross, components, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hscale, lc_angular_numerator]
  field_simp

/-- A simple imaginary-coordinate zero away from Z=0 is a transverse
alignment of X=Z² with the positive real exterior ray. -/
theorem lc_square_alignment_hasDerivAt (Z : ℝ → ℂ) (W : ℂ) (t : ℝ)
    (hZ : HasDerivAt Z W t) (him : (Z t).im = 0) :
    HasDerivAt (fun s => (Z s ^ 2).im) (2*(Z t).re*W.im) t := by
  have hprod := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hZ.mul hZ)
  convert hprod using 1
  · funext s
    simp only [pow_two, Function.comp_apply, Complex.imCLM_apply, Pi.mul_apply]
  · simp only [Complex.imCLM_apply, Complex.mul_im, Complex.add_im, him, mul_zero, zero_mul,
      add_zero, zero_add]
    ring

theorem lc_square_alignment_transverse (Z : ℝ → ℂ) (W : ℂ) (t : ℝ)
    (hZ : HasDerivAt Z W t) (him : (Z t).im = 0)
    (hre : (Z t).re ≠ 0) (hW : W.im ≠ 0) :
    (Z t ^ 2).im = 0 ∧ deriv (fun s => (Z s ^ 2).im) t ≠ 0 := by
  constructor
  · simp [pow_two, Complex.mul_im, him]
  · rw [(lc_square_alignment_hasDerivAt Z W t hZ him).deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hre) hW

/-- The LC clock admits a genuine differentiable local inverse at every
ordinary point. Its derivative is derived, not postulated. -/
theorem lc_clock_local_inverse (Z : ℝ → ℂ) (T : ℝ → ℝ) (s : ℝ)
    (hZ : ContinuousAt Z s) (hne : Z s ≠ 0)
    (hT : ∀ᶠ r in 𝓝 s, HasDerivAt T (‖Z r‖^2) r) :
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      HasDerivAt τ (‖Z s‖^2)⁻¹ (T s) ∧
      (∀ᶠ r in 𝓝 s, τ (T r) = r) ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) := by
  have hs := hasStrictDerivAt_of_hasDerivAt_of_continuousAt hT (hZ.norm.pow 2)
  have hn : ‖Z s‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  refine ⟨hs.localInverse T _ s hn, ?_, (hs.to_localInverse hn).hasDerivAt,
    hs.eventually_left_inverse hn, hs.eventually_right_inverse hn⟩
  exact (hs.eventually_left_inverse hn).self_of_nhds

theorem lc_acceleration_clock_cancellation (X F : ℂ) (R μ : ℝ) (hR : R ≠ 0) :
    R⁻¹ • ((R^2)⁻¹ • ((-μ) • X + R^3 • F)) = (-μ/R^3) • X+F := by
  apply Complex.ext <;>
    simp only [Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
      smul_eq_mul] <;> field_simp <;> ring

/-- Reparametrizing the regularized chart by its local inverse clock gives
both physical equations: position derivative equals physical velocity, and
velocity derivative is the perturbed Kepler acceleration. -/
theorem lc_physical_equations (Z W : ℝ → ℂ) (T : ℝ → ℝ) (s h μ : ℝ) (F : ℂ)
    (hZ : HasDerivAt Z (W s) s)
    (hW : HasDerivAt W (lcAcceleration (Z s) h F) s)
    (hne : Z s ≠ 0) (hc : 2*‖W s‖^2-μ = h*‖Z s‖^2)
    (hT : ∀ᶠ r in 𝓝 s, HasDerivAt T (‖Z r‖^2) r) :
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) ∧
      HasDerivAt (fun t => Z (τ t)^2)
        ((‖Z s‖^2)⁻¹ • (2*Z s*W s)) (T s) ∧
      HasDerivAt (fun t => (‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)))
        ((-μ/‖Z s^2‖^3) • (Z s)^2+F) (T s) := by
  obtain ⟨τ, hτ, hdτ, hleft, hright⟩ := lc_clock_local_inverse Z T s hZ.continuousAt hne hT
  refine ⟨τ, hτ, hright, ?_, ?_⟩
  · have hd := (hZ.mul hZ).scomp_of_eq (T s) hdτ hτ.symm
    convert hd using 1
    · funext t; simp only [Function.comp_apply, Pi.mul_apply, pow_two]
    · congr 1
      ring
  · have hd := (lc_velocity_hasDerivAt Z W h μ s F hZ hW hne hc).scomp_of_eq
      (T s) hdτ hτ.symm
    rw [lc_acceleration_clock_cancellation _ _ _ _
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))] at hd
    convert hd using 1
    · funext t; rfl
    · rw [norm_pow]

/-- The physical clock, anchored at the selected regularized time. -/
def lcClock (Z : ℝ → ℂ) (a s : ℝ) : ℝ := ∫ r in a..s, ‖Z r‖^2

theorem lc_integral_clock_local_inverse (Z : ℝ → ℂ) {U : Set ℝ} (hU : IsOpen U)
    (hZ : ContinuousOn Z U) {s : ℝ} (hs : s ∈ U) (hne : Z s ≠ 0) :
    ∃ τ : ℝ → ℝ, τ 0 = s ∧ HasDerivAt τ (‖Z s‖^2)⁻¹ 0 ∧
      (∀ᶠ r in 𝓝 s, τ (lcClock Z s r) = r) ∧
      (∀ᶠ t in 𝓝 0, lcClock Z s (τ t) = t) := by
  have hc : ContinuousOn (fun r => ‖Z r‖^2) U := hZ.norm.pow 2
  have hi : IntervalIntegrable (fun r => ‖Z r‖^2) MeasureTheory.volume s s := by simp
  have hd : HasStrictDerivAt (lcClock Z s) (‖Z s‖^2) s :=
    intervalIntegral.integral_hasStrictDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter hU hc s hs)
    (hc.continuousAt (hU.mem_nhds hs))
  have hn : ‖Z s‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  let τ := hd.localInverse (lcClock Z s) _ s hn
  have hleft : ∀ᶠ r in 𝓝 s, τ (lcClock Z s r) = r := hd.eventually_left_inverse hn
  refine ⟨τ, ?_, ?_, hleft, ?_⟩
  · simpa [lcClock] using hleft.self_of_nhds
  · have hder : HasDerivAt τ (‖Z s‖^2)⁻¹ (lcClock Z s s) := (hd.to_localInverse hn).hasDerivAt
    simpa only [lcClock, intervalIntegral.integral_same] using hder
  · have hright : ∀ᶠ t in 𝓝 (lcClock Z s s), lcClock Z s (τ t) = t :=
      hd.eventually_right_inverse hn
    simpa only [lcClock, intervalIntegral.integral_same] using hright

end ACS4



