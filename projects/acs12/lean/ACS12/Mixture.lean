import ACS12.Images
import ACS12.Moments
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The Gaussian mixture and cumulative comparison. -/

section PowerSine

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter
open scoped Topology

noncomputable def dampedPowerSine (p ε u : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, t ^ (-p) * Real.exp (-ε * t) * Real.sin (u * t)

noncomputable def sineScale (p : ℝ) : ℝ :=
  Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2)

theorem sineScale_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) : 0 < sineScale p := by
  unfold sineScale
  apply mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hp₁))
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos, mul_pos Real.pi_pos hp,
    mul_pos Real.pi_pos (sub_pos.mpr hp₁)]

theorem exp_sine_integral {c : ℝ} (hc : 0 < c) (u : ℝ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-c * t) * Real.sin (u * t)) = u / (c ^ 2 + u ^ 2) := by
  let z : ℂ := -(c : ℂ) + (u : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z, Complex.mul_re] using neg_neg_of_pos hc
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have h := integral_exp_mul_complex_Ioi hz 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  have him := congrArg Complex.im h
  have hm : (∫ t : ℝ in Ioi 0, (Complex.exp (z * (t : ℂ))).im) =
      (∫ t : ℝ in Ioi 0, Complex.exp (z * (t : ℂ))).im := integral_im hi
  rw [← hm] at him
  have hpoint (t : ℝ) :
      (Complex.exp (z * (t : ℂ))).im = Real.exp (-c * t) * Real.sin (u * t) := by
    rw [show z * (t : ℂ) = ((-c * t : ℝ) : ℂ) + ((u * t : ℝ) : ℂ) * Complex.I by
      dsimp [z]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add,
      add_zero]
  simp_rw [hpoint] at him
  rw [him, Complex.div_im, Complex.normSq_apply]
  simp [z, Complex.mul_re, Complex.mul_im, pow_two, neg_div]

theorem gamma_exp_integral {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∫ x : ℝ in Ioi 0, x ^ (a - 1) * Real.exp (-c * x)) =
      Real.Gamma a * c ^ (-a) := by
  rw [show (fun x : ℝ => x ^ (a - 1) * Real.exp (-c * x)) =
    fun x => x ^ (a - 1) * Real.exp (-(c * x)) by funext x; rw [neg_mul],
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc, Real.div_rpow zero_le_one hc.le,
    Real.one_rpow, Real.rpow_neg hc.le, div_eq_mul_inv]
  ring

theorem integrable_gamma_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-c * x)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gamma_exp_integral ha hc]
  exact (mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hc _)).ne'

private theorem dampedPowerSine_eq {p ε : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hε : 0 < ε) (u : ℝ) :
    dampedPowerSine p ε u =
      (Real.Gamma p)⁻¹ * ∫ x : ℝ in Ioi 0, x ^ (p - 1) * (u / ((x + ε) ^ 2 + u ^ 2)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let G (z : ℝ × ℝ) := z.2 ^ (p - 1) * Real.exp (-z.2 * z.1) * Real.exp (-ε * z.1)
  let F (z : ℝ × ℝ) := G z * Real.sin (u * z.1)
  have hGm : Measurable G := by unfold G; fun_prop
  have hFm : Measurable F := hGm.mul (by fun_prop)
  have hGi : Integrable G (ν.prod ν) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine ((integrable_gamma_exp hp ht).mul_const (Real.exp (-ε * t))).congr ?_
      exact Eventually.of_forall fun x => by dsimp [G]; rw [show -t * x = -x * t by ring]
    · have houter : Integrable (fun t : ℝ => Real.Gamma p * (t ^ (-p) * Real.exp (-ε * t))) ν := by
        have h := (integrable_gamma_exp (sub_pos.mpr hp₁) hε).const_mul (Real.Gamma p)
        simpa only [sub_sub_cancel_left] using h
      refine houter.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht₀ : 0 < t := ht
      calc
        _ = (∫ x : ℝ in Ioi 0, x ^ (p - 1) * Real.exp (-t * x)) * Real.exp (-ε * t) := by
          rw [gamma_exp_integral hp ht₀]
          ring
        _ = ∫ x : ℝ in Ioi 0, G (t, x) := by
          rw [← integral_mul_const]
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x _
          dsimp [G]
          rw [show -t * x = -x * t by ring]
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          change 0 < x at hx
          exact (Real.norm_of_nonneg (by dsimp [G]; positivity)).symm
  have hFi : Integrable F (ν.prod ν) := by
    refine hGi.mono' hFm.aestronglyMeasurable ?_
    have hpos : ∀ᵐ z : ℝ × ℝ ∂ν.prod ν, 0 < z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
      exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
    filter_upwards [hpos] with z hz
    have hn : 0 ≤ G z := by dsimp [G]; positivity
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (u * z.1)) hn
  have hrow_t : ∀ᵐ t ∂ν, (∫ x : ℝ, F (t, x) ∂ν) =
      Real.Gamma p * (t ^ (-p) * Real.exp (-ε * t) * Real.sin (u * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    calc
      _ = (∫ x : ℝ in Ioi 0, x ^ (p - 1) * Real.exp (-t * x)) *
          (Real.exp (-ε * t) * Real.sin (u * t)) := by
        rw [← integral_mul_const]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        dsimp [F, G]
        rw [show -x * t = -t * x by ring]
        ring
      _ = _ := by rw [gamma_exp_integral hp ht₀]; ring
  have hrow_x : ∀ᵐ x ∂ν, (∫ t : ℝ, F (t, x) ∂ν) =
      x ^ (p - 1) * (u / ((x + ε) ^ 2 + u ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := hx
    calc
      _ = x ^ (p - 1) * ∫ t : ℝ in Ioi 0, Real.exp (-(x + ε) * t) * Real.sin (u * t) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp [F, G]
        rw [show Real.exp (-(x + ε) * t) = Real.exp (-x * t) * Real.exp (-ε * t) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
      _ = _ := by rw [exp_sine_integral (add_pos hx₀ hε)]
  have he : Real.Gamma p * dampedPowerSine p ε u =
      ∫ x : ℝ in Ioi 0, x ^ (p - 1) * (u / ((x + ε) ^ 2 + u ^ 2)) := by
    calc
      _ = ∫ t : ℝ, (∫ x : ℝ, F (t, x) ∂ν) ∂ν := by
        unfold dampedPowerSine
        rw [← integral_const_mul]
        exact integral_congr_ae (hrow_t.mono fun _ h => h.symm)
      _ = ∫ z, F z ∂ν.prod ν := (integral_prod F hFi).symm
      _ = ∫ x : ℝ, (∫ t : ℝ, F (t, x) ∂ν) ∂ν := integral_prod_symm F hFi
      _ = _ := integral_congr_ae hrow_x
  rw [← he, ← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hp).ne', one_mul]

private theorem unit_lorentz_integral {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    (∫ y : ℝ in Ioi 0, y ^ (p - 1) / (1 + y ^ 2)) =
      Real.pi / (2 * Real.sin (Real.pi * p / 2)) := by
  let f (x : ℝ) := x ^ (p / 2 - 1) / (1 + x)
  have hsub := integral_comp_rpow_Ioi_of_pos (g := f) (p := 2) (by norm_num)
  have he : (∫ y : ℝ in Ioi 0, 2 * (y ^ (p - 1) / (1 + y ^ 2))) =
      ∫ x : ℝ in Ioi 0, f x := by
    refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans hsub
    intro y hy
    change 0 < y at hy
    simp only [f, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [← Real.rpow_mul hy.le, show (2 : ℝ) * (p / 2 - 1) = p - 2 by ring,
      Real.rpow_two, show y ^ (p - 1) = y ^ (p - 2) * y by
        rw [← Real.rpow_add_one hy.ne', show p - 2 + 1 = p - 1 by ring]]
    ring
  have hEuler := CenteredCircle.AllN.euler_integral (b := p / 2) (by positivity) (by linarith)
  change (∫ x : ℝ in Ioi 0, f x) = _ at hEuler
  rw [integral_const_mul, hEuler, show Real.pi * (p / 2) = Real.pi * p / 2 by ring] at he
  calc
    _ = (Real.pi / Real.sin (Real.pi * p / 2)) / 2 := by linarith
    _ = _ := by rw [div_div, mul_comm]

private theorem lorentz_integral {p u : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hu : 0 < u) :
    (∫ x : ℝ in Ioi 0, x ^ (p - 1) * (u / (x ^ 2 + u ^ 2))) =
      u ^ (p - 1) * (Real.pi / (2 * Real.sin (Real.pi * p / 2))) := by
  let f (x : ℝ) := x ^ (p - 1) * (u / (x ^ 2 + u ^ 2))
  have hscale := integral_comp_mul_left_Ioi f 0 hu
  simp only [mul_zero, smul_eq_mul] at hscale
  change (∫ x : ℝ in Ioi 0, f x) = _
  calc
    _ = u * ∫ y : ℝ in Ioi 0, f (u * y) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
    _ = ∫ y : ℝ in Ioi 0, u * f (u * y) := (integral_const_mul u _).symm
    _ = ∫ y : ℝ in Ioi 0, u ^ (p - 1) * (y ^ (p - 1) / (1 + y ^ 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change 0 < y at hy
      dsimp only [f]
      rw [Real.mul_rpow hu.le hy.le, mul_pow]
      field_simp [hu.ne', (show 0 < 1 + y ^ 2 by positivity).ne',
        (show 0 < u ^ 2 * y ^ 2 + u ^ 2 by positivity).ne']
      ring
    _ = _ := by rw [integral_const_mul, unit_lorentz_integral hp hp₁]

private theorem sineScale_eq {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    (Real.Gamma p)⁻¹ * (Real.pi / (2 * Real.sin (Real.pi * p / 2))) = sineScale p := by
  let x := Real.pi * p / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hxp : x < Real.pi / 2 := by
    dsimp [x]
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hp₁)]
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxp⟩
  have hs : Real.sin (Real.pi * p) = 2 * Real.sin x * Real.cos x := by
    rw [show Real.pi * p = 2 * x by dsimp [x]; ring, Real.sin_two_mul]
  have hΓ := (Real.Gamma_pos_of_pos hp).ne'
  change _ = Real.Gamma (1 - p) * Real.cos x
  calc
    _ = (Real.Gamma p)⁻¹ *
        ((Real.pi / (2 * Real.sin x * Real.cos x)) * Real.cos x) := by
      change (Real.Gamma p)⁻¹ * (Real.pi / (2 * Real.sin x)) = _
      field_simp [hsin.ne', hcos.ne']
    _ = _ := by
      rw [← hs, ← Real.Gamma_mul_Gamma_one_sub p, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hΓ,
        one_mul]

private noncomputable def lorentzProfile (p ε u x : ℝ) : ℝ :=
  x ^ (p - 1) * (u / ((x + ε) ^ 2 + u ^ 2))

private theorem lorentzProfile_nonneg {p ε u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    0 ≤ lorentzProfile p ε u x := by
  unfold lorentzProfile
  positivity

private theorem lorentzProfile_le {p ε u x : ℝ} (hε : 0 ≤ ε) (hu : 0 < u) (hx : 0 < x) :
    lorentzProfile p ε u x ≤ lorentzProfile p 0 u x := by
  unfold lorentzProfile
  rw [add_zero]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
  exact div_le_div_of_nonneg_left hu.le (by positivity)
    (by nlinarith [mul_nonneg hx.le hε, sq_nonneg ε])

private theorem lorentz_zero_integrable {p u : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hu : 0 < u) :
    IntegrableOn (lorentzProfile p 0 u) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  have h : 0 < Real.sin (Real.pi * p / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hp₁)]
  simpa only [lorentzProfile, add_zero, lorentz_integral hp hp₁ hu] using
    (mul_pos (Real.rpow_pos_of_pos hu (p - 1)) (div_pos Real.pi_pos (mul_pos (by norm_num) h))).ne'

theorem dampedPowerSine_bounds {p ε u : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hε : 0 < ε) (hu : 0 < u) :
    0 ≤ dampedPowerSine p ε u ∧ dampedPowerSine p ε u ≤ sineScale p * u ^ (p - 1) := by
  rw [dampedPowerSine_eq hp hp₁ hε]
  have hn : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), 0 ≤ lorentzProfile p ε u x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact lorentzProfile_nonneg hu hx
  have hle : lorentzProfile p ε u ≤ᵐ[volume.restrict (Ioi 0)] lorentzProfile p 0 u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact lorentzProfile_le hε.le hu hx
  have hΓ : 0 ≤ (Real.Gamma p)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hp).le
  constructor
  · exact mul_nonneg hΓ (integral_nonneg_of_ae hn)
  · have h := integral_mono_of_nonneg hn (lorentz_zero_integrable hp hp₁ hu) hle
    change (Real.Gamma p)⁻¹ * (∫ x : ℝ in Ioi 0, lorentzProfile p ε u x) ≤ _
    refine (mul_le_mul_of_nonneg_left h hΓ).trans_eq ?_
    simp only [lorentzProfile, add_zero, lorentz_integral hp hp₁ hu]
    rw [mul_left_comm, sineScale_eq hp hp₁, mul_comm]

theorem tendsto_dampedPowerSine {p u : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hu : 0 < u) :
    Tendsto (fun ε => dampedPowerSine p ε u) (𝓝[>] 0) (𝓝 (sineScale p * u ^ (p - 1))) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hlim : Tendsto (fun ε => ∫ x : ℝ, lorentzProfile p ε u x ∂ν) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : ℝ, lorentzProfile p 0 u x ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (lorentzProfile p 0 u)
    · exact Eventually.of_forall fun ε =>
        (by unfold lorentzProfile; fun_prop : Measurable (lorentzProfile p ε u)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (lorentzProfile_nonneg hu hx)]
      exact lorentzProfile_le (le_of_lt hε) hu hx
    · exact lorentz_zero_integrable hp hp₁ hu
    · exact Eventually.of_forall fun x => by
        have hcont : ContinuousAt (fun ε : ℝ => lorentzProfile p ε u x) 0 := by
          unfold lorentzProfile
          fun_prop (disch := positivity)
        exact hcont.continuousWithinAt
  have h := hlim.const_mul (Real.Gamma p)⁻¹
  have hlimit : (Real.Gamma p)⁻¹ * (∫ x : ℝ, lorentzProfile p 0 u x ∂ν) =
      sineScale p * u ^ (p - 1) := by
    simp only [ν, lorentzProfile, add_zero, lorentz_integral hp hp₁ hu]
    rw [mul_left_comm, sineScale_eq hp hp₁, mul_comm]
  rw [hlimit] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (dampedPowerSine_eq hp hp₁ hε u).symm

end ACS12.GammaDeficit

end PowerSine

section GaussianSine

namespace ACS12.GaussianSine

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def gaussian (A t : ℝ) : ℝ := Real.exp (-A * t ^ 2)

private noncomputable def sineIntegral (A U : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, gaussian A t * Real.sin (U * t)

private noncomputable def cosMoment (A U : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, t * gaussian A t * Real.cos (U * t)

private theorem sine_integrable {A : ℝ} (hA : 0 < A) (U : ℝ) :
    IntegrableOn (fun t : ℝ => gaussian A t * Real.sin (U * t)) (Ioi 0) := by
  refine (integrable_exp_neg_mul_sq hA).integrableOn.mono' ?_ ?_
  · unfold gaussian
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-A * t ^ 2) *
      Real.sin (U * t))).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      rw [gaussian, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      simpa only [gaussian, mul_one] using mul_le_mul_of_nonneg_left
        (Real.abs_sin_le_one (U * t)) (Real.exp_pos (-A * t ^ 2)).le

private theorem cos_integrable {A : ℝ} (hA : 0 < A) (U : ℝ) :
    IntegrableOn (fun t : ℝ => t * gaussian A t * Real.cos (U * t)) (Ioi 0) := by
  refine (integrable_mul_exp_neg_mul_sq hA).integrableOn.mono' ?_ ?_
  · unfold gaussian
    exact (by fun_prop : Continuous (fun t : ℝ => t * Real.exp (-A * t ^ 2) *
      Real.cos (U * t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [gaussian, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
    simpa only [gaussian, mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_cos_le_one (U * t)) (mul_nonneg ht.le (Real.exp_pos (-A * t ^ 2)).le)

private theorem hasDerivAt_sineIntegral {A : ℝ} (hA : 0 < A) (U : ℝ) :
    HasDerivAt (sineIntegral A) (cosMoment A U) U := by
  have hbound : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ V ∈ (univ : Set ℝ),
      ‖t * gaussian A t * Real.cos (V * t)‖ ≤ t * gaussian A t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    intro V _
    rw [gaussian, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (V * t))
      (mul_nonneg ht.le (Real.exp_pos (-A * t ^ 2)).le)
  have hderiv : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ V ∈ (univ : Set ℝ),
      HasDerivAt (fun V => gaussian A t * Real.sin (V * t))
        (t * gaussian A t * Real.cos (V * t)) V := by
    apply Eventually.of_forall
    intro t V _
    refine ((((hasDerivAt_id V).mul_const t).sin).const_mul (gaussian A t)).congr_deriv ?_
    simp only [id_eq]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := univ) (Filter.univ_mem : univ ∈ 𝓝 U)
    (Eventually.of_forall fun V => (sine_integrable hA V).aestronglyMeasurable)
    (sine_integrable hA U) (cos_integrable hA U).aestronglyMeasurable
    hbound (integrable_mul_exp_neg_mul_sq hA).integrableOn hderiv
  exact h.2

private theorem gaussian_cos_limit {A : ℝ} (hA : 0 < A) (U : ℝ) :
    Tendsto (fun t : ℝ => gaussian A t * Real.cos (U * t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => Real.exp (-A * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hA))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [gaussian, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ gaussian A t * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (U * t)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_one, gaussian]
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg hA.le (mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht))
      nlinarith

private theorem gaussian_sine_relation {A : ℝ} (hA : 0 < A) (U : ℝ) :
    2 * A * cosMoment A U + U * sineIntegral A U = 1 := by
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => gaussian A t * Real.cos (U * t))
      (-(2 * A) * (t * gaussian A t * Real.cos (U * t)) -
        U * (gaussian A t * Real.sin (U * t))) t := by
    have hg := (((hasDerivAt_id t).pow 2).const_mul (-A)).exp
    have hc := ((hasDerivAt_id t).const_mul U).cos
    refine (hg.mul hc).congr_deriv ?_
    simp only [gaussian, Pi.pow_apply, id_eq, Nat.cast_ofNat]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 0) (fun t _ => hder t)
    (((cos_integrable hA U).const_mul (-(2 * A))).sub ((sine_integrable hA U).const_mul U))
    (gaussian_cos_limit hA U)
  rw [integral_sub ((cos_integrable hA U).const_mul (-(2 * A)))
    ((sine_integrable hA U).const_mul U), integral_const_mul, integral_const_mul] at h
  simp only [gaussian, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, Real.cos_zero,
    mul_one, zero_sub] at h
  unfold cosMoment sineIntegral gaussian
  linarith

private theorem sineIntegral_eq_unit {A U : ℝ} (hA : 0 < A) :
    sineIntegral A U = U / (2 * A) *
      ∫ y : ℝ in (0 : ℝ)..1, Real.exp (-(U ^ 2 / (4 * A)) * (1 - y ^ 2)) := by
  let E := U ^ 2 / (4 * A)
  let w (v : ℝ) := Real.exp (v ^ 2 / (4 * A))
  have hder (v : ℝ) : HasDerivAt (fun v => w v * sineIntegral A v) ((2 * A)⁻¹ * w v) v := by
    have hw := ((((hasDerivAt_id v).pow 2).div_const (4 * A)).exp)
    refine (hw.mul (hasDerivAt_sineIntegral hA v)).congr_deriv ?_
    have hM : cosMoment A v = (1 - v * sineIntegral A v) / (2 * A) :=
      (eq_div_iff (by positivity : (2 * A) ≠ 0)).mpr
        (by linarith [gaussian_sine_relation hA v])
    simp only [w, Pi.pow_apply, id_eq, Nat.cast_ofNat]
    rw [hM]
    field_simp [hA.ne']; ring
  have hi : IntervalIntegrable (fun v => (2 * A)⁻¹ * w v) volume 0 U := by
    apply Continuous.intervalIntegrable
    unfold w
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder v) hi
  have hzero : sineIntegral A 0 = 0 := by simp [sineIntegral]
  rw [intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero] at h
  have hscale := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) w U
  simp only [smul_eq_mul, zero_mul, one_mul] at hscale
  have hprod : Real.exp (-E) * w U = 1 := by
    dsimp [w, E]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ = Real.exp (-E) * (w U * sineIntegral A U) := by rw [← mul_assoc, hprod, one_mul]
    _ = Real.exp (-E) * ((2 * A)⁻¹ * (U * ∫ y : ℝ in (0 : ℝ)..1, w (y * U))) := by
      rw [← h, ← hscale]
    _ = (U / (2 * A)) * (Real.exp (-E) * ∫ y : ℝ in (0 : ℝ)..1, w (y * U)) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [w]
      rw [← Real.exp_add]
      congr 1
      dsimp [E]
      ring

private theorem interval_weight_identity (E : ℝ) :
    (∫ y : ℝ in (0 : ℝ)..1, (1 + 2 * E * y ^ 2) * Real.exp (-E * (1 - y ^ 2))) = 1 := by
  have hder (y : ℝ) : HasDerivAt (fun y => y * Real.exp (-E * (1 - y ^ 2)))
      ((1 + 2 * E * y ^ 2) * Real.exp (-E * (1 - y ^ 2))) y := by
    have h := ((((hasDerivAt_const y (1 : ℝ)).sub
      ((hasDerivAt_id y).pow 2)).const_mul (-E)).exp)
    refine ((hasDerivAt_id y).mul h).congr_deriv ?_
    simp only [id_eq, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)
    (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable
      (fun y : ℝ => (1 + 2 * E * y ^ 2) * Real.exp (-E * (1 - y ^ 2))) volume 0 1)
  simpa using h

/-- The Gaussian sine bracket is positive even though the bracket itself
can have both signs on the positive axis. -/
theorem integral_sine_bracket_pos {A U : ℝ} (hA : 0 < A) (hU : 0 < U) :
    0 < ∫ t : ℝ in Ioi 0, Real.exp (-A * t ^ 2) *
      (Real.sin (U * t) - U * t * Real.cos (U * t)) := by
  let E := U ^ 2 / (4 * A)
  let ψ (y : ℝ) := Real.exp (-E * (1 - y ^ 2))
  let L := ∫ y : ℝ in (0 : ℝ)..1, ψ y
  let P := ∫ y : ℝ in (0 : ℝ)..1, (1 - y ^ 2) * ψ y
  have hE : 0 < E := by dsimp [E]; positivity
  have hP : 0 < P := by
    apply intervalIntegral.integral_pos (by norm_num)
    · apply Continuous.continuousOn
      unfold ψ
      fun_prop
    · intro y hy
      change 0 < y ∧ y ≤ 1 at hy
      apply mul_nonneg _ (Real.exp_pos _).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (show 0 ≤ 1 + y by linarith [hy.1])]
    · exact ⟨0, by simp, by simpa [ψ] using Real.exp_pos (-E)⟩
  have hdiff : (1 + 2 * E) * L - 1 = 2 * E * P := by
    have h₁ : IntervalIntegrable (fun y : ℝ => (1 + 2 * E) * ψ y) volume 0 1 := by
      apply Continuous.intervalIntegrable
      unfold ψ
      fun_prop
    have h₂ : IntervalIntegrable (fun y : ℝ => (1 + 2 * E * y ^ 2) * ψ y) volume 0 1 := by
      apply Continuous.intervalIntegrable
      unfold ψ
      fun_prop
    have hweight : (∫ y : ℝ in (0 : ℝ)..1, (1 + 2 * E * y ^ 2) * ψ y) = 1 :=
      interval_weight_identity E
    calc
      _ = (∫ y : ℝ in (0 : ℝ)..1, (1 + 2 * E) * ψ y) -
          ∫ y : ℝ in (0 : ℝ)..1, (1 + 2 * E * y ^ 2) * ψ y := by
        rw [hweight, intervalIntegral.integral_const_mul (1 + 2 * E) ψ]
      _ = ∫ y : ℝ in (0 : ℝ)..1, ((1 + 2 * E) * ψ y - (1 + 2 * E * y ^ 2) * ψ y) :=
        (intervalIntegral.integral_sub h₁ h₂).symm
      _ = _ := by
        change _ = 2 * E * ∫ y : ℝ in (0 : ℝ)..1, (1 - y ^ 2) * ψ y
        rw [← intervalIntegral.integral_const_mul (2 * E) (fun y => (1 - y ^ 2) * ψ y)]
        apply intervalIntegral.integral_congr
        intro y _
        ring
  have hI : sineIntegral A U = U / (2 * A) * L := sineIntegral_eq_unit hA
  have hM : cosMoment A U = (1 - U * sineIntegral A U) / (2 * A) :=
    (eq_div_iff (by positivity : (2 * A) ≠ 0)).mpr
      (by linarith [gaussian_sine_relation hA U])
  have heq : (∫ t : ℝ in Ioi 0, Real.exp (-A * t ^ 2) *
      (Real.sin (U * t) - U * t * Real.cos (U * t))) =
        sineIntegral A U - U * cosMoment A U := by
    change _ = (∫ t : ℝ in Ioi 0, gaussian A t * Real.sin (U * t)) -
      U * ∫ t : ℝ in Ioi 0, t * gaussian A t * Real.cos (U * t)
    rw [← integral_const_mul U (fun t : ℝ => t * gaussian A t * Real.cos (U * t)),
      ← integral_sub (sine_integrable hA U) ((cos_integrable hA U).const_mul U)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold gaussian
    ring
  rw [heq]
  calc
    0 < (U / (2 * A)) * (2 * E * P) := by positivity
    _ = (U / (2 * A)) * ((1 + 2 * E) * L - 1) := by rw [hdiff]
    _ = _ := by
      rw [hM, hI]
      dsimp [E]
      field_simp [hA.ne']; ring

end ACS12.GaussianSine

end GaussianSine

section DeficitMixture

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter
open scoped ENNReal
open ACS12.GammaMixture (gammaProduct gammaProduct_probability gammaTotal
  measurable_gammaTotal gammaTotal_laplace)

private theorem integral_exp_toTime {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    (∫ q : ℝ in Ioo 0 v, Real.exp (-(t ^ 2) * q)) =
      (1 - Real.exp (-(t ^ 2) * v)) / t ^ 2 := by
  have hc : -(t ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ ht.ne')
  have hd (q : ℝ) : HasDerivAt (fun q => Real.exp (-(t ^ 2) * q) / (-(t ^ 2)))
      (Real.exp (-(t ^ 2) * q)) q := by
    refine ((((hasDerivAt_id q).const_mul (-(t ^ 2))).exp).div_const (-(t ^ 2))).congr_deriv ?_
    simp only [id_eq]
    field_simp [hc]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q)
    (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable
      (fun q : ℝ => Real.exp (-(t ^ 2) * q)) volume 0 v)
  rw [h, mul_zero, Real.exp_zero]
  ring

private theorem gammaTotal_nonneg (ω : ℕ → ℝ) : 0 ≤ gammaTotal ω :=
  ENNReal.toReal_nonneg

private theorem integrable_exp_gammaTotal {p t : ℝ} (hp : 0 < p) :
    Integrable (fun ω : ℕ → ℝ => Real.exp (-(t ^ 2) * gammaTotal ω)) (gammaProduct p) := by
  letI : IsProbabilityMeasure (gammaProduct p) := gammaProduct_probability hp
  have hm : Measurable (fun ω : ℕ → ℝ => Real.exp (-(t ^ 2) * gammaTotal ω)) :=
    (((measurable_const (a := -(t ^ 2))).mul measurable_gammaTotal).exp)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg t)) (gammaTotal_nonneg ω))

/-- The auxiliary deficit is a positive average of exponential intervals. -/
theorem deficitProfile_div_sq_eq {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    deficitProfile p t / t ^ 2 =
      t ^ (-p) * ∫ ω : ℕ → ℝ, (∫ q : ℝ in Ioo 0 (gammaTotal ω),
        Real.exp (-(t ^ 2) * q)) ∂gammaProduct p := by
  letI : IsProbabilityMeasure (gammaProduct p) := gammaProduct_probability hp
  let f (ω : ℕ → ℝ) := Real.exp (-(t ^ 2) * gammaTotal ω)
  have hf : Integrable f (gammaProduct p) := integrable_exp_gammaTotal hp
  have hsin : 0 < 2 * Real.sinh (t / 2) :=
    mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  have he : t ^ (-p) * (t / (2 * Real.sinh (t / 2))) ^ p = sinhProfile p t := by
    rw [sinhProfile, Real.div_rpow ht.le hsin.le, Real.rpow_neg ht.le, Real.rpow_neg hsin.le]
    field_simp [(Real.rpow_pos_of_pos ht p).ne', (Real.rpow_pos_of_pos hsin p).ne']
  calc
    _ = (t ^ (-p) / t ^ 2) * (1 - ∫ ω : ℕ → ℝ, f ω ∂gammaProduct p) := by
      change _ = _ * (1 - ∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * gammaTotal ω) ∂gammaProduct p)
      rw [gammaTotal_laplace hp ht, deficitProfile, ← he]
      ring
    _ = t ^ (-p) * ∫ ω : ℕ → ℝ, (1 - f ω) / t ^ 2 ∂gammaProduct p := by
      rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hf, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      ring
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => (integral_exp_toTime ht (gammaTotal_nonneg ω)).symm

private theorem gaussian_power_integral {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (∫ r : ℝ in Ioi 0, (r ^ (p / 2 - 1) / Real.Gamma (p / 2)) *
      Real.exp (-(r * t ^ 2))) = t ^ (-p) := by
  have hp₂ : 0 < p / 2 := by positivity
  have ht₂ : 0 < t ^ (2 : ℕ) := by positivity
  calc
    _ = (Real.Gamma (p / 2))⁻¹ *
        ∫ r : ℝ in Ioi 0, r ^ (p / 2 - 1) * Real.exp (-(t ^ 2 * r)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      dsimp only
      ring_nf
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp₂ ht₂,
        Real.div_rpow zero_le_one ht₂.le, Real.one_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul ht.le, show (↑(2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring,
        Real.rpow_neg ht.le]
      field_simp [(Real.Gamma_pos_of_pos hp₂).ne', (Real.rpow_pos_of_pos ht p).ne']

private abbrev MixtureSpace := (ℕ → ℝ) × (ℝ × ℝ)

private noncomputable def mixtureMeasure (p : ℝ) : Measure MixtureSpace :=
  (gammaProduct p).prod (volume.prod volume)

private noncomputable def timeIndicator (x : (ℕ → ℝ) × ℝ) : ℝ :=
  if 0 < x.2 ∧ x.2 < gammaTotal x.1 then 1 else 0

private noncomputable def powerWeightDensity (p r : ℝ) : ℝ :=
  if 0 < r then r ^ (p / 2 - 1) / Real.Gamma (p / 2) else 0

private noncomputable def mixtureWeight (p : ℝ) (x : MixtureSpace) : ℝ :=
  timeIndicator (x.1, x.2.1) * powerWeightDensity p x.2.2

private noncomputable def mixtureKernel (p t : ℝ) (x : MixtureSpace) : ℝ :=
  mixtureWeight p x * Real.exp (-(x.2.1 + x.2.2) * t ^ 2)

private theorem timeIndicator_nonneg (x : (ℕ → ℝ) × ℝ) : 0 ≤ timeIndicator x := by
  unfold timeIndicator
  split_ifs <;> norm_num

private theorem powerWeightDensity_nonneg {p : ℝ} (hp : 0 < p) (r : ℝ) : 0 ≤ powerWeightDensity p r := by
  unfold powerWeightDensity
  split_ifs with hr
  · exact div_nonneg (Real.rpow_nonneg hr.le _) (Real.Gamma_pos_of_pos (by positivity)).le
  · exact le_rfl

private theorem mixtureWeight_nonneg {p : ℝ} (hp : 0 < p) (x : MixtureSpace) :
    0 ≤ mixtureWeight p x :=
  mul_nonneg (timeIndicator_nonneg _) (powerWeightDensity_nonneg hp _)

private theorem measurable_timeIndicator : Measurable timeIndicator := by
  unfold timeIndicator
  have h1 : MeasurableSet {x : (ℕ → ℝ) × ℝ | 0 < x.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {x : (ℕ → ℝ) × ℝ | x.2 < gammaTotal x.1} :=
    measurableSet_lt measurable_snd (measurable_gammaTotal.comp measurable_fst)
  have hms : MeasurableSet {x : (ℕ → ℝ) × ℝ | 0 < x.2 ∧ x.2 < gammaTotal x.1} := h1.inter h2
  exact Measurable.ite hms measurable_const measurable_const

private theorem measurable_powerWeightDensity (p : ℝ) : Measurable (powerWeightDensity p) := by
  unfold powerWeightDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private theorem measurable_mixtureWeight (p : ℝ) : Measurable (mixtureWeight p) := by
  unfold mixtureWeight
  exact (measurable_timeIndicator.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((measurable_powerWeightDensity p).comp measurable_snd.snd)

private theorem measurable_mixtureKernel (p t : ℝ) : Measurable (mixtureKernel p t) := by
  unfold mixtureKernel
  exact (measurable_mixtureWeight p).mul (by fun_prop)

private theorem lintegral_timeIndicator {t : ℝ} (ht : 0 < t) (ω : ℕ → ℝ) :
    (∫⁻ q : ℝ, ENNReal.ofReal (timeIndicator (ω, q) * Real.exp (-(t ^ 2) * q))) =
      ENNReal.ofReal ((1 - Real.exp (-(t ^ 2) * gammaTotal ω)) / t ^ 2) := by
  have hfun : (fun q : ℝ => ENNReal.ofReal (timeIndicator (ω, q) * Real.exp (-(t ^ 2) * q))) =
      (Ioo 0 (gammaTotal ω)).indicator (fun q => ENNReal.ofReal (Real.exp (-(t ^ 2) * q))) := by
    funext q
    by_cases h : q ∈ Ioo 0 (gammaTotal ω)
    · simp [timeIndicator, h.1, h.2]
    · rw [indicator_of_notMem h]
      have h' : ¬(0 < q ∧ q < gammaTotal ω) := h
      simp [timeIndicator, h']
  rw [hfun, lintegral_indicator measurableSet_Ioo]
  have hc : Continuous (fun q : ℝ => Real.exp (-(t ^ 2) * q)) := by fun_prop
  have hi := (hc.integrableOn_Icc (μ := volume) (a := 0) (b := gammaTotal ω)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    integral_exp_toTime ht (gammaTotal_nonneg ω)]

private theorem lintegral_powerWeightDensity {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (∫⁻ r : ℝ, ENNReal.ofReal (powerWeightDensity p r * Real.exp (-(t ^ 2) * r))) =
      ENNReal.ofReal (t ^ (-p)) := by
  have hfun : (fun r : ℝ => ENNReal.ofReal (powerWeightDensity p r * Real.exp (-(t ^ 2) * r))) =
      (Ioi (0 : ℝ)).indicator (fun r =>
        ENNReal.ofReal ((r ^ (p / 2 - 1) / Real.Gamma (p / 2)) * Real.exp (-(r * t ^ 2)))) := by
    funext r
    by_cases h : r ∈ Ioi (0 : ℝ)
    · change 0 < r at h
      simp only [powerWeightDensity, if_pos h, indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h)]
      rw [show -(t ^ 2) * r = -(r * t ^ 2) by ring]
    · rw [indicator_of_notMem h]
      have h' : ¬0 < r := h
      simp [powerWeightDensity, h']
  rw [hfun, lintegral_indicator measurableSet_Ioi]
  have h := gaussian_power_integral hp ht
  have hi : IntegrableOn (fun r : ℝ => (r ^ (p / 2 - 1) / Real.Gamma (p / 2)) *
      Real.exp (-(r * t ^ 2))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (h ▸ (Real.rpow_pos_of_pos ht (-p)).ne')
  have hn : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), 0 ≤
      (r ^ (p / 2 - 1) / Real.Gamma (p / 2)) * Real.exp (-(r * t ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hr.le _)
      (Real.Gamma_pos_of_pos (by positivity : 0 < p / 2)).le) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, h]

private theorem lintegral_mixtureKernel {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (∫⁻ x : MixtureSpace, ENNReal.ofReal (mixtureKernel p t x) ∂mixtureMeasure p) =
      ENNReal.ofReal (deficitProfile p t / t ^ 2) := by
  letI : IsProbabilityMeasure (gammaProduct p) := gammaProduct_probability hp
  rw [mixtureMeasure, lintegral_prod _ (measurable_mixtureKernel p t).ennreal_ofReal.aemeasurable]
  have hinner (ω : ℕ → ℝ) :
      (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (mixtureKernel p t (ω, x)) ∂volume.prod volume) =
        ENNReal.ofReal ((1 - Real.exp (-(t ^ 2) * gammaTotal ω)) / t ^ 2) *
          ENNReal.ofReal (t ^ (-p)) := by
    have hfun : (fun x : ℝ × ℝ => ENNReal.ofReal (mixtureKernel p t (ω, x))) =
        fun x => ENNReal.ofReal (timeIndicator (ω, x.1) * Real.exp (-(t ^ 2) * x.1)) *
          ENNReal.ofReal (powerWeightDensity p x.2 * Real.exp (-(t ^ 2) * x.2)) := by
      funext x
      rw [← ENNReal.ofReal_mul (mul_nonneg (timeIndicator_nonneg _) (Real.exp_pos _).le)]
      congr 1
      unfold mixtureKernel mixtureWeight
      rw [show -(x.1 + x.2) * t ^ 2 = -(t ^ 2) * x.1 + -(t ^ 2) * x.2 by ring, Real.exp_add]
      ring
    have hq : AEMeasurable (fun q : ℝ =>
        ENNReal.ofReal (timeIndicator (ω, q) * Real.exp (-(t ^ 2) * q))) volume :=
      (((measurable_timeIndicator.comp (measurable_const.prodMk measurable_id)).mul
        (by fun_prop)).ennreal_ofReal).aemeasurable
    have hr : AEMeasurable (fun r : ℝ =>
        ENNReal.ofReal (powerWeightDensity p r * Real.exp (-(t ^ 2) * r))) volume :=
      (((measurable_powerWeightDensity p).mul (by fun_prop)).ennreal_ofReal).aemeasurable
    calc
      _ = (∫⁻ q : ℝ, ENNReal.ofReal (timeIndicator (ω, q) * Real.exp (-(t ^ 2) * q))) *
          (∫⁻ r : ℝ, ENNReal.ofReal (powerWeightDensity p r * Real.exp (-(t ^ 2) * r))) := by
        rw [hfun]
        exact lintegral_prod_mul hq hr
      _ = _ := by rw [lintegral_timeIndicator ht, lintegral_powerWeightDensity hp ht]
  simp_rw [hinner]
  let f (ω : ℕ → ℝ) := (1 - Real.exp (-(t ^ 2) * gammaTotal ω)) / t ^ 2
  have hf : Integrable f (gammaProduct p) :=
    ((integrable_const (1 : ℝ)).sub (integrable_exp_gammaTotal hp (t := t))).div_const _
  have hnn (ω : ℕ → ℝ) : 0 ≤ f ω := by
    apply div_nonneg _ (sq_nonneg t)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg t)) (gammaTotal_nonneg ω)))
  change (∫⁻ ω, ENNReal.ofReal (f ω) * ENNReal.ofReal (t ^ (-p)) ∂gammaProduct p) = _
  rw [lintegral_mul_const'' _ hf.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hnn),
    ← ENNReal.ofReal_mul (integral_nonneg hnn), mul_comm _ (t ^ (-p)),
    deficitProfile_div_sq_eq hp ht]
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => (integral_exp_toTime ht (gammaTotal_nonneg ω)).symm

private theorem mixtureKernel_nonneg {p : ℝ} (hp : 0 < p) (t : ℝ) (x : MixtureSpace) :
    0 ≤ mixtureKernel p t x :=
  mul_nonneg (mixtureWeight_nonneg hp _) (Real.exp_pos _).le

private theorem integral_mixtureKernel {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (∫ x : MixtureSpace, mixtureKernel p t x ∂mixtureMeasure p) = deficitProfile p t / t ^ 2 := by
  have hn := mixtureKernel_nonneg hp t
  have hi : Integrable (mixtureKernel p t) (mixtureMeasure p) := by
    refine ⟨(measurable_mixtureKernel p t).aestronglyMeasurable, ?_⟩
    change (∫⁻ x : MixtureSpace, ‖mixtureKernel p t x‖ₑ ∂mixtureMeasure p) < ∞
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn _)]
    rw [lintegral_mixtureKernel hp ht]
    exact ENNReal.ofReal_lt_top
  have h := (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)).trans
    (lintegral_mixtureKernel hp ht)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn)
    (div_nonneg (deficitProfile_nonneg hp ht) (sq_nonneg t))).mp h

private theorem mixtureWeight_positive_time {p : ℝ} (x : MixtureSpace)
    (h : mixtureWeight p x ≠ 0) : 0 < x.2.1 + x.2.2 := by
  have hq : 0 < x.2.1 := by
    by_contra! hq
    apply h
    simp [mixtureWeight, timeIndicator, not_lt.mpr hq]
  have hr : 0 < x.2.2 := by
    by_contra! hr
    apply h
    simp [mixtureWeight, powerWeightDensity, not_lt.mpr hr]
  exact add_pos hq hr

/-- The integrated deficit sine bracket is strictly positive after the
absolute Fubini interchange over the Gamma mixture. -/
theorem integral_deficit_bracket_pos {p U : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hU : 0 < U) :
    0 < ∫ t : ℝ in Ioi 0, deficitProfile p t / t ^ 2 * sineBracket U t := by
  letI : IsProbabilityMeasure (gammaProduct p) := gammaProduct_probability hp
  letI : SFinite (mixtureMeasure p) := by unfold mixtureMeasure; infer_instance
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (z : MixtureSpace × ℝ) := mixtureKernel p z.2 z.1 * sineBracket U z.2
  have hm : Measurable F := by
    unfold F mixtureKernel sineBracket
    exact (((measurable_mixtureWeight p).comp measurable_fst).mul (by fun_prop)).mul
      (by fun_prop)
  have hI : Integrable F ((mixtureMeasure p).prod ν) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖F z‖ₑ ∂(mixtureMeasure p).prod ν) < ∞
    rw [lintegral_prod_symm _ hm.enorm.aemeasurable]
    have hfun : ∀ᵐ t ∂ν, (∫⁻ x : MixtureSpace, ‖F (x, t)‖ₑ ∂mixtureMeasure p) =
        ‖deficitProfile p t / t ^ 2 * sineBracket U t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      have he (x : MixtureSpace) : ‖F (x, t)‖ₑ =
          ENNReal.ofReal |sineBracket U t| * ENNReal.ofReal (mixtureKernel p t x) := by
        simp only [F, Real.enorm_eq_ofReal_abs, abs_mul,
          abs_of_nonneg (mixtureKernel_nonneg hp t x), ENNReal.ofReal_mul (mixtureKernel_nonneg hp t x)]
        rw [mul_comm]
      simp_rw [he]
      rw [lintegral_const_mul _ (measurable_mixtureKernel p t).ennreal_ofReal,
        lintegral_mixtureKernel hp ht, ← ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs,
        abs_mul, abs_of_nonneg (div_nonneg (deficitProfile_nonneg hp ht) (sq_nonneg t)), mul_comm]
    rw [lintegral_congr_ae hfun]
    exact (integrable_deficit_bracket hp hp₂ hU).hasFiniteIntegral
  have hrow : ∀ᵐ t ∂ν,
      (∫ x : MixtureSpace, F (x, t) ∂mixtureMeasure p) =
        deficitProfile p t / t ^ 2 * sineBracket U t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change (∫ x : MixtureSpace, mixtureKernel p t x * sineBracket U t ∂mixtureMeasure p) = _
    rw [integral_mul_const, integral_mixtureKernel hp ht]
  have hswap : (∫ t : ℝ in Ioi 0, deficitProfile p t / t ^ 2 * sineBracket U t) =
      ∫ x : MixtureSpace, (∫ t : ℝ, F (x, t) ∂ν) ∂mixtureMeasure p := by
    calc
      _ = ∫ t : ℝ, (∫ x : MixtureSpace, F (x, t) ∂mixtureMeasure p) ∂ν :=
        integral_congr_ae (hrow.mono fun _ h => h.symm)
      _ = ∫ z, F z ∂(mixtureMeasure p).prod ν := (integral_prod_symm F hI).symm
      _ = _ := integral_prod F hI
  let G (x : MixtureSpace) := ∫ t : ℝ, F (x, t) ∂ν
  have hG (x : MixtureSpace) : G x = mixtureWeight p x *
      ∫ t : ℝ in Ioi 0, Real.exp (-(x.2.1 + x.2.2) * t ^ 2) * sineBracket U t := by
    unfold G F mixtureKernel
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  have hGpos (x : MixtureSpace) (hw : mixtureWeight p x ≠ 0) : 0 < G x := by
    rw [hG]
    exact mul_pos (lt_of_le_of_ne (mixtureWeight_nonneg hp x) (Ne.symm hw))
      (GaussianSine.integral_sine_bracket_pos (mixtureWeight_positive_time x hw) hU)
  have hsupp : Function.support G =
      Function.support (fun x : MixtureSpace => ENNReal.ofReal (mixtureKernel p 1 x)) := by
    ext x
    by_cases hw : mixtureWeight p x = 0
    · simp [hG, mixtureKernel, hw, Function.mem_support]
    · have h := hGpos x hw
      have h' : 0 < mixtureKernel p 1 x :=
        mul_pos (lt_of_le_of_ne (mixtureWeight_nonneg hp x) (Ne.symm hw)) (Real.exp_pos _)
      simp [Function.mem_support, h.ne', (ENNReal.ofReal_pos.mpr h').ne']
  have hDeficit : 0 < deficitProfile p 1 := by
    have hSinh : (1 : ℝ) < 2 * Real.sinh (1 / 2) := by
      linarith [Real.self_lt_sinh_iff.mpr (by norm_num : 0 < (1 : ℝ) / 2)]
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg zero_lt_one hSinh (neg_neg_of_pos hp))
  have hSupport : 0 < mixtureMeasure p
      (Function.support (fun x : MixtureSpace => ENNReal.ofReal (mixtureKernel p 1 x))) := by
    apply (lintegral_pos_iff_support (measurable_mixtureKernel p 1).ennreal_ofReal).mp
    rw [lintegral_mixtureKernel hp zero_lt_one]
    simpa using ENNReal.ofReal_pos.mpr hDeficit
  rw [hswap]
  change 0 < ∫ x : MixtureSpace, G x ∂mixtureMeasure p
  have hGnn (x : MixtureSpace) : 0 ≤ G x := by
    by_cases hw : mixtureWeight p x = 0
    · simp [hG, hw]
    · exact (hGpos x hw).le
  have hGi : Integrable G (mixtureMeasure p) := hI.integral_prod_left
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hGnn) hGi).mpr
  rw [hsupp]
  exact hSupport

end ACS12.GammaDeficit

end DeficitMixture

section CumulativeDeficit

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def dampedSinhSine (p ε u : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, sinhProfile p t * Real.exp (-ε * t) * Real.sin (u * t)

private noncomputable def dampedDeficitSine (p ε u : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, deficitProfile p t * Real.exp (-ε * t) * Real.sin (u * t)

private theorem sinhProfile_nonneg {p t : ℝ} (ht : 0 < t) : 0 ≤ sinhProfile p t := by
  unfold sinhProfile
  exact Real.rpow_nonneg (mul_nonneg (by norm_num)
    (Real.sinh_pos_iff.mpr (by positivity : 0 < t / 2)).le) _

private theorem abs_damped_sine_le {ε t u : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    |Real.exp (-ε * t) * Real.sin (u * t)| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-ε * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) ht)
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans
    (by simpa only [mul_one] using he)

private theorem damped_sine_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (hi : IntegrableOn g (Ioi 0)) (hpos : ∀ t > 0, 0 ≤ g t)
    {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    IntegrableOn (fun t : ℝ => g t * Real.exp (-ε * t) * Real.sin (u * t)) (Ioi 0) := by
  refine hi.mono' ((hg.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hpos t ht₀)]
  exact (mul_le_mul_of_nonneg_left (abs_damped_sine_le hε ht₀.le) (hpos t ht₀)).trans_eq
    (mul_one _)

private theorem dampedSinhSine_bound {p ε : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hε : 0 ≤ ε) (u : ℝ) :
    |dampedSinhSine p ε u| ≤ ∫ t : ℝ in Ioi 0, sinhProfile p t := by
  unfold dampedSinhSine
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (sinhProfile_integrable hp hp₁)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (sinhProfile_nonneg ht₀)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_damped_sine_le hε ht₀.le)
    (sinhProfile_nonneg (p := p) ht₀)

private theorem tendsto_dampedSinhSine {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (u : ℝ) :
    Tendsto (fun ε => dampedSinhSine p ε u) (𝓝[>] 0) (𝓝 (sineScale p * normalizedImage p u)) := by
  rw [sineScale, ← sinhProfile_sine hp hp₁ u]
  unfold dampedSinhSine
  apply tendsto_integral_filter_of_dominated_convergence (sinhProfile p)
  · exact Eventually.of_forall fun ε =>
      (by unfold sinhProfile; fun_prop : Measurable (fun t : ℝ => sinhProfile p t *
        Real.exp (-ε * t) * Real.sin (u * t))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (sinhProfile_nonneg ht₀)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_damped_sine_le hε.le ht₀.le)
      (sinhProfile_nonneg (p := p) ht₀)
  · exact sinhProfile_integrable hp hp₁
  · exact Eventually.of_forall fun t => by
      have hc : ContinuousAt (fun ε : ℝ => sinhProfile p t * Real.exp (-ε * t) *
          Real.sin (u * t)) 0 := by fun_prop
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using h

private theorem dampedDeficitSine_eq {p ε : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hε : 0 < ε) (u : ℝ) :
    dampedDeficitSine p ε u = dampedPowerSine p ε u - dampedSinhSine p ε u := by
  have hPow : IntegrableOn (fun t : ℝ => t ^ (-p) * Real.exp (-ε * t) * Real.sin (u * t))
      (Ioi 0) := by
    have hExp : IntegrableOn (fun t : ℝ => t ^ (-p) * Real.exp (-ε * t)) (Ioi 0) := by
      simpa only [sub_sub_cancel_left] using integrable_gamma_exp (sub_pos.mpr hp₁) hε
    refine hExp.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    have hn : 0 ≤ t ^ (-p) * Real.exp (-ε * t) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (u * t)) hn
  have hSinh := damped_sine_integrable (g := sinhProfile p) (by unfold sinhProfile; fun_prop)
    (sinhProfile_integrable hp hp₁) (fun _ ht => sinhProfile_nonneg ht) hε.le u
  unfold dampedDeficitSine dampedPowerSine dampedSinhSine
  rw [← integral_sub hPow hSinh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only [deficitProfile]
  ring

noncomputable def normalizedCumulative (p U : ℝ) : ℝ :=
  ∫ u : ℝ in Ioo 0 U, u * (u ^ (p - 1) - normalizedImage p u)

private theorem tendsto_damped_deficit_integral {p U : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hU : 0 < U) :
    Tendsto (fun ε => ∫ u : ℝ in Ioo 0 U, u * dampedDeficitSine p ε u)
      (𝓝[>] 0) (𝓝 (sineScale p * normalizedCumulative p U)) := by
  let B := ∫ t : ℝ in Ioi 0, sinhProfile p t
  have hBound : IntegrableOn (fun u : ℝ => sineScale p * u ^ p + B * u) (Ioo 0 U) := by
    have hr := (intervalIntegral.integrableOn_Ioo_rpow_iff hU).mpr
      (show -1 < p by linarith)
    have hi : IntegrableOn (fun u : ℝ => u) (Ioo 0 U) :=
      (continuous_id.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    exact (hr.const_mul _).add (hi.const_mul _)
  unfold normalizedCumulative
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => sineScale p * u ^ p + B * u)
  · refine Eventually.of_forall fun ε => ?_
    have hm : Measurable (fun z : ℝ × ℝ => deficitProfile p z.2 *
        Real.exp (-ε * z.2) * Real.sin (z.1 * z.2)) := by
      unfold deficitProfile sinhProfile
      fun_prop
    exact (measurable_id.mul (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu₀ : 0 < u := hu.1
    obtain ⟨hP₀, hP⟩ := dampedPowerSine_bounds hp hp₁ hε₀ hu₀
    have hS := dampedSinhSine_bound hp hp₁ hε₀.le u
    rw [dampedDeficitSine_eq hp hp₁ hε₀, Real.norm_eq_abs, abs_mul, abs_of_pos hu₀]
    calc
      _ ≤ u * (|dampedPowerSine p ε u| + |dampedSinhSine p ε u|) := by
        apply mul_le_mul_of_nonneg_left _ hu₀.le
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (dampedPowerSine p ε u) (-dampedSinhSine p ε u)
      _ ≤ u * (sineScale p * u ^ (p - 1) + B) := by
        rw [abs_of_nonneg hP₀]
        exact mul_le_mul_of_nonneg_left (add_le_add hP hS) hu₀.le
      _ = _ := by
        rw [show u ^ p = u ^ (p - 1) * u by
          rw [← Real.rpow_add_one hu₀.ne', sub_add_cancel]]
        ring
  · exact hBound
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu₀ : 0 < u := hu.1
    have hlim := ((tendsto_dampedPowerSine hp hp₁ hu₀).sub
      (tendsto_dampedSinhSine hp hp₁ u)).const_mul u
    have he : u * (sineScale p * u ^ (p - 1) - sineScale p * normalizedImage p u) =
        sineScale p * (u * (u ^ (p - 1) - normalizedImage p u)) := by ring
    rw [he] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [dampedDeficitSine_eq hp hp₁ hε]

private theorem integral_u_sine {U t : ℝ} (hU : 0 < U) (ht : 0 < t) :
    (∫ u : ℝ in Ioo 0 U, u * Real.sin (u * t)) = sineBracket U t / t ^ 2 := by
  have hd (u : ℝ) : HasDerivAt (fun u => sineBracket u t / t ^ 2)
      (u * Real.sin (u * t)) u := by
    have hx := (hasDerivAt_id u).mul_const t
    have h := (hx.sin.sub (hx.mul hx.cos)).div_const (t ^ 2)
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp [ht.ne']
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hU.le]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (by apply Continuous.intervalIntegrable; fun_prop :
      IntervalIntegrable (fun u : ℝ => u * Real.sin (u * t)) volume 0 U)
  simpa only [sineBracket, zero_mul, Real.sin_zero, sub_zero, zero_div] using h

private theorem damped_bracket_eq {p U ε : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hU : 0 < U) (hε : 0 < ε) :
    (∫ u : ℝ in Ioo 0 U, u * dampedDeficitSine p ε u) =
      ∫ t : ℝ in Ioi 0, (deficitProfile p t / t ^ 2 * sineBracket U t) * Real.exp (-ε * t) := by
  let μ := volume.restrict (Ioo (0 : ℝ) U)
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (z : ℝ × ℝ) := z.1 * (deficitProfile p z.2 * Real.exp (-ε * z.2) *
    Real.sin (z.1 * z.2))
  let G (z : ℝ × ℝ) := z.1 * (z.2 ^ (-p) * Real.exp (-ε * z.2))
  have hU' : Integrable (fun u : ℝ => u) μ :=
    (continuous_id.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hT : Integrable (fun t : ℝ => t ^ (-p) * Real.exp (-ε * t)) ν := by
    simpa only [IntegrableOn, sub_sub_cancel_left] using integrable_gamma_exp (sub_pos.mpr hp₁) hε
  have hGi : Integrable G (μ.prod ν) := hU'.mul_prod hT
  have hFm : Measurable F := by
    unfold F deficitProfile sinhProfile
    fun_prop
  have hFi : Integrable F (μ.prod ν) := by
    refine hGi.mono' hFm.aestronglyMeasurable ?_
    have hPos : ∀ᵐ z : ℝ × ℝ ∂μ.prod ν, 0 < z.1 ∧ 0 < z.2 := by
      have h1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1} :=
        measurableSet_lt measurable_const measurable_fst
      have h2 : MeasurableSet {z : ℝ × ℝ | 0 < z.2} :=
        measurableSet_lt measurable_const measurable_snd
      have hms : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := h1.inter h2
      apply (Measure.ae_prod_iff_ae_ae hms).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ⟨hu.1, ht⟩
    filter_upwards [hPos] with z hz
    have hd := deficitProfile_nonneg hp hz.2
    dsimp only [F, G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz.1, abs_mul, abs_of_nonneg (mul_nonneg hd
      (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hz.1.le
    calc
      _ ≤ (deficitProfile p z.2 * Real.exp (-ε * z.2)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hd (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (deficitProfile_le_power p _ hz.2) (Real.exp_pos _).le
  have hrow_u (u : ℝ) : (∫ t : ℝ, F (u, t) ∂ν) = u * dampedDeficitSine p ε u := by
    exact integral_const_mul _ _
  have hrow_t : ∀ᵐ t ∂ν, (∫ u : ℝ, F (u, t) ∂μ) =
      (deficitProfile p t / t ^ 2 * sineBracket U t) * Real.exp (-ε * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    calc
      _ = (deficitProfile p t * Real.exp (-ε * t)) *
          ∫ u : ℝ in Ioo 0 U, u * Real.sin (u * t) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u _
        dsimp [F]
        ring
      _ = _ := by rw [integral_u_sine hU ht₀]; ring
  calc
    _ = ∫ u : ℝ, (∫ t : ℝ, F (u, t) ∂ν) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun u => (hrow_u u).symm)
    _ = ∫ z, F z ∂μ.prod ν := (integral_prod F hFi).symm
    _ = ∫ t : ℝ, (∫ u : ℝ, F (u, t) ∂μ) ∂ν := integral_prod_symm F hFi
    _ = _ := integral_congr_ae hrow_t

private theorem tendsto_damped_bracket {p U : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hU : 0 < U) :
    Tendsto (fun ε => ∫ t : ℝ in Ioi 0,
      (deficitProfile p t / t ^ 2 * sineBracket U t) * Real.exp (-ε * t))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, deficitProfile p t / t ^ 2 * sineBracket U t)) := by
  let g (t : ℝ) := deficitProfile p t / t ^ 2 * sineBracket U t
  have hg : Measurable g := by unfold g deficitProfile sinhProfile sineBracket; fun_prop
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖)
  · exact Eventually.of_forall fun ε => (hg.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    change ‖g t * Real.exp (-ε * t)‖ ≤ ‖g t‖
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  · exact (integrable_deficit_bracket hp (by linarith) hU).norm
  · exact Eventually.of_forall fun t => by
      have hc : ContinuousAt (fun ε : ℝ => g t * Real.exp (-ε * t)) 0 := by fun_prop
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using h

theorem normalizedCumulative_pos {p U : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hU : 0 < U) :
    0 < normalizedCumulative p U := by
  have hlim := tendsto_damped_deficit_integral hp hp₁ hU
  have hlim' := tendsto_damped_bracket hp hp₁ hU
  have heq : (fun ε => ∫ u : ℝ in Ioo 0 U, u * dampedDeficitSine p ε u) =ᶠ[𝓝[>] 0]
      (fun ε => ∫ t : ℝ in Ioi 0,
        (deficitProfile p t / t ^ 2 * sineBracket U t) * Real.exp (-ε * t)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact damped_bracket_eq hp hp₁ hU hε
  have he := tendsto_nhds_unique (hlim.congr' heq) hlim'
  have hpos : 0 < sineScale p * normalizedCumulative p U := he.symm ▸
    integral_deficit_bracket_pos hp (by linarith) hU
  exact pos_of_mul_pos_right hpos (sineScale_pos hp hp₁).le

noncomputable def lineDensity (p s : ℝ) : ℝ := s ^ (p - 1) / Real.Gamma p

noncomputable def cumulativeDeficit (p L T : ℝ) : ℝ :=
  ∫ s : ℝ in Ioo 0 T, s * (lineDensity p s - GammaMeasure.imageDensity p L s)

private theorem imageDensity_eq_normalized (p : ℝ) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    GammaMeasure.imageDensity p L s =
      (2 * Real.pi / L) ^ (p - 1) / Real.Gamma p *
        normalizedImage p (L * s / (2 * Real.pi)) := by
  rw [GammaMeasure.imageDensity_eq_spectral p hL, GammaMeasure.gammaDensity, normalizedImage,
    show 2 * Real.pi / L = 2 * (Real.pi / L) by ring,
    Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity),
    show Real.pi * (L * s / (2 * Real.pi)) = L * s / 2 by field_simp [Real.pi_ne_zero]]
  ring

private theorem cumulativeDeficit_eq_normalized {p L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    cumulativeDeficit p L T =
      (2 * Real.pi / L) ^ (p + 1) / Real.Gamma p *
        normalizedCumulative p (T / (2 * Real.pi / L)) := by
  let η := 2 * Real.pi / L
  let f (s : ℝ) := s * (lineDensity p s - GammaMeasure.imageDensity p L s)
  have hη : 0 < η := by dsimp [η]; positivity
  have hTη : 0 < T / η := div_pos hT hη
  have hscale := intervalIntegral.integral_comp_mul_left (a := 0) (b := T / η) f hη.ne'
  rw [mul_zero, show η * (T / η) = T by field_simp [hη.ne'], smul_eq_mul] at hscale
  have hpoint (u : ℝ) (hu : 0 < u) : f (η * u) =
      η ^ p / Real.Gamma p * (u * (u ^ (p - 1) - normalizedImage p u)) := by
    unfold f lineDensity
    rw [Real.mul_rpow hη.le hu.le, imageDensity_eq_normalized p hL,
      show L * (η * u) / (2 * Real.pi) = u by
        dsimp [η]; field_simp [hL.ne', Real.pi_ne_zero],
      show η ^ p = η ^ (p - 1) * η by
        rw [← Real.rpow_add_one hη.ne', sub_add_cancel]]
    change η * u * (η ^ (p - 1) * u ^ (p - 1) / Real.Gamma p -
      η ^ (p - 1) / Real.Gamma p * normalizedImage p u) = _
    ring
  calc
    _ = ∫ s : ℝ in (0 : ℝ)..T, f s := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      rfl
    _ = η * ∫ u : ℝ in (0 : ℝ)..(T / η), f (η * u) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
    _ = η * ∫ u : ℝ in Ioo 0 (T / η), f (η * u) := by
      rw [intervalIntegral.integral_of_le hTη.le, integral_Ioc_eq_integral_Ioo]
    _ = η * ∫ u : ℝ in Ioo 0 (T / η),
        (η ^ p / Real.Gamma p) * (u * (u ^ (p - 1) - normalizedImage p u)) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      exact fun u hu => hpoint u hu.1
    _ = _ := by
      rw [integral_const_mul, ← mul_assoc, ← mul_div_assoc, mul_comm η (η ^ p),
        ← Real.rpow_add_one hη.ne']
      rfl

/-- The actual Gamma density has strictly positive cumulative signed
deficit at each finite truncation in the subunit range. -/
theorem cumulativeDeficit_pos {p L T : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hL : 0 < L) (hT : 0 < T) : 0 < cumulativeDeficit p L T := by
  rw [cumulativeDeficit_eq_normalized hL hT]
  have hη : 0 < 2 * Real.pi / L := by positivity
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hη _) (Real.Gamma_pos_of_pos hp))
    (normalizedCumulative_pos hp hp₁ (div_pos hT hη))

theorem cumulativeDeficit_nonneg {p L T : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hL : 0 < L) (hT : 0 < T) : 0 ≤ cumulativeDeficit p L T := by
  rcases lt_or_eq_of_le hp₁ with h | rfl
  · exact (cumulativeDeficit_pos hp h hL hT).le
  · unfold cumulativeDeficit
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [lineDensity, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, GammaMeasure.imageDensity_one]
    exact mul_nonneg hs.1.le (sub_nonneg.mpr (Real.tanh_lt_one _).le)

end ACS12.GammaDeficit

end CumulativeDeficit

section CumulativeWeight

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter
open scoped Topology

noncomputable def signedDensity (p L s : ℝ) : ℝ :=
  lineDensity p s - GammaMeasure.imageDensity p L s

noncomputable def signedFirstDensity (p L s : ℝ) : ℝ :=
  s ^ p / Real.Gamma p - s * GammaMeasure.imageDensity p L s

theorem signedFirstDensity_eq {p L s : ℝ} (hs : 0 < s) :
    signedFirstDensity p L s = s * signedDensity p L s := by
  rw [signedFirstDensity, signedDensity, lineDensity,
    show s ^ p = s ^ (p - 1) * s by rw [← Real.rpow_add_one hs.ne', sub_add_cancel]]
  ring

private theorem continuous_signedFirstDensity {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    Continuous (signedFirstDensity p L) := by
  unfold signedFirstDensity
  exact ((Real.continuous_rpow_const hp.le).div_const _).sub
    (continuous_id.mul (GammaMeasure.continuous_imageDensity hp hL))

private noncomputable def signedPrimitive (p L t : ℝ) : ℝ :=
  ∫ s : ℝ in (0 : ℝ)..t, signedFirstDensity p L s

private theorem signedPrimitive_nonneg {p L t : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hL : 0 < L) (ht : 0 < t) : 0 ≤ signedPrimitive p L t := by
  unfold signedPrimitive
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  have h : (∫ s : ℝ in Ioo 0 t, signedFirstDensity p L s) = cumulativeDeficit p L t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    exact fun s hs => signedFirstDensity_eq hs.1
  rw [h]
  exact cumulativeDeficit_nonneg hp hp₁ hL ht

/-- A bounded-at-zero nonnegative smooth decreasing weight integrates
nonnegatively against the signed first density. -/
theorem signedFirstDensity_test_nonneg {p L : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hf₀ : ∀ s > 0, 0 ≤ f s) (hAnti : AntitoneOn f (Ioi 0))
    {B : ℝ} (hB : ∀ s ∈ Ioc (0 : ℝ) 1, |f s| ≤ B)
    (hInt : IntegrableOn (fun s : ℝ => signedFirstDensity p L s * f s) (Ioi 0)) :
    0 ≤ ∫ s : ℝ in Ioi 0, signedFirstDensity p L s * f s := by
  let σ := signedFirstDensity p L
  let H := signedPrimitive p L
  let g (s : ℝ) := σ s * f s
  have hσ : Continuous σ := continuous_signedFirstDensity hp hL
  have hHd (s : ℝ) : HasDerivAt H (σ s) s := (hσ.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun s => (hHd s).continuousAt
  have hfd (s : ℝ) (hs : 0 < s) : HasDerivAt f (deriv f s) s :=
    (hf.differentiableOn_one.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
  have hcont_deriv : ContinuousOn (deriv f) (Ioi 0) :=
    hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hderiv (s : ℝ) (hs : 0 < s) : deriv f s ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hs)]
    exact hAnti.derivWithin_nonpos
  have hHpos (s : ℝ) (hs : 0 < s) : 0 ≤ H s := signedPrimitive_nonneg hp hp₁ hL hs
  have hnear : Tendsto (fun a : ℝ => H a * f a) (𝓝[>] 0) (𝓝 0) := by
    have hH0 := hH.continuousAt (x := 0)
    have hlim := hH0.tendsto.norm.const_mul B
    simp only [H, signedPrimitive, intervalIntegral.integral_same, norm_zero, mul_zero] at hlim
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hlim.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 1 from Iio_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds] with a ha ha₁
    have hbound := hB a ⟨ha, ha₁.le⟩
    rw [norm_mul, mul_comm B, Real.norm_eq_abs (f a)]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  have hfinite (T : ℝ) (hT : 0 < T) : 0 ≤ ∫ s : ℝ in (0 : ℝ)..T, g s := by
    have hintT : IntervalIntegrable g volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (hInt.mono_set Ioc_subset_Ioi_self)
    have hq := intervalIntegral.continuousOn_primitive_interval' hintT (a := 0) left_mem_uIcc
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc (0 : ℝ) T] 0 := by
      rw [nhdsWithin]
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < T from Iio_mem_nhds hT).filter_mono
        nhdsWithin_le_nhds]
        with a ha haT
      exact mem_uIcc_of_le ha.le haT.le
    have hq0 := ((hq 0 left_mem_uIcc).tendsto).mono_left hnhds
    simp only [intervalIntegral.integral_same] at hq0
    have hUpper := (tendsto_const_nhds (x := ∫ s : ℝ in (0 : ℝ)..T, g s)).sub hq0
    have hLower := hnear.neg
    simp only [sub_zero] at hUpper
    simp only [neg_zero] at hLower
    apply le_of_tendsto_of_tendsto hLower hUpper
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < T from Iio_mem_nhds hT).filter_mono
        nhdsWithin_le_nhds]
      with a ha haT
    have ha₀ : 0 < a := ha
    have haT' : a < T := haT
    have hsub : uIcc a T ⊆ Ioi 0 := by
      rw [uIcc_of_le haT'.le]
      exact fun x hx => ha₀.trans_le hx.1
    have hInt' : IntervalIntegrable (fun s : ℝ => H s * deriv f s) volume a T :=
      (hH.continuousOn.mul (hcont_deriv.mono hsub)).intervalIntegrable
    have hIntg : IntervalIntegrable g volume a T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haT'.le).mpr
        (hInt.mono_set fun x hx => ha₀.trans hx.1)
    have hIBP := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := T)
      (fun s hs => (hHd s).mul (hfd s (hsub hs))) (hIntg.add hInt')
    rw [intervalIntegral.integral_add hIntg hInt'] at hIBP
    have hnonpos : (∫ s : ℝ in a..T, H s * deriv f s) ≤ 0 :=
      by
        rw [intervalIntegral.integral_of_le haT'.le]
        apply integral_nonpos_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonpos_of_nonneg_of_nonpos (hHpos s (ha₀.trans hs.1)) (hderiv s (ha₀.trans hs.1))
    have haInt : IntervalIntegrable g volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀.le).mpr
        (hInt.mono_set Ioc_subset_Ioi_self)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals haInt hIntg
    change (∫ s : ℝ in a..T, g s) + (∫ s : ℝ in a..T, H s * deriv f s) =
      H T * f T - H a * f a at hIBP
    linarith [mul_nonneg (hHpos T hT) (hf₀ T hT)]
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact hfinite T hT

end ACS12.GammaDeficit

end CumulativeWeight

section GammaRadialComparison

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter
open scoped Topology
open ACS12.GammaMeasure (imageDensity imagePotential imageSlope imageSelf
  imagePotential_integrable imageSlope_integrable tendsto_line_sub_imagePotential)

theorem lineDensity_exp_integrable {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => lineDensity p s * Real.exp (-s * t)) (Ioi 0) := by
  refine ((integrable_gamma_exp hp ht).div_const (Real.Gamma p)).congr ?_
  exact Eventually.of_forall fun s => by
    dsimp [lineDensity]
    rw [show -t * s = -s * t by ring]
    ring

theorem lineDensity_exp_integral {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (∫ s : ℝ in Ioi 0, lineDensity p s * Real.exp (-s * t)) = t ^ (-p) := by
  calc
    _ = (∫ s : ℝ in Ioi 0, s ^ (p - 1) * Real.exp (-t * s)) / Real.Gamma p := by
      rw [← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp [lineDensity]
      rw [show -s * t = -t * s by ring]
      ring
    _ = _ := by rw [gamma_exp_integral hp ht, mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hp).ne']

theorem signedDensity_exp_integrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => signedDensity p L s * Real.exp (-s * t)) (Ioi 0) := by
  refine ((lineDensity_exp_integrable hp ht).sub (imagePotential_integrable hp hL ht)).congr ?_
  exact Eventually.of_forall fun s => by dsimp [signedDensity]; ring

theorem signedDensity_exp_integral {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    (∫ s : ℝ in Ioi 0, signedDensity p L s * Real.exp (-s * t)) =
      t ^ (-p) - imagePotential p L t := by
  rw [← lineDensity_exp_integral hp ht, imagePotential,
    ← integral_sub (lineDensity_exp_integrable hp ht) (imagePotential_integrable hp hL ht)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp [signedDensity]
  ring

private theorem signedFirstDensity_exp_integrable {p L t : ℝ} (hp : 0 < p)
    (hL : 0 < L) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => signedFirstDensity p L s * Real.exp (-s * t)) (Ioi 0) := by
  have h := integrable_gamma_exp (a := p + 1) (by positivity) ht
  simp only [add_sub_cancel_right] at h
  refine ((h.div_const (Real.Gamma p)).sub (imageSlope_integrable hp hL ht)).congr ?_
  exact Eventually.of_forall fun s => by dsimp [signedFirstDensity]; rw [show -t * s = -s * t by ring]; ring

private theorem signedFirstDensity_exp_integral_one {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    (∫ s : ℝ in Ioi 0, signedFirstDensity p L s * Real.exp (-s)) = p - imageSlope p L 1 := by
  have h := integrable_gamma_exp (a := p + 1) (by positivity : 0 < p + 1) (by norm_num : 0 < (1 : ℝ))
  simp only [add_sub_cancel_right, neg_one_mul] at h
  have hline : (∫ s : ℝ in Ioi 0, (s ^ p * Real.exp (-s)) / Real.Gamma p) = p := by
    have hg := gamma_exp_integral (a := p + 1) (by positivity : 0 < p + 1)
      (by norm_num : 0 < (1 : ℝ))
    simp only [add_sub_cancel_right, neg_one_mul, Real.one_rpow, mul_one] at hg
    rw [integral_div, hg, Real.Gamma_add_one hp.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hp).ne']
  have hi := imageSlope_integrable hp hL (show 0 < (1 : ℝ) by norm_num)
  calc
    _ = (∫ s : ℝ in Ioi 0, (s ^ p * Real.exp (-s)) / Real.Gamma p) -
        imageSlope p L 1 := by
      rw [imageSlope, ← integral_sub (h.div_const _) hi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp [signedFirstDensity]
      simp only [mul_one]
      ring
    _ = _ := by rw [hline]

private noncomputable def radialWeight (p τ s : ℝ) : ℝ :=
  p * ((Real.exp (-τ * s) - Real.exp (-s)) / s) + Real.exp (-s)

private theorem radialWeight_eq_integral (p τ : ℝ) {s : ℝ} (hs : 0 < s) :
    radialWeight p τ s = p * (∫ x : ℝ in τ..1, Real.exp (-s * x)) + Real.exp (-s) := by
  have hDer (x : ℝ) : HasDerivAt (fun x => Real.exp (-s * x) / (-s)) (Real.exp (-s * x)) x := by
    refine ((((hasDerivAt_id x).const_mul (-s)).exp).div_const (-s)).congr_deriv ?_
    simp only [id_eq]
    field_simp [hs.ne']
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDer x)
    (by apply Continuous.intervalIntegrable; fun_prop :
      IntervalIntegrable (fun x : ℝ => Real.exp (-s * x)) volume τ 1)
  rw [radialWeight, h, mul_one, show -s * τ = -τ * s by ring]
  ring

private theorem radialWeight_nonneg {p τ s : ℝ} (hp : 0 < p) (hτ : τ ≤ 1) (hs : 0 < s) :
    0 ≤ radialWeight p τ s := by
  rw [radialWeight_eq_integral p τ hs]
  exact add_nonneg (mul_nonneg hp.le (intervalIntegral.integral_nonneg hτ (fun _ _ =>
    (Real.exp_pos _).le))) (Real.exp_pos _).le

private theorem radialWeight_antitone {p τ : ℝ} (hp : 0 < p) (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1) :
    AntitoneOn (radialWeight p τ) (Ioi 0) := by
  intro s hs t ht hst
  rw [radialWeight_eq_integral p τ ht, radialWeight_eq_integral p τ hs]
  apply add_le_add _ (Real.exp_le_exp.mpr (by linarith))
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply intervalIntegral.integral_mono_on hτ
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hst) (hτ₀.trans hx.1)])

private theorem radialWeight_bound {p τ s : ℝ} (hp : 0 < p) (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1)
    (hs : 0 < s) : |radialWeight p τ s| ≤ p + 1 := by
  rw [abs_of_nonneg (radialWeight_nonneg hp hτ hs), radialWeight_eq_integral p τ hs]
  have he := intervalIntegral.integral_mono_on hτ
    (by apply Continuous.intervalIntegrable; fun_prop :
      IntervalIntegrable (fun x : ℝ => Real.exp (-s * x)) volume τ 1)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun x hx =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
        (hτ₀.trans hx.1)))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at he
  have h := mul_le_mul_of_nonneg_left he hp.le
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le),
    mul_nonneg hp.le hτ₀]

private theorem radialWeight_pair_nonneg {p L τ : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hL : 0 < L) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    0 ≤ p * ((τ ^ (-p) - imagePotential p L τ) - (1 - imagePotential p L 1)) +
      (p - imageSlope p L 1) := by
  let e (t : ℝ) (s : ℝ) := signedDensity p L s * Real.exp (-s * t)
  let σ (s : ℝ) := signedFirstDensity p L s * Real.exp (-s)
  have heτ : IntegrableOn (e τ) (Ioi 0) := signedDensity_exp_integrable hp hL hτ
  have he₁ : IntegrableOn (e 1) (Ioi 0) := signedDensity_exp_integrable hp hL zero_lt_one
  have hσ : IntegrableOn σ (Ioi 0) := by
    simpa only [σ, mul_one] using signedFirstDensity_exp_integrable hp hL zero_lt_one
  have hInt : IntegrableOn (fun s : ℝ => p * (e τ s - e 1 s) + σ s) (Ioi 0) :=
    ((heτ.sub he₁).const_mul p).add hσ
  have he (s : ℝ) (hs : 0 < s) :
      signedFirstDensity p L s * radialWeight p τ s = p * (e τ s - e 1 s) + σ s := by
    rw [radialWeight]
    dsimp only [e, σ]
    rw [signedFirstDensity_eq hs]
    rw [show -s * τ = -τ * s by ring, mul_one]
    field_simp [hs.ne']
  have hInt' : IntegrableOn (fun s : ℝ => signedFirstDensity p L s * radialWeight p τ s) (Ioi 0) := by
    refine hInt.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (he s hs).symm
  have hSmooth : ContDiffOn ℝ 1 (radialWeight p τ) (Ioi 0) := by
    intro s hs
    have hs' : s ≠ 0 := (mem_Ioi.mp hs).ne'
    apply ContDiffAt.contDiffWithinAt
    unfold radialWeight
    fun_prop (disch := assumption)
  have h := signedFirstDensity_test_nonneg hp hp₁ hL hSmooth
    (fun _ hs => radialWeight_nonneg hp hτ₁ hs)
    (radialWeight_antitone hp hτ.le hτ₁)
    (fun _ hs => radialWeight_bound hp hτ.le hτ₁ hs.1) hInt'
  have hE : (∫ s : ℝ in Ioi 0, signedFirstDensity p L s * radialWeight p τ s) =
      ∫ s : ℝ in Ioi 0, p * (e τ s - e 1 s) + σ s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact he
  have hsum : (∫ s : ℝ in Ioi 0, p * (e τ s - e 1 s) + σ s) =
      p * ((∫ s : ℝ in Ioi 0, e τ s) - (∫ s : ℝ in Ioi 0, e 1 s)) +
        ∫ s : ℝ in Ioi 0, σ s := by
    calc
      _ = (∫ s : ℝ in Ioi 0, p * (e τ s - e 1 s)) + ∫ s : ℝ in Ioi 0, σ s :=
        integral_add ((heτ.sub he₁).const_mul p) hσ
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg (fun v : ℝ => p * v + ∫ s : ℝ in Ioi 0, σ s) (integral_sub heτ he₁)
  rw [hE, hsum] at h
  change 0 ≤ p * ((∫ s : ℝ in Ioi 0, signedDensity p L s * Real.exp (-s * τ)) -
    (∫ s : ℝ in Ioi 0, signedDensity p L s * Real.exp (-s * 1))) +
      ∫ s : ℝ in Ioi 0, signedFirstDensity p L s * Real.exp (-s) at h
  rw [signedDensity_exp_integral hp hL hτ, signedDensity_exp_integral hp hL zero_lt_one,
    Real.one_rpow, signedFirstDensity_exp_integral_one hp hL] at h
  exact h

/-- The slope at unit spacing is bounded by the corrected radial value times the exponent. -/
theorem imageSlope_le_corrected {p L : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hL : 0 < L) :
    imageSlope p L 1 ≤ p * (imagePotential p L 1 + imageSelf p L) := by
  have h := (((tendsto_line_sub_imagePotential hp hp₁ hL).sub_const
    (1 - imagePotential p L 1)).const_mul p).add_const (p - imageSlope p L 1)
  have hlim : 0 ≤ p * (imageSelf p L - (1 - imagePotential p L 1)) +
      (p - imageSlope p L 1) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), τ < 1 from Iio_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds] with τ hτ hτ₁
    exact radialWeight_pair_nonneg hp hp₁ hL hτ hτ₁.le
  linarith

end ACS12.GammaDeficit

end GammaRadialComparison

section GammaBoseWeight

namespace ACS12.GammaDeficit

open MeasureTheory Set
open CenteredCircle.AllN

noncomputable def tailDifference (b s : ℝ) : ℝ := scaledExpTail s b - scaledExpTail s 1

noncomputable def defectCore (b s : ℝ) : ℝ :=
  rightMixPolynomial s * tailDifference b s - (1 - b) * ((s / 4 + 5 / 4) * Real.exp (-s))

noncomputable def defectConstant (b : ℝ) : ℝ := (5 / 4) * (1 - b)

noncomputable def defectWeight (b s : ℝ) : ℝ := (defectConstant b + defectCore b s) / s

private theorem hasDerivAt_rightMixPolynomial (s : ℝ) :
    HasDerivAt rightMixPolynomial (1 - (1 + s / 4) * Real.exp (-s)) s := by
  refine ((hasDerivAt_polyB s).sub ((hasDerivAt_polyA s).div_const 4)).congr_deriv ?_
  ring

private theorem rightMixPolynomial_div_monotone :
    MonotoneOn (fun s : ℝ => rightMixPolynomial s / s) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro s hs
    exact ((hasDerivAt_rightMixPolynomial s).div (hasDerivAt_id s)
      (mem_Ioi.mp hs).ne').continuousAt.continuousWithinAt
  · intro s hs
    have hs₀ : 0 < s := by simpa only [interior_Ioi, mem_Ioi] using hs
    exact ((hasDerivAt_rightMixPolynomial s).div (hasDerivAt_id s)
      hs₀.ne').differentiableAt.differentiableWithinAt
  · intro s hs
    have hs₀ : 0 < s := by simpa only [interior_Ioi, mem_Ioi] using hs
    have h := ((hasDerivAt_rightMixPolynomial s).div (hasDerivAt_id s) hs₀.ne').deriv
    change deriv (fun x => rightMixPolynomial x / x) s = _ at h
    rw [h]
    apply div_nonneg _ (sq_nonneg s)
    have he : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hs₀.le)
      (Real.exp_pos (-s)).le
    rw [he] at h
    have h₀ : 0 ≤ s ^ 2 * Real.exp (-s) := by positivity
    simp only [id_eq, mul_one, rightMixPolynomial, polyA, polyB]
    nlinarith only [h, h₀]

private theorem rightMixPolynomial_div_bounds {s : ℝ} (hs : 0 < s) :
    0 ≤ rightMixPolynomial s / s ∧ rightMixPolynomial s / s ≤ 1 := by
  refine ⟨(div_pos (rightMixPolynomial_pos hs) hs).le, (div_le_one hs).mpr ?_⟩
  unfold rightMixPolynomial polyB
  linarith [polyA_pos hs, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)]

private theorem neg_deriv_expTailFactor_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ -deriv expTailFactor x ∧ -deriv expTailFactor x ≤ 1 := by
  refine ⟨neg_nonneg.mpr ?_, ?_⟩
  · rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
    exact strictAntiOn_expTailFactor.antitoneOn.derivWithin_nonpos
  · rw [(hasDerivAt_expTailFactor hx).deriv, ← neg_div, div_le_iff₀ (sq_pos_of_pos (expTail_den_pos hx))]
    have h := mul_le_mul_of_nonneg_right ((Real.add_one_lt_exp hx.ne').le) (Real.exp_pos x).le
    nlinarith only [h]

private theorem tailDifference_continuousOn {b s : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hs : 0 < s) :
    ContinuousOn (fun x : ℝ => -deriv expTailFactor (s * x)) (uIcc b 1) := by
  have hpos (x : ℝ) (hx : x ∈ uIcc b 1) : 0 < s*x := by
    rw [uIcc_of_le hb₁] at hx
    exact mul_pos hs (hb.trans_le hx.1)
  have he : EqOn (fun x : ℝ => -deriv expTailFactor (s * x))
      (fun x : ℝ => -((Real.exp (s*x) - 1 - (s*x)*Real.exp (s*x)) /
        (Real.exp (s*x) - 1)^2)) (uIcc b 1) := by
    intro x hx
    dsimp only
    rw [(hasDerivAt_expTailFactor (hpos x hx)).deriv]
  apply ContinuousOn.congr _ he
  intro x hx
  have hne := pow_ne_zero 2 (expTail_den_pos (hpos x hx)).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)

private theorem tailDifference_eq_integral {b s : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hs : 0 < s) : tailDifference b s = ∫ x : ℝ in b..1, -deriv expTailFactor (s * x) := by
  have hSub : uIcc b 1 ⊆ Ioi 0 := by
    rw [uIcc_of_le hb₁]
    exact fun x hx => hb.trans_le hx.1
  have hD (x : ℝ) (hx : x ∈ uIcc b 1) :
      HasDerivAt (fun y : ℝ => -(expTailFactor (s * y) / s)) (-deriv expTailFactor (s * x)) x := by
    have h := (((hasDerivAt_expTailFactor (mul_pos hs (hSub hx))).comp x
      ((hasDerivAt_id x).const_mul s)).div_const s).neg
    refine h.congr_deriv ?_
    rw [(hasDerivAt_expTailFactor (mul_pos hs (hSub hx))).deriv]
    field_simp [hs.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (tailDifference_continuousOn hb hb₁ hs).intervalIntegrable, tailDifference,
    scaledExpTail_eq_factor hs, scaledExpTail_eq_factor hs]
  ring

private theorem tailDifference_bounds {b s : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hs : 0 < s) :
    0 ≤ tailDifference b s ∧ tailDifference b s ≤ 1 - b := by
  rw [tailDifference_eq_integral hb hb₁ hs]
  refine ⟨intervalIntegral.integral_nonneg hb₁ (fun x hx =>
    (neg_deriv_expTailFactor_bounds (mul_pos hs (hb.trans_le hx.1))).1), ?_⟩
  have h := intervalIntegral.integral_mono_on (μ := volume) hb₁
    (tailDifference_continuousOn hb hb₁ hs).intervalIntegrable
    (intervalIntegrable_const (c := (1 : ℝ)))
    (fun x hx => (neg_deriv_expTailFactor_bounds (mul_pos hs (hb.trans_le hx.1))).2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using h

private theorem tailDifference_antitone {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    AntitoneOn (tailDifference b) (Ioi 0) := by
  intro s hs t ht hst
  rw [tailDifference_eq_integral hb hb₁ ht, tailDifference_eq_integral hb hb₁ hs]
  apply intervalIntegral.integral_mono_on hb₁ (tailDifference_continuousOn hb hb₁ ht).intervalIntegrable
    (tailDifference_continuousOn hb hb₁ hs).intervalIntegrable
  intro x hx
  have hx₀ := hb.trans_le hx.1
  apply neg_le_neg
  exact (LowScalar.expTail_convex.monotoneOn_deriv
    (fun _ hx => (hasDerivAt_expTailFactor hx).differentiableAt))
    (mul_pos hs hx₀) (mul_pos ht hx₀) (mul_le_mul_of_nonneg_right hst hx₀.le)

private theorem defectWeight_eq {b s : ℝ} (hs : 0 < s) :
    defectWeight b s = (1 - b) - (rightMixPolynomial s / s) * ((1 - b) - tailDifference b s) := by
  unfold defectWeight defectConstant defectCore rightMixPolynomial polyA polyB
  field_simp [hs.ne']
  ring

theorem defectWeight_bounds {b s : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hs : 0 < s) :
    0 ≤ defectWeight b s ∧ defectWeight b s ≤ 1 - b := by
  rw [defectWeight_eq hs]
  obtain ⟨hv, hv₁⟩ := rightMixPolynomial_div_bounds hs
  obtain ⟨hd, hd₁⟩ := tailDifference_bounds hb hb₁ hs
  have hcost := sub_nonneg.mpr hd₁
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hcost hv₁).trans (by linarith)),
    sub_le_self _ (mul_nonneg hv hcost)⟩

theorem defectWeight_antitone {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    AntitoneOn (defectWeight b) (Ioi 0) := by
  intro s hs t ht hst
  rw [defectWeight_eq ht, defectWeight_eq hs]
  apply sub_le_sub_left
  apply mul_le_mul (rightMixPolynomial_div_monotone hs ht hst)
    (sub_le_sub_left (tailDifference_antitone hb hb₁ hs ht hst) _)
    (sub_nonneg.mpr (tailDifference_bounds hb hb₁ hs).2) (rightMixPolynomial_div_bounds ht).1

theorem contDiffOn_defectWeight {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ 1 (defectWeight b) (Ioi 0) := by
  intro s hs
  have hs₀ : 0 < s := hs
  have hne : s ≠ 0 := hs₀.ne'
  have h₁ := (expTail_den_pos hs₀).ne'
  have h₂ := (expTail_den_pos (mul_pos hs₀ hb)).ne'
  apply ContDiffAt.contDiffWithinAt
  unfold defectWeight defectCore tailDifference rightMixPolynomial polyA polyB scaledExpTail
  simp only [mul_one]
  fun_prop (disch := assumption)

end ACS12.GammaDeficit

end GammaBoseWeight
