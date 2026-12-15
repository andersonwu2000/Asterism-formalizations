import ACS12.Constants
import ACS12.Kernels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-! The line comparison, integrated against a power. -/

section LowScalar

namespace ACS12.LowScalar

open MeasureTheory Set

def massPolynomial (p b : ℝ) : ℝ :=
  (3 * p + 6) * b ^ 3 + 2 * p * b ^ 2 + (p - 4) * b - 2

/-- The actual finite-row estimate has to establish positivity of this
polynomial. Its numerical consequence follows by a direct factorization. -/
theorem two_thirds_lt_of_massPolynomial_pos {p b : ℝ} (hp : p ≤ 1) (hb : 0 < b)
    (hQ : 0 < massPolynomial p b) : 2 / 3 < b := by
  have hQp : massPolynomial 1 b - massPolynomial p b =
      (1 - p) * (3 * b ^ 3 + 2 * b ^ 2 + b) := by
    unfold massPolynomial
    ring
  have hQle : massPolynomial p b ≤ massPolynomial 1 b := by
    rw [← sub_nonneg, hQp]
    exact mul_nonneg (sub_nonneg.mpr hp) (by positivity)
  have hQ1 : massPolynomial 1 b =
      (b - 2 / 3) * (9 * b ^ 2 + 8 * b + 7 / 3) - 4 / 9 := by
    unfold massPolynomial
    ring
  by_contra! h
  have hprod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (show 0 ≤ 9 * b ^ 2 + 8 * b + 7 / 3 by positivity)
  linarith

/-- Mellin transport across a negative-to-positive crossing. This lemma
compares the weighted and unweighted signed integrals on the same measure. -/
theorem mellin_crossing_bound {μ : Measure ℝ} {f : ℝ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : p ≤ 1)
    (hf : IntegrableOn f (Ioi 0) μ)
    (hfp : IntegrableOn (fun x => x ^ (p - 1) * f x) (Ioi 0) μ)
    (hleft : ∀ x ∈ Ioo 0 c, f x ≤ 0) (hright : ∀ x ∈ Ioi c, 0 ≤ f x) :
    (∫ x in Ioi (0 : ℝ), x ^ (p - 1) * f x ∂μ) ≤
      c ^ (p - 1) * ∫ x in Ioi (0 : ℝ), f x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae hfp (hf.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rcases lt_trichotomy x c with h | rfl | h
  · exact mul_le_mul_of_nonpos_right (Real.rpow_le_rpow_of_nonpos hx0 h.le (sub_nonpos.mpr hp))
      (hleft x ⟨hx0, h⟩)
  · rfl
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc h.le (sub_nonpos.mpr hp))
      (hright x h)

theorem mellin_crossing_neg {μ : Measure ℝ} {f : ℝ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : p ≤ 1)
    (hf : IntegrableOn f (Ioi 0) μ)
    (hfp : IntegrableOn (fun x => x ^ (p - 1) * f x) (Ioi 0) μ)
    (hleft : ∀ x ∈ Ioo 0 c, f x ≤ 0) (hright : ∀ x ∈ Ioi c, 0 ≤ f x)
    (hnegative : (∫ x in Ioi (0 : ℝ), f x ∂μ) < 0) :
    (∫ x in Ioi (0 : ℝ), x ^ (p - 1) * f x ∂μ) < 0 :=
  (mellin_crossing_bound hc hp hf hfp hleft hright).trans_lt
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hc _) hnegative)

end ACS12.LowScalar

end LowScalar

section PositiveDensity

namespace CenteredCircle.AllN

open MeasureTheory Filter Set
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

noncomputable def densityMeasure (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun u => ENNReal.ofReal (g u))

theorem densityMeasure_positive_support (g : ℝ → ℝ) (hg : Measurable g) :
    ∀ᵐ u ∂densityMeasure g, 0 < u := by
  have hweight : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hg
  apply (ae_withDensity_iff (μ := volume.restrict (Ioi (0 : ℝ))) hweight).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  intro _
  exact hu

theorem densityMeasure_ne_zero (g : ℝ → ℝ) (hg : Measurable g)
    (hpos : ∀ u, 0 < u → 0 < g u) : densityMeasure g ≠ 0 := by
  haveI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by
    intro hz
    have hm := congrArg (fun ν : Measure ℝ => ν univ) hz
    simp at hm⟩
  intro hz
  have hae := (withDensity_eq_zero_iff
    (ENNReal.measurable_ofReal.comp hg).aemeasurable).mp hz
  obtain ⟨u, hu, heq⟩ := ((ae_restrict_mem measurableSet_Ioi).and hae).exists
  have hgt : 0 < ENNReal.ofReal (g u) := ENNReal.ofReal_pos.mpr (hpos u hu)
  exact hgt.ne' heq

theorem laplace_density_integral (g : ℝ → ℝ) (hg : Measurable g)
    (hg0 : ∀ u, 0 < u → 0 ≤ g u) (t : ℝ) :
    laplaceKernel (densityMeasure g) t =
      ∫ u : ℝ in Ioi 0, g u * Real.exp (-u * t) := by
  unfold laplaceKernel densityMeasure
  have hweight : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hg
  rw [integral_withDensity_eq_integral_toReal_smul
    (μ := volume.restrict (Ioi (0 : ℝ))) hweight
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [ENNReal.toReal_ofReal (hg0 u hu), smul_eq_mul]

theorem integrable_weighted_exponential (g : ℝ → ℝ) (C t : ℝ)
    (hg : Measurable g) (hg0 : ∀ u, 0 < u → 0 ≤ g u)
    (hbound : ∀ u, 0 < u → g u ≤ C * u ^ 2) (ht : 0 < t) :
    IntegrableOn (fun u => g u * Real.exp (-u * t)) (Ioi 0) := by
  have hexp : Measurable (fun u : ℝ => Real.exp (-u * t)) := by fun_prop
  apply ((integrable_power_exponential 2 t ht).const_mul C).mono'
    (hg.mul hexp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (hg0 u hu) (Real.exp_pos _).le)]
  calc
    g u * Real.exp (-u * t) ≤ (C * u ^ 2) * Real.exp (-u * t) :=
      mul_le_mul_of_nonneg_right (hbound u hu) (Real.exp_pos _).le
    _ = C * (u ^ 2 * Real.exp (-u * t)) := by ring

theorem integrable_exp_density (g : ℝ → ℝ) (C t : ℝ)
    (hg : Measurable g) (hg0 : ∀ u, 0 < u → 0 ≤ g u)
    (hbound : ∀ u, 0 < u → g u ≤ C * u ^ 2) (ht : 0 < t) :
    Integrable (fun u => Real.exp (-u * t)) (densityMeasure g) := by
  have hweight : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hg
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul'
    (μ := volume.restrict (Ioi (0 : ℝ))) hweight
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply (integrable_weighted_exponential g C t hg hg0 hbound ht).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [ENNReal.toReal_ofReal (hg0 u hu), smul_eq_mul]

theorem laplace_density_cubic_bound (g : ℝ → ℝ) (C t : ℝ)
    (hg : Measurable g) (hg0 : ∀ u, 0 < u → 0 ≤ g u)
    (hbound : ∀ u, 0 < u → g u ≤ C * u ^ 2) (ht : 0 < t) :
    laplaceKernel (densityMeasure g) t ≤ (2 * C) / t ^ 3 := by
  rw [laplace_density_integral g hg hg0 t]
  calc
    (∫ u : ℝ in Ioi 0, g u * Real.exp (-u * t)) ≤
        ∫ u : ℝ in Ioi 0, C * (u ^ 2 * Real.exp (-u * t)) := by
      apply integral_mono_ae (integrable_weighted_exponential g C t hg hg0 hbound ht)
        ((integrable_power_exponential 2 t ht).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hm := mul_le_mul_of_nonneg_right (hbound u hu) (Real.exp_pos (-u * t)).le
      simpa only [mul_assoc] using hm
    _ = (2 * C) / t ^ 3 := by
      rw [integral_const_mul, integral_power_exponential 2 t ht]
      norm_num
      ring

theorem summable_laplace_density (g : ℝ → ℝ) (C t s : ℝ)
    (hg : Measurable g) (hg0 : ∀ u, 0 < u → 0 ≤ g u)
    (hbound : ∀ u, 0 < u → g u ≤ C * u ^ 2)
    (hC : 0 ≤ C) (ht : 0 < t) (hs : 0 < s) :
    Summable (fun j : ℕ => laplaceKernel (densityMeasure g) (t + j * s)) := by
  apply summable_of_cubic_decay (laplaceKernel (densityMeasure g)) (2 * C) t s
    (by positivity) ht hs
  · intro x _
    exact integral_nonneg (fun u => (Real.exp_pos _).le)
  · intro x hx
    exact laplace_density_cubic_bound g C x hg hg0 hbound hx

end CenteredCircle.AllN

end PositiveDensity

section IntegralProductComparison

namespace CenteredCircle.AllN

open MeasureTheory Filter

theorem integral_four_terms {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h k : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) (a b c d : ℝ) :
    (∫ x, a * f x + b * g x - c * h x - d * k x ∂μ) =
      a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) -
        c * (∫ x, h x ∂μ) - d * (∫ x, k x ∂μ) := by
  have hab : Integrable (fun x => a * f x + b * g x) μ :=
    (hf.const_mul a).add (hg.const_mul b)
  have habc : Integrable (fun x => a * f x + b * g x - c * h x) μ :=
    hab.sub (hh.const_mul c)
  rw [integral_sub habc (hk.const_mul d), integral_sub hab (hh.const_mul c),
    integral_add (hf.const_mul a) (hg.const_mul b)]
  simp only [integral_const_mul]

theorem integral_product_comparison {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h k : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ)
    (hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      0 ≤ f x * g y + f y * g x - h x * k y - h y * k x) :
    (∫ x, h x ∂μ) * (∫ x, k x ∂μ) ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have heval (x : α) :
      (∫ y, f x * g y + f y * g x - h x * k y - h y * k x ∂μ) =
      f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x -
        h x * (∫ y, k y ∂μ) - (∫ y, h y ∂μ) * k x := by
    simpa only [mul_comm] using integral_four_terms hg hf hk hh (f x) (g x) (h x) (k x)
  have hnonneg : 0 ≤ ∫ x,
      f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x -
        h x * (∫ y, k y ∂μ) - (∫ y, h y ∂μ) * k x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hpair] with x hx
    rw [← heval x]
    exact integral_nonneg_of_ae hx
  have heval2 := integral_four_terms hf hg hh hk
    (∫ y, g y ∂μ) (∫ y, f y ∂μ) (∫ y, k y ∂μ) (∫ y, h y ∂μ)
  simp only [mul_comm] at heval2 hnonneg
  rw [heval2] at hnonneg
  nlinarith

end CenteredCircle.AllN

end IntegralProductComparison

section EulerIntegral

namespace CenteredCircle.AllN

open MeasureTheory Filter Set

theorem integrable_gamma_laplace {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(r * x))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  exact ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by positivity) a) (Real.Gamma_pos_of_pos ha))

theorem euler_integral_inner {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    (∫ x : ℝ in Ioi 0, x ^ (b - 1) * Real.exp (-(x + 1) * y)) =
      Real.Gamma b * (y ^ (-b) * Real.exp (-y)) := by
  have he (x : ℝ) : x ^ (b - 1) * Real.exp (-(x + 1) * y) =
      Real.exp (-y) * (x ^ (b - 1) * Real.exp (-(y * x))) := by
    rw [show -(x + 1) * y = -y + -(y * x) by ring, Real.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hb hy]
  rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
  ring

theorem euler_integral_inner_integrable {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    IntegrableOn (fun x : ℝ => x ^ (b - 1) * Real.exp (-(x + 1) * y)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [euler_integral_inner hb hy]
  exact ne_of_gt (mul_pos (Real.Gamma_pos_of_pos hb)
    (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _)))

theorem euler_integral_gamma_product {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (∫ x : ℝ in Ioi 0, x ^ (b - 1) / (1 + x)) =
      Real.Gamma b * Real.Gamma (1 - b) := by
  have hcomp : 0 < 1 - b := by linarith
  let f : ℝ → ℝ → ℝ := fun x y => x ^ (b - 1) * Real.exp (-(x + 1) * y)
  have hm : Measurable (Function.uncurry f) := by
    dsimp [f, Function.uncurry]
    fun_prop
  have hiOuter : IntegrableOn
      (fun y : ℝ => Real.Gamma b * (y ^ (-b) * Real.exp (-y))) (Ioi 0) := by
    have h := (integrable_gamma_laplace hcomp (by norm_num : (0 : ℝ) < 1)).const_mul
      (Real.Gamma b)
    simpa only [IntegrableOn, show 1 - b - 1 = -b by ring, one_mul] using h
  have hnorm : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0),
      (∫ x : ℝ in Ioi 0, ‖f x y‖) = Real.Gamma b * (y ^ (-b) * Real.exp (-y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [← euler_integral_inner hb hy]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    apply Real.norm_of_nonneg
    dsimp [f]
    exact (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)).le
  have hp : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact euler_integral_inner_integrable hb hy
    · exact hiOuter.congr (Filter.EventuallyEq.symm hnorm)
  have heOuter (x : ℝ) (hx : 0 < x) :
      (∫ y : ℝ in Ioi 0, f x y) = x ^ (b - 1) / (1 + x) := by
    dsimp [f]
    rw [integral_const_mul]
    have heval : (∫ y : ℝ in Ioi 0, Real.exp (-(x + 1) * y)) = 1 / (x + 1) := by
      calc
        (∫ y : ℝ in Ioi 0, Real.exp (-(x + 1) * y)) =
            ∫ y : ℝ in Ioi 0, Real.exp (-y * (x + 1)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y _
          dsimp only
          congr 1
          ring
        _ = 1 / (x + 1) := by
          simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
            Nat.zero_add, pow_one] using
            integral_power_exponential 0 (x + 1) (add_pos hx zero_lt_one)
    rw [heval]
    ring
  calc
    (∫ x : ℝ in Ioi 0, x ^ (b - 1) / (1 + x)) =
        ∫ x : ℝ in Ioi 0, ∫ y : ℝ in Ioi 0, f x y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact (heOuter x hx).symm
    _ = ∫ y : ℝ in Ioi 0, ∫ x : ℝ in Ioi 0, f x y := integral_integral_swap hp
    _ = ∫ y : ℝ in Ioi 0, Real.Gamma b * (y ^ (-b) * Real.exp (-y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact euler_integral_inner hb hy
    _ = Real.Gamma b * Real.Gamma (1 - b) := by
      rw [integral_const_mul]
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hcomp (by norm_num : (0 : ℝ) < 1)
      simpa only [sub_sub_cancel_left, one_mul, one_div_one, Real.one_rpow]
        using congrArg (fun z : ℝ => Real.Gamma b * z) h

theorem euler_integral {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (∫ x : ℝ in Ioi 0, x ^ (b - 1) / (1 + x)) = Real.pi / Real.sin (Real.pi * b) := by
  rw [euler_integral_gamma_product hb hb1, Real.Gamma_mul_Gamma_one_sub]

end CenteredCircle.AllN

end EulerIntegral

section DensitySampling

namespace CenteredCircle.AllN

open MeasureTheory Set Filter

set_option backward.isDefEq.respectTransparency false

theorem integral_densityMeasure (g : ℝ → ℝ) (hg : Measurable g)
    (hg0 : ∀ u, 0 < u → 0 ≤ g u) (f : ℝ → ℝ) :
    (∫ u, f u ∂densityMeasure g) = ∫ u : ℝ in Ioi 0, g u * f u := by
  unfold densityMeasure
  have hw : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hg
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume.restrict (Ioi (0 : ℝ)))
    hw (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [ENNReal.toReal_ofReal (hg0 u hu), smul_eq_mul]

theorem integrable_density_mul (g : ℝ → ℝ) (hg : Measurable g)
    (hg0 : ∀ u, 0 < u → 0 ≤ g u) (f : ℝ → ℝ)
    (hf : Integrable f (densityMeasure g)) :
    IntegrableOn (fun u : ℝ => g u * f u) (Ioi 0) := by
  have hw : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hg
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul'
    (μ := volume.restrict (Ioi (0 : ℝ))) hw
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hf
  apply hf.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [ENNReal.toReal_ofReal (hg0 u hu), smul_eq_mul]

theorem samplingTail_exponential_zero {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    samplingTail (fun x => Real.exp (-u * x)) 0 s = scaledExpTail u s := by
  rw [samplingTail_exponential u 0 s hu hs, scaledExpTail_eq_factor hu]
  simp only [mul_zero, Real.exp_zero]
  ring

theorem density_sampling_formula (g : ℝ → ℝ) (C : ℝ)
    (hg : Measurable g) (hpos : ∀ u, 0 < u → 0 < g u)
    (hbound : ∀ u, 0 < u → g u ≤ C * u ^ 2) (hC : 0 ≤ C)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => g u * scaledExpTail u s) (Ioi 0) ∧
      samplingTail (laplaceKernel (densityMeasure g)) 0 s =
        ∫ u : ℝ in Ioi 0, g u * scaledExpTail u s := by
  letI : NeZero (densityMeasure g) := ⟨densityMeasure_ne_zero g hg hpos⟩
  have hg0 : ∀ u, 0 < u → 0 ≤ g u := fun u hu => (hpos u hu).le
  have hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) (densityMeasure g) :=
    fun x hx => integrable_exp_density g C x hg hg0 hbound hx
  have hsum : Summable (fun j : ℕ => laplaceKernel (densityMeasure g) (0 + s + j * s)) := by
    simpa only [zero_add] using summable_laplace_density g C s s hg hg0 hbound hC hs hs
  have hi := integrable_density_mul g hg hg0
    (fun u => samplingTail (fun x => Real.exp (-u * x)) 0 s)
    (integrable_samplingTail_exponential (densityMeasure g) 0 s (by norm_num) hs hint hsum)
  have he := samplingTail_laplace (densityMeasure g) 0 s (by norm_num) hs hint hsum
  rw [integral_densityMeasure g hg hg0] at he
  constructor
  · apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [samplingTail_exponential_zero hu hs]
  · rw [he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [samplingTail_exponential_zero hu hs]

noncomputable def lineKernel (kind : CircleKernelKind) : ℝ → ℝ :=
  laplaceKernel (densityMeasure (densityPolynomial kind))

theorem line_density_sampling {s : ℝ} (hs : 0 < s) (kind : CircleKernelKind) :
    IntegrableOn (fun u : ℝ => densityPolynomial kind u * scaledExpTail u s) (Ioi 0) ∧
      samplingTail (lineKernel kind) 0 s =
        ∫ u : ℝ in Ioi 0, densityPolynomial kind u * scaledExpTail u s := by
  apply density_sampling_formula (densityPolynomial kind) (1 / 2)
    (continuous_densityPolynomial kind).measurable (fun _ hu => densityPolynomial_pos kind hu)
    (fun u hu => ?_) (by norm_num) hs
  have h := (densityPolynomial_lt_quadratic kind hu).le
  linarith

theorem lineKernel_summable (kind : CircleKernelKind) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Summable (fun j : ℕ => lineKernel kind (t + j * s)) := by
  apply summable_laplace_density (densityPolynomial kind) (1 / 2) t s
    (continuous_densityPolynomial kind).measurable (fun _ hu => (densityPolynomial_pos kind hu).le)
    (fun u hu => ?_) (by norm_num) ht hs
  have h := (densityPolynomial_lt_quadratic kind hu).le
  linarith

theorem samplingTail_sub_div (K H : ℝ → ℝ) (s c : ℝ)
    (hK : Summable (fun j : ℕ => K (s + j * s)))
    (hH : Summable (fun j : ℕ => H (s + j * s))) :
    samplingTail (fun t => K t - H t / c) 0 s =
      samplingTail K 0 s - samplingTail H 0 s / c := by
  simp_rw [samplingTail_eq_shift]
  simp only [zero_add, samplingHead]
  rw [hK.tsum_sub (hH.div_const c), tsum_div_const]
  ring

end CenteredCircle.AllN

end DensitySampling

section MixedSampling

namespace CenteredCircle.AllN

open MeasureTheory Set Filter

theorem samplingTail_sub_div_integral (K H f g : ℝ → ℝ) (s : ℝ)
    (hK : Summable (fun j : ℕ => K (s + j * s)))
    (hH : Summable (fun j : ℕ => H (s + j * s)))
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (heK : samplingTail K 0 s = ∫ u : ℝ in Ioi 0, f u)
    (heH : samplingTail H 0 s = ∫ u : ℝ in Ioi 0, g u) :
    IntegrableOn (fun u : ℝ => f u - g u / 4) (Ioi 0) ∧
      samplingTail (fun t => K t - H t / 4) 0 s =
        ∫ u : ℝ in Ioi 0, f u - g u / 4 := by
  constructor
  · exact hf.sub (hg.div_const 4)
  · rw [samplingTail_sub_div K H s 4 hK hH, heK, heH,
      integral_sub hf (hg.div_const 4), integral_div]

noncomputable def lineLeftKernel (t : ℝ) : ℝ := lineKernel .a t - lineKernel .b t / 4
noncomputable def lineRightKernel (t : ℝ) : ℝ := lineKernel .b t - lineKernel .a t / 4

theorem lineLeftKernel_sampling {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => leftMixPolynomial u * scaledExpTail u s) (Ioi 0) ∧
      samplingTail lineLeftKernel 0 s =
        ∫ u : ℝ in Ioi 0, leftMixPolynomial u * scaledExpTail u s := by
  have hA := line_density_sampling hs .a
  have hB := line_density_sampling hs .b
  have h := samplingTail_sub_div_integral (lineKernel .a) (lineKernel .b)
    _ _ s (lineKernel_summable .a hs hs) (lineKernel_summable .b hs hs)
    hA.1 hB.1 hA.2 hB.2
  have he : (fun u : ℝ => densityPolynomial .a u * scaledExpTail u s -
      (densityPolynomial .b u * scaledExpTail u s) / 4) =
      fun u => leftMixPolynomial u * scaledExpTail u s := by
    funext u
    dsimp [densityPolynomial, leftMixPolynomial]
    ring
  rw [he] at h
  exact h

theorem lineRightKernel_sampling {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => rightMixPolynomial u * scaledExpTail u s) (Ioi 0) ∧
      samplingTail lineRightKernel 0 s =
        ∫ u : ℝ in Ioi 0, rightMixPolynomial u * scaledExpTail u s := by
  have hA := line_density_sampling hs .a
  have hB := line_density_sampling hs .b
  have h := samplingTail_sub_div_integral (lineKernel .b) (lineKernel .a)
    _ _ s (lineKernel_summable .b hs hs) (lineKernel_summable .a hs hs)
    hB.1 hA.1 hB.2 hA.2
  have he : (fun u : ℝ => densityPolynomial .b u * scaledExpTail u s -
      (densityPolynomial .a u * scaledExpTail u s) / 4) =
      fun u => rightMixPolynomial u * scaledExpTail u s := by
    funext u
    dsimp [densityPolynomial, rightMixPolynomial]
    ring
  rw [he] at h
  exact h

end CenteredCircle.AllN

end MixedSampling

section ScalarIntegral

namespace CenteredCircle.AllN

open MeasureTheory Set Filter

noncomputable def lineScalar (b : ℝ) : ℝ :=
  samplingTail lineLeftKernel 0 1 + samplingTail lineRightKernel 0 b -
    (1 - b / 4) - (5 / 4) * (1 - b)

theorem lineScalar_integral {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => lineResidualDensity u b) (Ioi 0) ∧
      lineScalar b = ∫ u : ℝ in Ioi 0, lineResidualDensity u b := by
  have hf := lineLeftKernel_sampling (by norm_num : (0 : ℝ) < 1)
  have hg := lineRightKernel_sampling hb
  have hu : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) := by
    simpa only [pow_one, mul_one] using integrable_power_exponential 1 1 (by norm_num)
  have hr : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
    simpa using integrable_power_exponential 0 1 (by norm_num)
  have huval : (∫ u : ℝ in Ioi 0, u * Real.exp (-u)) = 1 := by
    simpa using integral_power_exponential 1 1 (by norm_num)
  have hrval : (∫ u : ℝ in Ioi 0, Real.exp (-u)) = 1 := by
    simpa using integral_power_exponential 0 1 (by norm_num)
  have he : (fun u : ℝ => lineResidualDensity u b) = fun u =>
      leftMixPolynomial u * scaledExpTail u 1 + rightMixPolynomial u * scaledExpTail u b -
      (1 - b / 4) * (u * Real.exp (-u)) - ((5 / 4) * (1 - b)) * Real.exp (-u) := by
    funext u
    dsimp [lineResidualDensity]
    ring
  rw [he]
  constructor
  · exact ((hf.1.add hg.1).sub (hu.const_mul (1 - b / 4))).sub
      (hr.const_mul ((5 / 4) * (1 - b)))
  · have hv := integral_four_terms hf.1 hg.1 hu hr 1 1 (1 - b / 4) ((5 / 4) * (1 - b))
    simp only [one_mul] at hv
    rw [huval, hrval, ← hf.2, ← hg.2] at hv
    simpa only [mul_one, lineScalar] using hv.symm

end CenteredCircle.AllN

end ScalarIntegral

section ComparisonFunctions

namespace CenteredCircle.AllN

open scoped BigOperators

noncomputable def comparisonF (t : ℝ) : ℝ :=
  (3 * t - 1) / (4 * t ^ 2 * (t + 1) ^ 2)

noncomputable def comparisonG (t : ℝ) : ℝ :=
  (3 * t + 4) / (4 * t ^ 2 * (t + 1) ^ 2)

end CenteredCircle.AllN

end ComparisonFunctions

section LineRational

namespace CenteredCircle.AllN

open MeasureTheory Set

theorem lineKernel_a_formula {t : ℝ} (ht : 0 < t) :
    lineKernel .a t = 1 / t - 1 / (t + 1) - 1 / (t + 1) ^ 2 := by
  rw [lineKernel, laplace_density_integral (densityPolynomial .a)
    (continuous_densityPolynomial .a).measurable (fun _ hu => (densityPolynomial_pos .a hu).le)]
  simpa [densityPolynomial] using integral_polyA_moment 0 ht

theorem lineKernel_b_formula {t : ℝ} (ht : 0 < t) :
    lineKernel .b t = 1 / t ^ 2 - 1 / t + 1 / (t + 1) := by
  rw [lineKernel, laplace_density_integral (densityPolynomial .b)
    (continuous_densityPolynomial .b).measurable (fun _ hu => (densityPolynomial_pos .b hu).le)]
  simpa [densityPolynomial] using integral_polyB_moment 0 ht

theorem lineLeftKernel_eq_comparisonF {t : ℝ} (ht : 0 < t) : lineLeftKernel t = comparisonF t := by
  rw [lineLeftKernel, lineKernel_a_formula ht, lineKernel_b_formula ht, comparisonF]
  have ht1 : 0 < t + 1 := by linarith
  field_simp
  ring

theorem lineRightKernel_eq_comparisonG {t : ℝ} (ht : 0 < t) : lineRightKernel t = comparisonG t := by
  rw [lineRightKernel, lineKernel_a_formula ht, lineKernel_b_formula ht, comparisonG]
  have ht1 : 0 < t + 1 := by linarith
  field_simp
  ring

theorem comparisonF_summable {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Summable (fun j : ℕ => comparisonF (t + j * s)) := by
  have h := (lineKernel_summable .a ht hs).sub ((lineKernel_summable .b ht hs).div_const 4)
  apply h.congr
  intro j
  exact lineLeftKernel_eq_comparisonF (by positivity)

theorem comparisonG_summable {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Summable (fun j : ℕ => comparisonG (t + j * s)) := by
  have h := (lineKernel_summable .b ht hs).sub ((lineKernel_summable .a ht hs).div_const 4)
  apply h.congr
  intro j
  exact lineRightKernel_eq_comparisonG (by positivity)

noncomputable def rationalPair (b : ℝ) (j : ℕ) : ℝ :=
  comparisonF ((j : ℝ) + 1) + b * comparisonG (((j : ℝ) + 1) * b)

theorem lineScalar_eq_rational {b : ℝ} (hb : 0 < b) :
    lineScalar b = (∑' j : ℕ, rationalPair b j) - 9 / 4 + (3 / 2) * b := by
  have hF : Summable (fun j : ℕ => comparisonF ((j : ℝ) + 1)) := by
    simpa only [mul_one, add_comm] using comparisonF_summable (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)
  have hG : Summable (fun j : ℕ => comparisonG (((j : ℝ) + 1) * b)) := by
    simpa only [add_mul, one_mul, add_comm] using comparisonG_summable hb hb
  have heF : samplingTail lineLeftKernel 0 1 = ∑' j : ℕ, comparisonF ((j : ℝ) + 1) := by
    simp only [samplingTail, zero_add, mul_one, one_mul, Nat.cast_add, Nat.cast_one]
    apply tsum_congr
    intro j
    exact lineLeftKernel_eq_comparisonF (by positivity)
  have heG : samplingTail lineRightKernel 0 b = b * ∑' j : ℕ, comparisonG (((j : ℝ) + 1) * b) := by
    simp only [samplingTail, zero_add, Nat.cast_add, Nat.cast_one]
    congr 1
    apply tsum_congr
    intro j
    exact lineRightKernel_eq_comparisonG (by positivity)
  rw [lineScalar, heF, heG]
  change _ = (∑' j : ℕ, (comparisonF ((j : ℝ) + 1) + b * comparisonG (((j : ℝ) + 1) * b))) - _ + _
  rw [hF.tsum_add (hG.mul_left b), tsum_mul_left]
  ring

end CenteredCircle.AllN

end LineRational

section MellinLine

namespace ACS12.LowScalar

open Set MeasureTheory Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false

/-- The smooth form of the Bose difference at the only mass ratio needed
for the selected Mellin transport, namely (b=2/3). -/
noncomputable def boseTwoThirds (s : ℝ) : ℝ :=
  let x := Real.exp (s / 3)
  x ^ 3 * (2 * x + 1) / (3 * (x + 1) * (x ^ 2 + x + 1))

theorem boseTwoThirds_eq {s : ℝ} (hs : 0 < s) :
    boseTwoThirds s =
      Real.exp s * ((2 / 3 : ℝ) / (Real.exp (2 / 3 * s) - 1) -
        1 / (Real.exp s - 1)) := by
  let x := Real.exp (s / 3)
  have hx : 1 < x := Real.one_lt_exp_iff.mpr (by positivity)
  have h1 : Real.exp s = x ^ 3 := by
    dsimp only [x]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Real.exp (2 / 3 * s) = x ^ 2 := by
    dsimp only [x]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hxp : 0 < x := zero_lt_one.trans hx
  have ha : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hb : x ^ 3 - 1 ≠ 0 := by
    have h := pow_lt_pow_left₀ hx (by norm_num : (0 : ℝ) ≤ 1) (by decide : 3 ≠ 0)
    norm_num at h
    exact (sub_pos.mpr h).ne'
  unfold boseTwoThirds
  rw [h1, h2]
  change x ^ 3 * (2 * x + 1) / (3 * (x + 1) * (x ^ 2 + x + 1)) =
    x ^ 3 * ((2 / 3 : ℝ) / (x ^ 2 - 1) - 1 / (x ^ 3 - 1))
  field_simp [ha, hb, show x + 1 ≠ 0 by positivity, show x ^ 2 + x + 1 ≠ 0 by positivity]
  ring

private theorem bose_pos (s : ℝ) : 0 < boseTwoThirds s := by
  unfold boseTwoThirds
  positivity

private theorem bose_factor (s : ℝ) :
    boseTwoThirds s =
      let x := Real.exp (s / 3)
      (2 - 1 / (x + 1)) * (x / (1 + 1 / x + 1 / x ^ 2)) / 3 := by
  unfold boseTwoThirds
  let x := Real.exp (s / 3)
  have hx : 0 < x := Real.exp_pos _
  change x ^ 3 * (2 * x + 1) / (3 * (x + 1) * (x ^ 2 + x + 1)) =
    (2 - 1 / (x + 1)) * (x / (1 + 1 / x + 1 / x ^ 2)) / 3
  field_simp [hx.ne', show x + 1 ≠ 0 by positivity, show x ^ 2 + x + 1 ≠ 0 by positivity,
    show 1 + 1 / x + 1 / x ^ 2 ≠ 0 by positivity]
  ring

private theorem bose_monotone : Monotone boseTwoThirds := by
  intro s t hst
  rw [bose_factor, bose_factor]
  let x := Real.exp (s / 3)
  let y := Real.exp (t / 3)
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have hxy : x ≤ y := Real.exp_le_exp.mpr (by linarith)
  have h₁ : 2 - 1 / (x + 1) ≤ 2 - 1 / (y + 1) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  have h₁p : 0 ≤ 2 - 1 / (y + 1) := by
    have hh : 1 / (y + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    linarith
  have hden : 1 + 1 / y + 1 / y ^ 2 ≤ 1 + 1 / x + 1 / x ^ 2 :=
    add_le_add (add_le_add_right (one_div_le_one_div_of_le hx hxy) 1)
      (one_div_le_one_div_of_le (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _))
  have h₂ : x / (1 + 1 / x + 1 / x ^ 2) ≤ y / (1 + 1 / y + 1 / y ^ 2) :=
    (div_le_div_of_nonneg_right hxy (by positivity)).trans
      (div_le_div_of_nonneg_left hy.le (by positivity) hden)
  exact div_le_div_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) h₁p) (by norm_num)

private theorem bose_lower {s : ℝ} (hs : 0 ≤ s) : Real.exp (s / 3) / 9 ≤ boseTwoThirds s := by
  let x := Real.exp (s / 3)
  have hx : 0 < x := Real.exp_pos _
  have hx1 : 1 ≤ x := Real.one_le_exp_iff.mpr (by linarith)
  change x / 9 ≤ x ^ 3 * (2 * x + 1) / (3 * (x + 1) * (x ^ 2 + x + 1))
  apply (le_div_iff₀ (by positivity)).mpr
  have hsq : x ^ 2 + x + 1 ≤ 3 * x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  calc
    x / 9 * (3 * (x + 1) * (x ^ 2 + x + 1)) ≤ x / 9 * (3 * (x + 1) * (3 * x ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
    _ = x ^ 3 * (x + 1) := by ring
    _ ≤ x ^ 3 * (2 * x + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private noncomputable def ratio (s : ℝ) : ℝ := 4 - 25 / (s + 5) + Real.exp (-s)

private theorem ratio_deriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt ratio (25 / (s + 5) ^ 2 - Real.exp (-s)) s := by
  have hden := (hasDerivAt_id s).add_const 5
  have hd : s + 5 ≠ 0 := by positivity
  have hq := (hasDerivAt_const s (25 : ℝ)).div hden hd
  have he := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  have h := ((hasDerivAt_const s (4 : ℝ)).sub hq).add he
  refine h.congr_deriv ?_
  simp only [id_eq, zero_mul, mul_one, mul_neg]
  ring

private theorem ratio_strictMono : StrictMonoOn ratio (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun s hs => (ratio_deriv hs).continuousAt.continuousWithinAt
  · intro s hs
    have hs0 : 0 < s := by simpa only [interior_Ici, mem_Ioi] using hs
    rw [(ratio_deriv hs0.le).deriv, sub_pos, Real.exp_neg]
    have hpos : 0 < (s + 5) ^ 2 / 25 := by positivity
    have hsmall : (s + 5) / 5 < Real.exp (s / 2) := by
      linarith only [Real.add_one_lt_exp (show s / 2 ≠ 0 by positivity), hs0]
    have hsq : ((s + 5) / 5) ^ 2 < Real.exp (s / 2) ^ 2 :=
      pow_lt_pow_left₀ hsmall (by positivity) (by decide)
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (s / 2) = s by push_cast; ring] at hsq
    have hE : (s + 5) ^ 2 / 25 < Real.exp s := by
      rw [div_pow, show (5 : ℝ) ^ 2 = 25 by norm_num] at hsq
      exact hsq
    have hInv := (inv_lt_inv₀ (Real.exp_pos s) hpos).mpr hE
    simpa only [inv_div] using hInv

private theorem ratio_zero : ratio 0 = 0 := by norm_num [ratio]

private noncomputable def crossValue (s : ℝ) : ℝ := boseTwoThirds s * ratio s

private theorem crossValue_strictMono : StrictMonoOn crossValue (Ici 0) := by
  intro s hs t ht hst
  have hnon : 0 ≤ ratio s := by
    rw [← ratio_zero]
    exact ratio_strictMono.monotoneOn (by simp) hs hs
  unfold crossValue
  calc
    _ ≤ boseTwoThirds t * ratio s := mul_le_mul_of_nonneg_right (bose_monotone hst.le) hnon
    _ < _ := mul_lt_mul_of_pos_left (ratio_strictMono hs ht hst) (bose_pos t)

private theorem crossValue_at_five : (1 / 3 : ℝ) < crossValue 5 := by
  have hE : (8 / 27 : ℝ) < boseTwoThirds 5 := by
    have h := Real.add_one_lt_exp (show (5 : ℝ) / 3 ≠ 0 by norm_num)
    linarith only [bose_lower (show 0 ≤ (5 : ℝ) by norm_num), h]
  have hR : (3 / 2 : ℝ) < ratio 5 := by
    unfold ratio
    linarith only [Real.exp_pos (-(5 : ℝ))]
  have h := mul_lt_mul_of_pos_right hE (show 0 < (3 / 2 : ℝ) by norm_num)
  have h' := mul_lt_mul_of_pos_left hR (bose_pos 5)
  unfold crossValue
  linarith

private theorem crossValue_continuousOn : ContinuousOn crossValue (Ici 0) := by
  have hE : Continuous (fun s : ℝ => Real.exp (s / 3)) :=
    Real.continuous_exp.comp (continuous_id.div_const 3)
  have hC : Continuous boseTwoThirds := by
    unfold boseTwoThirds
    exact ((hE.pow 3).mul ((continuous_const.mul hE).add continuous_const)).div
      ((continuous_const.mul (hE.add continuous_const)).mul
        (((hE.pow 2).add hE).add continuous_const)) (fun _ => by positivity)
  have hR : ContinuousOn ratio (Ici 0) := fun s hs => (ratio_deriv hs).continuousAt.continuousWithinAt
  exact hC.continuousOn.mul hR

/-- The exact signed integrand factor used at (b=2/3,lambda=1/4). -/
noncomputable def mellinDefect (s : ℝ) : ℝ :=
  (s / 4 + 5 / 4) * (crossValue s - 1 / 3)

theorem mellinDefect_eq {s : ℝ} (hs : 0 < s) :
    mellinDefect s = Real.exp s *
      (s - 1 + Real.exp (-s) - (1 / 4) * (1 - (1 + s) * Real.exp (-s))) *
      ((2 / 3 : ℝ) / (Real.exp (2 / 3 * s) - 1) - 1 / (Real.exp s - 1)) -
      (1 / 3) * (s / 4 + 5 / 4) := by
  rw [mellinDefect, crossValue, boseTwoThirds_eq hs, ratio]
  field_simp [show s + 5 ≠ 0 by positivity]
  ring

/-- The actual fixed-ratio Mellin factor changes sign exactly once. -/
theorem mellinDefect_crossing :
    ∃ c ∈ Ioo (0 : ℝ) 5, mellinDefect c = 0 ∧
      (∀ s ∈ Ioo 0 c, mellinDefect s < 0) ∧ (∀ s ∈ Ioi c, 0 < mellinDefect s) := by
  have hz : crossValue 0 = 0 := by simp [crossValue, ratio_zero]
  have hs : ContinuousOn crossValue (Icc 0 5) :=
    crossValue_continuousOn.mono fun _ h => h.1
  have hex : (1 / 3 : ℝ) ∈ crossValue '' Icc 0 5 :=
    intermediate_value_Icc (by norm_num) hs ⟨by rw [hz]; norm_num, crossValue_at_five.le⟩
  obtain ⟨c, hc, hC⟩ := hex
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 (by intro h; rw [← h, hz] at hC; norm_num at hC)
  have hc5 : c < 5 := lt_of_le_of_ne hc.2 (by intro h; rw [h] at hC; linarith [crossValue_at_five])
  refine ⟨c, ⟨hc0, hc5⟩, ?_, ?_, ?_⟩
  · rw [mellinDefect, hC, sub_self, mul_zero]
  · intro s hs'
    have h := crossValue_strictMono hs'.1.le hc0.le hs'.2
    rw [hC] at h
    exact mul_neg_of_pos_of_neg (by have := hs'.1; positivity) (sub_neg.mpr h)
  · intro s hs'
    have hs0 : 0 < s := hc0.trans hs'
    have h := crossValue_strictMono hc0.le hs0.le hs'
    rw [hC] at h
    exact mul_pos (by positivity) (sub_pos.mpr h)

private theorem bose_upper (s : ℝ) : boseTwoThirds s ≤ Real.exp (s / 3) := by
  let x := Real.exp (s / 3)
  have hx : 0 < x := Real.exp_pos _
  change x ^ 3 * (2 * x + 1) / (3 * (x + 1) * (x ^ 2 + x + 1)) ≤ x
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [pow_nonneg hx.le 4, pow_nonneg hx.le 3, sq_nonneg x, hx.le]

private theorem defect_bound {s : ℝ} (hs : 0 ≤ s) :
    |mellinDefect s| ≤ 8 * (s + 1) * Real.exp (s / 3) := by
  have hR0 : 0 ≤ ratio s := by
    rw [← ratio_zero]
    exact ratio_strictMono.monotoneOn (by simp) hs hs
  have hR5 : ratio s ≤ 5 := by
    unfold ratio
    linarith only [show 0 ≤ 25 / (s + 5) by positivity,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]
  have hE0 := (bose_pos s).le
  have hX : 1 ≤ Real.exp (s / 3) := Real.one_le_exp_iff.mpr (by positivity)
  have hP0 : 0 ≤ crossValue s := mul_nonneg hE0 hR0
  have hP5 : crossValue s ≤ 5 * Real.exp (s / 3) := by
    rw [crossValue, mul_comm (5 : ℝ)]
    exact mul_le_mul (bose_upper s) hR5 hR0 (by positivity)
  rw [mellinDefect, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / 4 + 5 / 4)]
  have habs : |crossValue s - 1 / 3| ≤ 6 * Real.exp (s / 3) := by
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ (s / 4 + 5 / 4) * (6 * Real.exp (s / 3)) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (6 * (s / 4 + 5 / 4)) * Real.exp (s / 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

noncomputable def mellinIntegrand (p s : ℝ) : ℝ :=
  s ^ (p - 1) * (Real.exp (-s) * mellinDefect s)

/-- The weighted actual Mellin integrand is integrable at zero and infinity
for every positive power. -/
theorem mellinIntegrand_integrable {p : ℝ} (hp : 0 < p) :
    IntegrableOn (mellinIntegrand p) (Ioi 0) := by
  have h1 := CenteredCircle.AllN.integrable_gamma_laplace hp (r := 2 / 3) (by norm_num)
  have h2 := CenteredCircle.AllN.integrable_gamma_laplace (a := p + 1)
    (by positivity) (r := 2 / 3) (by norm_num)
  have hdom : IntegrableOn (fun s : ℝ =>
      8 * (s ^ (p - 1) * Real.exp (-(2 / 3 * s)) + s ^ p * Real.exp (-(2 / 3 * s)))) (Ioi 0) := by
    simpa only [IntegrableOn, Pi.add_apply, add_sub_cancel_right] using (h1.add h2).const_mul 8
  have hmeas : Measurable (mellinIntegrand p) := by
    unfold mellinIntegrand mellinDefect crossValue boseTwoThirds ratio
    fun_prop
  apply hdom.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  have hx := Real.rpow_nonneg hs0.le (p - 1)
  rw [Real.norm_eq_abs, mellinIntegrand, abs_mul, abs_mul, abs_of_nonneg hx,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ s ^ (p - 1) * (Real.exp (-s) * (8 * (s + 1) * Real.exp (s / 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (defect_bound hs0.le) (by positivity)) hx
    _ = 8 * (s ^ (p - 1) + s ^ p) * (Real.exp (-s) * Real.exp (s / 3)) := by
      rw [show s ^ p = s ^ (p - 1) * s by
        rw [show s ^ p = s ^ ((p - 1) + 1) by congr 1; ring,
          Real.rpow_add hs0, Real.rpow_one]]
      ring
    _ = _ := by rw [← Real.exp_add, show -s + s / 3 = -(2 / 3 * s) by ring]; ring

/-- The signed crossing transports negativity of the integral at exponent one
to each lower positive power. -/
theorem actual_mellin_neg_of_endpoint {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hend : (∫ s in Ioi (0 : ℝ), Real.exp (-s) * mellinDefect s) < 0) :
    (∫ s in Ioi (0 : ℝ), mellinIntegrand p s) < 0 := by
  obtain ⟨c, hc, _, hl, hr⟩ := mellinDefect_crossing
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-s) * mellinDefect s) (Ioi 0) := by
    have he : mellinIntegrand 1 = (fun s : ℝ => Real.exp (-s) * mellinDefect s) := by
      funext s
      simp only [mellinIntegrand, sub_self, Real.rpow_zero, one_mul]
    rw [← he]
    exact mellinIntegrand_integrable one_pos
  exact mellin_crossing_neg hc.1 hp1 h1 (mellinIntegrand_integrable hp)
    (fun s hs => (mul_neg_of_pos_of_neg (Real.exp_pos _) (hl s hs)).le)
    (fun s hs => (mul_pos (Real.exp_pos _) (hr s hs)).le) hend

open CenteredCircle.AllN

end ACS12.LowScalar

end MellinLine

section LowLineConvex

namespace ACS12.LowScalar

open MeasureTheory Set Filter
open CenteredCircle.AllN
open scoped Topology
set_option backward.isDefEq.respectTransparency false

private noncomputable def tailCurvature (x : ℝ) : ℝ := (x - 2) * Real.exp x + x + 2
private noncomputable def tailCurvatureSlope (x : ℝ) : ℝ := (x - 1) * Real.exp x + 1

private theorem tailCurvature_pos {x : ℝ} (hx : 0 < x) : 0 < tailCurvature x := by
  have hSlope (t : ℝ) : HasDerivAt tailCurvatureSlope (t * Real.exp t) t := by
    have h := (((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  have hDer (t : ℝ) : HasDerivAt tailCurvature (tailCurvatureSlope t) t := by
    have h := ((((hasDerivAt_id t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id t)).add_const 2
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul, tailCurvatureSlope]
    ring
  have hs : StrictMonoOn tailCurvatureSlope (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun t _ => (hSlope t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hSlope t).deriv]
      exact mul_pos (by simpa only [interior_Ici, mem_Ioi] using ht) (Real.exp_pos _)
  have hz : tailCurvatureSlope 0 = 0 := by norm_num [tailCurvatureSlope]
  have hpos (t : ℝ) (ht : 0 < t) : 0 < tailCurvatureSlope t := by
    rw [← hz]
    exact hs (by simp) ht.le ht
  have hm : StrictMonoOn tailCurvature (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun t _ => (hDer t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hDer t).deriv]
      exact hpos t (by simpa only [interior_Ici, mem_Ioi] using ht)
  have h := hm (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simpa only [show tailCurvature 0 = 0 by norm_num [tailCurvature]] using h

theorem expTail_convex : ConvexOn ℝ (Ioi 0) expTailFactor := by
  apply StrictConvexOn.convexOn
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _)
  · exact fun x hx => (hasDerivAt_expTailFactor hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := hx
    have he : deriv expTailFactor =ᶠ[𝓝 x]
        fun t => (Real.exp t - 1 - t * Real.exp t) / (Real.exp t - 1) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx0] with t ht
      exact (hasDerivAt_expTailFactor ht).deriv
    have hden := (Real.hasDerivAt_exp x).sub_const 1
    have hnum := hden.sub ((hasDerivAt_id x).mul (Real.hasDerivAt_exp x))
    have h := hnum.div (hden.pow 2) (pow_ne_zero _ (expTail_den_pos hx).ne')
    have h' : HasDerivAt
        (fun t => (Real.exp t - 1 - t * Real.exp t) / (Real.exp t - 1) ^ 2)
        (Real.exp x * tailCurvature x / (Real.exp x - 1) ^ 3) x := by
      refine h.congr_deriv ?_
      simp only [id_eq, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, one_mul, tailCurvature,
        show (2 - 1 : ℕ) = 1 by decide, pow_one]
      field_simp [(expTail_den_pos hx).ne']
      ring
    change 0 < deriv (deriv expTailFactor) x
    rw [(h'.congr_of_eventuallyEq he).deriv]
    exact div_pos (mul_pos (Real.exp_pos _) (tailCurvature_pos hx)) (pow_pos (expTail_den_pos hx) _)

noncomputable def lineDensity (p b s : ℝ) : ℝ :=
  s ^ (p - 1) *
    (rightMixPolynomial s * (scaledExpTail s b - scaledExpTail s 1) -
      (1 - b) * ((s / 4 + 5 / 4) * Real.exp (-s)))

noncomputable def lineValue (p b : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), lineDensity p b s

theorem lineDensity_endpoint {p s : ℝ} (hs : 0 < s) :
    lineDensity p (2 / 3) s = mellinIntegrand p s := by
  have hExp : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul (v d c : ℝ) :
      Real.exp (-s) * (Real.exp s * v * d - c) = v * d - Real.exp (-s) * c := by
    simp only [mul_sub, ← mul_assoc, hExp, one_mul]
  unfold lineDensity mellinIntegrand
  rw [mellinDefect_eq hs, hmul]
  simp only [rightMixPolynomial, polyA, polyB, scaledExpTail, mul_one,
    mul_comm (2 / 3 : ℝ) s]
  ring

private noncomputable def correction (p s : ℝ) : ℝ :=
  s ^ (p - 1) * ((s / 4 + 5 / 4) * Real.exp (-s))

private theorem correction_integrable {p : ℝ} (hp : 0 < p) :
    IntegrableOn (correction p) (Ioi 0) := by
  have h1 := CenteredCircle.AllN.integrable_gamma_laplace hp (r := 1) one_pos
  have h2 := CenteredCircle.AllN.integrable_gamma_laplace (a := p + 1)
    (by positivity) (r := 1) one_pos
  have h := (h2.const_mul (1 / 4 : ℝ)).add (h1.const_mul (5 / 4 : ℝ))
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  simp only [Pi.add_apply, correction]
  rw [add_sub_cancel_right, one_mul, show s ^ p = s ^ (p - 1) * s by
    rw [show s ^ p = s ^ ((p - 1) + 1) by congr 1; ring, Real.rpow_add hs0, Real.rpow_one]]
  ring

theorem lineDensity_integrable {p b : ℝ} (hp : 0 < p) (hb : 2 / 3 ≤ b) (hb1 : b ≤ 1) :
    IntegrableOn (lineDensity p b) (Ioi 0) := by
  have h0 : IntegrableOn (lineDensity p (2 / 3)) (Ioi 0) := by
    apply (mellinIntegrand_integrable hp).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (lineDensity_endpoint hs).symm
  have hd : IntegrableOn (fun s => lineDensity p (2 / 3) s + (2 / 3) * correction p s) (Ioi 0) :=
    h0.add ((correction_integrable hp).const_mul _)
  have hm : Measurable (lineDensity p b) := by
    unfold lineDensity rightMixPolynomial polyA polyB scaledExpTail
    fun_prop
  apply hd.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  have hb0 : 0 < b := (by norm_num : (0 : ℝ) < 2 / 3).trans_le hb
  have hTail : scaledExpTail s b ≤ scaledExpTail s (2 / 3) := by
    rw [scaledExpTail_eq_factor hs0 b, scaledExpTail_eq_factor hs0 (2 / 3)]
    exact div_le_div_of_nonneg_right (strictAntiOn_expTailFactor.antitoneOn
      (mul_pos hs0 (by norm_num : (0 : ℝ) < 2 / 3)) (mul_pos hs0 hb0) (mul_le_mul_of_nonneg_left hb hs0.le)) hs0.le
  have hTail0 : scaledExpTail s 1 ≤ scaledExpTail s b := scaledExpTail_one_le hs0 hb0 hb1
  let P := s ^ (p - 1) * rightMixPolynomial s
  let Q := correction p s
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hs0.le _) (rightMixPolynomial_pos hs0).le
  have hQ : 0 ≤ Q := by dsimp [Q, correction]; positivity
  have hV0 : 0 ≤ P * (scaledExpTail s b - scaledExpTail s 1) :=
    mul_nonneg hP (sub_nonneg.mpr hTail0)
  have hV : P * (scaledExpTail s b - scaledExpTail s 1) ≤
      P * (scaledExpTail s (2 / 3) - scaledExpTail s 1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hTail _) hP
  have hE : 0 ≤ P * (scaledExpTail s (2 / 3) - scaledExpTail s 1) := hV0.trans hV
  have hc : (1 - b) * Q ≤ (1 / 3 : ℝ) * Q :=
    mul_le_mul_of_nonneg_right (by linarith) hQ
  have hc0 : 0 ≤ (1 - b) * Q := mul_nonneg (sub_nonneg.mpr hb1) hQ
  have hform (v : ℝ) : lineDensity p v s =
      P * (scaledExpTail s v - scaledExpTail s 1) - (1 - v) * Q := by
    dsimp only [lineDensity, P, Q, correction]
    ring
  rw [Real.norm_eq_abs, hform, hform, abs_le]
  constructor <;> linarith only [hV0, hV, hE, hc, hc0, hQ]

end ACS12.LowScalar

end LowLineConvex

section LowClosedSums

namespace ACS12.LowScalar

open Finset Filter Topology CenteredCircle.AllN

theorem low_hasSum_reciprocal_difference {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℕ => 1 / ((j:ℝ)+a) - 1 / ((j:ℝ)+a+1)) (1/a) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => ?_) _).2
  · have hsum (n : ℕ) :
        (∑ j ∈ range n, (1 / ((j:ℝ)+a) - 1 / ((j:ℝ)+a+1))) = 1/a - 1 / ((n:ℝ)+a) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih,Nat.cast_succ,show (n:ℝ)+1+a=(n:ℝ)+a+1 by ring]
        ring
    simp_rw [hsum]
    have hd : Tendsto (fun n : ℕ => (n:ℝ)+a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [sub_zero,one_div,Function.comp_apply] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hd)
  · have hj : 0 < (j:ℝ)+a := by positivity
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hj (by linarith))

theorem low_hasSum_odd_even_difference :
    HasSum (fun j : ℕ => 1 / (2*(j:ℝ)+1) - 1 / (2*(j:ℝ)+2)) (Real.log 2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => ?_) _).2
  · have hsum (n : ℕ) :
        (∑ j ∈ range n, (1/(2*(j:ℝ)+1)-1/(2*(j:ℝ)+2))) =
        (harmonic (2*n):ℝ)-(harmonic n:ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih,show 2*(n+1)=(2*n+1)+1 by omega,harmonic_succ,harmonic_succ (2*n),harmonic_succ n]
        push_cast
        rw [show (2*(n:ℝ)+1)+(1:ℝ)=2*(n:ℝ)+2 by ring]
        have h : 1 / ((n:ℝ)+1) = 2 / (2*(n:ℝ)+2) := by
          field_simp [show (n:ℝ)+1 ≠ 0 by positivity]
        simp only [one_div] at h ⊢
        rw [h]
        ring
    simp_rw [hsum]
    have hTop : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
    have h := ((Real.tendsto_harmonic_sub_log.comp hTop).sub Real.tendsto_harmonic_sub_log).const_add (Real.log 2)
    rw [sub_self,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_apply]
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num : (2:ℝ)≠0) hn'.ne']
    ring
  · have hj : 0 < 2*(j:ℝ)+1 := by positivity
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hj (by linarith))

theorem low_hasSum_shifted_difference :
    HasSum (fun j : ℕ => 1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+5/2)) (8/3-2*Real.log 2) := by
  have h1 := low_hasSum_reciprocal_difference (show (0:ℝ)<1/2 by norm_num)
  have h2 := low_hasSum_reciprocal_difference (show (0:ℝ)<3/2 by norm_num)
  have h := (h1.add h2).sub (low_hasSum_odd_even_difference.mul_left 2)
  norm_num at h
  convert h using 1
  · funext j
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    field_simp [show (j:ℝ)+1 ≠ 0 by positivity,show (j:ℝ)+1/2 ≠ 0 by positivity,
      show (j:ℝ)+3/2 ≠ 0 by positivity,show (j:ℝ)+5/2 ≠ 0 by positivity,
      show (2:ℝ)*(j:ℝ)+1 ≠ 0 by positivity,show (2:ℝ)*(j:ℝ)+2 ≠ 0 by positivity]
    ring

theorem low_hasSum_positive_inverse_square :
    HasSum (fun j : ℕ => 1/((j:ℝ)+1)^2) (Real.pi^2/6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa only [sum_range_one, Nat.cast_zero, zero_pow (by decide : (2:ℕ)≠0), div_zero, sub_zero,
    Nat.cast_add, Nat.cast_one] using h

theorem low_hasSum_shifted_inverse_square :
    HasSum (fun j : ℕ => 1/((j:ℝ)+2)^2) (Real.pi^2/6-1) := by
  have h := (hasSum_nat_add_iff' 1).mpr low_hasSum_positive_inverse_square
  norm_num [sum_range_one,Nat.cast_add,add_assoc] at h ⊢
  exact h

theorem low_hasSum_half_integer_square :
    HasSum (fun j : ℕ => 1/((j:ℝ)+5/2)^2) (3*(Real.pi^2/6)-4-4/9) := by
  let f (j : ℕ) : ℝ := 1 / (j:ℝ)^2
  have hE : HasSum (fun j : ℕ => f (2*j)) ((1/4:ℝ)*(Real.pi^2/6)) := by
    apply (hasSum_zeta_two.mul_left (1/4:ℝ)).congr_fun
    intro j
    unfold f
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hO : Summable (fun j : ℕ => f (2*j+1)) :=
    hasSum_zeta_two.summable.comp_injective (fun i j h => by omega)
  have hT := hE.even_add_odd hO.hasSum
  have hSame : (1/4:ℝ)*(Real.pi^2/6)+(∑' j : ℕ, f (2*j+1)) = Real.pi^2/6 :=
    hT.unique hasSum_zeta_two
  have hVal : (∑' j : ℕ, f (2*j+1)) = 3/4*(Real.pi^2/6) := by linarith only [hSame]
  have hOT : HasSum (fun j : ℕ => f (2*j+1)) (3/4*(Real.pi^2/6)) := hVal ▸ hO.hasSum
  have hTail := (hasSum_nat_add_iff' 2).mpr hOT
  norm_num [Finset.sum_range_succ,f] at hTail
  have h := hTail.mul_left (4:ℝ)
  convert h using 1
  · funext j
    field_simp [show (j:ℝ)+5/2≠0 by positivity,
      show (2:ℝ)*((j:ℝ)+2)+1≠0 by positivity]
    ring
  · ring

end ACS12.LowScalar

end LowClosedSums

section LowClosedEndpoint

namespace ACS12.LowScalar

open MeasureTheory Set CenteredCircle.AllN

theorem low_lineScalar_two_thirds_closed :
    lineScalar (2/3) = (11/8)*(Real.pi^2/6)+(5/2)*Real.log 2-4 := by
  let Z := Real.pi^2/6
  let f (j : ℕ) : ℝ :=
    (5*(1/((j:ℝ)+1)-1/((j:ℝ)+1+1))-1/((j:ℝ)+1)^2-4*(1/((j:ℝ)+2)^2))/4
  let g (j : ℕ) : ℝ :=
    (-5*(1/((j:ℝ)+1)-1/((j:ℝ)+5/2))+6*(1/((j:ℝ)+1)^2)+(3/2)*(1/((j:ℝ)+5/2)^2))/4
  have hA := low_hasSum_reciprocal_difference (a := 1) (by norm_num)
  have hZ := low_hasSum_positive_inverse_square
  have hZS := low_hasSum_shifted_inverse_square
  have hH := low_hasSum_half_integer_square
  have hD := low_hasSum_shifted_difference
  have hF : HasSum f ((5 - Z - 4*(Z-1))/4) := by
    have h := (((hA.mul_left 5).sub hZ).sub (hZS.mul_left 4)).div_const 4
    simpa only [f,Z,div_one,mul_one] using h
  have hG : HasSum g ((-5*(8/3-2*Real.log 2)+6*Z+(3/2)*(3*Z-4-4/9))/4) := by
    have h := (((hD.mul_left (-5)).add (hZ.mul_left 6)).add (hH.mul_left (3/2))).div_const 4
    simpa only [g,Z] using h
  have hPair (j : ℕ) : f j+g j=rationalPair (2/3) j := by
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    unfold f g rationalPair comparisonF comparisonG
    field_simp [show (j:ℝ)+1≠0 by positivity, show (j:ℝ)+2≠0 by positivity,
      show (j:ℝ)+1+1≠0 by positivity,show (j:ℝ)+5/2≠0 by positivity,
      show (2:ℝ)*((j:ℝ)+1)+3≠0 by positivity,
      show ((j:ℝ)+1)*(2/3)≠0 by positivity,
      show ((j:ℝ)+1)*(2/3)+1≠0 by positivity]
    ring
  have h := (hF.add hG).congr_fun (fun j => (hPair j).symm)
  rw [lineScalar_eq_rational (by norm_num : (0:ℝ)<2/3),h.tsum_eq]
  unfold Z
  ring
private theorem low_closed_weightedDefect_eq_residual {s : ℝ} (hs : 0 < s) :
    Real.exp (-s) * mellinDefect s = lineResidualDensity s (2 / 3) := by
  have hv : rightMixPolynomial s =
      s - 1 + Real.exp (-s) - (1 / 4) * (1 - (1 + s) * Real.exp (-s)) := by
    unfold rightMixPolynomial polyA polyB
    ring
  have hΔ : ((2 / 3 : ℝ) / (Real.exp (2 / 3 * s) - 1) - 1 / (Real.exp s - 1)) =
      scaledExpTail s (2 / 3) - scaledExpTail s 1 := by
    simp only [scaledExpTail, mul_one, mul_comm (2 / 3 : ℝ) s]
  have hE : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsum : leftMixPolynomial s * scaledExpTail s 1 + rightMixPolynomial s * scaledExpTail s 1 =
      (3 / 4 : ℝ) * s * Real.exp (-s) := by
    rw [← add_mul]
    exact polynomial_total_sample hs
  rw [mellinDefect_eq hs, ← hv, hΔ]
  calc
    _ = rightMixPolynomial s * (scaledExpTail s (2 / 3) - scaledExpTail s 1) -
        Real.exp (-s) * (1 / 3) * (s / 4 + 5 / 4) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, hE, one_mul]
      ring
    _ = _ := by
      unfold lineResidualDensity
      linear_combination -hsum

theorem newtonian_mellin_neg :
    (∫ s in Ioi (0 : ℝ), Real.exp (-s) * mellinDefect s) < 0 := by
  have hEq : (∫ s in Ioi (0 : ℝ), Real.exp (-s) * mellinDefect s) = lineScalar (2 / 3) := by
    rw [(lineScalar_integral (by norm_num : (0 : ℝ) < 2 / 3)).2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact low_closed_weightedDefect_eq_residual hs
  rw [hEq,low_lineScalar_two_thirds_closed]
  have hPi := pow_lt_pow_left₀ ACS12.pi_upper Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
  linarith only [hPi, ACS12.log_two_upper]

end ACS12.LowScalar

end LowClosedEndpoint
