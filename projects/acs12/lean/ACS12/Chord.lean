import ACS12.Exchange
import ACS12.Kernels
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion

/-! Periodization and normalized arcs between successive bodies. -/

section GammaMeasure

namespace ACS12.GammaMeasure

open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

noncomputable def betaProfile (p x : ℝ) : ℝ :=
  Real.exp (p * x / 2) / (1 + Real.exp x) ^ p

private noncomputable def logistic (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

private theorem logistic_range (x : ℝ) : logistic x ∈ Ioo (0 : ℝ) 1 := by
  unfold logistic
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem logistic_deriv (x : ℝ) :
    HasDerivAt logistic (logistic x * (1 - logistic x)) x := by
  have hx : 1 + Real.exp x ≠ 0 := by positivity
  have he := Real.hasDerivAt_exp x
  have h := he.div (he.const_add 1) hx
  refine h.congr_deriv ?_
  simp only [logistic]
  field_simp [hx]

private theorem logistic_injective : Function.Injective logistic := by
  apply StrictMono.injective
  intro x y hxy
  have h := Real.exp_lt_exp.mpr hxy
  unfold logistic
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

private theorem logistic_image : logistic '' (univ : Set ℝ) = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact logistic_range y
  · intro hx
    refine ⟨Real.log (x / (1 - x)), mem_univ _, ?_⟩
    have h1 := sub_pos.mpr hx.2
    rw [logistic, Real.exp_log (div_pos hx.1 h1)]
    have hdiv := div_pos hx.1 h1
    have hd : 1 + x / (1 - x) ≠ 0 := (by linarith : 0 < 1 + x / (1 - x)).ne'
    field_simp [h1.ne', hd]
    ring

private theorem logistic_beta_integrand (p t x : ℝ) :
    (↑(logistic x * (1 - logistic x)) : ℂ) *
      ((logistic x : ℂ) ^ ((p / 2 : ℝ) + (t : ℂ) * Complex.I - 1) *
        (1 - (logistic x : ℂ)) ^ ((p / 2 : ℝ) - (t : ℂ) * Complex.I - 1)) =
      (betaProfile p x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
  let y := logistic x
  let d := 1 + Real.exp x
  have hy : 0 < y := (logistic_range x).1
  have hy1 : 0 < 1 - y := sub_pos.mpr (logistic_range x).2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hcomplement : 1 - y = 1 / d := by
    dsimp only [y, logistic, d]
    field_simp [show 1 + Real.exp x ≠ 0 by positivity]
    ring
  have hlogy : Real.log y = x - Real.log d := by
    change Real.log (Real.exp x / d) = _
    rw [Real.log_div (Real.exp_pos x).ne' hd.ne', Real.log_exp]
  have hlog1 : Real.log (1 - y) = -Real.log d := by
    rw [hcomplement, Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub]
  change (↑(y * (1 - y)) : ℂ) *
      ((y : ℂ) ^ ((p / 2 : ℝ) + (t : ℂ) * Complex.I - 1) *
        (1 - (y : ℂ)) ^ ((p / 2 : ℝ) - (t : ℂ) * Complex.I - 1)) =
      (betaProfile p x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hbase : (↑(y * (1 - y)) : ℂ) =
      Complex.exp ((Real.log y + Real.log (1 - y) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log hy, Real.exp_log hy1]
  have hp : (betaProfile p x : ℂ) =
      Complex.exp ((p * x / 2 - p * Real.log d : ℝ) : ℂ) := by
    change ((Real.exp (p * x / 2) / d ^ p : ℝ) : ℂ) = _
    rw [← Complex.ofReal_exp, Real.exp_sub, Real.rpow_def_of_pos hd, mul_comm (Real.log d)]
  have hz : (1 - (y : ℂ)) = ((1 - y : ℝ) : ℂ) := by push_cast; rfl
  rw [hbase, hz, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy1.ne'),
    ← Complex.ofReal_log hy.le, ← Complex.ofReal_log hy1.le, hp,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hlogy, hlog1]
  push_cast
  ring

/-- The positive-power Gamma product is the exact Fourier integral of the
real logistic profile. The strip continuation is a separate step. -/
theorem gamma_product_fourier {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (∫ x : ℝ, (betaProfile p x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      (↑(‖Complex.Gamma ((p / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) : ℂ) /
        Complex.Gamma (p : ℂ) := by
  let u : ℂ := (p / 2 : ℝ) + (t : ℂ) * Complex.I
  let v : ℂ := (p / 2 : ℝ) - (t : ℂ) * Complex.I
  let g (s : ℝ) : ℂ := (s : ℂ) ^ (u - 1) * (1 - (s : ℂ)) ^ (v - 1)
  have h := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun x _ => (logistic_deriv x).hasDerivWithinAt)
    logistic_injective.injOn g
  rw [logistic_image, Measure.restrict_univ] at h
  have h1 : (∫ s in Ioo (0 : ℝ) 1, g s) = Complex.betaIntegral u v := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
  have h2 : (∫ x : ℝ, (betaProfile p x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      Complex.betaIntegral u v := by
    rw [← h1, h]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      have hη := logistic_range x
      change _ = |logistic x * (1 - logistic x)| • g (logistic x)
      rw [abs_of_pos (mul_pos hη.1 (sub_pos.mpr hη.2)), Complex.real_smul]
      exact (logistic_beta_integrand p t x).symm
  rw [h2, Complex.betaIntegral_eq_Gamma_mul_div u v
      (by simpa [u, Complex.mul_re] using (show 0 < p / 2 by positivity))
      (by simpa [v, Complex.mul_re] using (show 0 < p / 2 by positivity)),
    show u + v = (p : ℂ) by dsimp only [u, v]; push_cast; ring,
    show v = star u by dsimp only [u, v]; simp [Complex.conj_I]; ring,
    Complex.star_def, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem betaProfile_integrable {p : ℝ} (hp : 0 < p) :
    Integrable (betaProfile p) := by
  have hc : Integrable (fun x => (betaProfile p x : ℂ)) := by
    apply Integrable.of_integral_ne_zero
    have hh := gamma_product_fourier hp 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at hh
    rw [hh]
    have hu : 0 < ((p / 2 : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; positivity
    have hv : 0 < (p : ℂ).re := hp
    exact div_ne_zero
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr
        (Complex.Gamma_ne_zero_of_re_pos hu)))) (Complex.Gamma_ne_zero_of_re_pos hv)
  simpa only [Complex.ofReal_re, RCLike.re_to_complex] using hc.re

noncomputable def gammaDensity (p t : ℝ) : ℝ :=
  (2 : ℝ) ^ (p - 1) * ‖Complex.Gamma ((p / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 /
    (Real.pi * Real.Gamma p)

theorem gammaDensity_pos {p : ℝ} (hp : 0 < p) (t : ℝ) : 0 < gammaDensity p t := by
  have h : 0 < (((p / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
    simp [Complex.mul_re]
    positivity
  unfold gammaDensity
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (sq_pos_of_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos h))))
    (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos hp))

noncomputable def imageDensity (p L s : ℝ) : ℝ :=
  (2 : ℝ) ^ (p - 1) * Real.pi ^ (p - 2) * L ^ (1 - p) / Real.Gamma p *
    Real.sinh (L * s / 2) * ‖Complex.Gamma ((p / 2 : ℝ) + ((L * s / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.I)‖ ^ 2

theorem imageDensity_pos {p L s : ℝ} (hp : 0 < p) (hL : 0 < L) (hs : 0 < s) :
    0 < imageDensity p L s := by
  have h : 0 < (((p / 2 : ℝ) : ℂ) + ((L * s / (2 * Real.pi) : ℝ) : ℂ) * Complex.I).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using (show 0 < p / 2 by positivity)
  unfold imageDensity
  apply mul_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos h)))
  apply mul_pos
  · exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.rpow_pos_of_pos hL _)) (Real.Gamma_pos_of_pos hp)
  · exact Real.sinh_pos_iff.mpr (by positivity)

theorem betaProfile_eq_cosh (p x : ℝ) :
    betaProfile p x = (2 * Real.cosh (x / 2)) ^ (-p) := by
  have hc : 2 * Real.cosh (x / 2) = Real.exp (-(x / 2)) * (1 + Real.exp x) := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add,
      show -(x / 2) + x = x / 2 by ring]
    ring
  rw [betaProfile, hc, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
    ← Real.exp_sub, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  congr 1
  ring

theorem gammaDensity_even (p : ℝ) : Function.Even (gammaDensity p) := by
  intro t
  have h : ((p / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
      star (((p / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    simp [Complex.conj_I]
  rw [gammaDensity, gammaDensity, h, Complex.star_def, Complex.Gamma_conj, ← Complex.star_def, norm_star]

private theorem gamma_half_norm (t : ℝ) :
    ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hconj : 1 - z = star z := by
    dsimp only [z]
    simp [Complex.conj_I]
    ring
  have hs : Complex.sin ((Real.pi : ℂ) * z) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 by
      dsimp only [z]; push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [hconj, Complex.star_def, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs,
    ← Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

/-- At exponent one the Gamma image density is the hyperbolic tangent. -/
theorem imageDensity_one (L s : ℝ) :
    imageDensity 1 L s = Real.tanh (L * s / 2) := by
  unfold imageDensity
  simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, div_one,
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [gamma_half_norm, Real.tanh_eq_sinh_div_cosh,
    show Real.pi * (L * s / (2 * Real.pi)) = L * s / 2 by field_simp [Real.pi_pos.ne']]
  field_simp [Real.pi_pos.ne', (Real.cosh_pos _).ne']

end ACS12.GammaMeasure

end GammaMeasure

section GammaStrip

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology FourierTransform

private noncomputable def stripBase (z : ℂ) : ℂ := 2 * Complex.cosh (z / 2)

noncomputable def stripProfile (p : ℝ) (z : ℂ) : ℂ :=
  stripBase z ^ ((-p : ℝ) : ℂ)

private theorem stripBase_re (z : ℂ) :
    (stripBase z).re = 2 * Real.cosh (z.re / 2) * Real.cos (z.im / 2) := by
  have hdiv : z / 2 = ((z.re / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_div]
    push_cast
    calc
      z / 2 = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) / 2 := by
        rw [Complex.re_add_im]
      _ = _ := by ring
  rw [stripBase, hdiv, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
  ring

private theorem stripBase_re_pos {z : ℂ} (hz : |z.im| < Real.pi) :
    0 < (stripBase z).re := by
  have hc : 0 < Real.cos (z.im / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2]
  rw [stripBase_re]
  exact mul_pos (mul_pos (by norm_num) (Real.cosh_pos _)) hc

theorem stripProfile_differentiableAt (p : ℝ) {z : ℂ} (hz : |z.im| < Real.pi) :
    DifferentiableAt ℂ (stripProfile p) z := by
  apply DifferentiableAt.cpow_const (f := stripBase)
  · unfold stripBase
    fun_prop
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (stripBase_re_pos hz))

theorem stripProfile_real (p x : ℝ) :
    stripProfile p x = (betaProfile p x : ℂ) := by
  rw [betaProfile_eq_cosh, Complex.ofReal_cpow (by positivity), stripProfile, stripBase]
  push_cast
  rfl

theorem stripProfile_imaginary (p y : ℝ) (hy : |y| < Real.pi) :
    stripProfile p ((y : ℂ) * Complex.I) = ((2 * Real.cos (y / 2)) ^ (-p) : ℝ) := by
  have hc : 0 < Real.cos (y / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
  rw [Complex.ofReal_cpow (by positivity), stripProfile, stripBase,
    show (y : ℂ) * Complex.I / 2 = ((y / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cosh_mul_I]
  push_cast
  rfl

private theorem exp_le_two_cosh (x : ℝ) :
    Real.exp (|x| / 2) ≤ 2 * Real.cosh (x / 2) := by
  rw [show |x| / 2 = |x / 2| by rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))],
    ← Real.cosh_abs (x := x / 2),
    Real.cosh_eq]
  linarith [Real.exp_pos (-|x / 2|)]

theorem norm_stripProfile_le {p r : ℝ} (hp : 0 < p) (hr : r < Real.pi) {z : ℂ}
    (hz : |z.im| ≤ r) :
    ‖stripProfile p z‖ ≤ (Real.cos (r / 2)) ^ (-p) * Real.exp (-(p / 2) * |z.re|) := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hz
  have hc : 0 < Real.cos (r / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hc_le : Real.cos (r / 2) ≤ Real.cos (z.im / 2) := by
    rw [← Real.cos_abs (z.im / 2), abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
    exact Real.antitoneOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  have hb : Real.cos (r / 2) * Real.exp (|z.re| / 2) ≤ ‖stripBase z‖ := by
    calc
      _ ≤ Real.cos (r / 2) * (2 * Real.cosh (z.re / 2)) :=
        mul_le_mul_of_nonneg_left (exp_le_two_cosh _) hc.le
      _ ≤ (stripBase z).re := by
        rw [stripBase_re, mul_comm (Real.cos (r / 2))]
        exact mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ ≤ _ := Complex.re_le_norm _
  rw [stripProfile, Complex.norm_cpow_real]
  calc
    _ ≤ (Real.cos (r / 2) * Real.exp (|z.re| / 2)) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hp.le)
    _ = _ := by rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

private noncomputable def stripKernel (p t : ℝ) (z : ℂ) : ℂ :=
  stripProfile p z * Complex.exp ((t : ℂ) * z * Complex.I)

private theorem stripKernel_differentiableAt (p t : ℝ) {z : ℂ} (hz : |z.im| < Real.pi) :
    DifferentiableAt ℂ (stripKernel p t) z :=
  (stripProfile_differentiableAt p hz).mul (by fun_prop)

private theorem norm_stripKernel_le {p r : ℝ} (hp : 0 < p) (hr : r < Real.pi) (t : ℝ)
    {z : ℂ} (hz : |z.im| ≤ r) :
    ‖stripKernel p t z‖ ≤
      ((Real.cos (r / 2)) ^ (-p) * Real.exp (|t| * r)) * Real.exp (-(p / 2) * |z.re|) := by
  have he : ‖Complex.exp ((t : ℂ) * z * Complex.I)‖ ≤ Real.exp (|t| * r) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_sub, add_zero]
    calc
      _ ≤ |t * z.im| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; gcongr
  have hcos : 0 ≤ Real.cos (r / 2) := by
    apply (Real.cos_pos_of_mem_Ioo ?_).le
    have hr0 : 0 ≤ r := (abs_nonneg _).trans hz
    constructor <;> linarith [Real.pi_pos]
  rw [stripKernel, norm_mul]
  calc
    _ ≤ ((Real.cos (r / 2)) ^ (-p) * Real.exp (-(p / 2) * |z.re|)) *
        Real.exp (|t| * r) :=
      mul_le_mul (norm_stripProfile_le hp hr hz) he (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hcos _) (Real.exp_pos _).le)
    _ = _ := by ring

private theorem integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  have left : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos (mem_Iic.mp hx)]; ring_nf) measurableSet_Iic
  have right : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
      (fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using left.union right

private theorem stripKernel_line_integrable {p : ℝ} (hp : 0 < p) (t : ℝ)
    {y : ℝ} (hy : |y| < Real.pi) :
    Integrable (fun x : ℝ => stripKernel p t ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hc : Continuous (fun x : ℝ => stripKernel p t ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (stripKernel_differentiableAt p t
      (by simpa [Complex.mul_im] using hy)).continuousAt.comp (by fun_prop)
  refine ((integrable_exp_neg_abs (show 0 < p / 2 by positivity)).const_mul
    ((Real.cos (|y| / 2)) ^ (-p) * Real.exp (|t| * |y|))).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    simpa [Complex.mul_re, Complex.mul_im] using
      norm_stripKernel_le hp hy t
        (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simp [Complex.mul_im])

private theorem abs_le_of_mem_uIcc_zero {y s : ℝ} (hs : s ∈ uIcc 0 y) : |s| ≤ |y| := by
  apply abs_le.mpr
  rcases mem_uIcc.mp hs with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [abs_of_nonneg (h₀.trans h₁)]
    constructor <;> linarith
  · rw [abs_of_nonpos (h₀.trans h₁)]
    constructor <;> linarith

private theorem stripKernel_vertical_limit {p : ℝ} (hp : 0 < p) (t : ℝ)
    {y : ℝ} (hy : |y| < Real.pi) (sign : ℝ) (hsign : |sign| = 1) :
    Tendsto (fun X : ℝ => ∫ s in 0..y, stripKernel p t ((sign * X : ℝ) + (s : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C := (Real.cos (|y| / 2)) ^ (-p) * Real.exp (|t| * |y|)
  have hlim : Tendsto (fun X : ℝ => Real.exp (-(p / 2) * X)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(p / 2) < 0))
  have hlim' : Tendsto (fun X : ℝ => C * Real.exp (-(p / 2) * X) * |y|) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hlim.const_mul C).mul_const |y|
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  conv_rhs => rw [show |y| = |y - 0| by rw [sub_zero]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have h := norm_stripKernel_le hp hy t
    (z := ((sign * X : ℝ) : ℂ) + (s : ℂ) * Complex.I)
    (by simpa [Complex.mul_im] using abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hs))
  simpa [C, Complex.mul_re, Complex.mul_im, abs_mul, hsign, abs_of_nonneg hX] using h

/-- The Fourier integrand has the same integral along every horizontal
line inside the strip. -/
private theorem stripKernel_integral_shift {p : ℝ} (hp : 0 < p) (t : ℝ) {y : ℝ} (hy : |y| < Real.pi) :
    (∫ x : ℝ, stripKernel p t (x : ℂ)) =
      ∫ x : ℝ, stripKernel p t ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have h0 : |(0 : ℝ)| < Real.pi := by simpa using Real.pi_pos
  have lower := intervalIntegral_tendsto_integral
    (stripKernel_line_integrable hp t h0) tendsto_neg_atTop_atBot tendsto_id
  have upper := intervalIntegral_tendsto_integral
    (stripKernel_line_integrable hp t hy) tendsto_neg_atTop_atBot tendsto_id
  have right := stripKernel_vertical_limit hp t hy 1 (by norm_num)
  have left := stripKernel_vertical_limit hp t hy (-1) (by norm_num)
  have hlim := (((lower.sub upper).add (right.const_smul Complex.I)).sub
    (left.const_smul Complex.I))
  have hzero : ∀ X : ℝ,
      (∫ x : ℝ in -X..X, stripKernel p t ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in -X..X, stripKernel p t ((x : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I • (∫ s in 0..y, stripKernel p t ((1 * X : ℝ) + (s : ℂ) * Complex.I)) -
        Complex.I • (∫ s in 0..y, stripKernel p t (((-1) * X : ℝ) + (s : ℂ) * Complex.I)) = 0 := by
    intro X
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (stripKernel p t) ⟨-X, 0⟩ ⟨X, y⟩ (by
        intro z hz
        exact (stripKernel_differentiableAt p t
          ((abs_le_of_mem_uIcc_zero hz.2).trans_lt hy)).differentiableWithinAt)
    simpa using hrect
  have h := tendsto_nhds_unique (hlim.congr hzero) tendsto_const_nhds
  exact sub_eq_zero.mp (by simpa using h)

private theorem stripKernel_on_line (p t x y : ℝ) :
    stripKernel p t ((x : ℂ) + (y : ℂ) * Complex.I) =
      (Real.exp (-t * y) : ℂ) *
        (stripProfile p ((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
  have he : (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I =
      ((-t * y : ℝ) : ℂ) + (t : ℂ) * (x : ℂ) * Complex.I := by
    push_cast
    calc
      _ = (t : ℂ) * (x : ℂ) * Complex.I + (t : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by
        ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [stripKernel, he, Complex.exp_add, Complex.ofReal_exp]
  ring

private theorem stripProfile_integral_exp {p : ℝ} (hp : 0 < p) (t : ℝ)
    {y : ℝ} (hy : |y| < Real.pi) :
    (∫ x : ℝ, stripProfile p ((x : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        (Real.exp (t * y) : ℂ) *
          (↑(‖Complex.Gamma ((p / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) : ℂ) /
            Complex.Gamma (p : ℂ) := by
  have h := stripKernel_integral_shift hp t hy
  simp_rw [stripKernel_on_line] at h
  have h' := h.trans (integral_const_mul (μ := volume) (Real.exp (-t * y) : ℂ) (fun x : ℝ =>
    stripProfile p ((x : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))
  have h₀ : (∫ x : ℝ, stripKernel p t (x : ℂ)) =
      (↑(‖Complex.Gamma ((p / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) : ℂ) /
        Complex.Gamma (p : ℂ) := by
    simpa only [stripKernel, stripProfile_real] using gamma_product_fourier hp t
  rw [h₀] at h'
  have hprod : (Real.exp (t * y) : ℂ) * (Real.exp (-t * y) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show t * y + -t * y = 0 by ring]
    simp
  rw [mul_div_assoc, h', ← mul_assoc, hprod, one_mul]

private theorem stripProfile_integral_density {p : ℝ} (hp : 0 < p) (t : ℝ)
    {y : ℝ} (hy : |y| < Real.pi) :
    (∫ x : ℝ, stripProfile p ((x : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        ((Real.pi / (2 : ℝ) ^ (p - 1) * (gammaDensity p t * Real.exp (t * y)) : ℝ) : ℂ) := by
  rw [stripProfile_integral_exp hp t hy, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj, gammaDensity]
  field_simp [Real.pi_ne_zero, (Real.Gamma_pos_of_pos hp).ne',
    (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (p - 1)).ne']

theorem continuous_gammaDensity {p : ℝ} (hp : 0 < p) : Continuous (gammaDensity p) := by
  have hg : Continuous (fun t : ℝ => Complex.Gamma ((p / 2 : ℝ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
    intro n h
    have hr := congrArg Complex.re h
    simp [Complex.mul_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold gammaDensity
  exact (continuous_const.mul (hg.norm.pow 2)).div_const _

private theorem norm_stripProfile_integral_le {p r : ℝ} (hp : 0 < p) (hr : r < Real.pi)
    (t y : ℝ) (hy : |y| ≤ r) :
    ‖∫ x : ℝ, stripProfile p ((x : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ ≤
        (Real.cos (r / 2)) ^ (-p) * ∫ x : ℝ, Real.exp (-(p / 2) * |x|) := by
  let C := (Real.cos (r / 2)) ^ (-p)
  rw [← integral_const_mul C (fun x : ℝ => Real.exp (-(p / 2) * |x|))]
  refine norm_integral_le_of_norm_le ((integrable_exp_neg_abs (by positivity : 0 < p / 2)).const_mul C)
    (Eventually.of_forall fun x => ?_)
  have h := norm_stripProfile_le hp hr
    (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa [Complex.mul_im] using hy)
  simpa [C, Complex.mul_re, Complex.mul_im, norm_mul, Complex.norm_exp] using h

theorem gammaDensity_exp_bound {p r : ℝ} (hp : 0 < p) (hr : r < Real.pi) (hr₀ : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, gammaDensity p t ≤ C * Real.exp (-r * |t|) := by
  let B := (Real.cos (r / 2)) ^ (-p) * ∫ x : ℝ, Real.exp (-(p / 2) * |x|)
  let A := Real.pi / (2 : ℝ) ^ (p - 1)
  have hA : 0 < A := div_pos Real.pi_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hB : 0 ≤ B :=
    (norm_nonneg _).trans (norm_stripProfile_integral_le hp hr 0 0 (by simpa))
  refine ⟨B / A, div_nonneg hB hA.le, fun t => ?_⟩
  let y := if 0 ≤ t then r else -r
  have hy : |y| = r := by
    dsimp only [y]
    split_ifs <;> simp [abs_of_nonneg hr₀]
  have hty : t * y = r * |t| := by
    dsimp only [y]
    split_ifs with ht
    · rw [abs_of_nonneg ht, mul_comm]
    · rw [abs_of_neg (lt_of_not_ge ht)]
      ring
  have h := norm_stripProfile_integral_le hp hr t y hy.le
  rw [stripProfile_integral_density hp t (hy ▸ hr), Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hA.le
      (mul_nonneg (gammaDensity_pos hp t).le (Real.exp_pos _).le)), hty] at h
  have h' : gammaDensity p t * Real.exp (r * |t|) ≤ B / A :=
    (le_div_iff₀ hA).mpr (by simpa only [mul_comm _ A] using h)
  calc
    gammaDensity p t ≤ (B / A) / Real.exp (r * |t|) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr h'
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

theorem gammaDensity_exp_integrable {p y : ℝ} (hp : 0 < p) (hy : |y| < Real.pi) :
    Integrable (fun t : ℝ => gammaDensity p t * Real.exp (t * y)) := by
  obtain ⟨r, hyr, hr⟩ := exists_between hy
  obtain ⟨C, hC, hbound⟩ := gammaDensity_exp_bound hp hr ((abs_nonneg _).trans hyr.le)
  refine ((integrable_exp_neg_abs (sub_pos.mpr hyr)).const_mul C).mono'
    ((continuous_gammaDensity hp).mul (by fun_prop)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (mul_nonneg (gammaDensity_pos hp t).le (Real.exp_pos _).le)]
    calc
      _ ≤ (C * Real.exp (-r * |t|)) * Real.exp (t * y) :=
        mul_le_mul_of_nonneg_right (hbound t) (Real.exp_pos _).le
      _ ≤ C * Real.exp (-(r - |y|) * |t|) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        have h : t * y ≤ |t| * |y| := by
          rw [← abs_mul]
          exact le_abs_self _
        linarith

private theorem fourier_stripProfile {p : ℝ} (hp : 0 < p) {y : ℝ} (hy : |y| < Real.pi)
    (w : ℝ) :
    𝓕 (fun x : ℝ => stripProfile p ((x : ℂ) + (y : ℂ) * Complex.I)) w =
      ((Real.pi / (2 : ℝ) ^ (p - 1) *
        (gammaDensity p (-2 * Real.pi * w) * Real.exp ((-2 * Real.pi * w) * y)) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  convert stripProfile_integral_density hp (-2 * Real.pi * w) hy using 1
  congr 1
  ext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The Gamma density integrates against an exponential exactly throughout
the strip used by the physical chord and by the cell kernels. -/
theorem gammaDensity_exp_moment {p y : ℝ} (hp : 0 < p) (hy : |y| < Real.pi) :
    (∫ t : ℝ, gammaDensity p t * Real.exp (t * y)) = (Real.cos (y / 2)) ^ (-p) := by
  let f (x : ℝ) := stripProfile p ((x : ℂ) + (y : ℂ) * Complex.I)
  let g (t : ℝ) : ℝ := gammaDensity p t * Real.exp (t * y)
  let a := Real.pi / (2 : ℝ) ^ (p - 1)
  let b := -2 * Real.pi
  have hb : b < 0 := by dsimp [b]; linarith [Real.pi_pos]
  have hg : Integrable g := gammaDensity_exp_integrable hp hy
  have hf : Integrable f := by simpa [f, stripKernel] using stripKernel_line_integrable hp 0 hy
  have hF : 𝓕 f = fun w : ℝ => ((a * g (b * w) : ℝ) : ℂ) :=
    funext (fourier_stripProfile hp hy)
  have hFi : Integrable (𝓕 f) := by
    rw [hF]
    exact (((integrable_comp_mul_left_iff g hb.ne).mpr hg).const_mul a).ofReal
  have hc : ContinuousAt f 0 := by
    exact (stripProfile_differentiableAt p (by simpa [Complex.mul_im] using hy)).continuousAt.comp
      (by fun_prop)
  have hi := hf.fourierInv_fourier_eq hFi hc
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq_integral_exp_smul] at hi
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, hF] at hi
  change (∫ w : ℝ, ((a * g (b * w) : ℝ) : ℂ)) =
    stripProfile p (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) at hi
  rw [Complex.ofReal_zero, zero_add, stripProfile_imaginary p y hy] at hi
  have hreal := Complex.ofReal_injective
    ((integral_ofReal (μ := volume) (f := fun w : ℝ => a * g (b * w))).symm.trans hi)
  have hinv := (integral_const_mul (μ := volume) a (fun w => g (b * w))).symm.trans hreal
  rw [Measure.integral_comp_mul_left g b, smul_eq_mul, ← mul_assoc] at hinv
  have h₂ : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
    calc
      (2 : ℝ) ^ p = (2 : ℝ) ^ ((p - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hab : a * |b⁻¹| = (2 : ℝ) ^ (-p) := by
    rw [abs_inv, abs_of_neg hb, Real.rpow_neg (by norm_num), h₂]
    dsimp only [a, b]
    field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _).ne']
  have hcos : 0 < Real.cos (y / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
  rw [hab, Real.mul_rpow (by norm_num) hcos.le] at hinv
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne' hinv

/-- The equivalent positive-half-axis form of the strip moment. -/
theorem gammaDensity_cosh_moment {p y : ℝ} (hp : 0 < p) (hy : |y| < Real.pi) :
    (∫ t : ℝ in Ioi 0, 2 * gammaDensity p t * Real.cosh (t * y)) =
      (Real.cos (y / 2)) ^ (-p) := by
  let f (t : ℝ) := gammaDensity p t * Real.exp (t * y)
  have hf : Integrable f := gammaDensity_exp_integrable hp hy
  have he (t : ℝ) : gammaDensity p (-t) = gammaDensity p t := gammaDensity_even p t
  have hneg : Integrable (fun t : ℝ => f (-t)) := by
    simpa only [f, he, neg_mul, mul_neg] using
      gammaDensity_exp_integrable hp (y := -y) (by simpa only [abs_neg] using hy)
  calc
    _ = ∫ t : ℝ in Ioi 0, f t + f (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only [f]
      rw [he, neg_mul, Real.cosh_eq]
      ring
    _ = (∫ t : ℝ in Ioi 0, f t) + ∫ t : ℝ in Iic 0, f t := by
      rw [integral_add hf.integrableOn hneg.integrableOn, integral_comp_neg_Ioi, neg_zero]
    _ = ∫ t : ℝ, f t := by
      simpa only [compl_Ioi] using integral_add_compl measurableSet_Ioi hf
    _ = _ := gammaDensity_exp_moment hp hy

end ACS12.GammaMeasure

end GammaStrip

section GammaPeriodization

namespace ACS12.GammaMeasure

open MeasureTheory Set
open CenteredCircle.AllN (exponential_samples_hasSum periodic_angle_sin_pos)

noncomputable def imagePotential (p L t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, imageDensity p L s * Real.exp (-s * t)

theorem imageDensity_eq_spectral (p : ℝ) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    imageDensity p L s =
      (Real.pi / L) ^ (p - 1) * gammaDensity p (L * s / (2 * Real.pi)) *
        Real.sinh (L * s / 2) := by
  have hpi : Real.pi ^ (p - 2) * Real.pi = Real.pi ^ (p - 1) := by
    calc
      _ = Real.pi ^ (p - 2) * Real.pi ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  rw [imageDensity, gammaDensity, Real.div_rpow Real.pi_pos.le hL.le, ← hpi,
    div_eq_mul_inv (Real.pi ^ (p - 2) * Real.pi),
    ← Real.rpow_neg hL.le, show -(p - 1) = 1 - p by ring]
  field_simp [Real.pi_ne_zero]

theorem continuous_imageDensity {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    Continuous (imageDensity p L) := by
  rw [show imageDensity p L = fun s =>
      (Real.pi / L) ^ (p - 1) * gammaDensity p (L * s / (2 * Real.pi)) *
        Real.sinh (L * s / 2) from funext (imageDensity_eq_spectral p hL)]
  exact ((continuous_const.mul ((continuous_gammaDensity hp).comp (by fun_prop))).mul
    (by fun_prop))

private theorem sinh_mul_image_ratio {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (t : ℝ) :
    Real.sinh (L * s / 2) *
        ((Real.exp (-s * t) + Real.exp (-s * (L - t))) / (1 - Real.exp (-s * L))) =
      Real.cosh (s * (L / 2 - t)) := by
  let a := L * s / 2
  let b := s * (L / 2 - t)
  have ha : 0 < a := by dsimp [a]; positivity
  have h₁ : Real.exp (-s * t) = Real.exp (-a) * Real.exp b := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a, b]
    ring
  have h₂ : Real.exp (-s * (L - t)) = Real.exp (-a) * Real.exp (-b) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a, b]
    ring
  have h₃ : 1 - Real.exp (-s * L) = 2 * Real.exp (-a) * Real.sinh a := by
    rw [Real.sinh_eq]
    have h : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      _ = Real.exp (-a) * Real.exp a - Real.exp (-a) * Real.exp (-a) := by
        rw [h, ← Real.exp_add]
        congr 2
        dsimp [a]
        ring
      _ = _ := by ring
  change Real.sinh a * _ = Real.cosh b
  rw [h₁, h₂, ← mul_add, h₃, Real.cosh_eq]
  field_simp [(Real.sinh_pos_iff.mpr ha).ne', (Real.exp_pos (-a)).ne']

noncomputable def imageRowIntegrand (p L t s : ℝ) : ℝ :=
  imageDensity p L s *
    ((Real.exp (-s * t) + Real.exp (-s * (L - t))) / (1 - Real.exp (-s * L)))

private theorem imageRowIntegrand_eq (p : ℝ) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (t : ℝ) :
    imageRowIntegrand p L t s =
      (Real.pi / L) ^ (p - 1) * gammaDensity p (L * s / (2 * Real.pi)) *
        Real.cosh (s * (L / 2 - t)) := by
  rw [imageRowIntegrand, imageDensity_eq_spectral p hL, mul_assoc,
    sinh_mul_image_ratio hL hs]

theorem imageRowIntegral {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    (∫ s : ℝ in Ioi 0, imageRowIntegrand p L t s) = circlePower p L t := by
  let a := L / (2 * Real.pi)
  let y := Real.pi - 2 * Real.pi * t / L
  let B := (Real.pi / L) ^ (p - 1) / 2
  let f (u : ℝ) := 2 * gammaDensity p u * Real.cosh (u * y)
  have ha : 0 < a := by dsimp [a]; positivity
  have hy : |y| < Real.pi := by
    apply abs_lt.mpr
    have h : 0 < 2 * Real.pi * t / L := by positivity
    have h' : 2 * Real.pi * t / L < 2 * Real.pi := by
      apply (div_lt_iff₀ hL).mpr
      gcongr
    constructor <;> dsimp [y] <;> linarith
  have hc : Real.cos (y / 2) = Real.sin (Real.pi * t / L) := by
    rw [show y / 2 = Real.pi / 2 - Real.pi * t / L by dsimp [y]; ring,
      Real.cos_pi_div_two_sub]
  have hB : B * a⁻¹ = (Real.pi / L) ^ p := by
    dsimp [B, a]
    rw [show (L / (2 * Real.pi))⁻¹ = 2 * (Real.pi / L) by
      field_simp [hL.ne', Real.pi_ne_zero]]
    rw [show (Real.pi / L) ^ (p - 1) / 2 * (2 * (Real.pi / L)) =
      (Real.pi / L) ^ (p - 1) * (Real.pi / L) by ring]
    calc
      _ = (Real.pi / L) ^ (p - 1) * (Real.pi / L) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]
  calc
    _ = ∫ s : ℝ in Ioi 0, B * f (a * s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      rw [imageRowIntegrand_eq p hL hs]
      dsimp [B, f]
      rw [show a * s = L * s / (2 * Real.pi) by dsimp [a]; ring,
        show L * s / (2 * Real.pi) * y = s * (L / 2 - t) by
          dsimp [y]; field_simp [hL.ne', Real.pi_ne_zero]]
      ring
    _ = B * (∫ s : ℝ in Ioi 0, f (a * s)) :=
      integral_const_mul B _
    _ = _ := by
      rw [integral_comp_mul_left_Ioi f 0 ha, mul_zero, smul_eq_mul, ← mul_assoc, hB]
      change (Real.pi / L) ^ p * (∫ u : ℝ in Ioi 0,
        2 * gammaDensity p u * Real.cosh (u * y)) = _
      rw [gammaDensity_cosh_moment hp hy, hc, Real.rpow_neg
        (periodic_angle_sin_pos hL ht htL).le, ← div_eq_mul_inv, circlePower]

theorem imageRowIntegrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    IntegrableOn (imageRowIntegrand p L t) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [imageRowIntegral hp hL ht htL, circlePower]
  exact (div_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos hL) _)
    (Real.rpow_pos_of_pos (periodic_angle_sin_pos hL ht htL) _)).ne'

private theorem abs_image_nonneg {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (j : ℕ) :
    |t + ((j : ℤ) : ℝ) * L| = t + (j : ℝ) * L := by
  rw [Int.cast_natCast, abs_of_pos (by positivity)]

private theorem abs_image_neg {L t : ℝ} (hL : 0 < L) (htL : t < L) (j : ℕ) :
    |t + ((-(j + 1) : ℤ) : ℝ) * L| = L - t + (j : ℝ) * L := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  push_cast
  rw [abs_of_neg (by nlinarith)]
  ring

private theorem imageDensity_samples_hasSum {p L t s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (ht : 0 < t) (htL : t < L) :
    HasSum (fun j : ℤ => imageDensity p L s * Real.exp (-s * |t + (j : ℝ) * L|))
      (imageRowIntegrand p L t s) := by
  let f (j : ℤ) := imageDensity p L s * Real.exp (-s * |t + (j : ℝ) * L|)
  let q := (1 - Real.exp (-s * L))⁻¹
  have hpos : HasSum (fun j : ℕ => f (j : ℤ))
      (imageDensity p L s * (Real.exp (-s * t) * q)) := by
    simpa only [f, abs_image_nonneg hL ht, q] using (exponential_samples_hasSum s t L hs hL).mul_left
      (imageDensity p L s)
  have hneg : HasSum (fun j : ℕ => f (-(j + 1) : ℤ))
      (imageDensity p L s * (Real.exp (-s * (L - t)) * q)) := by
    simpa only [f, abs_image_neg hL htL, q] using (exponential_samples_hasSum s (L - t) L hs hL).mul_left
      (imageDensity p L s)
  change HasSum f (imageRowIntegrand p L t s)
  rw [show imageRowIntegrand p L t s =
      imageDensity p L s * (Real.exp (-s * t) * q) +
        imageDensity p L s * (Real.exp (-s * (L - t)) * q) by
    unfold imageRowIntegrand
    dsimp [q]
    rw [div_eq_mul_inv]
    ring]
  exact hpos.of_nat_of_neg_add_one hneg

/-- Periodizing the actual Gamma Laplace kernel gives the physical radial
power on the interior of a period. -/
theorem imagePotential_periodization {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    HasSum (fun j : ℤ => imagePotential p L |t + (j : ℝ) * L|) (circlePower p L t) := by
  let f (j : ℤ) (s : ℝ) := imageDensity p L s * Real.exp (-s * |t + (j : ℝ) * L|)
  have hpoint : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0),
      HasSum (fun j : ℤ => f j s) (imageRowIntegrand p L t s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact imageDensity_samples_hasSum hL hs ht htL
  rw [← imageRowIntegral hp hL ht htL]
  change HasSum (fun j : ℤ => ∫ s : ℝ in Ioi 0, f j s)
    (∫ s : ℝ in Ioi 0, imageRowIntegrand p L t s)
  refine hasSum_integral_of_dominated_convergence f (fun j => ?_) (fun j => ?_)
    (hpoint.mono fun _ hs => hs.summable) ?_ hpoint
  · have hc : Continuous (f j) := (continuous_imageDensity hp hL).mul (by fun_prop)
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact le_of_eq (Real.norm_of_nonneg (mul_nonneg (imageDensity_pos hp hL hs).le
      (Real.exp_pos _).le))
  · refine (imageRowIntegrable hp hL ht htL).congr ?_
    exact hpoint.mono fun _ hs => hs.tsum_eq.symm

theorem imagePotential_integrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => imageDensity p L s * Real.exp (-s * t)) (Ioi 0) := by
  let d := min t (L / 2)
  have hd : 0 < d := lt_min ht (by positivity)
  have hdL : d < L := (min_le_right _ _).trans_lt (by linarith)
  refine (imageRowIntegrable hp hL hd hdL).mono'
    (((continuous_imageDensity hp hL).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  have hw := (imageDensity_pos hp hL hs).le
  have hden : 0 < 1 - Real.exp (-s * L) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hdt : d ≤ t := min_le_left _ _
  rw [Real.norm_of_nonneg (mul_nonneg hw (Real.exp_pos _).le), imageRowIntegrand]
  apply mul_le_mul_of_nonneg_left _ hw
  calc
    _ ≤ Real.exp (-s * d) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := by
      apply (le_div_iff₀ hden).mpr
      calc
        _ ≤ Real.exp (-s * d) * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (Real.exp_pos _).le
        _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem imagePotential_pos {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    0 < imagePotential p L t := by
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) :=
    ⟨CenteredCircle.AllN.positiveHalfLine_ne_zero⟩
  have h := CenteredCircle.AllN.integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ)))
    (integrable_zero ℝ ℝ _) (imagePotential_integrable hp hL ht) ?_
  · simpa only [imagePotential, Pi.zero_apply, integral_zero] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_pos (imageDensity_pos hp hL hs) (Real.exp_pos _)

theorem imagePotential_antitoneOn {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    AntitoneOn (imagePotential p L) (Ioi 0) := by
  intro x hx y hy hxy
  apply integral_mono_ae (imagePotential_integrable hp hL hy)
    (imagePotential_integrable hp hL hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    change 0 < s at hs
    nlinarith)) (imageDensity_pos hp hL hs).le

theorem imagePotential_self_summable {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    Summable (fun j : ℕ => imagePotential p L ((j + 1) * L)) := by
  have hd : 0 < L / 2 := by positivity
  have hdL : L / 2 < L := by linarith
  have h := (imagePotential_periodization hp hL hd hdL).summable
  have h' := (summable_int_iff_summable_nat_and_neg.mp h).1
  have hmid (j : ℕ) : 0 < L / 2 + (j : ℝ) * L := by positivity
  have hsum : Summable (fun j : ℕ => imagePotential p L (L / 2 + (j : ℝ) * L)) := by
    simpa only [Int.cast_natCast, abs_of_pos (hmid _)] using h'
  have ht (j : ℕ) : 0 < ((j : ℝ) + 1) * L := by positivity
  refine Summable.of_nonneg_of_le (fun j => (imagePotential_pos hp hL (ht j)).le) ?_ hsum
  intro j
  have hle : L / 2 + (j : ℝ) * L ≤ ((j : ℝ) + 1) * L := by nlinarith
  exact imagePotential_antitoneOn hp hL (hmid j) (ht j) hle

noncomputable def imageSelf (p L : ℝ) : ℝ :=
  2 * ∑' j : ℕ, imagePotential p L ((j + 1) * L)

theorem imageSelf_pos {p L : ℝ} (hp : 0 < p) (hL : 0 < L) : 0 < imageSelf p L := by
  have hn (j : ℕ) : 0 ≤ imagePotential p L ((j + 1) * L) :=
    (imagePotential_pos hp hL (by positivity)).le
  have h := (imagePotential_self_summable hp hL).le_tsum 0 (fun j _ => hn j)
  simp only [Nat.cast_zero, zero_add, one_mul] at h
  exact mul_pos (by norm_num) ((imagePotential_pos hp hL hL).trans_le h)

theorem imagePotential_pair {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    CenteredCircle.AllN.imageTail (imagePotential p L) L t +
      CenteredCircle.AllN.imageTail (imagePotential p L) L (L - t) = circlePower p L t := by
  let f (j : ℤ) := imagePotential p L |t + (j : ℝ) * L|
  have h : HasSum f (circlePower p L t) := imagePotential_periodization hp hL ht htL
  have hi : Function.Injective (fun j : ℕ => (-(j + 1) : ℤ)) := by
    intro i j hij
    dsimp at hij
    omega
  have h₁ : Summable (fun j : ℕ => f (j : ℤ)) := h.summable.comp_injective Nat.cast_injective
  have h₂ : Summable (fun j : ℕ => f (-(j + 1) : ℤ)) := h.summable.comp_injective hi
  calc
    _ = (∑' j : ℕ, f (j : ℤ)) + ∑' j : ℕ, f (-(j + 1) : ℤ) := by
      simp only [CenteredCircle.AllN.imageTail, f, abs_image_nonneg hL ht, abs_image_neg hL htL]
    _ = ∑' j : ℤ, f j := (tsum_of_nat_of_neg_add_one h₁ h₂).symm
    _ = _ := h.tsum_eq

theorem imagePotential_samples_summable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    Summable (fun j : ℕ => imagePotential p L (t + (j : ℝ) * L)) := by
  let d := min t (L / 2)
  have hd : 0 < d := lt_min ht (by positivity)
  have hdL : d < L := (min_le_right _ _).trans_lt (by linarith)
  have h := (imagePotential_periodization hp hL hd hdL).summable
  have hs : Summable (fun j : ℕ => imagePotential p L (d + (j : ℝ) * L)) := by
    have hn := (summable_int_iff_summable_nat_and_neg.mp h).1
    simpa only [abs_image_nonneg hL hd] using hn
  have hdt : d ≤ t := min_le_left _ _
  have ht' (j : ℕ) : 0 < t + (j : ℝ) * L := by positivity
  have hd' (j : ℕ) : 0 < d + (j : ℝ) * L := by positivity
  exact Summable.of_nonneg_of_le (fun j => (imagePotential_pos hp hL (ht' j)).le)
    (fun j => imagePotential_antitoneOn hp hL (hd' j) (ht' j)
      (by have hdt' : d + (j : ℝ) * L ≤ t + (j : ℝ) * L := by linarith
          exact hdt')) hs

/-- A nonnegative Laplace density can be summed over a positive image
spacing once its geometric majorant is integrable. -/
theorem hasSum_laplace_samples (g : ℝ → ℝ) (hg : Measurable g)
    (hg₀ : ∀ s > 0, 0 ≤ g s) {t L : ℝ} (hL : 0 < L)
    (hi : IntegrableOn (fun s : ℝ => g s *
      (Real.exp (-s * t) / (1 - Real.exp (-s * L)))) (Ioi 0)) :
    HasSum (fun j : ℕ => ∫ s : ℝ in Ioi 0, g s * Real.exp (-s * (t + (j : ℝ) * L)))
      (∫ s : ℝ in Ioi 0, g s * (Real.exp (-s * t) / (1 - Real.exp (-s * L)))) := by
  let f (j : ℕ) (s : ℝ) := g s * Real.exp (-s * (t + (j : ℝ) * L))
  let G (s : ℝ) := g s * (Real.exp (-s * t) / (1 - Real.exp (-s * L)))
  have hpoint : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), HasSum (fun j => f j s) (G s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [f, G, div_eq_mul_inv] using (exponential_samples_hasSum s t L hs hL).mul_left (g s)
  change HasSum (fun j => ∫ s : ℝ in Ioi 0, f j s) (∫ s : ℝ in Ioi 0, G s)
  refine hasSum_integral_of_dominated_convergence f (fun j => ?_) (fun j => ?_)
    (hpoint.mono fun _ hs => hs.summable) ?_ hpoint
  · exact (hg.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact le_of_eq (Real.norm_of_nonneg (mul_nonneg (hg₀ s hs) (Real.exp_pos _).le))
  · exact hi.congr (hpoint.mono fun _ hs => hs.tsum_eq.symm)

end ACS12.GammaMeasure

end GammaPeriodization

section ChartExterior

namespace CenteredCircle.AllN.AnchoredCircleSource

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : AnchoredCircleSource ι)

noncomputable def backwardExterior (K : ℝ → ℝ) (i : ι) : ℝ :=
  ∑ k, S.mass k * imageTail K S.period (S.forwardDistance k i)

noncomputable def forwardExterior (K : ℝ → ℝ) (i : ι) : ℝ :=
  ∑ k, S.mass k * imageTail K S.period (S.forwardDistance i k)

theorem forwardExterior_edge (K : ℝ → ℝ) {i j : ι}
    (hij : S.coordinate i < S.coordinate j)
    (hEmpty : ∀ k, ¬(S.coordinate i < S.coordinate k ∧ S.coordinate k < S.coordinate j))
    (hSum : Summable (fun t : ℕ => K (S.forwardDistance i j + t * S.period))) :
    S.forwardExterior K i = S.mass j * K (S.forwardDistance i j) +
      S.forwardExterior (fun t => K (t + S.forwardDistance i j)) j := by
  let h := S.forwardDistance i j
  have hn : i ≠ j := fun he => (lt_irrefl _) (he ▸ hij)
  rw [forwardExterior, forwardExterior, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hPart : (∑ k ∈ Finset.univ.erase j, S.mass k * imageTail K S.period (S.forwardDistance i k)) =
      ∑ k ∈ Finset.univ.erase j, S.mass k * imageTail (fun t => K (t + h)) S.period
        (S.forwardDistance j k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [imageTail_shift]
    have hkj := (Finset.mem_erase.mp hk).1
    by_cases hki : k = i
    · subst k
      rw [S.forwardDistance_flip hn, S.forwardDistance_self]
      congr 2
      dsimp only [h]
      ring
    · rw [(S.consecutive_distance_split hij hEmpty hki hkj).1]
  rw [hPart, S.forwardDistance_self, imageTail_shift, imageTail_split K _ _ hSum]
  simp only [h]
  rw [add_comm S.period (S.forwardDistance i j)]
  ring

theorem backwardExterior_edge (K : ℝ → ℝ) {i j : ι}
    (hij : S.coordinate i < S.coordinate j)
    (hEmpty : ∀ k, ¬(S.coordinate i < S.coordinate k ∧ S.coordinate k < S.coordinate j))
    (hSum : Summable (fun t : ℕ => K (S.forwardDistance i j + t * S.period))) :
    S.backwardExterior K j = S.mass i * K (S.forwardDistance i j) +
      S.backwardExterior (fun t => K (t + S.forwardDistance i j)) i := by
  let h := S.forwardDistance i j
  have hn : i ≠ j := fun he => (lt_irrefl _) (he ▸ hij)
  rw [backwardExterior, backwardExterior, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hPart : (∑ k ∈ Finset.univ.erase i, S.mass k * imageTail K S.period (S.forwardDistance k j)) =
      ∑ k ∈ Finset.univ.erase i, S.mass k * imageTail (fun t => K (t + h)) S.period
        (S.forwardDistance k i) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [imageTail_shift]
    have hki := (Finset.mem_erase.mp hk).1
    by_cases hkj : k = j
    · subst k
      rw [S.forwardDistance_flip hn, S.forwardDistance_self]
      congr 2
      dsimp only [h]
      ring
    · rw [(S.consecutive_distance_split hij hEmpty hki hkj).2]
  rw [hPart, S.forwardDistance_self, imageTail_shift, imageTail_split K _ _ hSum]
  simp only [h]
  rw [add_comm S.period (S.forwardDistance i j)]
  ring

end CenteredCircle.AllN.AnchoredCircleSource

end ChartExterior

section ChartNext

namespace CenteredCircle.AllN.AnchoredCircleSource

variable {ι : Type*} [DecidableEq ι] (S : AnchoredCircleSource ι)

def IsNext (i j : ι) : Prop :=
  S.coordinate i < S.coordinate j ∧
    ∀ k, ¬(S.coordinate i < S.coordinate k ∧ S.coordinate k < S.coordinate j)

theorem root_neighbor_next : S.IsNext S.root S.neighbor := by
  rw [IsNext, S.coordinate_root, S.coordinate_neighbor]
  refine ⟨by norm_num, ?_⟩
  intro k hk
  by_cases hr : k = S.root
  · simp only [hr, S.coordinate_root, lt_self_iff_false, false_and] at hk
  by_cases hn : k = S.neighbor
  · simp only [hn, S.coordinate_neighbor, lt_self_iff_false, and_false] at hk
  exact (S.other_coordinate k hr hn).not_ge hk.2.le

theorem IsNext.forward_le {i j : ι} (h : S.IsNext i j) (k : ι) :
    S.forwardDistance i j ≤ S.forwardDistance i k := by
  rcases h with ⟨hij, hEmpty⟩
  by_cases hik : i = k
  · subst k
    rw [S.forwardDistance_self, S.forwardDistance_eq_sub hij]
    linarith [S.coordinate_nonneg i, S.coordinate_lt_period j]
  rcases lt_or_gt_of_ne (S.coordinate_injective.ne hik) with hk | hk
  · rw [S.forwardDistance_eq_sub hij, S.forwardDistance_eq_sub hk]
    have hle : S.coordinate j ≤ S.coordinate k := le_of_not_gt fun hlt => hEmpty k ⟨hk, hlt⟩
    linarith
  · rw [S.forwardDistance_eq_sub hij, S.forwardDistance_eq_wrap hk]
    linarith [S.coordinate_nonneg k, S.coordinate_lt_period j]

theorem IsNext.backward_le {i j : ι} (h : S.IsNext i j) (k : ι) :
    S.forwardDistance i j ≤ S.forwardDistance k j := by
  rcases h with ⟨hij, hEmpty⟩
  by_cases hkj : k = j
  · subst k
    rw [S.forwardDistance_self, S.forwardDistance_eq_sub hij]
    linarith [S.coordinate_nonneg i, S.coordinate_lt_period j]
  rcases lt_or_gt_of_ne (S.coordinate_injective.ne hkj) with hk | hk
  · rw [S.forwardDistance_eq_sub hij, S.forwardDistance_eq_sub hk]
    have hle : S.coordinate k ≤ S.coordinate i := le_of_not_gt fun hlt => hEmpty k ⟨hlt, hk⟩
    linarith
  · rw [S.forwardDistance_eq_sub hij, S.forwardDistance_eq_wrap hk]
    linarith [S.coordinate_nonneg i, S.coordinate_lt_period k]

variable [Fintype ι]

theorem exists_third (hn : 3 ≤ Fintype.card ι) : ∃ j, S.IsNext S.neighbor j := by
  let W := (Finset.univ.erase S.root).erase S.neighbor
  have hnR : S.neighbor ≠ S.root := by
    intro h
    have he := congrArg S.coordinate h
    rw [S.coordinate_root, S.coordinate_neighbor] at he
    norm_num at he
  have hcard : W.card = Fintype.card ι - 1 - 1 := by
    simp only [W, Finset.card_erase_of_mem (Finset.mem_univ S.root),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hnR, Finset.mem_univ _⟩), Finset.card_univ]
  have hW : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj, hmin⟩ := W.exists_min_image S.coordinate hW
  have hjN := (Finset.mem_erase.mp hj).1
  have hjR := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have hj0 := S.other_coordinate j hjR hjN
  rw [← S.coordinate_neighbor] at hj0
  refine ⟨j, hj0, fun k hk => ?_⟩
  have hkN : k ≠ S.neighbor := fun h => (lt_irrefl _) (h ▸ hk.1)
  have hkR : k ≠ S.root := by
    intro h
    rw [h, S.coordinate_root, S.coordinate_neighbor] at hk
    linarith [hk.1]
  have hkW : k ∈ W := Finset.mem_erase.mpr
    ⟨hkN, Finset.mem_erase.mpr ⟨hkR, Finset.mem_univ _⟩⟩
  exact (hmin k hkW).not_gt hk.2

theorem exists_fourth (hn : 4 ≤ Fintype.card ι) {j : ι}
    (hj : S.IsNext S.neighbor j) : ∃ k, S.IsNext j k := by
  let W := ((Finset.univ.erase S.root).erase S.neighbor).erase j
  have hNR : S.neighbor ≠ S.root := by
    intro h
    have he := congrArg S.coordinate h
    rw [S.coordinate_root, S.coordinate_neighbor] at he
    norm_num at he
  have hjN : j ≠ S.neighbor := fun h => (lt_irrefl _) (h ▸ hj.1)
  have hjR : j ≠ S.root := by
    intro h
    have hh := hj.1
    rw [h, S.coordinate_root, S.coordinate_neighbor] at hh
    norm_num at hh
  have hjMem : j ∈ (Finset.univ.erase S.root).erase S.neighbor :=
    Finset.mem_erase.mpr ⟨hjN, Finset.mem_erase.mpr ⟨hjR, Finset.mem_univ _⟩⟩
  have hcard : W.card = Fintype.card ι - 1 - 1 - 1 := by
    simp only [W, Finset.card_erase_of_mem hjMem, Finset.card_erase_of_mem (Finset.mem_univ S.root),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hNR, Finset.mem_univ _⟩), Finset.card_univ]
  have hW : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k, hk, hmin⟩ := W.exists_min_image S.coordinate hW
  have hkj := (Finset.mem_erase.mp hk).1
  have hkN := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hkR := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
  have hk0 := S.other_coordinate k hkR hkN
  rw [← S.coordinate_neighbor] at hk0
  have hjk : S.coordinate j < S.coordinate k := by
    exact lt_of_le_of_ne (le_of_not_gt fun h => hj.2 k ⟨hk0, h⟩)
      (S.coordinate_injective.ne hkj.symm)
  refine ⟨k, hjk, fun l hl => ?_⟩
  have hlJ : l ≠ j := fun h => (lt_irrefl _) (h ▸ hl.1)
  have hlN : l ≠ S.neighbor := fun h => (lt_irrefl _) (h ▸ hj.1.trans hl.1)
  have hlR : l ≠ S.root := by
    intro h
    have hh := hj.1.trans hl.1
    rw [h, S.coordinate_root, S.coordinate_neighbor] at hh
    norm_num at hh
  have hlW : l ∈ W := Finset.mem_erase.mpr
    ⟨hlJ, Finset.mem_erase.mpr ⟨hlN, Finset.mem_erase.mpr ⟨hlR, Finset.mem_univ _⟩⟩⟩
  exact (hmin l hlW).not_gt hl.2

end CenteredCircle.AllN.AnchoredCircleSource

end ChartNext
