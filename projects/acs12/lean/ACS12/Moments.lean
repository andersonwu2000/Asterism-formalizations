import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Positive mixtures and sine transforms. -/

section DeficitProfile

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter

noncomputable def sinhProfile (p t : ℝ) : ℝ := (2 * Real.sinh (t / 2)) ^ (-p)

noncomputable def deficitProfile (p t : ℝ) : ℝ := t ^ (-p) - sinhProfile p t

noncomputable def sineBracket (U t : ℝ) : ℝ :=
  Real.sin (U * t) - U * t * Real.cos (U * t)

theorem deficitProfile_nonneg {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    0 ≤ deficitProfile p t := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ t / 2 by positivity)
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht (by linarith) (neg_nonpos.mpr hp.le))

theorem deficitProfile_le_power (p t : ℝ) (ht : 0 < t) :
    deficitProfile p t ≤ t ^ (-p) := by
  have h : 0 < 2 * Real.sinh (t / 2) := by
    exact mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  exact sub_le_self _ (Real.rpow_nonneg h.le _)

theorem abs_sineBracket_le_linear {U t : ℝ} (h : 0 ≤ U * t) :
    |sineBracket U t| ≤ 1 + U * t := by
  unfold sineBracket
  calc
    _ ≤ |Real.sin (U * t)| + |U * t * Real.cos (U * t)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (Real.sin (U * t)) (-(U * t * Real.cos (U * t)))
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg h]
      exact add_le_add (Real.abs_sin_le_one _) (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (U * t)) h)

theorem abs_sineBracket_le_cubic {U t : ℝ} (h : 0 ≤ U * t) :
    |sineBracket U t| ≤ (U * t) ^ 3 / 3 := by
  let x := U * t
  have hder (y : ℝ) : HasDerivAt (fun y => Real.sin y - y * Real.cos y)
      (y * Real.sin y) y := by
    refine ((Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y))).congr_deriv ?_
    simp only [id_eq]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun y _ => hder y)
    (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable
      (fun y : ℝ => y * Real.sin y) volume 0 x)
  simp only [Real.sin_zero, zero_mul, sub_zero] at hftc
  unfold sineBracket
  rw [← hftc]
  have hmono :
      (∫ y : ℝ in (0 : ℝ)..x, |y * Real.sin y|) ≤ ∫ y : ℝ in (0 : ℝ)..x, y ^ (2 : ℕ) := by
    apply intervalIntegral.integral_mono_on h
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro y hy
    rw [abs_mul, abs_of_nonneg hy.1, pow_two]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonneg hy.1] using
      (Real.abs_sin_le_abs (x := y))) hy.1
  have hle := (intervalIntegral.abs_integral_le_integral_abs h).trans hmono
  rw [integral_pow] at hle
  norm_num at hle ⊢
  exact hle

theorem integrable_deficit_bracket {p U : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hU : 0 < U) :
    IntegrableOn (fun t : ℝ => deficitProfile p t / t ^ 2 * sineBracket U t) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ => deficitProfile p t / t ^ 2 * sineBracket U t) := by
    unfold deficitProfile sinhProfile sineBracket
    fun_prop
  have hnear : IntegrableOn (fun t : ℝ => deficitProfile p t / t ^ 2 * sineBracket U t)
      (Ioo 0 2) := by
    have hbase : IntegrableOn (fun t : ℝ => t ^ (1 - p)) (Ioo 0 2) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr (by linarith)
    refine (hbase.const_mul (U ^ 3 / 3)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht₀ : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (deficitProfile_nonneg hp ht₀)
      (sq_nonneg t))]
    calc
      _ ≤ (t ^ (-p) / t ^ 2) * ((U * t) ^ 3 / 3) := mul_le_mul
        (div_le_div_of_nonneg_right (deficitProfile_le_power p t ht₀) (sq_nonneg t))
        (abs_sineBracket_le_cubic (by positivity)) (abs_nonneg _) (by positivity)
      _ = (U ^ 3 / 3) * (t ^ (-p) * t) := by field_simp [ht₀.ne']
      _ = _ := by rw [← Real.rpow_add_one ht₀.ne', show -p + 1 = 1 - p by ring]
  have htail : IntegrableOn (fun t : ℝ => deficitProfile p t / t ^ 2 * sineBracket U t)
      (Ioi 1) := by
    have hbase : IntegrableOn (fun t : ℝ => t ^ (-p - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine (hbase.const_mul (1 + U)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have ht₀ : 0 < t := zero_lt_one.trans ht'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (deficitProfile_nonneg hp ht₀)
      (sq_nonneg t))]
    calc
      _ ≤ (t ^ (-p) / t ^ 2) * ((1 + U) * t) := mul_le_mul
        (div_le_div_of_nonneg_right (deficitProfile_le_power p t ht₀) (sq_nonneg t))
        ((abs_sineBracket_le_linear (by positivity)).trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = (1 + U) * (t ^ (-p) / t) := by field_simp [ht₀.ne']
      _ = _ := by rw [Real.rpow_sub_one ht₀.ne']
  have hcover : Ioo (0 : ℝ) 2 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Ioi]
    constructor
    · rintro (⟨h, _⟩ | h) <;> linarith
    · intro h
      by_cases hx : x < 2
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (by linarith)
  rw [← hcover]
  exact hnear.union htail

end ACS12.GammaDeficit

end DeficitProfile

section GammaMixture

namespace ACS12.GammaMixture

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators

private theorem measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private theorem ae_pos_gammaMeasure {a r : ℝ} :
    ∀ᵐ x : ℝ ∂gammaMeasure a r, 0 < x := by
  unfold gammaMeasure
  apply (ae_withDensity_iff (measurable_gammaPDF a r)).mpr
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with x hx hpdf
  by_contra! h
  exact hpdf (gammaPDF_of_neg (lt_of_le_of_ne h hx))

private theorem integral_gammaMeasure_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂gammaMeasure a r) =
      ∫ x : ℝ in Ioi 0, (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) * f x := by
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDF a r)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) f,
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
    by_cases h : 0 ≤ x
    · simp [gammaPDFReal, h, indicator_of_mem]
    · simp [gammaPDFReal, h, indicator_of_notMem]

private theorem integral_gammaMeasure_id {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, x ∂gammaMeasure a r) = a / r := by
  rw [integral_gammaMeasure_eq ha hr]
  calc
    _ = ∫ x : ℝ in Ioi 0, (r ^ a / Real.Gamma a) * (x ^ a * Real.exp (-(r * x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      dsimp only
      rw [show x ^ a = x ^ (a - 1) * x by
        rw [← Real.rpow_add_one hx.ne', sub_add_cancel]]
      ring
    _ = _ := by
      have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := a + 1) (r := r)
        (by positivity) hr
      rw [add_sub_cancel_right] at hi
      rw [integral_const_mul, hi, Real.Gamma_add_one ha.ne',
        Real.div_rpow zero_le_one hr.le, Real.one_rpow, Real.rpow_add_one hr.ne']
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr a).ne', hr.ne']

private theorem lintegral_gammaMeasure_id {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ x : ℝ, ENNReal.ofReal x ∂gammaMeasure a r) = ENNReal.ofReal (a / r) := by
  have h := integral_gammaMeasure_id ha hr
  have hi : Integrable (fun x : ℝ => x) (gammaMeasure a r) :=
    Integrable.of_integral_ne_zero (h ▸ (div_pos ha hr).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_pos_gammaMeasure.mono fun _ hx => hx.le), h]

private theorem integral_gammaMeasure_exp {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫ x : ℝ, Real.exp (-c * x) ∂gammaMeasure a r) = (r / (r + c)) ^ a := by
  have hrc : 0 < r + c := add_pos_of_pos_of_nonneg hr hc
  rw [integral_gammaMeasure_eq ha hr]
  calc
    _ = ∫ x : ℝ in Ioi 0, (r ^ a / Real.Gamma a) *
        (x ^ (a - 1) * Real.exp (-((r + c) * x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [mul_assoc, mul_assoc, ← Real.exp_add,
        show -(r * x) + -c * x = -((r + c) * x) by ring]
    _ = _ := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hrc,
        Real.div_rpow zero_le_one hrc.le, Real.one_rpow, Real.div_rpow hr.le hrc.le]
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hrc a).ne']

noncomputable def gammaRate (n : ℕ) : ℝ := (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2

theorem gammaRate_pos (n : ℕ) : 0 < gammaRate n := by
  unfold gammaRate
  positivity

private theorem summable_gamma_mean (a : ℝ) :
    Summable (fun n : ℕ => a / gammaRate n) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hn : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  convert hn.mul_left (a / (2 * Real.pi) ^ (2 : ℕ)) using 1
  funext n
  unfold gammaRate
  field_simp [Real.pi_ne_zero, show (n : ℝ) + 1 ≠ 0 by positivity]

noncomputable def gammaProduct (a : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun n : ℕ => gammaMeasure a (gammaRate n))

theorem gammaProduct_probability {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (gammaProduct a) := by
  letI : ∀ n : ℕ, IsProbabilityMeasure (gammaMeasure a (gammaRate n)) :=
    fun n => isProbabilityMeasure_gammaMeasure ha (gammaRate_pos n)
  unfold gammaProduct
  infer_instance

theorem gammaProduct_coordinate {a : ℝ} (ha : 0 < a) (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ => ω n) (gammaProduct a) (gammaMeasure a (gammaRate n)) := by
  letI : ∀ n : ℕ, IsProbabilityMeasure (gammaMeasure a (gammaRate n)) :=
    fun n => isProbabilityMeasure_gammaMeasure ha (gammaRate_pos n)
  exact measurePreserving_eval_infinitePi (fun n : ℕ => gammaMeasure a (gammaRate n)) n

noncomputable def gammaTotal (ω : ℕ → ℝ) : ℝ :=
  (∑' n, ENNReal.ofReal (ω n)).toReal

theorem measurable_gammaTotal : Measurable gammaTotal :=
  (Measurable.tsum fun n =>
    (measurable_pi_apply n : Measurable (fun ω : ℕ → ℝ => ω n)).ennreal_ofReal).ennreal_toReal

private theorem gammaProduct_total_ne_top {a : ℝ} (ha : 0 < a) :
    (∫⁻ ω : ℕ → ℝ, ∑' n : ℕ, ENNReal.ofReal (ω n) ∂gammaProduct a) ≠ ∞ := by
  have hm (n : ℕ) : Measurable (fun ω : ℕ → ℝ => ENNReal.ofReal (ω n)) :=
    (measurable_pi_apply n).ennreal_ofReal
  have hi (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (ω n) ∂gammaProduct a) =
        ENNReal.ofReal (a / gammaRate n) := by
    calc
      _ = ∫⁻ x : ℝ, ENNReal.ofReal x ∂gammaMeasure a (gammaRate n) :=
        (gammaProduct_coordinate ha n).lintegral_comp (by fun_prop)
      _ = _ := lintegral_gammaMeasure_id ha (gammaRate_pos n)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  simp_rw [hi]
  exact (summable_gamma_mean a).tsum_ofReal_ne_top

private theorem gammaProduct_ae_finite {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂gammaProduct a, (∑' n : ℕ, ENNReal.ofReal (ω n)) < ∞ :=
  ae_lt_top (Measurable.tsum fun n =>
    (measurable_pi_apply n : Measurable (fun ω : ℕ → ℝ => ω n)).ennreal_ofReal)
    (gammaProduct_total_ne_top ha)

theorem integrable_gammaTotal {a : ℝ} (ha : 0 < a) :
    Integrable gammaTotal (gammaProduct a) :=
  integrable_toReal_of_lintegral_ne_top
    (Measurable.tsum fun n =>
      (measurable_pi_apply n : Measurable (fun ω : ℕ → ℝ => ω n)).ennreal_ofReal).aemeasurable
    (gammaProduct_total_ne_top ha)

theorem gammaTotal_integral {a : ℝ} (ha : 0 < a) :
    (∫ ω, gammaTotal ω ∂gammaProduct a) = a / 24 := by
  let μ := gammaProduct a
  let f (ω : ℕ → ℝ) (n : ℕ) := ENNReal.ofReal (ω n)
  have hNN : ∀ᵐ ω ∂μ, 0 ≤ gammaTotal ω :=
    Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hI := ofReal_integral_eq_lintegral_ofReal (integrable_gammaTotal ha) hNN
  have hE : (fun ω => ENNReal.ofReal (gammaTotal ω)) =ᵐ[μ] fun ω => ∑' n, f ω n := by
    filter_upwards [gammaProduct_ae_finite ha] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hm (n : ℕ) : Measurable (fun ω => f ω n) :=
    (measurable_pi_apply n : Measurable (fun ω : ℕ → ℝ => ω n)).ennreal_ofReal
  have hG (n : ℕ) : (∫⁻ ω, f ω n ∂μ) = ENNReal.ofReal (a / gammaRate n) := by
    calc
      _ = ∫⁻ x : ℝ, ENNReal.ofReal x ∂gammaMeasure a (gammaRate n) :=
        (gammaProduct_coordinate ha n).lintegral_comp (by fun_prop)
      _ = _ := lintegral_gammaMeasure_id ha (gammaRate_pos n)
  rw [lintegral_congr_ae hE,lintegral_tsum (fun n => (hm n).aemeasurable)] at hI
  simp_rw [hG] at hI
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (div_pos ha (gammaRate_pos n)).le) (summable_gamma_mean a)] at hI
  have hSum : (∑' n, a / gammaRate n) = a / 24 := by
    have hZ := hasSum_zeta_two.summable.tsum_eq_zero_add
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at hZ
    rw [show (1 : ℝ) / (0 : ℝ) ^ (2 : ℕ) = 0 by norm_num,zero_add] at hZ
    have hM (n : ℕ) : a / gammaRate n = (a / (2 * Real.pi) ^ (2 : ℕ)) *
        (1 / ((n : ℝ) + 1) ^ (2 : ℕ)) := by
      unfold gammaRate
      field_simp [Real.pi_ne_zero,(show 0 < (n : ℝ) + 1 by positivity).ne']
    simp_rw [hM,tsum_mul_left]
    rw [← hZ,hasSum_zeta_two.tsum_eq]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hSum] at hI
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hNN) (by positivity)).mp hI

private theorem gammaProduct_ae_coordinate_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ᵐ ω ∂gammaProduct a, 0 < ω n := by
  have h := gammaProduct_coordinate ha n
  have hp : ∀ᵐ x : ℝ ∂(gammaProduct a).map (fun ω : ℕ → ℝ => ω n), 0 < x := by
    rw [h.map_eq]
    exact ae_pos_gammaMeasure
  exact (ae_map_iff h.measurable.aemeasurable measurableSet_Ioi).mp hp

theorem gammaProduct_ae_total_pos {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂gammaProduct a, 0 < gammaTotal ω := by
  filter_upwards [gammaProduct_ae_finite ha, gammaProduct_ae_coordinate_pos ha 0] with ω hω h0
  have h := (ENNReal.ofReal_pos.mpr h0).trans_le
    (ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (ω n)) 0)
  exact ENNReal.toReal_pos h.ne' hω.ne

theorem gammaProduct_ae_hasSum {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂gammaProduct a, HasSum ω (gammaTotal ω) := by
  filter_upwards [gammaProduct_ae_finite ha,
    (eventually_countable_forall.mpr (gammaProduct_ae_coordinate_pos ha))] with ω hω hp
  have h := ENNReal.hasSum_toReal hω.ne
  rw [gammaTotal, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simpa only [ENNReal.toReal_ofReal (hp _).le] using h

private theorem tendsto_sinh_product {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, (1 + t ^ 2 / gammaRate j))
      atTop (𝓝 (2 * Real.sinh (t / 2) / t)) := by
  let z := ((t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  have hz : (Real.pi : ℂ) * z = ((t / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [z]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hz₀ : (Real.pi : ℂ) * z ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (t / 2) ≠ 0)) Complex.I_ne_zero
  have hfac (j : ℕ) : (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2 =
      ((1 + t ^ 2 / gammaRate j : ℝ) : ℂ) := by
    unfold gammaRate
    dsimp [z]
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      show (j : ℂ) + 1 ≠ 0 by exact_mod_cast (by positivity : (j : ℝ) + 1 ≠ 0)]
    ring
  have hs : Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z) =
      ((2 * Real.sinh (t / 2) / t : ℝ) : ℂ) := by
    rw [hz, Complex.sin_mul_I, ← Complex.ofReal_sinh, mul_div_mul_right _ _ Complex.I_ne_zero]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have hc := (Complex.tendsto_euler_sin_prod z).div_const ((Real.pi : ℂ) * z)
  rw [hs] at hc
  have hlim := (Complex.continuous_re.tendsto _).comp hc
  simp only [Complex.ofReal_re] at hlim
  convert hlim using 1
  funext n
  dsimp only [Function.comp_apply]
  rw [mul_div_cancel_left₀ _ hz₀]
  simp_rw [hfac]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

private theorem integral_finite_gamma_product {a : ℝ} (ha : 0 < a) (t : ℝ) (n : ℕ) :
    (∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * (∑ j ∈ Finset.range n, ω j)) ∂gammaProduct a) =
      ∏ j ∈ Finset.range n, (gammaRate j / (gammaRate j + t ^ 2)) ^ a := by
  letI : ∀ j : ℕ, IsProbabilityMeasure (gammaMeasure a (gammaRate j)) :=
    fun j => isProbabilityMeasure_gammaMeasure ha (gammaRate_pos j)
  have hInd : iIndepFun (fun j (ω : ℕ → ℝ) => Real.exp (-(t ^ 2) * ω j)) (gammaProduct a) :=
    iIndepFun_infinitePi (P := fun j : ℕ => gammaMeasure a (gammaRate j))
      (X := fun (_ : ℕ) (x : ℝ) => Real.exp (-(t ^ 2) * x)) (fun _ => by fun_prop)
  have hfin := (hInd.restrict (Finset.range n)).integral_fun_prod_eq_prod_integral
    (fun j => by
      change AEStronglyMeasurable (fun ω : ℕ → ℝ => Real.exp (-(t ^ 2) * ω j)) (gammaProduct a)
      exact (by fun_prop : Measurable (fun ω : ℕ → ℝ =>
        Real.exp (-(t ^ 2) * ω j))).aestronglyMeasurable)
  have hfactor (j : ℕ) :
      (∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * ω j) ∂gammaProduct a) =
        (gammaRate j / (gammaRate j + t ^ 2)) ^ a := by
    have h := gammaProduct_coordinate ha j
    have hm : Continuous (fun x : ℝ => Real.exp (-(t ^ 2) * x)) := by fun_prop
    have he := integral_map (μ := gammaProduct a) h.measurable.aemeasurable
      (f := fun x : ℝ => Real.exp (-(t ^ 2) * x)) hm.aestronglyMeasurable
    rw [h.map_eq] at he
    exact he.symm.trans (integral_gammaMeasure_exp ha (gammaRate_pos j) (sq_nonneg t))
  calc
    _ = ∫ ω : ℕ → ℝ, ∏ j ∈ Finset.range n, Real.exp (-(t ^ 2) * ω j) ∂gammaProduct a := by
      simp_rw [Finset.mul_sum, Real.exp_sum]
    _ = ∏ j ∈ Finset.range n, ∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * ω j) ∂gammaProduct a := by
      have hl (ω : ℕ → ℝ) :
          (∏ j : Finset.range n, Real.exp (-(t ^ 2) * ω j)) =
            ∏ j ∈ Finset.range n, Real.exp (-(t ^ 2) * ω j) :=
        Finset.prod_coe_sort (Finset.range n) (fun j : ℕ => Real.exp (-(t ^ 2) * ω j))
      have hr :
          (∏ j : Finset.range n, ∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * ω j) ∂gammaProduct a) =
            ∏ j ∈ Finset.range n, ∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * ω j) ∂gammaProduct a :=
        Finset.prod_coe_sort (Finset.range n) (fun j : ℕ =>
          ∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * ω j) ∂gammaProduct a)
      simp only [Finset.restrict] at hfin
      simp_rw [hl, hr] at hfin
      exact hfin
    _ = _ := by simp_rw [hfactor]

/-- The exact Gaussian transform of the summed independent Gamma variables. -/
theorem gammaTotal_laplace {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * gammaTotal ω) ∂gammaProduct a) =
      (t / (2 * Real.sinh (t / 2))) ^ a := by
  letI : IsProbabilityMeasure (gammaProduct a) := gammaProduct_probability ha
  let F (n : ℕ) (ω : ℕ → ℝ) := Real.exp (-(t ^ 2) * (∑ j ∈ Finset.range n, ω j))
  have hlim : Tendsto (fun n => ∫ ω, F n ω ∂gammaProduct a) atTop
      (𝓝 (∫ ω : ℕ → ℝ, Real.exp (-(t ^ 2) * gammaTotal ω) ∂gammaProduct a)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℝ => (1 : ℝ))
    · intro n
      exact (by unfold F; fun_prop : Measurable (F n)).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      filter_upwards [eventually_countable_forall.mpr (gammaProduct_ae_coordinate_pos ha)]
        with ω hω
      change ‖Real.exp (-(t ^ 2) * ∑ j ∈ Finset.range n, ω j)‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
        (Finset.sum_nonneg fun j _ => (hω j).le))
    · filter_upwards [gammaProduct_ae_hasSum ha] with ω hω
      exact (Real.continuous_exp.tendsto _).comp (hω.tendsto_sum_nat.const_mul (-(t ^ 2)))
  have hterm (n : ℕ) :
      (∫ ω, F n ω ∂gammaProduct a) = (∏ j ∈ Finset.range n, (1 + t ^ 2 / gammaRate j)) ^ (-a) := by
    rw [integral_finite_gamma_product ha t n,
      ← Real.finsetProd_rpow _ _ (fun j _ => by have hj := gammaRate_pos j; positivity) (-a)]
    apply Finset.prod_congr rfl
    intro j _
    have hr := gammaRate_pos j
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp [hr.ne', (add_pos_of_pos_of_nonneg hr (sq_nonneg t)).ne']
  have hs : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hpow := (tendsto_sinh_product ht).rpow_const (p := -a) (Or.inl (by positivity))
  have h := tendsto_nhds_unique (hlim.congr hterm) hpow
  rw [h, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  congr 1
  field_simp [ht.ne', hs.ne']

end ACS12.GammaMixture

end GammaMixture

section DeficitSine

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter

noncomputable def normalizedImage (p u : ℝ) : ℝ :=
  Real.sinh (Real.pi * u) *
    ‖Complex.Gamma ((p / 2 : ℝ) + (u : ℂ) * Complex.I)‖ ^ 2 / Real.pi

private theorem sinhProfile_eq_exp {p t : ℝ} (ht : 0 < t) :
    sinhProfile p t = Real.exp (-(p / 2) * t) * (1 - Real.exp (-t)) ^ (-p) := by
  have hbase : 2 * Real.sinh (t / 2) = Real.exp (t / 2) * (1 - Real.exp (-t)) := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add,
      show t / 2 + -t = -(t / 2) by ring]
    ring
  have he : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  rw [sinhProfile, hbase, Real.mul_rpow (Real.exp_pos _).le he.le, ← Real.exp_mul]
  congr 2
  ring

private theorem exp_neg_image_Ioi :
    (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
  · intro hx
    refine ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx.1 hx.2), ?_⟩
    simp only [neg_neg]
    exact Real.exp_log hx.1

private theorem sinh_beta_integrand {p u t : ℝ} (ht : 0 < t) :
    (Real.exp (-t) : ℂ) * ((Real.exp (-t) : ℂ) ^ ((p / 2 : ℝ) + (u : ℂ) * Complex.I - 1) *
      (1 - (Real.exp (-t) : ℂ)) ^ (((1 - p : ℝ) - 1 : ℝ) : ℂ)) =
      (sinhProfile p t : ℂ) * Complex.exp ((-(u * t) : ℝ) * Complex.I) := by
  have hbase : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  rw [show (1 - (Real.exp (-t) : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl]
  rw [← Complex.ofReal_cpow hbase.le, show (1 - p : ℝ) - 1 = -p by ring,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp]
  rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add]
  rw [sinhProfile_eq_exp ht, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [mul_assoc, mul_comm _ (Complex.exp ((↑(-(u * t)) : ℂ) * Complex.I)), ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem sinhProfile_beta {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (u : ℝ) :
    (∫ t : ℝ in Ioi 0, (sinhProfile p t : ℂ) * Complex.exp ((-(u * t) : ℝ) * Complex.I)) =
      Complex.Gamma ((p / 2 : ℝ) + (u : ℂ) * Complex.I) * Complex.Gamma (1 - (p : ℂ)) /
        Complex.Gamma (1 - star ((p / 2 : ℝ) + (u : ℂ) * Complex.I)) := by
  let z : ℂ := (p / 2 : ℝ) + (u : ℂ) * Complex.I
  let w : ℂ := (1 - p : ℝ)
  let g (x : ℝ) : ℂ := (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (w - 1)
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    refine ((hasDerivAt_id t).neg.exp).congr_deriv ?_
    simp
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun t _ => (hder t).hasDerivWithinAt)
    ((Real.exp_injective.comp neg_injective).injOn) g
  rw [exp_neg_image_Ioi] at h
  have hβ : (∫ x : ℝ in Ioo 0 1, g x) = Complex.betaIntegral z w := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
  have hg : (∫ t : ℝ in Ioi 0,
      (sinhProfile p t : ℂ) * Complex.exp ((-(u * t) : ℝ) * Complex.I)) =
      Complex.betaIntegral z w := by
    rw [← hβ, h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change _ = |(-Real.exp (-t))| • g (Real.exp (-t))
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Complex.real_smul]
    simpa only [g, z, w, Complex.ofReal_sub, Complex.ofReal_one] using
      (sinh_beta_integrand (p := p) (u := u) ht).symm
  have hz : 0 < z.re := by simp [z, Complex.mul_re]; positivity
  have hw : 0 < w.re := sub_pos.mpr hp₁
  have hz' : z + w = 1 - star z := by
    dsimp only [z, w]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_sub, Complex.ofReal_one]
    push_cast
    ring
  rw [hg, Complex.betaIntegral_eq_Gamma_mul_div z w hz hw, hz']
  simp only [z, w, Complex.ofReal_sub, Complex.ofReal_one]

theorem sinhProfile_integrable {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    IntegrableOn (sinhProfile p) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => (sinhProfile p t : ℂ)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    have h := sinhProfile_beta hp hp₁ 0
    simp only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, add_zero] at h
    rw [h]
    refine div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using (show
      0 < p / 2 by positivity))) (Complex.Gamma_ne_zero_of_re_pos (by simpa using sub_pos.mpr hp₁)))
      (Complex.Gamma_ne_zero_of_re_pos ?_)
    simp
    linarith
  simpa only [Complex.ofReal_re, RCLike.re_to_complex] using hi.re

private theorem im_sin_conj {p u : ℝ} :
    (Complex.sin ((Real.pi : ℂ) * star ((p / 2 : ℝ) + (u : ℂ) * Complex.I))).im =
      -Real.cos (Real.pi * p / 2) * Real.sinh (Real.pi * u) := by
  have h : (Real.pi : ℂ) * star ((p / 2 : ℝ) + (u : ℂ) * Complex.I) =
      ((Real.pi * p / 2 : ℝ) : ℂ) + ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I := by
    simp [Complex.conj_I]
    ring
  rw [h, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, mul_one, mul_zero, zero_mul, zero_add, add_zero, Real.sinh_neg, mul_neg, neg_mul]

/-- The exact sine transform of the hyperbolic profile in the subunit
range, with the original Gamma normalization. -/
theorem sinhProfile_sine {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (u : ℝ) :
    (∫ t : ℝ in Ioi 0, sinhProfile p t * Real.sin (u * t)) =
      Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * normalizedImage p u := by
  let z : ℂ := (p / 2 : ℝ) + (u : ℂ) * Complex.I
  let f (t : ℝ) := (sinhProfile p t : ℂ) * Complex.exp ((-(u * t) : ℝ) * Complex.I)
  have hbeta : (∫ t : ℝ in Ioi 0, f t) =
      Complex.Gamma z * Complex.Gamma (1 - (p : ℂ)) / Complex.Gamma (1 - star z) :=
    sinhProfile_beta hp hp₁ u
  have hz : 0 < z.re := by simp [z, Complex.mul_re]; positivity
  have hzs : 0 < (star z).re := by simpa
  have hw : 0 < (1 - (p : ℂ)).re := by simpa using sub_pos.mpr hp₁
  have hd : 0 < (1 - star z).re := by simp [z, Complex.mul_re]; linarith
  have hΓd := Complex.Gamma_ne_zero_of_re_pos hd
  have hΓs := Complex.Gamma_ne_zero_of_re_pos hzs
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : IntegrableOn f (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hbeta]
    exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hz)
      (Complex.Gamma_ne_zero_of_re_pos hw)) hΓd
  have hreflection := Complex.Gamma_mul_Gamma_one_sub (star z)
  have hs : Complex.sin ((Real.pi : ℂ) * star z) ≠ 0 := by
    intro h
    rw [h, div_zero] at hreflection
    exact (mul_ne_zero hΓs hΓd) hreflection
  have hinv : (Complex.Gamma (1 - star z))⁻¹ =
      Complex.Gamma (star z) * Complex.sin ((Real.pi : ℂ) * star z) / (Real.pi : ℂ) := by
    apply (eq_div_iff hpi).mpr
    rw [inv_mul_eq_div]
    apply (div_eq_iff hΓd).mpr
    calc
      _ = Complex.Gamma (star z) * Complex.Gamma (1 - star z) *
          Complex.sin ((Real.pi : ℂ) * star z) := ((eq_div_iff hs).mp hreflection).symm
      _ = _ := by ring
  have hComplex : (∫ t : ℝ in Ioi 0, f t) =
      ((‖Complex.Gamma z‖ ^ 2 * Real.Gamma (1 - p) / Real.pi : ℝ) : ℂ) *
        Complex.sin ((Real.pi : ℂ) * star z) := by
    rw [hbeta, div_eq_mul_inv, hinv]
    calc
      _ = (Complex.Gamma z * Complex.Gamma (star z)) * Complex.Gamma (1 - (p : ℂ)) *
        Complex.sin ((Real.pi : ℂ) * star z) / (Real.pi : ℂ) := by ring
      _ = _ := by
        rw [Complex.star_def, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          show 1 - (p : ℂ) = ((1 - p : ℝ) : ℂ) by push_cast; rfl,
          Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_mul]
        ring
  have hIm := congrArg Complex.im hComplex
  have hInt : (∫ t : ℝ in Ioi 0, (f t).im) = (∫ t : ℝ in Ioi 0, f t).im := integral_im hf
  rw [← hInt, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    at hIm
  change (∫ t : ℝ in Ioi 0, (f t).im) =
    ‖Complex.Gamma z‖ ^ 2 * Real.Gamma (1 - p) / Real.pi *
      (Complex.sin ((Real.pi : ℂ) * star ((p / 2 : ℝ) + (u : ℂ) * Complex.I))).im at hIm
  have hF (t : ℝ) : (f t).im = -(sinhProfile p t * Real.sin (u * t)) := by
    unfold f
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, Real.sin_neg, mul_zero, zero_mul, mul_one, add_zero,
      zero_add, mul_neg]
  simp_rw [hF, integral_neg, im_sin_conj] at hIm
  calc
    _ = -(-(∫ t : ℝ in Ioi 0, sinhProfile p t * Real.sin (u * t))) := (neg_neg _).symm
    _ = _ := by rw [hIm]; unfold normalizedImage; dsimp only [z]; ring

end ACS12.GammaDeficit

end DeficitSine
