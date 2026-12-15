import ACS12.Laplace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Uniform derivative estimates and Mellin moments. -/

section ExponentialPowerMoments

namespace ACS12
open MeasureTheory Filter

theorem integrable_rpow_of_exponential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hPos : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {c : ℝ} (hc : 0 < c) (hExp : Integrable (fun ω => Real.exp (c*X ω)) μ)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun ω => X ω^r) μ := by
  obtain ⟨k,hk⟩ := exists_nat_gt r
  let C : ℝ := (k.factorial:ℝ)/c^k
  have hC : 0 ≤ C := by unfold C; positivity
  have hPower (x : ℝ) (hx : 0 ≤ x) : x^k ≤ C*Real.exp (c*x) := by
    have h := Real.pow_div_factorial_le_exp (c*x) (mul_nonneg hc.le hx) k
    rw [mul_pow] at h
    have h' := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h
    have hId : C*Real.exp (c*x) = (Real.exp (c*x)*(k.factorial:ℝ))/c^k := by unfold C; ring
    rw [hId]
    apply (le_div_iff₀ (pow_pos hc k)).mpr
    nlinarith only [h']
  have hBound (x : ℝ) (hx : 0 ≤ x) : x^r ≤ 1+C*Real.exp (c*x) := by
    by_cases hx₁ : x ≤ 1
    · exact (Real.rpow_le_one hx hx₁ hr).trans (le_add_of_nonneg_right (mul_nonneg hC (Real.exp_pos _).le))
    · have hx₁ : 1 ≤ x := (lt_of_not_ge hx₁).le
      have h := Real.rpow_le_rpow_of_exponent_le hx₁ hk.le
      rw [Real.rpow_natCast] at h
      exact h.trans ((hPower x hx).trans (le_add_of_nonneg_left zero_le_one))
  apply ((integrable_const (1:ℝ)).add (hExp.const_mul C)).mono' (hX.pow_const r).aestronglyMeasurable
  filter_upwards [hPos] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hω r)]
  exact hBound _ hω

end ACS12

end ExponentialPowerMoments

section BoseNoiseExponential

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

theorem boseNoise_exponential_integrable {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < GammaMixture.gammaRate 0) :
    Integrable (fun s => Real.exp (c*boseNoise s)) boseNoiseMeasure := by
  let ν := nativeZetaMeasure 2
  let γ := gammaMeasure 1 1
  let r := GammaMixture.gammaRate 0
  have hr : 0 < r := GammaMixture.gammaRate_pos 0
  letI := nativeZeta_probability (by norm_num : (1:ℝ)<2)
  letI := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hExp := (GammaDistribution.gammaMeasure_exponential zero_lt_one zero_lt_one
    ((div_lt_one hr).mpr hc)).1
  have hLift : Integrable (fun s : BoseNoiseSample => Real.exp ((c/r)*s.2)) boseNoiseMeasure :=
    (measurePreserving_snd (μ := ν) (ν := γ)).integrable_comp_of_integrable hExp
  apply hLift.mono' ((measurable_boseNoise.const_mul c).exp.aestronglyMeasurable)
  have hE : ∀ᵐ s : BoseNoiseSample ∂boseNoiseMeasure, 0 < s.2 :=
    Measure.quasiMeasurePreserving_snd.ae (gammaUnit_ae_pos 1)
  filter_upwards [hE] with s hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hχ : boseNoise s ≤ s.2/r := by
    unfold boseNoise r
    exact div_le_div_of_nonneg_left hs.le (GammaMixture.gammaRate_pos 0) (GammaMixture.gammaRate_zero_le s.1)
  have h := mul_le_mul_of_nonneg_left hχ hc₀
  convert h using 1; ring

theorem boseNoise_integrableExpSet {c : ℝ} (hc : c < GammaMixture.gammaRate 0) :
    c ∈ integrableExpSet boseNoise boseNoiseMeasure := by
  letI := boseNoise_probability
  by_cases hc₀ : 0 ≤ c
  · exact boseNoise_exponential_integrable hc₀ hc
  · apply (integrable_const (μ := boseNoiseMeasure) (1:ℝ)).mono'
      ((measurable_boseNoise.const_mul c).exp.aestronglyMeasurable)
    filter_upwards [boseNoise_ae_pos] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc₀) hs.le)

theorem boseNoise_complexMGF_analytic {z : ℂ} (hz : z.re < GammaMixture.gammaRate 0) :
    AnalyticAt ℂ (complexMGF boseNoise boseNoiseMeasure) z := by
  have hSubset : Iio (GammaMixture.gammaRate 0) ⊆ integrableExpSet boseNoise boseNoiseMeasure :=
    fun _ h => boseNoise_integrableExpSet h
  exact analyticAt_complexMGF (interior_maximal hSubset isOpen_Iio hz)

theorem boseNoise_power_integrable {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun s => boseNoise s^r) boseNoiseMeasure := by
  letI := boseNoise_probability
  let c := GammaMixture.gammaRate 0/2
  have hc : 0 < c := half_pos (GammaMixture.gammaRate_pos 0)
  exact integrable_rpow_of_exponential measurable_boseNoise (boseNoise_ae_pos.mono fun _ h => h.le)
    hc (boseNoise_exponential_integrable hc.le (by unfold c; linarith [GammaMixture.gammaRate_pos 0])) hr

end ACS12.NativeCells

end BoseNoiseExponential

section GammaDeficitMomentReduction

namespace ACS12.GammaDeficit

open Set Filter MeasureTheory
open scoped Topology

private theorem sinhProfile_le_exp {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    sinhProfile a t ≤ (2 : ℝ) ^ a * Real.exp (-(a / 2) * t) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hE : 2 * Real.sinh (t / 2) = Real.exp (t / 2) * (1 - Real.exp (-t)) := by
    rw [Real.sinh_eq,mul_sub,mul_one,← Real.exp_add,show t / 2 + -t = -(t / 2) by ring]
    ring
  have hB : Real.exp (-t) ≤ 1 / 2 := by
    have h := (Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)).trans_le (Real.exp_le_exp.mpr ht)
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h; exact h.le)
  have hL : (1 / 2) * Real.exp (t / 2) ≤ 2 * Real.sinh (t / 2) := by
    rw [hE,mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hB]) (Real.exp_pos _).le
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _))
    hL (neg_nonpos.mpr ha.le)
  unfold sinhProfile
  refine h.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.exp_pos _).le,
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    show (t / 2) * (-a) = -(a / 2) * t by ring,
    show (1 / 2 : ℝ) ^ (-a) = (2 : ℝ) ^ a by
      rw [Real.rpow_neg (by norm_num),Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2),
        Real.one_rpow,one_div,inv_inv]]

theorem sinhProfile_moment_one_integrable {a : ℝ} (ha : 0 < a) (ha₂ : a < 2) :
    IntegrableOn (fun t => t * sinhProfile a t) (Ioi 0) := by
  let f (t : ℝ) := t * sinhProfile a t
  have hM : Measurable f := by unfold f sinhProfile; fun_prop
  have hLocal : IntegrableOn f (Ioo 0 2) := by
    have hI := (intervalIntegral.integrableOn_Ioo_rpow_iff (t := (2 : ℝ)) (by norm_num)).mpr
      (show -1 < 1 - a by linarith only [ha₂])
    refine hI.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht₀ := ht.1
    have h := Real.rpow_le_rpow_of_nonpos ht₀ (show t ≤ 2 * Real.sinh (t / 2) by
      have h := Real.self_le_sinh_iff.mpr (show 0 ≤ t / 2 by positivity); linarith only [h]) (neg_nonpos.mpr ha.le)
    have hPos : 0 ≤ f t := by unfold f sinhProfile; positivity
    rw [Real.norm_of_nonneg hPos]
    calc
      _ ≤ t * t ^ (-a) := mul_le_mul_of_nonneg_left h ht₀.le
      _ = _ := by rw [mul_comm,← Real.rpow_add_one ht₀.ne']; congr 1; ring
  have hFar : IntegrableOn f (Ioi 1) := by
    have hI : IntegrableOn (fun t : ℝ => t * Real.exp (-(a / 2) * t)) (Ioi 0) := by
      simpa only [pow_one,neg_mul,mul_comm (a / 2)] using GammaMeasure.expMoment_nat_integrable 1 (c := a / 2) (by positivity)
    have hI' : IntegrableOn (fun t : ℝ => (2 : ℝ) ^ a * (t * Real.exp (-(a / 2) * t))) (Ioi 0) :=
      hI.const_mul _
    refine (hI'.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).mono'
      hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ := zero_lt_one.trans (show 1 < t from ht)
    have h := mul_le_mul_of_nonneg_left (sinhProfile_le_exp ha (show 1 < t from ht).le) ht₀.le
    rw [Real.norm_of_nonneg (show 0 ≤ f t by unfold f sinhProfile; positivity)]
    convert h using 1
    ring
  rw [← show Ioo (0 : ℝ) 2 ∪ Ioi 1 = Ioi 0 by
    ext t
    simp only [mem_union,mem_Ioo,mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases ht : t < 2
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (by linarith)]
  exact hLocal.union hFar

end ACS12.GammaDeficit

end GammaDeficitMomentReduction

section NativeJointMellinKernel

namespace ACS12.NativeCells
open MeasureTheory Set Filter GammaDeficit
open scoped Topology

noncomputable def nativeJointLaplaceValue (p z s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-s*nativeJointEnergy z ω) ∂nativeJointMeasure p

theorem measurable_nativeJointLaplaceValue {p : ℝ} (hp : 0 < p) (z : ℝ) :
    Measurable (nativeJointLaplaceValue p z) := by
  letI := nativeJoint_probability hp
  have hM : Measurable (fun a : ℝ × NativeJointSample =>
      Real.exp (-a.1*nativeJointEnergy z a.2)) :=
    (measurable_fst.neg.mul ((measurable_nativeJointEnergy z).comp measurable_snd)).exp
  exact hM.stronglyMeasurable.integral_prod_right'.measurable

noncomputable def nativeJointNegativeKernel (p N s : ℝ) : ℝ :=
  s^(-p/2)*nativeJointLaplaceValue p (N^2) s

theorem jointNegativeKernel_square {p N t : ℝ} (hp : 0 < p) (_hN : 0 < N) (ht : 0 < t) :
    |2*t| * nativeJointNegativeKernel p N (t^2) =
      2*(t*sinhProfile p t) *
        ∫ s, Real.exp (-(t^2*N^2)*boseNoise s) ∂boseNoiseMeasure := by
  have hSin : 0 < 2*Real.sinh (t/2) := by positivity
  have hPow : (t^2)^(-p/2)*(t/(2*Real.sinh (t/2)))^p = sinhProfile p t := by
    have hT : (t^2)^(-p/2) = t^(-p) := by
      rw [show t^2 = t^(2:ℝ) by rw [Real.rpow_two],← Real.rpow_mul ht.le,
        show (2:ℝ)*(-p/2) = -p by ring]
    rw [hT,Real.div_rpow ht.le hSin.le,sinhProfile,Real.rpow_neg ht.le,Real.rpow_neg hSin.le]
    field_simp [(Real.rpow_pos_of_pos ht p).ne']
  unfold nativeJointNegativeKernel nativeJointLaplaceValue
  rw [abs_of_pos (mul_pos zero_lt_two ht),nativeJoint_laplace_product hp ht (sq_nonneg N)]
  linear_combination (2*t*(∫ s, Real.exp (-(t^2*N^2)*boseNoise s) ∂boseNoiseMeasure))*hPow

theorem nativeJointNegativeKernel_integrable {p N : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hN : 0 < N) :
    IntegrableOn (nativeJointNegativeKernel p N) (Ioi 0) := by
  let f (t : ℝ) := t^2
  have hImg : f '' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      change 0 < t at ht
      exact sq_pos_of_pos ht
    · intro hx
      exact ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le⟩
  have hD (t : ℝ) : HasDerivAt f (2*t) t := by
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one] using hasDerivAt_pow 2 t
  have hInj : (Ioi (0:ℝ)).InjOn f := by
    intro x hx y hy h
    exact (sq_eq_sq₀ hx.le hy.le).mp h
  have hK : Measurable (nativeJointNegativeKernel p N) :=
    (measurable_id.pow_const _).mul (measurable_nativeJointLaplaceValue hp (N^2))
  have hMajor := (sinhProfile_moment_one_integrable hp hp₂).const_mul (2:ℝ)
  have hI : IntegrableOn (fun t => |2*t| * nativeJointNegativeKernel p N (f t)) (Ioi 0) := by
    apply hMajor.mono' (((by fun_prop : Measurable (fun t : ℝ => |2*t|))).mul
      (hK.comp (by unfold f; fun_prop : Measurable f))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [show f t = t^2 by rfl,jointNegativeKernel_square hp hN ht₀]
    have hχ : 0 ≤ ∫ s, Real.exp (-(t^2*N^2)*boseNoise s) ∂boseNoiseMeasure :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hχU : (∫ s, Real.exp (-(t^2*N^2)*boseNoise s) ∂boseNoiseMeasure) ≤ 1 := by
      letI := boseNoise_probability
      have h := integral_mono_of_nonneg (μ := boseNoiseMeasure)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le) (integrable_const (1:ℝ))
        (boseNoise_ae_pos.mono fun s hs =>
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (mul_nonneg (sq_nonneg t) (sq_nonneg N))) hs.le))
      simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h
    have hP : 0 ≤ 2*(t*sinhProfile p t) := by unfold sinhProfile; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hP hχ)]
    exact mul_le_of_le_one_right hP hχU
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hD t).hasDerivWithinAt) hInj (nativeJointNegativeKernel p N)
  rw [hImg] at h
  exact h.mpr hI

end ACS12.NativeCells

end NativeJointMellinKernel

section JointLaplaceCarrier

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set
open GammaMixture

noncomputable def jointPhiLog (t : ℂ) : ℂ :=
  Complex.log (gammaLaplaceGerm 1 t)

noncomputable def jointLaplaceCarrier (α : ℂ) (z : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (α*jointPhiLog t) * complexMGF boseNoise boseNoiseMeasure (-(z:ℂ)*t)

theorem jointLaplaceCarrier_real {p z t : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (ht : 0 < t) :
    jointLaplaceCarrier (p:ℂ) z (t:ℂ) = (nativeJointLaplaceValue p z t : ℂ) := by
  let v := Real.sqrt t
  have hv : 0 < v := Real.sqrt_pos.mpr ht
  have hv₂ : v^2 = t := Real.sq_sqrt ht.le
  let φ := v/(2*Real.sinh (v/2))
  have hφ : 0 < φ := by unfold φ; positivity
  have hG : gammaLaplaceGerm 1 (t:ℂ) = (φ:ℂ) := by
    have h := gammaLaplaceGerm_real zero_lt_one hv
    rw [hv₂,Real.rpow_one] at h
    exact h
  have hLog : jointPhiLog (t:ℂ) = (Real.log φ:ℂ) := by
    unfold jointPhiLog
    rw [hG,← Complex.ofReal_log hφ.le]
  unfold jointLaplaceCarrier
  rw [hLog,← Complex.ofReal_mul,← Complex.ofReal_exp]
  have hExp : Real.exp (p*Real.log φ) = φ^p := by rw [Real.rpow_def_of_pos hφ]; congr 1; ring
  rw [hExp,show -(z:ℂ)*(t:ℂ) = (-(t*z):ℝ) by push_cast; ring,
    complexMGF_ofReal]
  unfold mgf nativeJointLaplaceValue
  have hRow := nativeJoint_laplace_product hp hv hz
  rw [hv₂] at hRow
  rw [hRow]
  push_cast
  rfl

end ACS12.NativeCells

end JointLaplaceCarrier

section MellinPhiBounds

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set GammaMixture

noncomputable def mellinPhi (t : ℝ) : ℝ :=
  Real.sqrt t/(2*Real.sinh (Real.sqrt t/2))

theorem mellinPhi_pos {t : ℝ} (ht : 0 < t) : 0 < mellinPhi t := by
  unfold mellinPhi
  positivity

theorem mellinPhi_le_one {t : ℝ} (ht : 0 < t) : mellinPhi t ≤ 1 := by
  have hv := Real.sqrt_pos.mpr ht
  unfold mellinPhi
  apply (div_le_one (by positivity)).mpr
  have h := Real.self_le_sinh_iff.mpr (half_pos hv).le
  linarith only [h]

theorem mellinPhi_tail {t : ℝ} (ht : 1 ≤ t) :
    mellinPhi t ≤ (1-Real.exp (-1))⁻¹*Real.sqrt t*Real.exp (-Real.sqrt t/2) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  let v := Real.sqrt t
  have hv : 0 < v := Real.sqrt_pos.mpr ht₀
  have hv₁ : 1 ≤ v := by
    unfold v
    have h := Real.sqrt_le_sqrt ht
    simpa only [Real.sqrt_one] using h
  have hK : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hD : 2*Real.sinh (v/2) = Real.exp (v/2)*(1-Real.exp (-v)) := by
    rw [Real.sinh_eq,mul_sub,mul_one,← Real.exp_add]
    rw [show v/2 + -v = -(v/2) by ring]
    ring
  have hGap : 1-Real.exp (-1) ≤ 1-Real.exp (-v) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith only [hv₁])) 1
  have hBound : v/(2*Real.sinh (v/2)) ≤ v/(Real.exp (v/2)*(1-Real.exp (-1))) := by
    apply div_le_div_of_nonneg_left hv.le (mul_pos (Real.exp_pos _) hK)
    rw [hD]
    exact mul_le_mul_of_nonneg_left hGap (Real.exp_pos _).le
  have hEq : v/(Real.exp (v/2)*(1-Real.exp (-1))) =
      (1-Real.exp (-1))⁻¹*v*Real.exp (-v/2) := by
    rw [show -v/2 = -(v/2) by ring,Real.exp_neg]
    field_simp [hK.ne',Real.exp_ne_zero]
    simp only [← Real.exp_add,add_neg_cancel,Real.exp_zero,one_div]
  exact hBound.trans_eq hEq

theorem gammaLaplaceGerm_one_real {t : ℝ} (ht : 0 < t) :
    gammaLaplaceGerm 1 (t:ℂ) = (mellinPhi t:ℂ) := by
  have h := gammaLaplaceGerm_real zero_lt_one (Real.sqrt_pos.mpr ht)
  rw [Real.sq_sqrt ht.le,Real.rpow_one] at h
  exact h

theorem jointLaplaceCarrier_norm_le {α : ℂ} {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    ‖jointLaplaceCarrier α z (t:ℂ)‖ ≤ (mellinPhi t)^α.re := by
  letI := boseNoise_probability
  have hφ := mellinPhi_pos ht
  have hLog : jointPhiLog (t:ℂ) = (Real.log (mellinPhi t):ℂ) := by
    unfold jointPhiLog
    rw [gammaLaplaceGerm_one_real ht,← Complex.ofReal_log hφ.le]
  have hNoise : ‖complexMGF boseNoise boseNoiseMeasure (-(z:ℂ)*(t:ℂ))‖ ≤ 1 := by
    have h := norm_complexMGF_le_mgf (X := boseNoise) (μ := boseNoiseMeasure)
      (z := -(z:ℂ)*(t:ℂ))
    have hR : (-(z:ℂ)*(t:ℂ)).re = -(z*t) := by simp
    rw [hR] at h
    apply h.trans
    unfold mgf
    have hB := integral_mono_of_nonneg (μ := boseNoiseMeasure)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (integrable_const (1:ℝ))
      (boseNoise_ae_pos.mono fun s hs =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hz ht.le)) hs.le))
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hB
  unfold jointLaplaceCarrier
  rw [hLog,norm_mul,Complex.norm_exp]
  have hRe : (α*(Real.log (mellinPhi t):ℂ)).re = α.re*Real.log (mellinPhi t) := by simp
  rw [hRe,Real.rpow_def_of_pos hφ]
  have h := mul_le_mul_of_nonneg_left hNoise (Real.exp_pos (α.re*Real.log (mellinPhi t))).le
  simpa only [mul_one,one_mul,mul_comm] using h

end ACS12.NativeCells

end MellinPhiBounds

section MellinFarBound

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set

noncomputable def mellinFarConstant (ε : ℝ) : ℝ := ((1-Real.exp (-1))⁻¹)^ε

theorem mellinPhi_rpow_tail {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) :
    (mellinPhi t)^ε ≤ mellinFarConstant ε*t^(ε/2)*Real.exp (-(ε/2)*Real.sqrt t) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hK : 0 < (1-Real.exp (-1))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have h := Real.rpow_le_rpow (mellinPhi_pos ht₀).le (mellinPhi_tail ht) hε.le
  have hEq : ((1-Real.exp (-1))⁻¹*Real.sqrt t*Real.exp (-Real.sqrt t/2))^ε =
      mellinFarConstant ε*t^(ε/2)*Real.exp (-(ε/2)*Real.sqrt t) := by
    rw [Real.mul_rpow (mul_nonneg hK.le (Real.sqrt_nonneg t)) (Real.exp_pos _).le,
      Real.mul_rpow hK.le (Real.sqrt_nonneg t)]
    have hSqrt : (Real.sqrt t)^ε = t^(ε/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht₀.le]
      congr 1
      ring
    have hExp : (Real.exp (-Real.sqrt t/2))^ε = Real.exp (-(ε/2)*Real.sqrt t) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      ring
    rw [hSqrt,hExp]
    rfl
  exact h.trans_eq hEq

theorem mellinFar_norm_bound {α h : ℂ} {z ε B t : ℝ} (hz : 0 ≤ z)
    (hε : 0 < ε) (hα : ε ≤ α.re) (hh : -B ≤ h.re) (ht : 1 ≤ t) :
    ‖(t:ℂ)^(-h-1)*jointLaplaceCarrier α z (t:ℂ)‖ ≤
      mellinFarConstant ε*t^(B+ε/2)*Real.exp (-(ε/2)*Real.sqrt t) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hWeight : t^((-h-1).re) ≤ t^B := by
    apply Real.rpow_le_rpow_of_exponent_le ht
    simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
    linarith only [hh]
  have hCarrier : ‖jointLaplaceCarrier α z (t:ℂ)‖ ≤ (mellinPhi t)^ε :=
    (jointLaplaceCarrier_norm_le hz ht₀).trans
      (Real.rpow_le_rpow_of_exponent_ge (mellinPhi_pos ht₀) (mellinPhi_le_one ht₀) hα)
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
  have h := mul_le_mul hWeight
    (hCarrier.trans (mellinPhi_rpow_tail hε ht)) (norm_nonneg _) (Real.rpow_nonneg ht₀.le B)
  convert h using 1
  rw [Real.rpow_add ht₀]
  ring

end ACS12.NativeCells

end MellinFarBound

section PositiveSquareSubstitution

namespace ACS12
open MeasureTheory Set

theorem integral_positiveSquare (g : ℝ → ℝ) :
    (∫ s : ℝ in Ioi 0, g s) = ∫ t : ℝ in Ioi 0, 2*t*g (t^2) := by
  let f (t : ℝ) := t^2
  have hImg : f '' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      change 0 < t at ht
      exact sq_pos_of_pos ht
    · intro hx
      exact ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le⟩
  have hD (t : ℝ) : HasDerivAt f (2*t) t := by
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one] using hasDerivAt_pow 2 t
  have hInj : (Ioi (0:ℝ)).InjOn f := by
    intro x hx y hy h
    exact (sq_eq_sq₀ hx.le hy.le).mp h
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hD t).hasDerivWithinAt) hInj g
  rw [hImg] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht₀ : 0 < t := ht
  change |2*t| • g (t^2) = 2*t*g (t^2)
  rw [abs_of_pos (mul_pos zero_lt_two ht₀),smul_eq_mul]

theorem integrableOn_positiveSquare_iff (g : ℝ → ℝ) :
    IntegrableOn g (Ioi 0) ↔ IntegrableOn (fun t : ℝ => 2*t*g (t^2)) (Ioi 0) := by
  let f (t : ℝ) := t^2
  have hImg : f '' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact sq_pos_of_pos (show 0 < t from ht)
    · intro hx
      exact ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le⟩
  have hD (t : ℝ) : HasDerivAt f (2*t) t := by
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one] using hasDerivAt_pow 2 t
  have hInj : (Ioi (0:ℝ)).InjOn f := by
    intro x hx y hy h
    exact (sq_eq_sq₀ hx.le hy.le).mp h
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hD t).hasDerivWithinAt) hInj g
  rw [hImg] at h
  refine h.trans (integrableOn_congr_fun ?_ measurableSet_Ioi)
  intro t ht
  change |2*t| • g (t^2) = 2*t*g (t^2)
  rw [abs_of_pos (mul_pos zero_lt_two (show 0<t from ht)),smul_eq_mul]

end ACS12

end PositiveSquareSubstitution

section SquareRootExponentialTail

namespace ACS12
open MeasureTheory Set Filter

theorem integrableOn_rpow_exp_neg_sqrt {q c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t^q*Real.exp (-c*Real.sqrt t)) (Ioi 1) := by
  let R := max q 0
  let g (t : ℝ) := t^R*Real.exp (-c*Real.sqrt t)
  have hR : 0 ≤ R := le_max_right _ _
  have hRq : q ≤ R := le_max_left _ _
  have hGamma : IntegrableOn
      (fun v : ℝ => v^(2*R+1)*Real.exp (-c*v)) (Ioi 0) := by
    simpa only [show 2*R+2-1 = 2*R+1 by ring] using
      GammaDeficit.integrable_gamma_exp (a := 2*R+2) (by linarith only [hR]) hc
  have hPoint (v : ℝ) (hv : 0 < v) :
      2*v*g (v^2) = 2*(v^(2*R+1)*Real.exp (-c*v)) := by
    have hPow : (v^2)^R = v^(2*R) := by
      rw [show v^2 = v^(2:ℝ) by rw [Real.rpow_two],← Real.rpow_mul hv.le]
    have hPow₁ : v^(2*R+1) = v^(2*R)*v := Real.rpow_add_one hv.ne' (2*R)
    unfold g
    rw [Real.sqrt_sq hv.le,hPow,hPow₁]
    ring
  have hI : IntegrableOn g (Ioi 0) := by
    apply (integrableOn_positiveSquare_iff g).mpr
    apply (hGamma.const_mul (2:ℝ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (hPoint v hv).symm
  have hI' : IntegrableOn g (Ioi 1) := hI.mono_set (fun t ht => by
    change 0<t
    have ht₀ : 1<t := ht
    linarith only [ht₀])
  apply hI'.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₁ : 1<t := ht
  have ht₀ : 0<t := zero_lt_one.trans ht₁
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht₀.le _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht₁.le hRq) (Real.exp_pos _).le

end ACS12

end SquareRootExponentialTail

section JointAllPositiveMoments

namespace ACS12.NativeCells
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem nativeJoint_exponential_moment {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    ∃ c > 0, Integrable (fun s => Real.exp (c*nativeJointEnergy z s)) (nativeJointMeasure p) := by
  let r := GammaMixture.gammaRate 0
  let c := r/(2*(z+1))
  have hr : 0 < r := GammaMixture.gammaRate_pos 0
  have hc : 0 < c := by unfold c; positivity
  have hcz : 0 ≤ c*z := mul_nonneg hc.le hz
  have hEq : c*(z+1) = r/2 := by unfold c; field_simp [show z+1≠0 by positivity]
  have hcR : c < r := by nlinarith only [hEq,hcz,hr]
  have hczR : c*z < r := by nlinarith only [hEq,hc,hr]
  have hX := GammaMixture.gammaTotal_exponential_integrable hp hc.le hcR
  have hχ := boseNoise_exponential_integrable hcz hczR
  have hProd := hX.smul_prod hχ
  refine ⟨c,hc,?_⟩
  convert hProd using 1
  funext s
  change Real.exp (c*(GammaMixture.gammaTotal s.1+z*boseNoise s.2)) =
    Real.exp (c*GammaMixture.gammaTotal s.1)*Real.exp ((c*z)*boseNoise s.2)
  rw [←Real.exp_add]
  congr 1
  ring
  rfl

theorem nativeJoint_all_positive_moments {p z q : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hq : 0 ≤ q) :
    Integrable (fun s => nativeJointEnergy z s^q) (nativeJointMeasure p) := by
  letI := nativeJoint_probability hp
  obtain ⟨c,hc,hExp⟩ := nativeJoint_exponential_moment hp hz
  exact ACS12.integrable_rpow_of_exponential (measurable_nativeJointEnergy z)
    ((nativeJointEnergy_ae_pos hp hz).mono fun _ hs => hs.le) hc hExp hq

end ACS12.NativeCells

end JointAllPositiveMoments

section ComplexMGFMeasurable

namespace ACS12
open MeasureTheory ProbabilityTheory

theorem measurable_complexMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {X : Ω → ℝ} (hX : Measurable X) : Measurable (complexMGF X μ) := by
  have hXC : Measurable (fun ω => (X ω:ℂ)) := Complex.continuous_ofReal.measurable.comp hX
  have hM : Measurable (fun a : ℂ × Ω => Complex.exp (a.1*(X a.2:ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_fst.mul (hXC.comp measurable_snd))
  exact hM.stronglyMeasurable.integral_prod_right'.measurable

end ACS12

end ComplexMGFMeasurable

section MellinFarIntegrability

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set GammaMixture

theorem measurable_jointLaplaceCarrier (α : ℂ) (z : ℝ) :
    Measurable (fun t : ℝ => jointLaplaceCarrier α z (t:ℂ)) := by
  letI := gammaProduct_probability zero_lt_one
  letI := boseNoise_probability
  have hGM : Measurable (gammaLaplaceGerm 1) :=
    (measurable_complexMGF measurable_gammaTotal).comp measurable_neg
  have hNM := measurable_complexMGF (μ := boseNoiseMeasure) measurable_boseNoise
  have hReal := Complex.continuous_ofReal.measurable
  have hLog : Measurable (fun t : ℝ => jointPhiLog (t:ℂ)) :=
    Complex.measurable_log.comp (hGM.comp hReal)
  have hArg : Measurable (fun t : ℝ => -(z:ℂ)*(t:ℂ)) := by fun_prop
  exact (Complex.continuous_exp.measurable.comp (hLog.const_mul α)).mul (hNM.comp hArg)

theorem mellinFar_integrable {α h : ℂ} {z : ℝ} (hα : 0 < α.re) (hz : 0 ≤ z) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(-h-1)*jointLaplaceCarrier α z (t:ℂ)) (Ioi 1) := by
  let B := max (-h.re) 0
  have hh : -B ≤ h.re := by
    have h := le_max_left (-h.re) 0
    unfold B
    linarith only [h]
  have hMajor := (integrableOn_rpow_exp_neg_sqrt (q := B+α.re/2) (half_pos hα)).const_mul
    (mellinFarConstant α.re)
  have hPow : Measurable (fun t : ℝ => (t:ℂ)^(-h-1)) := by fun_prop
  apply hMajor.mono' (hPow.mul (measurable_jointLaplaceCarrier α z)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [mul_assoc, Pi.mul_apply] using mellinFar_norm_bound hz hα le_rfl hh (show (1:ℝ)≤t from ht.le)

end ACS12.NativeCells

end MellinFarIntegrability

section NegativeMomentMellin

namespace ACS12
open MeasureTheory Set Filter
open GammaDeficit (gamma_exp_integral integrable_gamma_exp)

theorem negativeMoment_eq_laplace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hPos : ∀ᵐ ω ∂μ, 0 < X ω) {r : ℝ} (hr : 0 < r)
    (hK : IntegrableOn (fun t => t^(r-1)*(∫ ω, Real.exp (-t*X ω) ∂μ)) (Ioi 0)) :
    Integrable (fun ω => X ω^(-r)) μ ∧
      (∫ ω, X ω^(-r) ∂μ) =
        (Real.Gamma r)⁻¹ * ∫ t : ℝ in Ioi 0, t^(r-1)*(∫ ω, Real.exp (-t*X ω) ∂μ) := by
  let ν := volume.restrict (Ioi (0:ℝ))
  let F (a : Ω × ℝ) := a.2^(r-1)*Real.exp (-a.2*X a.1)
  have hM : Measurable F := by unfold F; fun_prop
  have hColI (t : ℝ) (ht : 0 < t) : Integrable (fun ω => F (ω,t)) μ := by
    apply (integrable_const (μ := μ) (t^(r-1))).mono' (by unfold F; fun_prop)
    filter_upwards [hPos] with ω hω
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith only [ht,hω]))
  have hCol (t : ℝ) : (∫ ω, F (ω,t) ∂μ) = t^(r-1)*(∫ ω, Real.exp (-t*X ω) ∂μ) := by
    dsimp only [F]
    rw [integral_const_mul]
  have hFI : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hM.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hColI t ht
    · apply hK.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← hCol]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => (Real.norm_of_nonneg (by
        dsimp only [F]
        exact mul_nonneg (Real.rpow_nonneg (show 0 ≤ t from ht.le) _) (Real.exp_pos _).le)).symm
  have hRow : ∀ᵐ ω ∂μ, (∫ t, F (ω,t) ∂ν) = Real.Gamma r * X ω^(-r) := by
    filter_upwards [hPos] with ω hω
    dsimp only [F,ν]
    calc
      _ = ∫ t : ℝ in Ioi 0, t^(r-1)*Real.exp (-X ω*t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp only
        rw [show -t*X ω = -X ω*t by ring]
      _ = _ := gamma_exp_integral hr hω
  have hRowI := hFI.integral_prod_left
  have hPower : Integrable (fun ω => X ω^(-r)) μ := by
    have h := (hRowI.congr hRow).const_mul (Real.Gamma r)⁻¹
    apply h.congr
    exact Eventually.of_forall fun ω => by
      simp only [← mul_assoc,inv_mul_cancel₀ (Real.Gamma_pos_of_pos hr).ne',one_mul]
  refine ⟨hPower,?_⟩
  have hInt : Real.Gamma r * (∫ ω, X ω^(-r) ∂μ) =
      ∫ t : ℝ in Ioi 0, t^(r-1)*(∫ ω, Real.exp (-t*X ω) ∂μ) := by
    calc
      _ = ∫ ω, ∫ t, F (ω,t) ∂ν ∂μ := by rw [integral_congr_ae hRow,integral_const_mul]
      _ = ∫ a, F a ∂μ.prod ν := (integral_prod F hFI).symm
      _ = ∫ t, ∫ ω, F (ω,t) ∂μ ∂ν := integral_prod_symm F hFI
      _ = _ := by simp_rw [hCol]; rfl
  rw [← hInt,← mul_assoc,inv_mul_cancel₀ (Real.Gamma_pos_of_pos hr).ne',one_mul]

end ACS12

end NegativeMomentMellin

section JointAllNegativeMoments

namespace ACS12.NativeCells
open Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

theorem joint_negative_kernel_integrable {p z r : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t^(r-1)*nativeJointLaplaceValue p z t) (Ioi 0) := by
  let K (t : ℝ) := (t:ℂ)^((r:ℂ)-1)*jointLaplaceCarrier (p:ℂ) z (t:ℂ)
  have hM : Measurable K := by
    apply Measurable.mul (by fun_prop)
    exact measurable_jointLaplaceCarrier _ _
  have hNear : IntegrableOn K (Ioo 0 1) := by
    have hR : IntegrableOn (fun t : ℝ => t^(r-1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith only [hr])
    apply hR.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [K]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.one_re]
    have hC : ‖jointLaplaceCarrier (p:ℂ) z (t:ℂ)‖ ≤ 1 := by
      exact (jointLaplaceCarrier_norm_le hz ht.1).trans
        (Real.rpow_le_one (mellinPhi_pos ht.1).le (mellinPhi_le_one ht.1) hp.le)
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) hC
  have hFar : IntegrableOn K (Ioi 1) := by
    have h := mellinFar_integrable (α:=(p:ℂ)) (h:=(-r:ℂ)) hp hz
    have he : -(-r:ℂ)-1 = (r:ℂ)-1 := by ring
    simpa only [he] using h
  have hKC : IntegrableOn K (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1),integrableOn_union]
    exact ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (μ:=volume)).mpr hNear,hFar⟩
  have hPoint (t : ℝ) (ht : 0 < t) : K t = (t^(r-1)*nativeJointLaplaceValue p z t:ℝ) := by
    dsimp only [K]
    rw [jointLaplaceCarrier_real hp hz ht,
      show (r:ℂ)-1 = ((r-1:ℝ):ℂ) by push_cast; rfl,
      ←Complex.ofReal_cpow ht.le,←Complex.ofReal_mul]
  have hRe := hKC.re
  apply hRe.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (K t).re = _
  rw [hPoint t ht,Complex.ofReal_re]

theorem nativeJoint_all_negative_moments {p z r : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hr : 0 < r) :
    Integrable (fun s => nativeJointEnergy z s^(-r)) (nativeJointMeasure p) ∧
      (∫ s, nativeJointEnergy z s^(-r) ∂nativeJointMeasure p) =
        (Real.Gamma r)⁻¹*∫ t : ℝ in Ioi 0, t^(r-1)*nativeJointLaplaceValue p z t := by
  letI := nativeJoint_probability hp
  exact ACS12.negativeMoment_eq_laplace (measurable_nativeJointEnergy z)
    (nativeJointEnergy_ae_pos hp hz) hr (joint_negative_kernel_integrable hp hz hr)

end ACS12.NativeCells

end JointAllNegativeMoments
