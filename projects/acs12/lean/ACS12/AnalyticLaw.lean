import ACS12.Dispersion
import ACS12.Differentiation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Analyticity of the positive representation. -/

section BaseBoseEvenMoments

namespace ACS12.NativeCells

open MeasureTheory Set GammaMeasure CenteredCircle.AllN

theorem completeBose_natMoment {r : ℕ} (hr : 0 < r) {d : ℝ} (hd : 0 < d) :
    (∫ s : ℝ in Ioi 0, s ^ r / (Real.exp (d * s) - 1)) =
      (r.factorial : ℝ) * powerTail ((r : ℝ) + 1) 1 / d ^ (r + 1) := by
  let f (x : ℝ) := x ^ r * (Real.exp (-x) / (1 - Real.exp (-x)))
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      s ^ r / (Real.exp (d * s) - 1) = (d ^ r)⁻¹ * f (d * s) := by
    have hD := mul_pos hd (show 0 < s from hs)
    have hDen := (expHead_den_pos hD).ne'
    have hDen' := (expTail_den_pos hD).ne'
    unfold f
    rw [mul_pow,Real.exp_neg]
    field_simp [hd.ne',hDen',Real.exp_ne_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_const_mul,
    integral_comp_mul_left_Ioi f 0 hd,mul_zero,smul_eq_mul]
  have hE : (∫ s : ℝ in Ioi 0, f s) = (r.factorial : ℝ) * powerTail ((r : ℝ) + 1) 1 := by
    simpa only [f,Nat.cast_one,mul_one] using boseMoment_nat_integral hr (by decide : 0 < (1 : ℕ))
  rw [hE,pow_succ]
  field_simp [hd.ne']

end ACS12.NativeCells

end BaseBoseEvenMoments

section FullBoseSine

namespace ACS12.NativeCells
open MeasureTheory Set Filter GammaMeasure GammaDeficit
open CenteredCircle.AllN

theorem fullBoseSine_hasSum {d : ℝ} (hd : 0 < d) (v : ℝ) :
    HasSum (fun j : ℕ => v/((d*((j:ℝ)+1))^2+v^2))
      (∫ s : ℝ in Ioi 0, Real.sin (v*s)/(Real.exp (d*s)-1)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let c (j : ℕ) := d*((j:ℝ)+1)
  let F (j : ℕ) (s : ℝ) := Real.exp (-c j*s)*Real.sin (v*s)
  let G (j : ℕ) (s : ℝ) := |v| * (s*Real.exp (-s*c j))
  have hc (j : ℕ) : 0 < c j := by unfold c; positivity
  have hG (j : ℕ) : Integrable (G j) μ := by
    simpa only [G,μ,pow_one] using (expMoment_nat_integrable 1 (hc j)).const_mul |v|
  have hBound (j : ℕ) : ∀ᵐ s ∂μ, ‖F j s‖ ≤ G j s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    unfold F G
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := Real.abs_sin_le_abs (x := v*s)
    rw [abs_mul,abs_of_pos hs₀] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-c j*s)).le
    rw [show -s*c j = -c j*s by ring]
    nlinarith only [h']
  have hF (j : ℕ) : Integrable (F j) μ :=
    (hG j).mono' (by unfold F; fun_prop) (hBound j)
  have hIntG (j : ℕ) : (∫ s, G j s ∂μ) = |v|/(c j)^2 := by
    unfold G
    rw [integral_const_mul]
    have h := expMoment_nat_integral 1 (hc j)
    norm_num only [pow_one,Nat.factorial_one,Nat.cast_one,show (1:ℕ)+1=2 by decide] at h
    rw [h]
    ring
  have hS : Summable (fun j : ℕ => |v|/(c j)^2) := by
    have h := (powerTail_summable (by norm_num : (1:ℝ)<2) 1).mul_left (|v|/d^2)
    convert h using 1
    funext j
    unfold c
    rw [Real.rpow_neg (by positivity),Real.rpow_two]
    push_cast
    field_simp [hd.ne',show (1+(j:ℝ))≠0 by positivity,show ((j:ℝ)+1)≠0 by positivity]
    ring
  have hNorm : Summable (fun j => ∫ s, ‖F j s‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => by rw [← hIntG]; exact integral_mono_ae (hF j).norm (hG j) (hBound j)) hS
  have h := hasSum_integral_of_summable_integral_norm hF hNorm
  have hValue (j : ℕ) : (∫ s, F j s ∂μ) = v/((c j)^2+v^2) :=
    exp_sine_integral (hc j) v
  simp_rw [hValue] at h
  have hPoint (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      (∑' j, F j s) = Real.sin (v*s)/(Real.exp (d*s)-1) := by
    have hs₀ : 0 < s := hs
    have hExp := (exponential_samples_hasSum (d*s) 1 1 (mul_pos hd hs₀) zero_lt_one).mul_right
      (Real.sin (v*s))
    have hTerm (j : ℕ) :
        Real.exp (-(d*s)*(1+(j:ℝ)*1))*Real.sin (v*s) = F j s := by
      unfold F c
      congr 2
      ring
    simp_rw [hTerm] at hExp
    rw [hExp.tsum_eq,mul_one,Real.exp_neg]
    field_simp [(Real.exp_ne_zero (d*s)),
      (expTail_den_pos (mul_pos hd hs₀)).ne',
      show 1-(Real.exp (d*s))⁻¹≠0 by
        intro he
        have hE := expTail_den_pos (mul_pos hd hs₀)
        field_simp [Real.exp_ne_zero (d*s)] at he
        linarith]
  change HasSum (fun x => v/((c x)^2+v^2)) (∫ s : ℝ in Ioi 0, ∑' j, F j s) at h
  have hEq : (∫ s : ℝ in Ioi 0, ∑' j, F j s) =
      ∫ s : ℝ in Ioi 0, Real.sin (v*s)/(Real.exp (d*s)-1) :=
    setIntegral_congr_fun measurableSet_Ioi hPoint
  rw [hEq] at h
  simpa only [c] using h

end ACS12.NativeCells

end FullBoseSine

section BetaIntegralInitialRange

namespace ACS12.NativeCells
open MeasureTheory Set Filter GammaMeasure GammaDeficit
open CenteredCircle.AllN

theorem ordinaryBeta_bose_sine {p N : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hN : 0 < N) :
    boseRow p N = (4*nativeGammaScale p/sineScale p) *
      ∫ v : ℝ in Ioi 0, sinhProfile p v *
        ∫ s : ℝ in Ioi 0, Real.sin (v*s)/(Real.exp ((2*Real.pi/N)*s)-1) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let d := 2*Real.pi/N
  let F (a : ℝ × ℝ) := sinhProfile p a.2 * (Real.sin (a.1*a.2)/(Real.exp (d*a.1)-1))
  let G (s : ℝ) := s/(Real.exp (d*s)-1)
  let H (v : ℝ) := v*sinhProfile p v
  have hd : 0 < d := by unfold d; positivity
  have hG : Integrable G μ := by
    apply Integrable.of_integral_ne_zero
    change (∫ s : ℝ in Ioi 0, s/(Real.exp (d*s)-1)) ≠ 0
    have h := completeBose_natMoment (r := 1) (by decide) hd
    norm_num only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul,one_add_one_eq_two] at h
    rw [h]
    exact (div_pos (powerTail_pos (by norm_num : (1:ℝ)<2) (by decide)) (pow_pos hd 2)).ne'
  have hH : Integrable H μ := sinhProfile_moment_one_integrable hp (by linarith : p<2)
  have hM : Measurable F := by unfold F sinhProfile; fun_prop
  have hS : ∀ᵐ a : ℝ × ℝ ∂μ.prod μ, 0 < a.1 ∧ 0 < a.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  have hFI : Integrable F (μ.prod μ) := by
    apply (hG.mul_prod hH).mono' hM.aestronglyMeasurable
    filter_upwards [hS] with a ha
    have hDen := expTail_den_pos (mul_pos hd ha.1)
    have hProfile : 0 ≤ sinhProfile p a.2 := by
      unfold sinhProfile
      exact Real.rpow_nonneg (mul_nonneg (by norm_num)
        (Real.sinh_pos_iff.mpr (half_pos ha.2)).le) _
    unfold F G H
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hProfile,abs_div,abs_of_pos hDen]
    have hSin := Real.abs_sin_le_abs (x := a.1*a.2)
    rw [abs_mul,abs_of_pos ha.1,abs_of_pos ha.2] at hSin
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSin hDen.le) hProfile
    convert h using 1; ring
  have hRow (s : ℝ) : (∫ v, F (s,v) ∂μ) =
      sineScale p*normalizedImage p s/(Real.exp (d*s)-1) := by
    have hE : (fun v => F (s,v)) =
        (fun v => (sinhProfile p v*Real.sin (s*v))/(Real.exp (d*s)-1)) := by
      funext v
      unfold F
      ring
    rw [hE,integral_div,sinhProfile_sine hp hp₁]
    rfl
  have hRaw (s : ℝ) :
      2*gammaDensity p s*(2*Real.sinh (Real.pi*s)/(Real.exp (2*Real.pi*s/N)-1)) =
        (4*nativeGammaScale p/sineScale p)*(∫ v, F (s,v) ∂μ) := by
    rw [hRow]
    unfold normalizedImage gammaDensity nativeGammaScale
    have hArg : 2*Real.pi*s/N = d*s := by unfold d; ring
    rw [hArg]
    field_simp [(sineScale_pos hp hp₁).ne',(Real.Gamma_pos_of_pos hp).ne',Real.pi_ne_zero]
    ring
  have hCol (v : ℝ) : (∫ s, F (s,v) ∂μ) =
      sinhProfile p v * ∫ s : ℝ in Ioi 0, Real.sin (v*s)/(Real.exp (d*s)-1) := by
    dsimp only [F]
    rw [integral_const_mul]
    refine congrArg (fun z : ℝ => sinhProfile p v * z) ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only
    rw [mul_comm s v]
  calc
    _ = (4*nativeGammaScale p/sineScale p)*(∫ s, ∫ v, F (s,v) ∂μ ∂μ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun s _ => hRaw s)
    _ = (4*nativeGammaScale p/sineScale p)*(∫ v, ∫ s, F (s,v) ∂μ ∂μ) := by
      rw [integral_integral_swap hFI]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      exact hCol v

end ACS12.NativeCells

end BetaIntegralInitialRange

section NativeBoseNoiseSine

namespace ACS12.NativeCells
open MeasureTheory Set GammaMeasure

theorem boseNoise_laplace_eq_fullSine {N v : ℝ} (hN : 0 < N) (hv : 0 < v) :
    (∫ s, Real.exp (-(N^2*v^2)*boseNoise s) ∂boseNoiseMeasure) =
      (24/(N^2*v)) * ∫ s : ℝ in Ioi 0,
        Real.sin (v*s)/(Real.exp ((2*Real.pi/N)*s)-1) := by
  rw [boseNoise_laplace (by positivity : 0 ≤ N^2*v^2)]
  have hS := fullBoseSine_hasSum (d := 2*Real.pi/N) (by positivity) v
  have hZ : powerTail 2 1 = Real.pi^2/6 := by
    simpa only [pureZ,one_mul,show (1:ℝ)+1=2 by norm_num] using pureZ_one_eq
  have hTerm (k : ℕ) :
      nativeZetaWeight 2 k/(1+(N^2*v^2)/GammaMixture.gammaRate k) =
        (24/(N^2*v)) * (v/(((2*Real.pi/N)*((k:ℝ)+1))^2+v^2)) := by
    unfold nativeZetaWeight GammaMixture.gammaRate
    rw [hZ,Real.rpow_neg (by positivity),Real.rpow_two]
    have hK : 0 < 1+(k:ℝ) := by positivity
    have hD : 0 < ((2*Real.pi/N)*((k:ℝ)+1))^2+v^2 := by positivity
    field_simp [hN.ne',hv.ne',Real.pi_ne_zero,hK.ne',
      show (k:ℝ)+1 ≠ 0 by positivity,hD.ne']
    ring
  simp_rw [hTerm]
  rw [tsum_mul_left,hS.tsum_eq]

end ACS12.NativeCells

end NativeBoseNoiseSine

section NativeJointNegativeMoment

namespace ACS12.NativeCells
open MeasureTheory Set Filter GammaDeficit

theorem nativeJoint_negative_moment {p N : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hN : 0 < N) :
    Integrable (fun s => nativeJointEnergy (N^2) s^((p-2)/2)) (nativeJointMeasure p) ∧
      (∫ s, nativeJointEnergy (N^2) s^((p-2)/2) ∂nativeJointMeasure p) =
        (Real.Gamma (1-p/2))⁻¹ * ∫ t : ℝ in Ioi 0, nativeJointNegativeKernel p N t := by
  letI := nativeJoint_probability hp
  have hR : 0 < 1-p/2 := by linarith only [hp₂]
  have hExp : 1-p/2-1 = -p/2 := by ring
  have hPow : -(1-p/2) = (p-2)/2 := by ring
  have hK : IntegrableOn
      (fun t => t^(1-p/2-1)*(∫ s, Real.exp (-t*nativeJointEnergy (N^2) s) ∂nativeJointMeasure p))
      (Ioi 0) := by
    have h0 := nativeJointNegativeKernel_integrable hp hp₂ hN
    unfold nativeJointNegativeKernel nativeJointLaplaceValue at h0
    simpa only [hExp] using h0
  have h := negativeMoment_eq_laplace (measurable_nativeJointEnergy (N^2))
    (nativeJointEnergy_ae_pos hp (sq_nonneg N)) hR hK
  simpa only [hPow,hExp,nativeJointNegativeKernel,nativeJointLaplaceValue] using h

theorem nativeJointNegativeKernel_integral {p N : ℝ} (hp : 0 < p) (hN : 0 < N) :
    (∫ t : ℝ in Ioi 0, nativeJointNegativeKernel p N t) =
      2 * ∫ v : ℝ in Ioi 0, (v*sinhProfile p v) *
        ∫ s, Real.exp (-(v^2*N^2)*boseNoise s) ∂boseNoiseMeasure := by
  rw [integral_positiveSquare,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv₀ : 0 < v := hv
  dsimp only
  have h := jointNegativeKernel_square hp hN hv₀
  rw [abs_of_pos (mul_pos zero_lt_two hv₀)] at h
  simpa only [mul_assoc] using h

end ACS12.NativeCells

end NativeJointNegativeMoment

section RealBetaCore

namespace ACS12.GammaDeficit
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

noncomputable def betaKernel (a b x : ℝ) : ℝ := x ^ (a - 1) * (1 - x) ^ (b - 1)

noncomputable def betaReal (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

theorem betaReal_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in Ioo 0 1, betaKernel a b x) = betaReal a b := by
  apply Complex.ofReal_inj.mp
  have h : (∫ x : ℝ in Ioo 0 1, (betaKernel a b x : ℂ)) = Complex.betaIntegral a b := by
    rw [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx₀ : 0 < x := hx.1
    have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
    simp only [betaKernel]
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hx₀.le,Complex.ofReal_cpow hx₁.le,
      Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_one]
  calc
    Complex.ofReal (∫ x : ℝ in Ioo 0 1, betaKernel a b x) =
        (∫ x : ℝ in Ioo 0 1, (betaKernel a b x : ℂ)) := (integral_ofReal (𝕜 := ℂ)).symm
    _ = _ := by
      rw [h,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa only [Complex.ofReal_re] using ha)
        (by simpa only [Complex.ofReal_re] using hb),← Complex.ofReal_add,Complex.Gamma_ofReal,
        Complex.Gamma_ofReal,Complex.Gamma_ofReal]
      unfold betaReal
      push_cast
      rfl

end ACS12.GammaDeficit

end RealBetaCore

section OrdinaryGammaOrder

namespace ACS12
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem ordinaryBeta_norm_le {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖Complex.betaIntegral u v‖ ≤ GammaDeficit.betaReal u.re v.re := by
  rw [← GammaDeficit.betaReal_eq_integral hu hv]
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ x : ℝ in Ioo 0 1, ‖(x:ℂ)^(u-1)*(1-(x:ℂ))^(v-1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change ‖(x:ℂ)^(u-1)*(1-(x:ℂ))^(v-1)‖ = GammaDeficit.betaKernel u.re v.re x
      rw [norm_mul,show (1:ℂ)-(x:ℂ) = ((1-x:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
      simp only [Complex.sub_re,Complex.one_re,GammaDeficit.betaKernel]

theorem normalizedGammaModulus_le_of_lt {s t ξ : ℝ} (hs : 0 < s) (hst : s < t) :
    ‖Complex.Gamma ((s:ℂ)+(ξ:ℂ)*Complex.I)‖/Real.Gamma s ≤
      ‖Complex.Gamma ((t:ℂ)+(ξ:ℂ)*Complex.I)‖/Real.Gamma t := by
  let u : ℂ := (s:ℂ)+(ξ:ℂ)*Complex.I
  let v : ℂ := ((t-s:ℝ):ℂ)
  have hReu : u.re = s := by simp [u,Complex.mul_re]
  have hRev : v.re = t-s := by simp [v]
  have hu : 0 < u.re := by rwa [hReu]
  have hv : 0 < v.re := by rw [hRev]; exact sub_pos.mpr hst
  have ht : 0 < t := hs.trans hst
  have hGs := Real.Gamma_pos_of_pos hs
  have hGt := Real.Gamma_pos_of_pos ht
  have hGv := Real.Gamma_pos_of_pos (sub_pos.mpr hst)
  have hSum : u+v = (t:ℂ)+(ξ:ℂ)*Complex.I := by
    dsimp only [u,v]
    push_cast
    ring
  have hNormV : ‖Complex.Gamma v‖ = Real.Gamma (t-s) := by
    dsimp only [v]
    rw [Complex.Gamma_ofReal,Complex.norm_real,Real.norm_of_nonneg hGv.le]
  have hNorm := congrArg norm (Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv)
  rw [norm_mul,norm_mul,hSum,hNormV] at hNorm
  have hBeta := ordinaryBeta_norm_le hu hv
  unfold GammaDeficit.betaReal at hBeta
  rw [hReu,hRev,show s+(t-s) = t by ring] at hBeta
  have hScaled := mul_le_mul_of_nonneg_left hBeta
    (norm_nonneg (Complex.Gamma ((t:ℂ)+(ξ:ℂ)*Complex.I)))
  rw [← hNorm] at hScaled
  have hId : ‖Complex.Gamma ((t:ℂ)+(ξ:ℂ)*Complex.I)‖*
      (Real.Gamma s*Real.Gamma (t-s)/Real.Gamma t) =
      ‖Complex.Gamma ((t:ℂ)+(ξ:ℂ)*Complex.I)‖*Real.Gamma s*Real.Gamma (t-s)/Real.Gamma t := by ring
  rw [hId] at hScaled
  have hWeightedBound := (le_div_iff₀ hGt).mp hScaled
  have hCancel : (‖Complex.Gamma u‖*Real.Gamma t)*Real.Gamma (t-s) ≤
      (‖Complex.Gamma ((t:ℂ)+(ξ:ℂ)*Complex.I)‖*Real.Gamma s)*Real.Gamma (t-s) := by
    nlinarith only [hWeightedBound]
  have h := (mul_le_mul_iff_of_pos_right hGv).mp hCancel
  exact (div_le_div_iff₀ hGs hGt).mpr h

theorem normalizedGammaModulus_mono {s t ξ : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖Complex.Gamma ((s:ℂ)+(ξ:ℂ)*Complex.I)‖/Real.Gamma s ≤
      ‖Complex.Gamma ((t:ℂ)+(ξ:ℂ)*Complex.I)‖/Real.Gamma t := by
  rcases hst.eq_or_lt with h | h
  · subst t
    exact le_rfl
  · exact normalizedGammaModulus_le_of_lt hs h

end ACS12

end OrdinaryGammaOrder

section JointIntegralInitialRange

namespace ACS12.NativeCells
open MeasureTheory Set GammaDeficit

theorem boseRow_joint_mellin_initial {p N : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hN : 0 < N) :
    boseRow p N = (N^2*nativeGammaScale p/(12*sineScale p)) *
      ∫ t : ℝ in Ioi 0, nativeJointNegativeKernel p N t := by
  rw [ordinaryBeta_bose_sine hp hp₁ hN,nativeJointNegativeKernel_integral hp hN]
  have hPoint (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) :
      sinhProfile p v * (∫ s : ℝ in Ioi 0,
          Real.sin (v*s)/(Real.exp ((2*Real.pi/N)*s)-1)) =
        (N^2/24)*((v*sinhProfile p v) *
          ∫ s, Real.exp (-(v^2*N^2)*boseNoise s) ∂boseNoiseMeasure) := by
    have hv₀ : 0 < v := hv
    have h := boseNoise_laplace_eq_fullSine hN hv₀
    rw [show N^2*v^2 = v^2*N^2 by ring] at h
    have hWeightedBound : (∫ s : ℝ in Ioi 0,
        Real.sin (v*s)/(Real.exp ((2*Real.pi/N)*s)-1)) =
        (N^2*v/24)*(∫ s, Real.exp (-(v^2*N^2)*boseNoise s) ∂boseNoiseMeasure) := by
      rw [h]
      have hCoeff : (N^2*v/24)*(24/(N^2*v)) = 1 := by
        field_simp [hN.ne',hv₀.ne']
      rw [← mul_assoc,hCoeff,one_mul]
    rw [hWeightedBound]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hPoint,integral_const_mul]
  field_simp [(sineScale_pos hp hp₁).ne']
  ring

theorem boseRow_joint_ordinary_initial {p N : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hN : 0 < N) :
    boseRow p N = N^2*nativeJointScale p *
      ∫ s, nativeJointEnergy (N^2) s^((p-2)/2) ∂nativeJointMeasure p := by
  have hMoment := (nativeJoint_negative_moment hp (by linarith : p<2) hN).2
  have hΓ := Real.Gamma_pos_of_pos (by linarith : 0<1-p/2)
  have hIntegral : (∫ t : ℝ in Ioi 0, nativeJointNegativeKernel p N t) =
      Real.Gamma (1-p/2)*(∫ s, nativeJointEnergy (N^2) s^((p-2)/2) ∂nativeJointMeasure p) := by
    rw [hMoment]
    rw [← mul_assoc,mul_inv_cancel₀ hΓ.ne',one_mul]
  rw [boseRow_joint_mellin_initial hp hp₁ hN,hIntegral]
  have hScale := nativeJoint_initial_scale hp hp₁
  convert congrArg (fun a : ℝ => N^2*a*
    (∫ s, nativeJointEnergy (N^2) s^((p-2)/2) ∂nativeJointMeasure p)) hScale using 1; ring

end ACS12.NativeCells

end JointIntegralInitialRange

section ComplexBoseCore

namespace ACS12.NativeCells
open MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

noncomputable def complexGammaPair (α : ℂ) (ξ : ℝ) : ℂ :=
  Complex.Gamma (α/2+(ξ:ℂ)*Complex.I)*Complex.Gamma (α/2-(ξ:ℂ)*Complex.I)

noncomputable def boseWeight (N ξ : ℝ) : ℝ :=
  Real.sinh (Real.pi*ξ)/(Real.exp (2*Real.pi*ξ/N)-1)

noncomputable def complexBoseKernel (N : ℝ) (α : ℂ) (ξ : ℝ) : ℂ :=
  complexGammaPair α ξ * (boseWeight N ξ:ℂ)

noncomputable def complexBoseCoefficient (α : ℂ) : ℂ :=
  (2:ℂ)^(α+1)/((Real.pi:ℂ)*Complex.Gamma α)

noncomputable def complexBoseRow (N : ℝ) (α : ℂ) : ℂ :=
  complexBoseCoefficient α * ∫ ξ : ℝ in Ioi 0, complexBoseKernel N α ξ

theorem complexGammaPair_real (p ξ : ℝ) :
    complexGammaPair (p:ℂ) ξ = (‖Complex.Gamma (GammaMeasure.gammaArgument (p/2) ξ)‖^2:ℝ) := by
  have hc : (p:ℂ)/2-(ξ:ℂ)*Complex.I =
      star ((p:ℂ)/2+(ξ:ℂ)*Complex.I) := by simp [Complex.conj_I,sub_eq_add_neg]
  unfold complexGammaPair
  rw [hc,Complex.star_def,Complex.Gamma_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [GammaMeasure.gammaArgument,Complex.ofReal_div]

theorem complexBoseRow_real (p N : ℝ) :
    complexBoseRow N (p:ℂ) = (boseRow p N:ℂ) := by
  have hCoeff : complexBoseCoefficient (p:ℂ) =
      (((2:ℝ)^(p+1)/(Real.pi*Real.Gamma p):ℝ):ℂ) := by
    unfold complexBoseCoefficient
    rw [show (p:ℂ)+1 = ((p+1:ℝ):ℂ) by push_cast; rfl,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow (by norm_num : (0:ℝ)≤2),
      Complex.Gamma_ofReal]
    push_cast
    rfl
  have hKernel : complexBoseKernel N (p:ℂ) =
      (fun ξ => ((‖Complex.Gamma (GammaMeasure.gammaArgument (p/2) ξ)‖^2*boseWeight N ξ:ℝ):ℂ)) := by
    funext ξ
    rw [complexBoseKernel,complexGammaPair_real]
    push_cast
    rfl
  unfold complexBoseRow
  rw [hCoeff,hKernel,integral_complex_ofReal,←Complex.ofReal_mul]
  congr 1
  rw [←integral_const_mul]
  unfold boseRow
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ξ _
  unfold GammaMeasure.gammaDensity GammaMeasure.gammaArgument boseWeight
  have hPow : (2:ℝ)^(p+1) = 4*(2:ℝ)^(p-1) := by
    rw [show p+1 = 2+(p-1) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [hPow]
  ring

theorem complexGammaPair_differentiableAt {α : ℂ} (hα : 0 < α.re) (ξ : ℝ) :
    DifferentiableAt ℂ (fun a => complexGammaPair a ξ) α := by
  have hArgPlus : DifferentiableAt ℂ (fun a : ℂ => a/2+(ξ:ℂ)*Complex.I) α := by fun_prop
  have hArgMinus : DifferentiableAt ℂ (fun a : ℂ => a/2-(ξ:ℂ)*Complex.I) α := by fun_prop
  have hAvoid (z : ℂ) (hz : 0 < z.re) (n : ℕ) : z ≠ -(n:ℂ) := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.neg_re,Complex.natCast_re] at hh
    linarith only [hz,hh,Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 < (α/2+(ξ:ℂ)*Complex.I).re := by simp; linarith only [hα]
  have hm : 0 < (α/2-(ξ:ℂ)*Complex.I).re := by simp; linarith only [hα]
  exact ((Complex.differentiableAt_Gamma _ (hAvoid _ hp)).comp α hArgPlus).mul
    ((Complex.differentiableAt_Gamma _ (hAvoid _ hm)).comp α hArgMinus)

theorem complexBoseKernel_differentiableAt {α : ℂ} (hα : 0 < α.re) (N ξ : ℝ) :
    DifferentiableAt ℂ (fun a => complexBoseKernel N a ξ) α :=
  (complexGammaPair_differentiableAt hα ξ).mul_const _

theorem complexBoseCoefficient_differentiableAt {α : ℂ} (hα : 0 < α.re) :
    DifferentiableAt ℂ complexBoseCoefficient α := by
  have hn : DifferentiableAt ℂ (fun a : ℂ => (2:ℂ)^(a+1)) α := by
    have he : (fun a : ℂ => (2:ℂ)^(a+1)) =
        (fun a => Complex.exp (Complex.log 2*(a+1))) := by
      funext a
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ)≠0)]
    rw [he]
    fun_prop
  have hAvoid (n : ℕ) : α ≠ -(n:ℂ) := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.neg_re,Complex.natCast_re] at hh
    linarith only [hα,hh,Nat.cast_nonneg (α:=ℝ) n]
  exact hn.div ((Complex.differentiableAt_Gamma _ hAvoid).const_mul _)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.Gamma_ne_zero_of_re_pos hα))

end ACS12.NativeCells

end ComplexBoseCore

section OrdinaryGammaPolynomial

namespace ACS12.GammaMeasure
set_option backward.isDefEq.respectTransparency false

theorem gammaArgument_norm_le (s t : ℝ) (hs : 0 ≤ s) :
    ‖gammaArgument s t‖ ≤ s + |t| := by
  calc
    _ ≤ ‖(s:ℂ)‖ + ‖(t:ℂ)*Complex.I‖ := norm_add_le _ _
    _ = s + |t| := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]

theorem gammaUnit_norm_even (t : ℝ) :
    ‖Complex.Gamma (gammaArgument 1 (-t))‖ = ‖Complex.Gamma (gammaArgument 1 t)‖ := by
  have h : gammaArgument 1 (-t) = star (gammaArgument 1 t) := by
    simp [gammaArgument,Complex.conj_I]
  rw [h,Complex.star_def,Complex.Gamma_conj]
  exact Complex.norm_conj _

theorem gammaUnit_norm_abs (t : ℝ) :
    ‖Complex.Gamma (gammaArgument 1 |t|)‖ = ‖Complex.Gamma (gammaArgument 1 t)‖ := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,gammaUnit_norm_even]

theorem gamma_integer_norm_le (k : ℕ) (t : ℝ) :
    ‖Complex.Gamma (gammaArgument (k+1:ℕ) t)‖ ≤
      Real.Gamma (k+1:ℕ) * (1+|t|)^k * ‖Complex.Gamma (gammaArgument 1 t)‖ := by
  induction k with
  | zero => simp [gammaArgument]
  | succ k ih =>
    have hk : 0 < (k+1:ℕ) := by omega
    have hkR : 0 < ((k+1:ℕ):ℝ) := by exact_mod_cast hk
    have hz : gammaArgument (k+1:ℕ) t ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp only [gammaArgument_re,Complex.zero_re] at hh
      linarith
    have harg : gammaArgument (k+1+1:ℕ) t = gammaArgument (k+1:ℕ) t + 1 := by
      simp only [gammaArgument,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_one]
      ring
    have hΓ : Real.Gamma (k+1+1:ℕ) = (k+1:ℕ)*Real.Gamma (k+1:ℕ) := by
      rw [show ((k+1+1:ℕ):ℝ) = (k+1:ℕ)+1 by push_cast; ring]
      exact Real.Gamma_add_one hkR.ne'
    have hn : ‖gammaArgument (k+1:ℕ) t‖ ≤ (k+1:ℕ)*(1+|t|) := by
      have h := gammaArgument_norm_le (k+1:ℕ) t hkR.le
      have hOne : (1:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast (by omega : 1 ≤ k+1)
      have habs := abs_nonneg t
      nlinarith
    rw [harg,Complex.Gamma_add_one _ hz,norm_mul,hΓ,pow_succ]
    calc
      _ ≤ ((k+1:ℕ)*(1+|t|)) *
          (Real.Gamma (k+1:ℕ)*(1+|t|)^k*‖Complex.Gamma (gammaArgument 1 t)‖) :=
        mul_le_mul hn ih (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem gamma_shape_integer_bound {s t : ℝ} (hs : 0 < s) (k : ℕ)
    (hsk : s ≤ (k+1:ℕ)) :
    ‖Complex.Gamma (gammaArgument s t)‖ ≤
      Real.Gamma s * (1+|t|)^k * ‖Complex.Gamma (gammaArgument 1 t)‖ := by
  have hG : 0 < Real.Gamma (k+1:ℕ) := Real.Gamma_pos_of_pos (by positivity)
  have hS := ACS12.normalizedGammaModulus_mono (ξ:=t) hs hsk
  change ‖Complex.Gamma (gammaArgument s t)‖/Real.Gamma s ≤
    ‖Complex.Gamma (gammaArgument (k+1:ℕ) t)‖/Real.Gamma (k+1:ℕ) at hS
  have hI : ‖Complex.Gamma (gammaArgument (k+1:ℕ) t)‖/Real.Gamma (k+1:ℕ) ≤
      (1+|t|)^k*‖Complex.Gamma (gammaArgument 1 t)‖ := by
    apply (div_le_iff₀ hG).mpr
    nlinarith only [gamma_integer_norm_le k t]
  have h := hS.trans hI
  have hp := (div_le_iff₀ (Real.Gamma_pos_of_pos hs)).mp h
  nlinarith only [hp]

end ACS12.GammaMeasure

end OrdinaryGammaPolynomial

section GammaUnitTail

namespace ACS12.GammaMeasure
set_option backward.isDefEq.respectTransparency false

noncomputable def gammaUnitTailConstant : ℝ :=
  1+2*Real.pi/(1-Real.exp (-(2*Real.pi)))

theorem gammaUnitTailConstant_pos : 0 < gammaUnitTailConstant := by
  have h : Real.exp (-(2*Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  unfold gammaUnitTailConstant
  exact add_pos zero_lt_one (div_pos (by positivity) (sub_pos.mpr h))

theorem gammaUnit_tail {u : ℝ} (hu : 1 ≤ u) :
    ‖Complex.Gamma (gammaArgument 1 u)‖ ≤
      gammaUnitTailConstant*u*Real.exp (-Real.pi*u/2) := by
  have hu₀ : 0 < u := by linarith
  let k := 1-Real.exp (-(2*Real.pi))
  have hk : 0 < k := by
    dsimp only [k]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hExp : Real.exp (-(2*Real.pi*u)) ≤ Real.exp (-(2*Real.pi)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hS : k*Real.exp (Real.pi*u)/2 ≤ Real.sinh (Real.pi*u) := by
    rw [Real.sinh_eq]
    have he : Real.exp (-(Real.pi*u)) =
        Real.exp (Real.pi*u)*Real.exp (-(2*Real.pi*u)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hExp (Real.exp_pos (Real.pi*u)).le
    dsimp only [k]
    nlinarith only [hh]
  have hLeft : 0 < k*Real.exp (Real.pi*u)/2 := by positivity
  have hSq : ‖Complex.Gamma (gammaArgument 1 u)‖^2 ≤
      (2*Real.pi/k)*u*Real.exp (-(Real.pi*u)) := by
    rw [gammaUnit_norm_sq hu₀]
    calc
      _ ≤ Real.pi*u/(k*Real.exp (Real.pi*u)/2) :=
        div_le_div_of_nonneg_left (by positivity) hLeft hS
      _ = _ := by
        rw [Real.exp_neg]
        field_simp [hk.ne',Real.exp_ne_zero]
  have hC : gammaUnitTailConstant = 1+2*Real.pi/k := rfl
  have hCoeff : (2*Real.pi/k)*u ≤ (gammaUnitTailConstant*u)^2 := by
    have hb : 0 ≤ 2*Real.pi/k := by positivity
    rw [hC]
    nlinarith [sq_nonneg (2*Real.pi/k),sq_nonneg (u-1),
      mul_nonneg hb (sub_nonneg.mpr hu)]
  have hTarget : (gammaUnitTailConstant*u*Real.exp (-Real.pi*u/2))^2 =
      (gammaUnitTailConstant*u)^2*Real.exp (-(Real.pi*u)) := by
    rw [mul_pow,←Real.exp_nat_mul]
    congr 2
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg gammaUnitTailConstant_pos.le hu₀.le) (Real.exp_pos _).le)).mp
  rw [hTarget]
  exact hSq.trans (mul_le_mul_of_nonneg_right hCoeff (Real.exp_pos _).le)

end ACS12.GammaMeasure

end GammaUnitTail

section OrdinaryGammaTail

namespace ACS12.GammaMeasure
open Set
set_option backward.isDefEq.respectTransparency false

theorem gamma_shape_tail {s t : ℝ} (hs : 0 < s) (k : ℕ) (hsk : s ≤ (k+1:ℕ))
    (ht : 1 ≤ |t|) :
    ‖Complex.Gamma (gammaArgument s t)‖ ≤
      (Real.Gamma s*gammaUnitTailConstant)*(1+|t|)^(k+1)*Real.exp (-Real.pi*|t|/2) := by
  have hU := gammaUnit_tail ht
  rw [gammaUnit_norm_abs] at hU
  have hBound := (gamma_shape_integer_bound hs k hsk).trans
    (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ Real.Gamma s*(1+|t|)^k))
  have hAbs : |t| ≤ 1+|t| := by linarith
  calc
    _ ≤ Real.Gamma s*(1+|t|)^k*(gammaUnitTailConstant*|t| *Real.exp (-Real.pi*|t|/2)) := hBound
    _ ≤ Real.Gamma s*(1+|t|)^k*(gammaUnitTailConstant*(1+|t|)*Real.exp (-Real.pi*|t|/2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAbs gammaUnitTailConstant_pos.le)
          (Real.exp_pos _).le) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem gamma_compact_shape_tail {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∃ k : ℕ, ∀ s ∈ Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma (gammaArgument s t)‖ ≤ C*(1+|t|)^k*Real.exp (-Real.pi*|t|/2) := by
  have hCont : ContinuousOn Real.Gamma (Icc a b) := by
    intro x hx
    exact (Real.differentiableOn_Gamma_Ioi x (ha.trans_le hx.1)).continuousWithinAt.mono
      (fun y hy => ha.trans_le hy.1)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  obtain ⟨k,hk⟩ := exists_nat_gt b
  refine ⟨(max B 1)*gammaUnitTailConstant, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
    gammaUnitTailConstant_pos,k+1,?_⟩
  intro s hs t ht
  have hs₀ : 0 < s := ha.trans_le hs.1
  have hSk : s ≤ (k+1:ℕ) := by
    have hk' : b < (k:ℝ) := hk
    push_cast
    linarith only [hs.2,hk']
  have hG : Real.Gamma s ≤ max B 1 :=
    (le_abs_self _).trans ((hB s hs).trans (le_max_left B 1))
  exact (gamma_shape_tail hs₀ k hSk ht).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG gammaUnitTailConstant_pos.le) (by positivity))
      (Real.exp_pos _).le)

end ACS12.GammaMeasure

end OrdinaryGammaTail

section GammaShiftedPairTail

namespace ACS12.GammaMeasure
open Set
set_option backward.isDefEq.respectTransparency false

theorem gamma_pair_compact_tail {a b T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    ∃ C > 0, ∃ k : ℕ, ∀ s ∈ Icc a b, ∀ v : ℝ, |v| ≤ T →
      ∀ ξ : ℝ, T+1 ≤ ξ →
      ‖Complex.Gamma (gammaArgument s (v+ξ)) * Complex.Gamma (gammaArgument s (v-ξ))‖ ≤
        C*(1+ξ)^k*Real.exp (-Real.pi*ξ) := by
  obtain ⟨B,hB,k,hTail⟩ := gamma_compact_shape_tail (b:=b) ha
  refine ⟨B^2*(1+T)^(2*k),by positivity,2*k,?_⟩
  intro s hs v hv ξ hξ
  have hv₂ : v ≤ T := (le_abs_self v).trans hv
  have hv₁' : -T ≤ v := by have h := (abs_le.mp hv).1; exact h
  have hξ₀ : 0 ≤ ξ := by linarith
  have hp : 1 ≤ v+ξ := by linarith only [hv₁',hξ]
  have hm : v-ξ ≤ -1 := by linarith only [hv₂,hξ]
  have habsPlus : |v+ξ| = v+ξ := abs_of_nonneg (by linarith only [hp])
  have habsMinus : |v-ξ| = ξ-v := by rw [abs_of_nonpos (by linarith only [hm])]; ring
  have hOne : 0 ≤ 1+ξ := by positivity
  have hPow (w : ℝ) (hw : w ≤ ξ+T) (hw₀ : 0 ≤ 1+w) :
      (1+w)^k ≤ ((1+T)*(1+ξ))^k := by
    apply pow_le_pow_left₀ hw₀
    nlinarith [mul_nonneg hT hξ₀]
  have hP := hPow (v+ξ) (by linarith only [hv₂]) (by linarith only [hp])
  have hM := hPow (ξ-v) (by linarith only [hv₁']) (by linarith only [hm])
  have hPlus := hTail s hs (v+ξ) (by rwa [habsPlus])
  have hMinus := hTail s hs (v-ξ) (by rw [habsMinus]; linarith only [hm])
  rw [habsPlus] at hPlus
  rw [habsMinus] at hMinus
  rw [norm_mul]
  calc
    _ ≤ (B*((1+T)*(1+ξ))^k*Real.exp (-Real.pi*(v+ξ)/2)) *
        (B*((1+T)*(1+ξ))^k*Real.exp (-Real.pi*(ξ-v)/2)) :=
      mul_le_mul (hPlus.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP hB.le) (Real.exp_pos _).le))
        (hMinus.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM hB.le) (Real.exp_pos _).le))
        (norm_nonneg _) (by positivity)
    _ = _ := by
      have he : Real.exp (-Real.pi*(v+ξ)/2)*Real.exp (-Real.pi*(ξ-v)/2) =
          Real.exp (-Real.pi*ξ) := by
        rw [←Real.exp_add]
        congr 1
        ring
      calc
        _ = B^2*(((1+T)*(1+ξ))^k)^2*
          (Real.exp (-Real.pi*(v+ξ)/2)*Real.exp (-Real.pi*(ξ-v)/2)) := by ring
        _ = _ := by rw [he,←pow_mul,mul_pow]; ring

end ACS12.GammaMeasure

end GammaShiftedPairTail

section GammaPositiveNorm

namespace ACS12.GammaMeasure
open Set MeasureTheory

theorem norm_Gamma_le_realGamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  calc
    _ ≤ ∫ x : ℝ in Ioi 0, ‖(Real.exp (-x):ℂ)*(x:ℂ)^(z-1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp

theorem realGamma_compact_bound {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ s ∈ Icc a b, Real.Gamma s ≤ C := by
  have hCont : ContinuousOn Real.Gamma (Icc a b) := by
    intro x hx
    exact (Real.differentiableOn_Gamma_Ioi x (ha.trans_le hx.1)).continuousWithinAt.mono
      (fun y hy => ha.trans_le hy.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  exact ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right C 1),fun s hs =>
    (le_abs_self _).trans ((hC s hs).trans (le_max_left C 1))⟩

end ACS12.GammaMeasure

end GammaPositiveNorm

section ComplexGammaPairBounds

namespace ACS12.NativeCells
open Set
set_option backward.isDefEq.respectTransparency false

theorem complexGammaPair_eq_arguments (α : ℂ) (ξ : ℝ) :
    complexGammaPair α ξ =
      Complex.Gamma (GammaMeasure.gammaArgument (α.re/2) (α.im/2+ξ)) *
        Complex.Gamma (GammaMeasure.gammaArgument (α.re/2) (α.im/2-ξ)) := by
  unfold complexGammaPair
  congr 2 <;> apply Complex.ext <;> simp [GammaMeasure.gammaArgument]

theorem complexGammaPair_norm_bound {α : ℂ} {a b B : ℝ} (ha : 0 < a)
    (hα : α.re/2 ∈ Icc a b) (hB : ∀ s ∈ Icc a b, Real.Gamma s ≤ B) (ξ : ℝ) :
    ‖complexGammaPair α ξ‖ ≤ B^2 := by
  have hPos : 0 < α.re/2 := ha.trans_le hα.1
  have hp : 0 < (α/2+(ξ:ℂ)*Complex.I).re := by simpa using hPos
  have hm : 0 < (α/2-(ξ:ℂ)*Complex.I).re := by simpa using hPos
  have hPlus := GammaMeasure.norm_Gamma_le_realGamma hp
  have hMinus := GammaMeasure.norm_Gamma_le_realGamma hm
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.div_ofNat_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,
    add_zero] at hPlus hMinus
  rw [complexGammaPair,norm_mul]
  have hB₀ : 0 ≤ B := (Real.Gamma_pos_of_pos hPos).le.trans (hB _ hα)
  simpa only [pow_two] using
    mul_le_mul (hPlus.trans (hB _ hα)) (hMinus.trans (hB _ hα)) (norm_nonneg _) hB₀

theorem complexGammaPair_rect_tail {a b T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    ∃ C > 0, ∃ k : ℕ, ∀ α : ℂ, α.re/2 ∈ Icc a b → |α.im/2| ≤ T →
      ∀ ξ : ℝ, T+1 ≤ ξ →
      ‖complexGammaPair α ξ‖ ≤ C*(1+ξ)^k*Real.exp (-Real.pi*ξ) := by
  obtain ⟨C,hC,k,h⟩ := GammaMeasure.gamma_pair_compact_tail (b:=b) ha hT
  refine ⟨C,hC,k,?_⟩
  intro α hα hIm ξ hξ
  rw [complexGammaPair_eq_arguments]
  exact h _ hα _ hIm ξ hξ

end ACS12.NativeCells

end ComplexGammaPairBounds

section BoseWeightBounds

namespace ACS12.NativeCells
set_option backward.isDefEq.respectTransparency false

theorem sinh_le_mul_exp {x : ℝ} (_hx : 0 ≤ x) : Real.sinh x ≤ x*Real.exp x := by
  rw [Real.sinh_eq]
  have h := Real.add_one_le_exp (-2*x)
  have he : Real.exp (-x) = Real.exp x*Real.exp (-2*x) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  nlinarith only [hh]

theorem bose_weight_origin_bound {d L ξ : ℝ} (hd : 0 < d) (hξ : 0 < ξ) (hξL : ξ ≤ L) :
    Real.sinh (Real.pi*ξ)/(Real.exp (d*ξ)-1) ≤ Real.pi*Real.exp (Real.pi*L)/d := by
  have hDen : 0 < Real.exp (d*ξ)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hd hξ))
  have hD : d*ξ ≤ Real.exp (d*ξ)-1 := by linarith only [Real.add_one_le_exp (d*ξ)]
  have hS : Real.sinh (Real.pi*ξ) ≤ Real.pi*ξ*Real.exp (Real.pi*L) := by
    exact (sinh_le_mul_exp (by positivity)).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξL Real.pi_pos.le)) (by positivity))
  apply (div_le_iff₀ hDen).mpr
  have h := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ Real.pi*Real.exp (Real.pi*L)/d by positivity)
  have hEq : (Real.pi*Real.exp (Real.pi*L)/d)*(d*ξ) =
      Real.pi*ξ*Real.exp (Real.pi*L) := by field_simp [hd.ne']
  rw [hEq] at h
  exact hS.trans h

theorem bose_weight_tail_bound {d L ξ : ℝ} (hd : 0 < d) (hL : 0 < L) (hξ : L ≤ ξ) :
    Real.sinh (Real.pi*ξ)/(Real.exp (d*ξ)-1) ≤
      (1-Real.exp (-d*L))⁻¹*Real.exp (Real.pi*ξ)*Real.exp (-d*ξ) := by
  have hξ₀ : 0 < ξ := hL.trans_le hξ
  have hk : 0 < 1-Real.exp (-d*L) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hd hL]))
  have hD : (1-Real.exp (-d*L))*Real.exp (d*ξ) ≤ Real.exp (d*ξ)-1 := by
    have hE : 1 ≤ Real.exp (-d*L)*Real.exp (d*ξ) := by
      rw [←Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      nlinarith only [hξ,hd]
    nlinarith only [hE]
  have hS : Real.sinh (Real.pi*ξ) ≤ Real.exp (Real.pi*ξ) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(Real.pi*ξ)),Real.exp_pos (Real.pi*ξ)]
  calc
    _ ≤ Real.exp (Real.pi*ξ)/((1-Real.exp (-d*L))*Real.exp (d*ξ)) :=
      div_le_div₀ (Real.exp_pos _).le hS (by positivity) hD
    _ = _ := by
      rw [show -d*ξ = -(d*ξ) by ring,Real.exp_neg]
      field_simp [hk.ne',Real.exp_ne_zero]

end ACS12.NativeCells

end BoseWeightBounds

section ComplexBoseBounds

namespace ACS12.NativeCells
open Set
set_option backward.isDefEq.respectTransparency false

theorem boseWeight_nonneg {N ξ : ℝ} (hN : 0 < N) (hξ : 0 < ξ) : 0 ≤ boseWeight N ξ := by
  unfold boseWeight
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).le

theorem complexBoseKernel_origin_bound {α : ℂ} {N ξ L B : ℝ} (hN : 0 < N)
    (hξ : 0 < ξ) (hξL : ξ ≤ L) (hB : 0 ≤ B) (hGamma : ‖complexGammaPair α ξ‖ ≤ B) :
    ‖complexBoseKernel N α ξ‖ ≤
      B*(Real.pi*Real.exp (Real.pi*L)/(2*Real.pi/N)) := by
  have hd : 0 < 2*Real.pi/N := by positivity
  have hWeight := bose_weight_origin_bound hd hξ hξL
  have hArg : 2*Real.pi*ξ/N = (2*Real.pi/N)*ξ := by ring
  rw [←hArg] at hWeight
  change boseWeight N ξ ≤ _ at hWeight
  rw [complexBoseKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (boseWeight_nonneg hN hξ)]
  exact mul_le_mul hGamma hWeight (boseWeight_nonneg hN hξ) hB

theorem complexBoseKernel_tail_bound {α : ℂ} {N ξ L C : ℝ} (k : ℕ) (hN : 0 < N)
    (hL : 0 < L) (hξ : L ≤ ξ) (hC : 0 ≤ C)
    (hGamma : ‖complexGammaPair α ξ‖ ≤ C*(1+ξ)^k*Real.exp (-Real.pi*ξ)) :
    ‖complexBoseKernel N α ξ‖ ≤
      (C*(1-Real.exp (-(2*Real.pi/N)*L))⁻¹)*(1+ξ)^k*Real.exp (-(2*Real.pi/N)*ξ) := by
  have hξ₀ : 0 < ξ := hL.trans_le hξ
  have hd : 0 < 2*Real.pi/N := by positivity
  have hk : 0 < 1-Real.exp (-(2*Real.pi/N)*L) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hd hL]))
  have hWeight := bose_weight_tail_bound hd hL hξ
  have hArg : 2*Real.pi*ξ/N = (2*Real.pi/N)*ξ := by ring
  rw [←hArg] at hWeight
  change boseWeight N ξ ≤ _ at hWeight
  rw [complexBoseKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (boseWeight_nonneg hN hξ₀)]
  calc
    _ ≤ (C*(1+ξ)^k*Real.exp (-Real.pi*ξ))*
        ((1-Real.exp (-(2*Real.pi/N)*L))⁻¹*Real.exp (Real.pi*ξ)*Real.exp (-(2*Real.pi/N)*ξ)) :=
      mul_le_mul hGamma hWeight (boseWeight_nonneg hN hξ₀) (by positivity)
    _ = _ := by
      have he : Real.exp (-Real.pi*ξ)*Real.exp (Real.pi*ξ) = 1 := by
        rw [←Real.exp_add]
        simp
      calc
        _ = (C*(1-Real.exp (-(2*Real.pi/N)*L))⁻¹)*(1+ξ)^k*
          (Real.exp (-Real.pi*ξ)*Real.exp (Real.pi*ξ))*Real.exp (-(2*Real.pi/N)*ξ) := by ring
        _ = _ := by rw [he,mul_one]

end ACS12.NativeCells

end ComplexBoseBounds

section BosePolynomialTail

namespace ACS12.NativeCells
open Set MeasureTheory

theorem integrableOn_bosePolynomialTail {d : ℝ} (hd : 0 < d) (k : ℕ) :
    IntegrableOn (fun ξ : ℝ => (1+ξ)^k*Real.exp (-d*ξ)) (Ioi 1) := by
  have hI : IntegrableOn (fun ξ : ℝ => ξ^k*Real.exp (-d*ξ)) (Ioi 0) := by
    have h := GammaDeficit.integrable_gamma_exp (a := (k:ℝ)+1) (by positivity) hd
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using h
  have hSub : Ioi (1:ℝ) ⊆ Ioi (0:ℝ) := by
    intro ξ hξ
    change 0 < ξ
    exact zero_lt_one.trans hξ
  have hI' : IntegrableOn (fun ξ : ℝ => (2:ℝ)^k*(ξ^k*Real.exp (-d*ξ))) (Ioi 1) :=
    (hI.mono_set hSub).const_mul _
  apply hI'.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξ₀ : 0 ≤ ξ := (zero_lt_one.trans hξ).le
  rw [Real.norm_of_nonneg (by positivity)]
  have hPow : (1+ξ)^k ≤ (2*ξ)^k := by
    apply pow_le_pow_left₀ (by positivity)
    change 1 < ξ at hξ
    linarith only [hξ]
  rw [mul_pow] at hPow
  nlinarith [mul_le_mul_of_nonneg_right hPow (Real.exp_pos (-d*ξ)).le]

end ACS12.NativeCells

end BosePolynomialTail

section ComplexRowBounds

namespace ACS12.NativeCells
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem complexBose_rect_uniform_envelope {a b T N : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (hN : 0 < N) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioi 0) ∧
      ∀ α : ℂ, α.re/2 ∈ Icc a b → |α.im/2| ≤ T →
        ∀ ξ : ℝ, 0 < ξ → ‖complexBoseKernel N α ξ‖ ≤ G ξ := by
  obtain ⟨B,hB,hGamma⟩ := GammaMeasure.realGamma_compact_bound (b:=b) ha
  obtain ⟨C,hC,k,hTail⟩ := complexGammaPair_rect_tail (b:=b) ha hT
  let L := T+1
  let d := 2*Real.pi/N
  let A := B^2*(Real.pi*Real.exp (Real.pi*L)/d)
  let D := C*(1-Real.exp (-d*L))⁻¹
  let G (ξ : ℝ) := if ξ ≤ L then A else D*(1+ξ)^k*Real.exp (-d*ξ)
  have hL : 0 < L := by dsimp only [L]; linarith only [hT]
  have hL₁ : 1 ≤ L := by dsimp only [L]; linarith only [hT]
  have hd : 0 < d := by dsimp only [d]; positivity
  have hNear : IntegrableOn G (Ioc 0 L) := by
    have hI : IntegrableOn (fun _ : ℝ => A) (Ioc 0 L) := integrableOn_const (by simp)
    apply hI.congr_fun _ measurableSet_Ioc
    intro ξ hξ
    dsimp only [G]
    rw [if_pos hξ.2]
  have hFar : IntegrableOn G (Ioi L) := by
    have hSub : Ioi L ⊆ Ioi (1:ℝ) := by
      intro ξ hξ
      exact hL₁.trans_lt hξ
    have hI : IntegrableOn (fun ξ : ℝ => D*((1+ξ)^k*Real.exp (-d*ξ))) (Ioi L) :=
      ((integrableOn_bosePolynomialTail hd k).mono_set hSub).const_mul D
    apply hI.congr_fun _ measurableSet_Ioi
    intro ξ hξ
    dsimp only [G]
    rw [if_neg (not_le.mpr hξ)]
    ring
  have hG : IntegrableOn G (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi hL.le,integrableOn_union]
    exact ⟨hNear,hFar⟩
  refine ⟨G,hG,?_⟩
  intro α hα hIm ξ hξ
  by_cases hξL : ξ ≤ L
  · dsimp only [G]
    rw [if_pos hξL]
    exact complexBoseKernel_origin_bound hN hξ hξL (sq_nonneg B)
      (complexGammaPair_norm_bound ha hα hGamma ξ)
  · dsimp only [G]
    rw [if_neg hξL]
    simpa only [D,d,mul_assoc] using
      complexBoseKernel_tail_bound k hN hL (le_of_not_ge hξL) hC.le
        (hTail α hα hIm ξ (le_of_not_ge hξL))

end ACS12.NativeCells

end ComplexRowBounds

section ComplexBoseMeasurable

namespace ACS12.NativeCells
open Set MeasureTheory

theorem measurable_Gamma_vertical (z : ℂ) :
    Measurable (fun ξ : ℝ => Complex.Gamma (z+(ξ:ℂ)*Complex.I)) := by
  apply measurable_of_continuousOn_compl_singleton (-z.im)
  intro ξ hξ
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.comp (Complex.continuousAt_Gamma _ ?_) (by fun_prop)
  intro n he
  have hIm := congrArg Complex.im he
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero,
    Complex.neg_im,Complex.natCast_im,neg_zero] at hIm
  have hEq : ξ = -z.im := by linarith only [hIm]
  exact hξ (Set.mem_singleton_iff.mpr hEq)

theorem measurable_complexGammaPair (α : ℂ) : Measurable (complexGammaPair α) := by
  have hP := measurable_Gamma_vertical (α/2)
  have hM := hP.comp measurable_neg
  have hEq : (fun ξ : ℝ => Complex.Gamma (α/2+((-ξ:ℝ):ℂ)*Complex.I)) =
      (fun ξ : ℝ => Complex.Gamma (α/2-(ξ:ℂ)*Complex.I)) := by
    funext ξ
    congr 1
    push_cast
    ring
  change Measurable (fun ξ : ℝ => Complex.Gamma (α/2+((-ξ:ℝ):ℂ)*Complex.I)) at hM
  rw [hEq] at hM
  exact hP.mul hM

theorem measurable_boseWeight (N : ℝ) : Measurable (boseWeight N) := by
  unfold boseWeight
  fun_prop

theorem measurable_complexBoseKernel (N : ℝ) (α : ℂ) : Measurable (complexBoseKernel N α) :=
  (measurable_complexGammaPair α).mul (Complex.measurable_ofReal.comp (measurable_boseWeight N))

end ACS12.NativeCells

end ComplexBoseMeasurable

section ComplexBoseHolomorphy

namespace ACS12.NativeCells
open Set MeasureTheory Metric Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem complexBose_local_rectangle {α β : ℂ} (_hα : 0 < α.re)
    (hβ : β ∈ closedBall α (α.re/2)) :
    β.re/2 ∈ Icc (α.re/4) (3*α.re/4) ∧
      |β.im/2| ≤ (|α.im|+α.re/2)/2 := by
  have hNorm : ‖β-α‖ ≤ α.re/2 := by simpa only [dist_eq_norm] using mem_closedBall.mp hβ
  have hr := (Complex.abs_re_le_norm (β-α)).trans hNorm
  have hi := (Complex.abs_im_le_norm (β-α)).trans hNorm
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  constructor
  · constructor <;> linarith only [hr₁,hr₂]
  · apply abs_le.mpr
    constructor
    · linarith [neg_le_abs α.im]
    · linarith [le_abs_self α.im]

theorem complexBoseIntegral_differentiableAt {α : ℂ} {N : ℝ} (hα : 0 < α.re) (hN : 0 < N) :
    DifferentiableAt ℂ (fun a => ∫ ξ : ℝ in Ioi 0, complexBoseKernel N a ξ) α := by
  let T := (|α.im|+α.re/2)/2
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  obtain ⟨G,hG,hBound⟩ := complexBose_rect_uniform_envelope
    (a:=α.re/4) (b:=3*α.re/4) (T:=T) (by positivity) hT hN
  refine differentiableAt_integral_of_holomorphic_dominated (half_pos hα)
    (fun a => (measurable_complexBoseKernel N a).aestronglyMeasurable) hG ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
    intro a ha
    have hDom := (complexBose_local_rectangle hα ha).1.1
    have hPos : 0 < a.re := by linarith only [hDom,hα]
    exact complexBoseKernel_differentiableAt hPos N ξ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    intro a ha
    have hDom := complexBose_local_rectangle hα ha
    exact hBound a hDom.1 hDom.2 ξ hξ

theorem complexBoseRow_differentiableAt {α : ℂ} {N : ℝ} (hα : 0 < α.re) (hN : 0 < N) :
    DifferentiableAt ℂ (complexBoseRow N) α :=
  (complexBoseCoefficient_differentiableAt hα).mul (complexBoseIntegral_differentiableAt hα hN)

theorem complexBoseRow_analytic {α : ℂ} {N : ℝ} (hα : 0 < α.re) (hN : 0 < N) :
    AnalyticAt ℂ (complexBoseRow N) α := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hOpen : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hOpen.mem_nhds (show α ∈ {a : ℂ | 0 < a.re} from hα)] with a ha
  exact complexBoseRow_differentiableAt ha hN

end ACS12.NativeCells

end ComplexBoseHolomorphy

section JointDifferentiatedBoseLaw

namespace ACS12.NativeCells
open MeasureTheory Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

noncomputable def jointDifferentiatedScale (α : ℂ) : ℂ :=
  (4:ℂ)^(jointDifferentiatedExponent α)/(3*Complex.Gamma (α/2))

theorem jointDifferentiatedScale_differentiableAt {α : ℂ} (hα : 0 < α.re) :
    DifferentiableAt ℂ jointDifferentiatedScale α := by
  have hPos : 0 < (α/2).re := by simp; linarith only [hα]
  have hAvoid (n : ℕ) : α/2 ≠ -(n:ℂ) := by
    intro he
    have h := congrArg Complex.re he
    rw [Complex.neg_re,Complex.natCast_re] at h
    linarith only [h,hPos,Nat.cast_nonneg (α := ℝ) n]
  have hGamma := (Complex.differentiableAt_Gamma _ hAvoid).comp α
    (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a/2) α)
  have hNum : DifferentiableAt ℂ (fun a : ℂ => (4:ℂ)^(jointDifferentiatedExponent a)) α := by
    have hEq : (fun a : ℂ => (4:ℂ)^(jointDifferentiatedExponent a)) =
        (fun a => Complex.exp (Complex.log 4*jointDifferentiatedExponent a)) := by
      funext a
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (4:ℂ)≠0)]
    rw [hEq]
    unfold jointDifferentiatedExponent
    fun_prop
  exact hNum.div (hGamma.const_mul 3) (mul_ne_zero (by norm_num) (Complex.Gamma_ne_zero_of_re_pos hPos))

theorem jointDifferentiatedScale_analytic {α : ℂ} (hα : 0 < α.re) : AnalyticAt ℂ jointDifferentiatedScale α := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hOpen : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hOpen.mem_nhds (show α ∈ {a : ℂ | 0 < a.re} from hα)] with a ha
  exact jointDifferentiatedScale_differentiableAt ha

theorem jointDifferentiatedScale_real {p : ℝ} (_hp : 0 < p) :
    jointDifferentiatedScale (p:ℂ) = (nativeJointScale p:ℂ) := by
  have hExp : jointDifferentiatedExponent (p:ℂ) = (((p-2)/2:ℝ):ℂ) := by
    unfold jointDifferentiatedExponent
    push_cast
    rfl
  unfold jointDifferentiatedScale nativeJointScale
  rw [hExp,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0:ℝ)≤4)]
  have hArg : (p:ℂ)/2 = ((p/2:ℝ):ℂ) := by push_cast; rfl
  rw [hArg,Complex.Gamma_ofReal]
  push_cast
  rfl

noncomputable def jointDifferentiatedBoseModel (k : ℕ) (N : ℝ) (α : ℂ) : ℂ :=
  (N:ℂ)^2*jointDifferentiatedScale α*jointDifferentiatedMoment (N^2) k α

theorem jointDifferentiatedBoseModel_analytic {α : ℂ} (hα : 0 < α.re) (k : ℕ)
    (hStrip : (jointDifferentiatedExponent α).re < (k:ℝ)) (N : ℝ) :
    AnalyticAt ℂ (jointDifferentiatedBoseModel k N) α := by
  have hConst : AnalyticAt ℂ (fun _ : ℂ => (N:ℂ)^2) α := by fun_prop
  exact (hConst.mul (jointDifferentiatedScale_analytic hα)).mul
    (jointDifferentiatedMoment_analytic (sq_nonneg N) hα k hStrip)

theorem jointDifferentiatedBoseModel_initial {p N : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hN : 0 < N) (k : ℕ) : jointDifferentiatedBoseModel k N (p:ℂ) = (boseRow p N:ℂ) := by
  have hβ : (p-2)/2 < (k:ℝ) := by
    have hk := Nat.cast_nonneg (α:=ℝ) k
    linarith only [hp₁,hk]
  unfold jointDifferentiatedBoseModel
  rw [jointDifferentiatedScale_real hp,jointDifferentiatedMoment_real hp (sq_nonneg N) k hβ]
  have h := congrArg (fun x : ℝ => (x:ℂ)) (boseRow_joint_ordinary_initial hp hp₁ hN)
  push_cast at h
  exact h.symm

private theorem analytic_differentiated_strip_identity (k : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {a : ℂ | 0 < a.re ∧ (jointDifferentiatedExponent a).re < (k:ℝ)})
    (hg : AnalyticOnNhd ℂ g {a : ℂ | 0 < a.re ∧ (jointDifferentiatedExponent a).re < (k:ℝ)})
    (hInitialRange : ∀ p : ℝ, 0 < p → p < 1 → f (p:ℂ)=g (p:ℂ)) :
    EqOn f g {a : ℂ | 0 < a.re ∧ (jointDifferentiatedExponent a).re < (k:ℝ)} := by
  have hAccum : (1/2:ℂ) ∈ closure ({a : ℂ | f a = g a}\{(1/2:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε/2) (1/4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδε : δ ≤ ε/2 := min_le_left _ _
    have hδ₁ : δ ≤ 1/4 := min_le_right _ _
    let p := (1/2:ℝ)+δ
    have hp : 0 < p := by dsimp only [p]; linarith only [hδ]
    have hp₁ : p < 1 := by dsimp only [p]; linarith only [hδ₁]
    refine ⟨(p:ℂ),⟨hInitialRange p hp hp₁,?_⟩,?_⟩
    · intro he
      have he' : (p:ℂ) = (1/2:ℂ) := Set.mem_singleton_iff.mp he
      have hh := congrArg Complex.re he'
      simp only [Complex.ofReal_re,Complex.div_ofNat_re,Complex.one_re] at hh
      dsimp only [p] at hh
      linarith only [hh,hδ]
    · have he : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
      rw [he,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have hpδ : p-(1/2:ℝ) = δ := by dsimp only [p]; ring
      rw [abs_sub_comm,hpδ,abs_of_pos hδ]
      linarith only [hδε,hε]
  have hSet : {a : ℂ | 0 < a.re ∧ (jointDifferentiatedExponent a).re < (k:ℝ)} =
      {a : ℂ | 0 < a.re} ∩ {a : ℂ | a.re < 2*((k:ℝ)+1)} := by
    ext a
    simp only [mem_setOf_eq,mem_inter_iff,jointDifferentiatedExponent_re]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hConv : Convex ℝ {a : ℂ | 0 < a.re ∧ (jointDifferentiatedExponent a).re < (k:ℝ)} := by
    rw [hSet]
    exact (convex_halfSpace_re_gt (r:=0)).inter (convex_halfSpace_re_lt (r:=2*((k:ℝ)+1)))
  have hHalf : (1/2:ℂ) ∈ {a : ℂ | 0 < a.re ∧ (jointDifferentiatedExponent a).re < (k:ℝ)} := by
    simp only [mem_setOf_eq,jointDifferentiatedExponent_re]
    norm_num
    have hk := Nat.cast_nonneg (α:=ℝ) k
    linarith only [hk]
  exact hf.eqOn_of_preconnected_of_mem_closure hg hConv.isPreconnected hHalf hAccum

theorem complexBoseRow_eq_differentiatedModel {α : ℂ} {N : ℝ} (hα : 0 < α.re) (hN : 0 < N)
    (k : ℕ) (hStrip : (jointDifferentiatedExponent α).re < (k:ℝ)) :
    complexBoseRow N α = jointDifferentiatedBoseModel k N α := by
  apply analytic_differentiated_strip_identity k
    (fun a ha => complexBoseRow_analytic ha.1 hN)
    (fun a ha => jointDifferentiatedBoseModel_analytic ha.1 k ha.2 N)
    (fun p hp hp₁ => by rw [complexBoseRow_real,jointDifferentiatedBoseModel_initial hp hp₁ hN])
    ⟨hα,hStrip⟩

theorem boseRow_joint_differentiated {p N : ℝ} (hp : 0 < p) (hN : 0 < N) :
    boseRow p N = N^2*nativeJointScale p*
      ∫ ω, nativeJointEnergy (N^2) ω^((p-2)/2) ∂nativeJointMeasure p := by
  let k := Nat.ceil ((p-2)/2)+1
  have hβ : (p-2)/2 < (k:ℝ) := by
    have hCeil := Nat.le_ceil ((p-2)/2)
    dsimp [k]
    push_cast
    linarith only [hCeil]
  have hStrip : (jointDifferentiatedExponent (p:ℂ)).re < (k:ℝ) := by
    simpa only [jointDifferentiatedExponent_re,Complex.ofReal_re] using hβ
  have h := complexBoseRow_eq_differentiatedModel hp hN k hStrip
  rw [complexBoseRow_real] at h
  unfold jointDifferentiatedBoseModel at h
  rw [jointDifferentiatedScale_real hp,jointDifferentiatedMoment_real hp (sq_nonneg N) k hβ] at h
  apply Complex.ofReal_injective
  convert h using 1; push_cast; rfl

end ACS12.NativeCells

end JointDifferentiatedBoseLaw

section NativeJointBoseLaw

namespace ACS12.NativeCells
open MeasureTheory

theorem boseRow_joint_all {p N : ℝ} (hp : 0 < p) (hN : 0 < N) :
    boseRow p N = N^2*nativeJointScale p*
      ∫ s, nativeJointEnergy (N^2) s^((p-2)/2) ∂nativeJointMeasure p :=
  boseRow_joint_differentiated hp hN

end ACS12.NativeCells

end NativeJointBoseLaw
