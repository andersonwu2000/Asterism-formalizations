import ACS12.Dispersion
import ACS12.Differentiation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.NumberTheory.Bernoulli

/-! Weighted first and second moments of the tilted law. -/

section BoseBernoulliCoefficients

namespace ACS12.NativeCells
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

private theorem bernoulliSix : bernoulli' 6 = (1/42:ℚ) := by
  have h₅ : bernoulli' 5 = (0:ℚ) := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  rw [bernoulli'_def]
  norm_num [Nat.choose,Finset.sum_range_succ,bernoulli'_two,bernoulli'_four,h₅]

end ACS12.NativeCells

end BoseBernoulliCoefficients

section BoseNoiseMoments

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter
open GammaMeasure (powerTail)
set_option backward.isDefEq.respectTransparency false

noncomputable def scaledBoseNoise (s : BoseNoiseSample) : ℝ := 60*boseNoise s
noncomputable def scaledBoseMoment (k : ℕ) : ℝ :=
  ∫ s, (scaledBoseNoise s)^k ∂boseNoiseMeasure

theorem scaledBoseNoise_measurable : Measurable scaledBoseNoise :=
  measurable_boseNoise.const_mul 60

theorem scaledBoseNoise_ae_pos : ∀ᵐ s ∂boseNoiseMeasure, 0 < scaledBoseNoise s :=
  boseNoise_ae_pos.mono (fun _ hs => mul_pos (by norm_num) hs)

theorem scaledBoseNoise_pow_integrable (k : ℕ) :
    Integrable (fun s => (scaledBoseNoise s)^k) boseNoiseMeasure := by
  have h := (boseNoise_power_integrable (show (0:ℝ)≤(k:ℝ) by positivity)).const_mul ((60:ℝ)^k)
  simpa only [scaledBoseNoise,mul_pow,Real.rpow_natCast] using h

theorem scaledBoseMoment_formula (k : ℕ) :
    scaledBoseMoment k = (k.factorial:ℝ)*(15/Real.pi^2)^k*
      powerTail (2+2*(k:ℝ)) 1/powerTail 2 1 := by
  let ν := nativeZetaMeasure 2
  let γ := gammaMeasure 1 1
  letI := nativeZeta_probability (by norm_num : (1:ℝ)<2)
  letI := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hG := gammaUnit_power (q:=1) (r:=(k:ℝ)) zero_lt_one (by positivity)
  have hSlice (j : ℕ) :
      (∫ e, (scaledBoseNoise (j,e))^k ∂γ) =
        (k.factorial:ℝ)*(15/Real.pi^2)^k*(1+(j:ℝ))^(-(2*(k:ℝ))) := by
    have hR := GammaMixture.gammaRate_pos j
    have hE : (fun e => (scaledBoseNoise (j,e))^k) =
        (fun e : ℝ => ((60:ℝ)/GammaMixture.gammaRate j)^k*e^k) := by
      funext e
      unfold scaledBoseNoise boseNoise
      rw [←mul_pow]
      congr 1
      ring
    rw [hE,integral_const_mul]
    have hGamma : (∫ e, e^k ∂γ) = (k.factorial:ℝ) := by
      simpa only [γ,Real.rpow_natCast,Real.Gamma_one,div_one,
        add_comm (1:ℝ) (k:ℝ),Real.Gamma_nat_eq_factorial] using hG.2
    rw [hGamma,Real.rpow_neg (by positivity : (0:ℝ)≤1+(j:ℝ)),
      show 2*(k:ℝ)=((2*k:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    have hBase : (60:ℝ)/GammaMixture.gammaRate j = (15/Real.pi^2)/(1+(j:ℝ))^2 := by
      unfold GammaMixture.gammaRate
      field_simp [Real.pi_ne_zero,show (1+(j:ℝ))≠0 by positivity,
        show ((j:ℝ)+1)≠0 by positivity]
      ring
    rw [hBase,div_pow,pow_mul]
    ring
  have hJ := nativeZeta_power (p:=2) (r:=-(2*(k:ℝ))) (by norm_num)
    (by have h := Nat.cast_nonneg (α:=ℝ) k; linarith : (1:ℝ)<2- -(2*(k:ℝ)))
  rw [show 2- -(2*(k:ℝ))=2+2*(k:ℝ) by ring] at hJ
  change (∫ s, (scaledBoseNoise s)^k ∂ν.prod γ) = _
  rw [integral_prod _ (scaledBoseNoise_pow_integrable k)]
  rw [show (fun x : ℕ => ∫ e, scaledBoseNoise (x,e)^k ∂γ) =
    (fun x : ℕ => (k.factorial:ℝ)*(15/Real.pi^2)^k*(1+(x:ℝ))^(-(2*(k:ℝ)))) by
      funext x; exact hSlice x]
  rw [integral_const_mul]
  change _*(∫ x, (1+(x:ℝ))^(-(2*(k:ℝ))) ∂nativeZetaMeasure 2) = _
  rw [hJ.2]
  ring

theorem powerTail_even_bernoulli {k : ℕ} (hk : k ≠ 0) :
    powerTail (2*(k:ℝ)) 1 =
      (-1:ℝ)^(k+1)*2^(2*k-1)*Real.pi^(2*k)*(bernoulli (2*k):ℚ)/(2*k).factorial := by
  have h := hasSum_zeta_nat hk
  have hPow : (fun n : ℕ => 1/(n:ℝ)^(2*k)) =
      (fun n : ℕ => (n:ℝ)^(-(2*(k:ℝ)))) := by
    funext n
    rw [Real.rpow_neg (Nat.cast_nonneg n),
      show 2*(k:ℝ)=((2*k:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,one_div]
  rw [hPow] at h
  have hs := h.summable.tsum_eq_zero_add
  have hkR : (0:ℝ)<(k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  simp only [Nat.cast_zero,Real.zero_rpow (by linarith : -(2*(k:ℝ))≠0),zero_add] at hs
  have hp : powerTail (2*(k:ℝ)) 1 =
      ∑' n : ℕ, ((n+1:ℕ):ℝ)^(-(2*(k:ℝ))) := by
    simp only [powerTail,Nat.cast_one,Nat.cast_add,add_comm]
  rw [hp,←hs,h.tsum_eq]

end ACS12.NativeCells

end BoseNoiseMoments

section NoiseMoments

namespace ACS12.NativeCells
open MeasureTheory
open GammaMeasure (powerTail)
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

theorem scaledBoseMoment_1 : scaledBoseMoment 1 = (1:ℝ) := by
  have hZ := powerTail_even_bernoulli (k:=2) (by decide)
  have hB : bernoulli 4 = (-1/30:ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    rw [bernoulli'_four]; norm_num
  norm_num [hB,Nat.factorial] at hZ
  have hTwo := powerTail_even_bernoulli (k:=1) (by decide)
  have hBTwo : bernoulli 2 = (1/6:ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    rw [bernoulli'_two]; norm_num
  norm_num [hBTwo,Nat.factorial] at hTwo
  rw [scaledBoseMoment_formula]
  norm_num [hZ,hTwo,Nat.factorial]
  all_goals field_simp [Real.pi_ne_zero]
  ring

theorem scaledBoseMoment_2 : scaledBoseMoment 2 = (20/7:ℝ) := by
  have hZ := powerTail_even_bernoulli (k:=3) (by decide)
  have hB : bernoulli 6 = (1/42:ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    exact bernoulliSix
  norm_num [hB,Nat.factorial] at hZ
  have hTwo := powerTail_even_bernoulli (k:=1) (by decide)
  have hBTwo : bernoulli 2 = (1/6:ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    rw [bernoulli'_two]; norm_num
  norm_num [hBTwo,Nat.factorial] at hTwo
  rw [scaledBoseMoment_formula]
  norm_num [hZ,hTwo,Nat.factorial]
  all_goals field_simp [Real.pi_ne_zero]
  ring

end ACS12.NativeCells

end NoiseMoments

section AnchorDenominator

namespace ACS12.NativeCells
open MeasureTheory
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

noncomputable def anchorMeanDen (β x z : ℝ) := 5*(β+1)/x+β+(1-β)*z

end ACS12.NativeCells

end AnchorDenominator

section JointPowerContinuity

namespace ACS12.NativeCells
open Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

noncomputable def jointPowerRow (p q z : ℝ) : ℝ :=
  ∫ s, nativeJointEnergy z s^q ∂nativeJointMeasure p

end ACS12.NativeCells

end JointPowerContinuity

section JointNativeTiltCore

namespace ACS12.NativeCells
open MeasureTheory Set Filter

noncomputable def jointNativeTiltWeight (p z : ℝ) (s : NativeJointSample) : ℝ :=
  ((p-2)/2)*Real.log (nativeJointEnergy z s)
noncomputable def jointNativeTilt (p z : ℝ) : Measure NativeJointSample :=
  (nativeJointMeasure p).tilted (jointNativeTiltWeight p z)
noncomputable def jointNativeVariable (z : ℝ) (s : NativeJointSample) : ℝ :=
  z*boseNoise s.2/nativeJointEnergy z s
noncomputable def jointNativeMean (p z : ℝ) : ℝ :=
  ∫ s, jointNativeVariable z s ∂jointNativeTilt p z

theorem jointPowerRow_pos {p q z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    0 < jointPowerRow p q z := by
  letI := nativeJoint_probability hp
  have hEq : (fun s => nativeJointEnergy z s^q) =ᵐ[nativeJointMeasure p]
      (fun s => Real.exp (q*Real.log (nativeJointEnergy z s))) := by
    filter_upwards [nativeJointEnergy_ae_pos hp hz] with s hs
    rw [Real.rpow_def_of_pos hs,mul_comm]
  have hPos := integral_exp_pos ((nativeJoint_all_real_moments (q:=q) hp hz).congr hEq)
  rw [←integral_congr_ae hEq] at hPos
  exact hPos

theorem measurable_jointNativeVariable (z : ℝ) : Measurable (jointNativeVariable z) :=
  ((measurable_boseNoise.comp measurable_snd).const_mul z).div (measurable_nativeJointEnergy z)

theorem jointNativeTilt_exp_eq {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    (fun s => Real.exp (jointNativeTiltWeight p z s)) =ᵐ[nativeJointMeasure p]
      (fun s => nativeJointEnergy z s^((p-2)/2)) := by
  filter_upwards [nativeJointEnergy_ae_pos hp hz] with s hs
  rw [jointNativeTiltWeight,Real.rpow_def_of_pos hs,mul_comm]

theorem jointNativeTilt_probability {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    IsProbabilityMeasure (jointNativeTilt p z) := by
  letI := nativeJoint_probability hp
  exact isProbabilityMeasure_tilted ((nativeJoint_all_real_moments hp hz).congr
    (jointNativeTilt_exp_eq hp hz).symm)

theorem jointNativeTilt_coordinates_ae_pos {p z : ℝ} (hp : 0 < p) :
    ∀ᵐ s ∂jointNativeTilt p z, 0 < GammaMixture.gammaTotal s.1 ∧ 0 < boseNoise s.2 :=
  (tilted_absolutelyContinuous _ _).ae_le (nativeJoint_coordinates_ae_pos hp)

theorem jointNativeVariable_ae_mem {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    ∀ᵐ s ∂jointNativeTilt p z, jointNativeVariable z s ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [jointNativeTilt_coordinates_ae_pos (z:=z) hp] with s hs
  have hY : 0 < nativeJointEnergy z s :=
    add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz.le hs.2.le)
  constructor
  · exact div_pos (mul_pos hz hs.2) hY
  · apply (div_lt_one hY).mpr
    unfold nativeJointEnergy
    linarith only [hs.1]

end ACS12.NativeCells

end JointNativeTiltCore

section JointWeightedPowerBounds

namespace ACS12.NativeCells
open MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

noncomputable def jointWeightedPower (β : ℝ) (j : ℕ) (z : ℝ) (s : NativeJointSample) : ℝ :=
  (boseNoise s.2)^j*nativeJointEnergy z s^(β-(j:ℝ))
noncomputable def jointWeightedPowerRow (p β : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  ∫ s, jointWeightedPower β j z s ∂nativeJointMeasure p

theorem measurable_jointWeightedPower (β : ℝ) (j : ℕ) (z : ℝ) :
    Measurable (jointWeightedPower β j z) :=
  ((measurable_boseNoise.comp measurable_snd).pow_const j).mul
    ((measurable_nativeJointEnergy z).pow_const _)

theorem jointWeightedPower_ratio {β z : ℝ} (j : ℕ) (s : NativeJointSample)
    (hY : 0 < nativeJointEnergy z s) :
    jointWeightedPower β j z s =
      (boseNoise s.2/nativeJointEnergy z s)^j*nativeJointEnergy z s^β := by
  unfold jointWeightedPower
  rw [Real.rpow_sub hY,Real.rpow_natCast,div_pow]
  ring

theorem jointWeightedPower_bound {β a b z : ℝ} (hβ : 0 ≤ β) (ha : 0 < a)
    (haz : a ≤ z) (hzb : z ≤ b) (j : ℕ) (s : NativeJointSample)
    (hs : 0 < GammaMixture.gammaTotal s.1 ∧ 0 < boseNoise s.2) :
    jointWeightedPower β j z s ≤ (1/a)^j*nativeJointEnergy b s^β := by
  have hz : 0 < z := ha.trans_le haz
  have hb : 0 < b := hz.trans_le hzb
  have hY : 0 < nativeJointEnergy z s :=
    add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz.le hs.2.le)
  have hRatio : boseNoise s.2/nativeJointEnergy z s ≤ 1/a := by
    apply (div_le_iff₀ hY).mpr
    rw [show (1/a)*nativeJointEnergy z s = nativeJointEnergy z s/a by ring]
    apply (le_div_iff₀ ha).mpr
    change boseNoise s.2*a ≤ nativeJointEnergy z s
    unfold nativeJointEnergy
    nlinarith only [mul_le_mul_of_nonneg_right haz hs.2.le,hs.1]
  have hYB : nativeJointEnergy z s ≤ nativeJointEnergy b s := by
    unfold nativeJointEnergy
    nlinarith only [mul_le_mul_of_nonneg_right hzb hs.2.le]
  rw [jointWeightedPower_ratio j s hY]
  exact mul_le_mul
    (pow_le_pow_left₀ (div_nonneg hs.2.le hY.le) hRatio j)
    (Real.rpow_le_rpow hY.le hYB hβ) (Real.rpow_nonneg hY.le _)
    (pow_nonneg (by positivity) _)

theorem jointWeightedPower_integrable {p β z : ℝ} (hp : 0 < p) (hβ : 0 ≤ β)
    (hz : 0 < z) (j : ℕ) :
    Integrable (jointWeightedPower β j z) (nativeJointMeasure p) := by
  have hI := (nativeJoint_all_positive_moments (q:=β) hp hz.le hβ).const_mul ((1/z)^j)
  apply hI.mono' (measurable_jointWeightedPower β j z).aestronglyMeasurable
  filter_upwards [nativeJoint_coordinates_ae_pos hp] with s hs
  have hY : 0 < nativeJointEnergy z s :=
    add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz.le hs.2.le)
  have hNon : 0 ≤ jointWeightedPower β j z s :=
    mul_nonneg (pow_nonneg hs.2.le j) (Real.rpow_nonneg hY.le _)
  rw [Real.norm_of_nonneg hNon]
  exact jointWeightedPower_bound hβ hz le_rfl le_rfl j s hs

end ACS12.NativeCells

end JointWeightedPowerBounds

section JointNativeTiltMoments

namespace ACS12.NativeCells
open MeasureTheory Set Filter
set_option backward.isDefEq.respectTransparency false

noncomputable def jointNativeMoment (p z : ℝ) (j : ℕ) : ℝ :=
  ∫ s, (jointNativeVariable z s)^j ∂jointNativeTilt p z

theorem jointNativeMoment_integrable {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (j : ℕ) :
    Integrable (fun s => (jointNativeVariable z s)^j) (jointNativeTilt p z) := by
  letI := jointNativeTilt_probability hp hz.le
  apply (integrable_const (μ:=jointNativeTilt p z) (1:ℝ)).mono'
    ((measurable_jointNativeVariable z).pow_const j).aestronglyMeasurable
  filter_upwards [jointNativeVariable_ae_mem hp hz] with s hs
  rw [Real.norm_of_nonneg (pow_nonneg hs.1.le j)]
  exact pow_le_one₀ hs.1.le hs.2.le

theorem jointNativeMoment_weighted {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (j : ℕ) :
    jointNativeMoment p z j =
      z^j*jointWeightedPowerRow p ((p-2)/2) j z/jointPowerRow p ((p-2)/2) z := by
  let μ := nativeJointMeasure p
  let β := (p-2)/2
  let Y := jointNativeVariable z
  have hDen : (∫ s, Real.exp (jointNativeTiltWeight p z s) ∂μ) = jointPowerRow p β z :=
    integral_congr_ae (jointNativeTilt_exp_eq hp hz.le)
  have hNum : (fun s => Real.exp (jointNativeTiltWeight p z s)*(Y s)^j) =ᵐ[μ]
      (fun s => z^j*jointWeightedPower β j z s) := by
    filter_upwards [nativeJoint_coordinates_ae_pos hp,jointNativeTilt_exp_eq hp hz.le] with s hs hE
    have hEnergy : 0 < nativeJointEnergy z s :=
      add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz.le hs.2.le)
    rw [hE,jointWeightedPower_ratio j s hEnergy]
    unfold Y jointNativeVariable
    rw [div_pow,mul_pow,div_pow]
    ring
  unfold jointNativeMoment jointNativeTilt
  rw [integral_tilted,hDen]
  simp_rw [smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div,integral_congr_ae hNum,integral_const_mul]
  rfl

theorem jointNativeMean_weighted {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    jointNativeMean p z =
      z*jointWeightedPowerRow p ((p-2)/2) 1 z/jointPowerRow p ((p-2)/2) z := by
  simpa only [jointNativeMoment,pow_one,jointNativeMean] using jointNativeMoment_weighted hp hz 1

theorem jointNativeMean_bounds {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    0 ≤ jointNativeMean p z ∧ jointNativeMean p z ≤ 1 := by
  letI := jointNativeTilt_probability hp hz.le
  have hY := jointNativeVariable_ae_mem hp hz
  have hI : Integrable (jointNativeVariable z) (jointNativeTilt p z) := by
    simpa only [pow_one] using jointNativeMoment_integrable hp hz 1
  constructor
  · exact integral_nonneg_of_ae (hY.mono fun s hs => hs.1.le)
  · have h := integral_mono_ae hI (integrable_const (1:ℝ)) (hY.mono fun s hs => hs.2.le)
    simpa only [jointNativeMean,integral_const,probReal_univ,one_smul] using h

end ACS12.NativeCells

end JointNativeTiltMoments

section NegativePowerSupport

namespace ACS12

theorem negativePower_support {q x y : ℝ} (hq : q ≤ 0) (hx : 0 < x) (hy : 0 < y) :
    y^q+q*y^(q-1)*(x-y) ≤ x^q := by
  have hR := div_pos hx hy
  have hL := Real.log_le_sub_one_of_pos hR
  have hTermBound := mul_le_mul_of_nonpos_left hL hq
  have hE := Real.add_one_le_exp (q*Real.log (x/y))
  have hQ : 1+q*(x/y-1) ≤ (x/y)^q := by
    rw [Real.rpow_def_of_pos hR,mul_comm (Real.log (x/y)) q]
    linarith only [hTermBound,hE]
  have hMul := mul_le_mul_of_nonneg_left hQ (Real.rpow_pos_of_pos hy q).le
  rw [Real.div_rpow hx.le hy.le] at hMul
  have hY : y^(q-1) = y^q/y := by rw [Real.rpow_sub hy,Real.rpow_one]
  have hId : y^q*(1+q*(x/y-1)) = y^q+q*y^(q-1)*(x-y) := by
    rw [hY]
    field_simp [hy.ne']
  rw [hId] at hMul
  simpa only [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy q).ne'] using hMul

end ACS12

end NegativePowerSupport

section BoseMeanReduction

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter
open GammaMixture (gammaProduct gammaTotal)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem boseNoise_integrable : Integrable boseNoise boseNoiseMeasure := by
  simpa only [Real.rpow_one] using boseNoise_power_integrable (by norm_num : (0:ℝ)≤1)

theorem boseNoise_mean : (∫ s, boseNoise s ∂boseNoiseMeasure) = 1/60 := by
  have h := scaledBoseMoment_1
  change (∫ s, (60*boseNoise s)^1 ∂boseNoiseMeasure) = 1 at h
  simp only [pow_one,integral_const_mul] at h
  linarith only [h]

theorem nativeJointEnergy_mean {p z : ℝ} (hp : 0<p) :
    (∫ s, nativeJointEnergy z s ∂nativeJointMeasure p) = p/24+z/60 := by
  letI := GammaMixture.gammaProduct_probability hp
  letI := boseNoise_probability
  have hX : Integrable (fun s : NativeJointSample => gammaTotal s.1) (nativeJointMeasure p) :=
    (measurePreserving_fst (μ:=gammaProduct p) (ν:=boseNoiseMeasure)).integrable_comp_of_integrable
      (GammaMixture.integrable_gammaTotal hp)
  have hW : Integrable (fun s : NativeJointSample => z*boseNoise s.2) (nativeJointMeasure p) :=
    ((measurePreserving_snd (μ:=gammaProduct p) (ν:=boseNoiseMeasure)).integrable_comp_of_integrable
      boseNoise_integrable).const_mul z
  change (∫ s, gammaTotal s.1+z*boseNoise s.2 ∂nativeJointMeasure p) = _
  rw [integral_add hX hW,integral_const_mul,nativeJointMeasure,
    integral_fun_fst,integral_fun_snd,GammaMixture.gammaTotal_integral hp,boseNoise_mean]
  simp only [probReal_univ,one_smul]
  ring

theorem jointPowerRow_low_Jensen {p β z : ℝ} (hp : 0<p) (hβ : 0≤β) (hβ₁ : β≤1)
    (hz : 0≤z) :
    jointPowerRow p β z ≤ (p/24+z/60)^β := by
  letI := nativeJoint_probability hp
  have hI : Integrable (nativeJointEnergy z) (nativeJointMeasure p) := by
    simpa only [Real.rpow_one] using nativeJoint_all_positive_moments (q:=1) hp hz (by norm_num)
  have hJ := (Real.concaveOn_rpow hβ hβ₁).le_map_integral
    (Real.continuous_rpow_const hβ).continuousOn isClosed_Ici
    ((nativeJointEnergy_ae_pos hp hz).mono fun _ hs => hs.le) hI
    (nativeJoint_all_positive_moments hp hz hβ)
  rw [nativeJointEnergy_mean hp] at hJ
  exact hJ

theorem gammaTotal_negative_support {p β w : ℝ} (hp : 0<p) (hβ₁ : β≤1) (hw : 0<w) :
    (p/24+w)^(β-1) ≤ ∫ ω, (gammaTotal ω+w)^(β-1) ∂gammaProduct p := by
  letI := GammaMixture.gammaProduct_probability hp
  let μ := p/24
  let c := (β-1)*(μ+w)^(β-2)
  have hμ : 0<μ := div_pos hp (by norm_num)
  have hI : Integrable (fun ω => (gammaTotal ω+w)^(β-1)) (gammaProduct p) := by
    apply (integrable_const (μ:=gammaProduct p) (w^(β-1))).mono'
      (((GammaMixture.measurable_gammaTotal.add_const w).pow_const _).aestronglyMeasurable)
    filter_upwards [GammaMixture.gammaProduct_ae_total_pos hp] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0≤gammaTotal ω+w) _)]
    exact Real.rpow_le_rpow_of_nonpos hw (by linarith) (by linarith only [hβ₁])
  have hL : Integrable (fun ω => (μ+w)^(β-1)+c*(gammaTotal ω-μ)) (gammaProduct p) :=
    (integrable_const _).add (((GammaMixture.integrable_gammaTotal hp).sub (integrable_const μ)).const_mul c)
  have hCmp := integral_mono_ae hL hI ((GammaMixture.gammaProduct_ae_total_pos hp).mono
    fun ω hω => by
      have h := ACS12.negativePower_support (by linarith only [hβ₁] : β-1≤0)
        (add_pos hω hw) (add_pos hμ hw)
      simpa only [show β-1-1=β-2 by ring,add_sub_add_right_eq_sub,c] using h)
  have hDiff : Integrable (fun ω => gammaTotal ω-μ) (gammaProduct p) :=
    (GammaMixture.integrable_gammaTotal hp).sub (integrable_const μ)
  have hAdd := integral_add (integrable_const (μ:=gammaProduct p) ((μ+w)^(β-1)))
    (hDiff.const_mul c)
  have hSub := integral_sub (GammaMixture.integrable_gammaTotal hp) (integrable_const μ)
  rw [hAdd,integral_const_mul,hSub,integral_const,integral_const,
    GammaMixture.gammaTotal_integral hp] at hCmp
  simpa only [μ,probReal_univ,one_smul,sub_self,mul_zero,add_zero] using hCmp

end ACS12.NativeCells

end BoseMeanReduction

section JointAnchorMeanReduction

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter
open GammaMixture (gammaProduct gammaTotal)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem boseAnchorMean_pointwise {p z χ : ℝ} (hp : 2≤p) (hp₄ : p≤4)
    (hz : 0<z) (hχ : 0<χ) :
    let β := (p-2)/2
    let μ := p/24
    let a := z/60
    let w := z*χ
    (60*χ)/anchorMeanDen β z (60*χ) ≤ w*(μ+w)^(β-1)/(μ+a)^β := by
  let β := (p-2)/2
  let μ := p/24
  let a := z/60
  let w := z*χ
  have hβ : 0≤β := by dsimp only [β]; linarith only [hp]
  have hβ₁ : β≤1 := by dsimp only [β]; linarith only [hp₄]
  have hμ : 0<μ := by dsimp only [μ]; linarith only [hp]
  have ha : 0<a := div_pos hz (by norm_num)
  have hw : 0<w := mul_pos hz hχ
  have hU := add_pos hμ hw
  have hV := add_pos hμ ha
  have hAM := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr hβ₁) hβ hU.le hV.le (by ring : (1-β)+β=1)
  have hMul : (μ+w)^(1-β)*(μ+a)^β ≤ a*anchorMeanDen β z (60*χ) := by
    convert hAM using 1
    unfold anchorMeanDen β μ a w
    field_simp [hz.ne']
    ring
  have hDen : 0<anchorMeanDen β z (60*χ) := by
    unfold anchorMeanDen
    have hB : 0<5*(β+1)/z := by positivity
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hB hβ)
      (mul_nonneg (sub_nonneg.mpr hβ₁) (by positivity))
  have hInv : (μ+w)^(β-1) = 1/(μ+w)^(1-β) := by
    rw [show β-1=-(1-β) by ring,Real.rpow_neg hU.le,one_div]
  change (60*χ)/anchorMeanDen β z (60*χ) ≤ w*(μ+w)^(β-1)/(μ+a)^β
  rw [hInv,mul_one_div,div_div]
  have hBase : 0<(μ+w)^(1-β)*(μ+a)^β := by positivity
  apply (div_le_div_iff₀ hDen hBase).mpr
  have hTermBound:=mul_le_mul_of_nonneg_left hMul (by positivity : (0:ℝ)≤60*χ)
  dsimp only [a,w] at hTermBound ⊢
  nlinarith only [hTermBound]

theorem jointNativeMean_anchor_reduction {p z : ℝ} (hp : 2≤p) (hp₄ : p≤4) (hz : 0<z) :
    (∫ s, scaledBoseNoise s/anchorMeanDen ((p-2)/2) z (scaledBoseNoise s) ∂boseNoiseMeasure) ≤
      jointNativeMean p z := by
  let β := (p-2)/2
  let e := (p/24+z/60)^β
  let G (s : NativeJointSample) := z*boseNoise s.2*nativeJointEnergy z s^(β-1)/e
  have hp₀ : 0<p := by linarith only [hp]
  have hz₀ : 0<z := by linarith only [hz]
  have hβ : 0≤β := by dsimp only [β]; linarith only [hp]
  have hβ₁ : β≤1 := by dsimp only [β]; linarith only [hp₄]
  have he : 0<e := Real.rpow_pos_of_pos (by positivity : 0<p/24+z/60) _
  letI := GammaMixture.gammaProduct_probability hp₀
  letI := boseNoise_probability
  have hGI : Integrable G (nativeJointMeasure p) := by
    have h := ((jointWeightedPower_integrable hp₀ hβ hz₀ 1).const_mul z).div_const e
    simpa only [G,jointWeightedPower,pow_one,Nat.cast_one,mul_assoc] using h
  have hPoint : ∀ᵐ s ∂boseNoiseMeasure,
      scaledBoseNoise s/anchorMeanDen β z (scaledBoseNoise s) ≤
        ∫ ω, G (ω,s) ∂gammaProduct p := by
    filter_upwards [boseNoise_ae_pos] with s hs
    have hSupp := gammaTotal_negative_support hp₀ hβ₁ (mul_pos hz₀ hs)
    have hWeightedBound := mul_le_mul_of_nonneg_left hSupp (div_pos (mul_pos hz₀ hs) he).le
    have hCmp := boseAnchorMean_pointwise hp hp₄ hz hs
    change scaledBoseNoise s/anchorMeanDen β z (scaledBoseNoise s) ≤ _ at hCmp
    have hId : (∫ ω, G (ω,s) ∂gammaProduct p) =
        z*boseNoise s*(∫ ω, (gammaTotal ω+z*boseNoise s)^(β-1) ∂gammaProduct p)/e := by
      unfold G nativeJointEnergy
      simp only
      rw [integral_div,integral_const_mul]
    rw [hId]
    exact hCmp.trans (by convert hWeightedBound using 1 <;> ring)
  have hCmp := integral_mono_of_nonneg
    (boseNoise_ae_pos.mono fun s hs => by
      apply div_nonneg (mul_nonneg (by norm_num) hs.le)
      unfold anchorMeanDen
      exact add_nonneg (add_nonneg (by positivity) hβ) (mul_nonneg (sub_nonneg.mpr hβ₁)
        (mul_nonneg (by norm_num) hs.le)))
    hGI.integral_prod_right hPoint
  have hInt : (∫ s, ∫ ω, G (ω,s) ∂gammaProduct p ∂boseNoiseMeasure) =
      z*jointWeightedPowerRow p β 1 z/e := by
    rw [←integral_prod_symm _ hGI]
    change (∫ s, G s ∂nativeJointMeasure p) = _
    unfold G jointWeightedPowerRow jointWeightedPower
    simp only [pow_one,Nat.cast_one]
    rw [integral_div,←integral_const_mul]
    congr 2
    funext s
    ring
  rw [hInt] at hCmp
  have hNum : 0≤z*jointWeightedPowerRow p β 1 z := by
    apply mul_nonneg hz₀.le
    apply integral_nonneg_of_ae
    filter_upwards [nativeJoint_coordinates_ae_pos hp₀] with s hs
    unfold jointWeightedPower
    exact mul_nonneg (pow_nonneg hs.2.le _) (Real.rpow_nonneg
      (add_nonneg hs.1.le (mul_nonneg hz₀.le hs.2.le)) _)
  have hRow : jointPowerRow p β z ≤ e := jointPowerRow_low_Jensen hp₀ hβ hβ₁ hz₀.le
  have hRPos := jointPowerRow_pos (q:=β) hp₀ hz₀.le
  have hRatio := div_le_div_of_nonneg_left hNum hRPos hRow
  rw [jointNativeMean_weighted hp₀ hz₀]
  exact hCmp.trans hRatio

end ACS12.NativeCells

end JointAnchorMeanReduction

section NativeAdaptedAnchor

namespace ACS12.NativeCells

open MeasureTheory Set Filter

theorem adaptedAnchor_Jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hYrange : ∀ᵐ s ∂μ, Y s ∈ Icc (0 : ℝ) 1) {h t : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    let m := ∫ s, Y s ∂μ
    (∫ s, (1 + Y s * (t ^ 2 - 1)) ^ h ∂μ) ≤ (1 - m + m * t ^ 2) ^ h := by
  let f (s : Ω) := 1 + Y s * (t ^ 2 - 1)
  let B := max 1 (t ^ 2)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hF : ∀ᵐ s ∂μ, f s ∈ Icc (0 : ℝ) B := by
    filter_upwards [hYrange] with s hs
    have hE : f s = (1 - Y s) * 1 + Y s * t ^ 2 := by unfold f; ring
    rw [hE]
    have ha := sub_nonneg.mpr hs.2
    have h₀ := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (t ^ 2)) ha
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (t ^ 2)) hs.1
    refine ⟨add_nonneg (mul_nonneg ha zero_le_one) (mul_nonneg hs.1 (sq_nonneg _)),?_⟩
    unfold B
    linarith only [h₀,h₁]
  have hYM : Integrable Y μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' hY.aestronglyMeasurable
    filter_upwards [hYrange] with s hs
    simpa only [Real.norm_of_nonneg hs.1] using hs.2
  have hM : Measurable f := (hY.mul_const _).const_add _
  have hI : Integrable f μ := by
    apply (integrable_const (μ := μ) B).mono' hM.aestronglyMeasurable
    filter_upwards [hF] with s hs
    simpa only [Real.norm_of_nonneg hs.1] using hs.2
  have hJ : Integrable (fun s => f s ^ h) μ := by
    apply (integrable_const (μ := μ) (B ^ h)).mono'
      (hM.pow_const h).aestronglyMeasurable
    filter_upwards [hF] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
    exact Real.rpow_le_rpow hs.1 hs.2 hh.le
  have hC := (Real.concaveOn_rpow hh.le hh₁).subset
    (show Icc (0 : ℝ) B ⊆ Ici 0 from fun _ hs => hs.1) (convex_Icc _ _)
  have hE : (∫ s, f s ∂μ) = 1 - (∫ s, Y s ∂μ) + (∫ s, Y s ∂μ) * t ^ 2 := by
    unfold f
    rw [integral_add (integrable_const _) (hYM.mul_const _),integral_const,probReal_univ,one_smul,integral_mul_const]
    ring
  have hK := hC.le_map_integral (Real.continuous_rpow_const hh.le).continuousOn
    isClosed_Icc hF hI hJ
  rw [hE] at hK
  exact hK

end ACS12.NativeCells

end NativeAdaptedAnchor

section TiltTest

namespace ACS12.Analytic
open MeasureTheory Set ProbabilityTheory ACS12.NativeCells ACS12.GammaMeasure
noncomputable section

def trialScale (t : ℝ) (s : BoseNoiseSample) := if s.1 = 0 then Real.exp (-(t*s.2)) else 1

def noiseTest (k : ℕ) (t : ℝ) (s : BoseNoiseSample) :=
  scaledBoseNoise s ^ k * trialScale t s

theorem test_integrable (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (noiseTest k t) boseNoiseMeasure := by
  letI := nativeZeta_probability (by norm_num : (1:ℝ)<2)
  letI := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hs : ∀ᵐ s : BoseNoiseSample ∂boseNoiseMeasure, 0 < s.2 :=
    Measure.quasiMeasurePreserving_snd.ae (gammaUnit_ae_pos 1)
  have hT : Measurable (trialScale t) := by
    unfold trialScale
    exact Measurable.ite (measurable_fst (measurableSet_singleton 0))
      (Real.measurable_exp.comp (measurable_snd.const_mul t).neg) measurable_const
  refine (scaledBoseNoise_pow_integrable k).mono'
    (((scaledBoseNoise_measurable.pow_const k).mul hT).aestronglyMeasurable) ?_
  filter_upwards [hs,scaledBoseNoise_ae_pos] with s he hz
  have hsc : trialScale t s ∈ Icc (0:ℝ) 1 := by
    unfold trialScale
    split
    · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht he.le))⟩
    · exact ⟨zero_le_one,le_rfl⟩
  rw [noiseTest,Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.le k) hsc.1)]
  exact mul_le_of_le_one_right (pow_nonneg hz.le _) hsc.2

theorem exponential_slice (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ e, noiseTest k t (0,e) ∂gammaMeasure 1 1) =
      (15/Real.pi^2)^k * (1/(1+t))^(k+1) * k.factorial := by
  have ha : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hr : (0:ℝ) < 1+t := by positivity
  have hX := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one] at hX
  simp only [Real.rpow_natCast] at hX
  rw [gammaUnitIntegral zero_lt_one]
  conv_rhs => rw [mul_assoc,← hX,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun e => ?_
  simp only [noiseTest,trialScale,if_true,Real.Gamma_one,sub_self,Real.rpow_zero,
    inv_one,one_mul]
  have hz : scaledBoseNoise (0,e) = 15/Real.pi^2 * e := by
    simp only [scaledBoseNoise,boseNoise,GammaMixture.gammaRate,Nat.cast_zero]
    ring_nf
  rw [hz,mul_pow,show -((1+t)*e)= -e + -(t*e) by ring,Real.exp_add]
  ring

theorem noise_test_formula (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s, noiseTest k t s ∂boseNoiseMeasure) = scaledBoseMoment k -
      6/Real.pi^2 * ((15/Real.pi^2)^k * k.factorial * (1-(1/(1+t))^(k+1))) := by
  let ν := nativeZetaMeasure 2
  let γ := gammaMeasure 1 1
  letI := nativeZeta_probability (by norm_num : (1:ℝ)<2)
  letI := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hZ : powerTail 2 1 = Real.pi^2/6 := by
    simpa only [pureZ,one_mul,show (1:ℝ)+1=2 by norm_num] using pureZ_one_eq
  have hW : nativeZetaWeight 2 0 = 6/Real.pi^2 := by
    simp only [nativeZetaWeight,Nat.cast_zero,add_zero,Real.one_rpow,hZ]
    ring
  let D (s : BoseNoiseSample) := noiseTest k 0 s - noiseTest k t s
  have hD : Integrable D (ν.prod γ) :=
    (test_integrable k (le_refl 0)).sub (test_integrable k ht)
  have h0 : (∫ s, noiseTest k 0 s ∂boseNoiseMeasure) = scaledBoseMoment k := by
    simp only [noiseTest,trialScale,zero_mul,neg_zero,Real.exp_zero,ite_self,mul_one,scaledBoseMoment]
  have hL : (∫ s, D s ∂ν.prod γ) = scaledBoseMoment k -
      (∫ s, noiseTest k t s ∂boseNoiseMeasure) := by
    exact (integral_sub (test_integrable k (le_refl 0)) (test_integrable k ht)).trans
      (congrArg (fun z => z - (∫ s, noiseTest k t s ∂boseNoiseMeasure)) h0)
  suffices he : (∫ s, D s ∂ν.prod γ) =
      6/Real.pi^2 * ((15/Real.pi^2)^k * k.factorial * (1-(1/(1+t))^(k+1))) by
    linarith only [he,hL]
  rw [integral_prod D hD,nativeZeta_integral_eq_tsum (by norm_num : (1:ℝ)<2)
    _ hD.integral_prod_left]
  rw [tsum_eq_single 0]
  · have hg (u : ℝ) (hu : 0 ≤ u) :
        Integrable (fun e => noiseTest k u (0,e)) γ := by
      have hn := (exponential_slice k hu)
      by_contra hi
      rw [integral_undef hi] at hn
      have hc : 0 < (↑k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (show 0 < (15/Real.pi^2)^k * (1/(1+u))^(k+1) * k.factorial by positivity).ne hn
    rw [hW]
    unfold D
    rw [integral_sub (hg 0 le_rfl) (hg t ht),exponential_slice k le_rfl,exponential_slice k ht]
    simp only [add_zero,div_one,one_pow]
    ring
  · intro j hj
    simp only [D,noiseTest,trialScale,if_neg hj,sub_self,integral_zero,mul_zero]

end
end ACS12.Analytic

end TiltTest

section TiltMean

namespace ACS12.Analytic
open MeasureTheory ACS12.NativeCells

private theorem noise_test_endpoints :
    let A := ∫ s, noiseTest 1 (1/2) s ∂boseNoiseMeasure
    let B := ∫ s, noiseTest 1 1 s ∂boseNoiseMeasure
    let D := ∫ s, noiseTest 2 1 s ∂boseNoiseMeasure
    1/2 < 2*A - B/5 - D ∧ 1/2 < 2*A - 7*B/5 := by
  let c : ℝ := 15 / Real.pi^2
  let v : ℝ := 90 / Real.pi^4
  have hV : v < 1 := by
    have hπ : (314:ℝ)/100 < Real.pi := by linarith only [ACS12.pi_lower]
    have hpow := pow_lt_pow_left₀ hπ (by norm_num) (by decide : (4:ℕ) ≠ 0)
    exact (div_lt_one (by positivity)).mpr (by linarith only [hpow])
  have hu : Real.pi < 22/7 := by linarith only [ACS12.pi_upper]
  have hC : (91:ℝ)/60 < c := by
    have hpow := pow_lt_pow_left₀ hu Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [hpow])
  have hV' : (23:ℝ)/25 < v := by
    have hpow := pow_lt_pow_left₀ hu Real.pi_pos.le (by decide : (4:ℕ) ≠ 0)
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [hpow])
  have hproduct := mul_le_mul hV'.le
    (show (7/4)*(91/60) - 173/180 ≤ (7/4)*c - 173/180 by linarith only [hC])
    (by norm_num) (by linarith only [hV'])
  dsimp only
  rw [noise_test_formula 1 (by norm_num), noise_test_formula 1 (by norm_num),
    noise_test_formula 2 (by norm_num), scaledBoseMoment_1, scaledBoseMoment_2]
  have hA : (1 : ℝ) - 6/Real.pi^2 * ((15/Real.pi^2)^1 * (↑(1:ℕ).factorial) *
      (1-(1/(1+1/2))^(1+1))) = 1 - 5*v/9 := by
    norm_num [Nat.factorial, v]; field_simp [Real.pi_pos.ne']; ring
  have hB : (1 : ℝ) - 6/Real.pi^2 * ((15/Real.pi^2)^1 * (↑(1:ℕ).factorial) *
      (1-(1/(1+1))^(1+1))) = 1 - 3*v/4 := by
    norm_num [Nat.factorial, v]; field_simp [Real.pi_pos.ne']; ring
  have hD : (20/7 : ℝ) - 6/Real.pi^2 * ((15/Real.pi^2)^2 * (↑(2:ℕ).factorial) *
      (1-(1/(1+1))^(2+1))) = 20/7 - 7*c*v/4 := by
    norm_num [Nat.factorial, c, v]; field_simp [Real.pi_pos.ne']; ring
  rw [hA, hB, hD]
  constructor
  · nlinarith only [hproduct]
  · linarith only [hV]

private theorem test_step {x β : ℝ} (hx : 25 ≤ x) (hb : 0 ≤ β) (hb₁ : β ≤ 1) :
    1/2 < ∫ s, scaledBoseNoise s / anchorMeanDen β x (scaledBoseNoise s) ∂boseNoiseMeasure := by
  let Z := scaledBoseNoise
  let b := 5*(β+1)/x
  have hx₀ : 0 < x := by linarith
  have hb₀ : 0 < b := by unfold b; positivity
  have hDe (s : BoseNoiseSample) (hs : 0 < Z s) : b ≤ anchorMeanDen β x (Z s) :=
    (le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hb₁) hs.le))
  have hGi : Integrable (fun s => Z s / anchorMeanDen β x (Z s)) boseNoiseMeasure := by
    apply ((scaledBoseNoise_pow_integrable 1).div_const b).mono'
      ((scaledBoseNoise_measurable.div
        ((scaledBoseNoise_measurable.const_mul (1-β)).const_add (b+β))).aestronglyMeasurable)
    filter_upwards [scaledBoseNoise_ae_pos] with s hs
    change ‖Z s / anchorMeanDen β x (Z s)‖ ≤ (Z s)^1/b
    rw [Real.norm_of_nonneg (div_nonneg hs.le (hb₀.trans_le (hDe s hs)).le),pow_one]
    exact div_le_div_of_nonneg_left hs.le hb₀ (hDe s hs)
  let T (s : BoseNoiseSample) :=
    2 * noiseTest 1 (1/2) s - (b+β) * noiseTest 1 1 s - (1-β) * noiseTest 2 1 s
  have hA := test_integrable 1 (by norm_num : (0:ℝ) ≤ 1/2)
  have hB := test_integrable 1 zero_le_one
  have hD := test_integrable 2 zero_le_one
  have hE : Integrable (fun s => 2*noiseTest 1 (1/2) s - (b+β)*noiseTest 1 1 s)
      boseNoiseMeasure := (hA.const_mul 2).sub (hB.const_mul (b+β))
  have hT : Integrable T boseNoiseMeasure := hE.sub (hD.const_mul (1-β))
  have hcmp : (∫ s, T s ∂boseNoiseMeasure) ≤
      ∫ s, Z s / anchorMeanDen β x (Z s) ∂boseNoiseMeasure := by
    refine integral_mono_ae hT hGi ?_
    filter_upwards [scaledBoseNoise_ae_pos] with s hs
    have hs₀ := hb₀.trans_le (hDe s hs)
    apply (le_div_iff₀ hs₀).mpr
    have hsq : trialScale 1 s = trialScale (1/2) s ^ 2 := by
      unfold trialScale
      split
      · rw [sq,← Real.exp_add]
        congr 1
        ring
      · norm_num
    have hnn := mul_nonneg hs.le (sq_nonneg (1-anchorMeanDen β x (Z s)*trialScale (1/2) s))
    unfold T noiseTest
    rw [hsq]
    unfold Z anchorMeanDen at hnn ⊢
    unfold b
    linarith only [hnn]
  apply lt_of_lt_of_le _ hcmp
  unfold T
  rw [integral_sub hE (hD.const_mul _),integral_sub (hA.const_mul _) (hB.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  have hb₂ : b ≤ (1+β)/5 := by
    unfold b
    rw [div_le_div_iff₀ hx₀ (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 1+β)]
  let A := ∫ s, noiseTest 1 (1/2) s ∂boseNoiseMeasure
  let B := ∫ s, noiseTest 1 1 s ∂boseNoiseMeasure
  let D := ∫ s, noiseTest 2 1 s ∂boseNoiseMeasure
  change 1/2 < 2*A - (b+β)*B - (1-β)*D
  have hB₀ : 0 ≤ B := by
    apply integral_nonneg_of_ae
    filter_upwards [scaledBoseNoise_ae_pos] with s hs
    unfold noiseTest trialScale
    exact mul_nonneg (pow_nonneg hs.le _) (by split <;> positivity)
  have hcost := mul_le_mul_of_nonneg_right (add_le_add_right hb₂ β) hB₀
  obtain ⟨hzero, hone⟩ : 1/2 < 2*A - B/5 - D ∧ 1/2 < 2*A - 7*B/5 :=
    noise_test_endpoints
  have hmix : 1/2 < (1-β)*(2*A-B/5-D) + β*(2*A-7*B/5) := by
    rcases lt_or_eq_of_le hb₁ with hlt | rfl
    · have hfirst := mul_lt_mul_of_pos_left hzero (sub_pos.mpr hlt)
      have hsecond := mul_le_mul_of_nonneg_left hone.le hb
      nlinarith only [hfirst, hsecond]
    · simpa using hone
  nlinarith only [hmix, hcost]

theorem joint_mean_half {p n : ℝ} (hp : 2 ≤ p) (hp₄ : p ≤ 4) (hn : 5 ≤ n) :
    1/2 < jointNativeMean p (n^2) :=
  (test_step (by nlinarith only [hn]) (by linarith only [hp]) (by linarith only [hp₄])).trans_le
    (jointNativeMean_anchor_reduction hp hp₄ (by nlinarith only [hn]))

end ACS12.Analytic

end TiltMean
