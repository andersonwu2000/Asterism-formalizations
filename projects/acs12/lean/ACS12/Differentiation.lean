import ACS12.MellinBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

/-! Differentiation of the Laplace transform and of the moments. -/

section AnalyticVerticalDerivative

namespace ACS12
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

private noncomputable def verticalCLM : ℂ →L[ℂ] ℂ × ℂ :=
  (0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)

noncomputable def verticalDerivative (F : ℂ × ℂ → ℂ) (k : ℕ) (a : ℂ × ℂ) : ℂ :=
  iteratedFDeriv ℂ k F a (fun _ => (0,1))

theorem verticalDerivative_eq {F : ℂ × ℂ → ℂ} {a t : ℂ}
    (hF : AnalyticAt ℂ F (a,t)) (k : ℕ) :
    verticalDerivative F k (a,t) = iteratedDeriv k (fun u => F (a,u)) t := by
  obtain ⟨q,r,hq⟩ := hF
  have hShift : HasFPowerSeriesAt (fun v : ℂ × ℂ => F (v - -(a,t))) q (verticalCLM 0) := by
    simpa only [verticalCLM,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.id_apply,add_neg_cancel,Prod.mk_zero_zero] using hq.hasFPowerSeriesAt.comp_sub (-(a,t))
  have hTrace : HasFPowerSeriesAt (fun u : ℂ => F (a,u+t))
      (q.compContinuousLinearMap verticalCLM) 0 := by
    convert hShift.compContinuousLinearMap (u:=verticalCLM) using 1
    ext u
    simp [Function.comp_apply,verticalCLM]
  have hJoint := hq.factorial_smul ((0:ℂ),(1:ℂ)) k
  obtain ⟨rT,hTraceOn⟩ := hTrace
  have hOne := hTraceOn.factorial_smul (1:ℂ) k
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply,Function.comp_def,verticalCLM,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.id_apply,
    nsmul_eq_mul] at hOne hJoint
  have hTraceD : iteratedFDeriv ℂ k (fun u : ℂ => F (a,u+t)) 0 (fun _=>1) =
      iteratedDeriv k (fun u=>F (a,u)) t := by
    change iteratedDeriv k (fun u=>F (a,u+t)) 0 = _
    have hEq := congrFun (iteratedDeriv_comp_add_const (n:=k) (f:=fun u => F (a,u)) (s:=t)) 0
    simpa only [zero_add] using hEq
  dsimp only [verticalDerivative]
  rw [←hJoint,←hTraceD,←hOne]

private noncomputable def verticalEvaluation (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => ℂ × ℂ) ℂ →L[ℂ] ℂ :=
  ({toFun:=fun f=>f (fun _=>(0,1)),map_add':=by intro f g; simp,
    map_smul':=by intro c f; simp} :
      ContinuousMultilinearMap ℂ (fun _ : Fin k => ℂ × ℂ) ℂ →ₗ[ℂ] ℂ).mkContinuous
    (∏ _ : Fin k, ‖((0:ℂ),(1:ℂ))‖) (fun f => by simpa only [mul_comm, LinearMap.coe_mk, AddHom.coe_mk] using f.le_opNorm (fun _=>(0,1)))

theorem verticalDerivative_analytic {F : ℂ × ℂ → ℂ} {a : ℂ × ℂ}
    (hF : AnalyticAt ℂ F a) (k : ℕ) : AnalyticAt ℂ (verticalDerivative F k) a := by
  have hOn : AnalyticOnNhd ℂ F {a} := fun x hx => by have h : x=a := hx; subst x; exact hF
  have hD := hOn.iteratedFDeriv k a (by simp)
  exact (verticalEvaluation k).analyticAt _ |>.comp hD

theorem section_iteratedDeriv_analytic {F : ℂ × ℂ → ℂ} {a t : ℂ}
    (hF : AnalyticAt ℂ F (a,t)) (k : ℕ) :
    AnalyticAt ℂ (fun b => iteratedDeriv k (fun u => F (b,u)) t) a := by
  have hArg : AnalyticAt ℂ (fun b : ℂ => (b,t)) a := by fun_prop
  have h := (verticalDerivative_analytic hF k).comp_of_eq' hArg rfl
  apply h.congr
  have hE := hF.eventually_analyticAt
  have hT : Tendsto (fun b : ℂ => (b,t)) (𝓝 a) (𝓝 (a,t)) :=
    (continuous_id.prodMk continuous_const).tendsto a
  filter_upwards [hT.eventually hE] with b hb
  exact verticalDerivative_eq hb k

end ACS12

end AnalyticVerticalDerivative

section NativeTranslatedSpectrum

namespace ACS12.NativeCells

open MeasureTheory Set Filter
open GammaMeasure
open CenteredCircle.AllN (expTail_den_pos)

noncomputable def nativeGammaScale (p : ℝ) : ℝ := (2 : ℝ) ^ (p - 1) / Real.Gamma p

end ACS12.NativeCells

end NativeTranslatedSpectrum

section GammaLaplaceTilt

namespace ACS12.GammaMixture
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

theorem gammaLaplace_exponential_tilt {a t δ : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (hRate : δ < gammaRate 0) :
    (∫ ω, Real.exp (-t*gammaTotal ω)*(Real.exp (δ*gammaTotal ω)-1) ∂gammaProduct a) ≤
      (mgf gammaTotal (gammaProduct a) (-t))*(mgf gammaTotal (gammaProduct a) δ-1) := by
  letI := gammaProduct_probability ha
  let f (ω : ℕ → ℝ) := Real.exp (δ*gammaTotal ω)-1
  let g (ω : ℕ → ℝ) := Real.exp (-t*gammaTotal ω)
  have hE := gammaTotal_integrableExpSet ha hRate
  have hG := gammaTotal_integrableExpSet ha (show -t < gammaRate 0 by linarith only [ht,gammaRate_pos 0])
  have hF : Integrable f (gammaProduct a) := hE.sub (integrable_const 1)
  have hFG : Integrable (fun ω => f ω*g ω) (gammaProduct a) := by
    have h := (gammaTotal_integrableExpSet ha (show δ-t < gammaRate 0 by linarith only [ht,hRate])).sub hG
    apply h.congr
    exact Eventually.of_forall fun ω => by
      dsimp [f,g]
      rw [show (δ-t)*gammaTotal ω=δ*gammaTotal ω+(-t*gammaTotal ω) by ring,Real.exp_add]
      ring
  have hCov := CenteredCircle.AllN.integral_product_comparison hF hG hFG (integrable_const (1:ℝ)) (show
      ∀ᵐ x ∂gammaProduct a, ∀ᵐ y ∂gammaProduct a,
        0 ≤ f x*g y+f y*g x-(f x*g x)*1-(f y*g y)*1 from by
    exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
      have hPair : 0 ≤ (f x-f y)*(g y-g x) := by
        rcases le_total (gammaTotal x) (gammaTotal y) with hxy | hyx
        · have hFxy : f x ≤ f y := sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hδ)) 1
          have hGyx : g y ≤ g x := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ht))
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hFxy) (sub_nonpos.mpr hGyx)
        · have hFyx : f y ≤ f x := sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyx hδ)) 1
          have hGxy : g x ≤ g y := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hyx (neg_nonpos.mpr ht))
          exact mul_nonneg (sub_nonneg.mpr hFyx) (sub_nonneg.mpr hGxy)
      nlinarith only [hPair])
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at hCov
  have hFI : (∫ ω, f ω ∂gammaProduct a) = mgf gammaTotal (gammaProduct a) δ-1 := by
    rw [integral_sub hE (integrable_const 1)]
    simp only [mgf,integral_const,probReal_univ,smul_eq_mul,mul_one]
  rw [hFI] at hCov
  change (∫ ω, g ω*f ω ∂gammaProduct a) ≤ _
  simpa only [f,g,mul_comm,mgf] using hCov

theorem gammaLaplace_small_exponential_moment :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ < gammaRate 0 ∧
      mgf gammaTotal (gammaProduct 1) δ < 3/2 := by
  letI := gammaProduct_probability zero_lt_one
  have hCC := (gammaTotal_complexMGF_analytic zero_lt_one (z:=0)
    (show (0:ℝ)<gammaRate 0 from gammaRate_pos 0)).continuousAt
  have hCComplex : ContinuousAt (fun x : ℝ => complexMGF gammaTotal (gammaProduct 1) (x:ℂ)) 0 :=
    ContinuousAt.comp (g:=complexMGF gammaTotal (gammaProduct 1)) (f:=fun x : ℝ => (x:ℂ))
      hCC Complex.continuous_ofReal.continuousAt
  have hC : ContinuousAt (fun x : ℝ => (complexMGF gammaTotal (gammaProduct 1) (x:ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp hCComplex
  have hEq : (fun x : ℝ => (complexMGF gammaTotal (gammaProduct 1) (x:ℂ)).re) =
      mgf gammaTotal (gammaProduct 1) := by
    funext x
    rw [complexMGF_ofReal]
    rfl
  rw [hEq] at hC
  have h0 : mgf gammaTotal (gammaProduct 1) 0 = 1 := mgf_zero
  have hEvent : ∀ᶠ x : ℝ in 𝓝 0, mgf gammaTotal (gammaProduct 1) x < 3/2 := by
    exact hC.eventually (eventually_lt_nhds (by rw [h0]; norm_num : mgf gammaTotal (gammaProduct 1) 0 < 3/2))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hEvent
  let δ := min (ε/2) (min (gammaRate 0/2) (1/2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos (gammaRate_pos 0)) (by norm_num))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδR : δ < gammaRate 0 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (gammaRate_pos 0))
  refine ⟨δ,hδ,(min_le_right _ _).trans (min_le_right _ _),hδR,?_⟩
  exact hBall (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ] using hδε)

end ACS12.GammaMixture

end GammaLaplaceTilt

section GammaLaplaceComplexShift

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter GammaMixture
set_option maxHeartbeats 1500000

private theorem exp_sub_one_norm_estimate (x : ℂ) :
    ‖Complex.exp x-1‖ ≤ Real.exp ‖x‖-1 := by
  simpa only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] using
    Complex.norm_exp_sub_sum_le_exp_norm_sub_sum x 1

theorem gammaLaplace_complex_shift_bound {t δ : ℝ} {h : ℂ} (ht : 0 < t)
    (hδ : 0 ≤ δ) (hRate : δ < gammaRate 0) (hh : ‖h‖ ≤ δ) :
    ‖gammaLaplaceGerm 1 ((t:ℂ)+h)-gammaLaplaceGerm 1 (t:ℂ)‖ ≤
      mellinPhi t*(mgf gammaTotal (gammaProduct 1) δ-1) := by
  let μ := gammaProduct 1
  letI : IsProbabilityMeasure μ := gammaProduct_probability zero_lt_one
  let X := gammaTotal
  let D (ω : ℕ → ℝ) : ℂ := (Real.exp (-t*X ω):ℂ)*(Complex.exp (-h*(X ω:ℂ))-1)
  let B (ω : ℕ → ℝ) : ℝ := Real.exp (-t*X ω)
  let G (ω : ℕ → ℝ) : ℝ := B ω*(Real.exp (δ*X ω)-1)
  have hE := gammaTotal_integrableExpSet zero_lt_one hRate
  have hB : Integrable B μ := gammaTotal_integrableExpSet zero_lt_one
    (show -t < gammaRate 0 by linarith only [ht,gammaRate_pos 0])
  have hGI : Integrable G μ := by
    have h := (gammaTotal_integrableExpSet zero_lt_one
      (show δ-t < gammaRate 0 by linarith only [ht,hRate])).sub hB
    apply h.congr
    exact Eventually.of_forall fun ω => by
      dsimp [G,B,X]
      rw [show (δ-t)*gammaTotal ω=(-t*gammaTotal ω)+(δ*gammaTotal ω) by ring,Real.exp_add]
      ring
  have hPoint (ω : ℕ → ℝ) : ‖D ω‖ ≤ G ω := by
    have hX : 0 ≤ X ω := ENNReal.toReal_nonneg
    have hArg : ‖-h*(X ω:ℂ)‖ ≤ δ*X ω := by
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hX]
      exact mul_le_mul_of_nonneg_right hh hX
    have hExp := (exp_sub_one_norm_estimate (-h*(X ω:ℂ))).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr hArg) 1)
    dsimp only [D,G]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le
  have hDM : Measurable D := by
    have hX := measurable_gammaTotal
    dsimp [D,X]
    fun_prop
  have hDI : Integrable D μ := hGI.mono' hDM.aestronglyMeasurable
    (Eventually.of_forall hPoint)
  have hBC : Integrable (fun ω => (B ω:ℂ)) μ := hB.ofReal
  have hShift (ω : ℕ → ℝ) : Complex.exp (-((t:ℂ)+h)*(X ω:ℂ)) = D ω+(B ω:ℂ) := by
    dsimp [D,B]
    rw [show -((t:ℂ)+h)*(X ω:ℂ)=((-t*X ω:ℝ):ℂ)+(-h*(X ω:ℂ)) by push_cast; ring,
      Complex.exp_add,←Complex.ofReal_exp]
    ring
  have hShiftI : Integrable (fun ω => Complex.exp (-((t:ℂ)+h)*(X ω:ℂ))) μ :=
    (hDI.add hBC).congr (Eventually.of_forall fun ω => (hShift ω).symm)
  have hDifference : gammaLaplaceGerm 1 ((t:ℂ)+h)-gammaLaplaceGerm 1 (t:ℂ) = ∫ ω, D ω ∂μ := by
    unfold gammaLaplaceGerm complexMGF
    change (∫ ω, Complex.exp (-((t:ℂ)+h)*(X ω:ℂ)) ∂μ)-
      (∫ ω, Complex.exp (-(t:ℂ)*(X ω:ℂ)) ∂μ) = _
    have hBase (ω : ℕ → ℝ) : Complex.exp (-(t:ℂ)*(X ω:ℂ)) = (B ω:ℂ) := by
      dsimp [B]
      rw [show -(t:ℂ)*(X ω:ℂ)=((-t*X ω:ℝ):ℂ) by push_cast; ring,←Complex.ofReal_exp]
    simp_rw [hBase]
    rw [←integral_sub hShiftI hBC]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by dsimp only; rw [hShift]; ring
  have hNorm : ‖∫ ω, D ω ∂μ‖ ≤ ∫ ω, G ω ∂μ :=
    (norm_integral_le_integral_norm _).trans (integral_mono_ae hDI.norm hGI (Eventually.of_forall hPoint))
  have hCov := gammaLaplace_exponential_tilt (a:=1) zero_lt_one ht.le hδ hRate
  have hPhi : mgf gammaTotal μ (-t) = mellinPhi t := by
    apply Complex.ofReal_injective
    have h := gammaLaplaceGerm_one_real ht
    unfold gammaLaplaceGerm at h
    rw [←Complex.ofReal_neg,complexMGF_ofReal] at h
    exact h
  dsimp [μ] at hPhi
  rw [hPhi] at hCov
  rw [hDifference]
  exact hNorm.trans (by simpa only [G,B,X,μ] using hCov)

end ACS12.NativeCells

end GammaLaplaceComplexShift

section JointLaplaceUniformDisc

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter GammaMixture Metric
set_option maxHeartbeats 1500000

noncomputable def gammaLaplaceRatio (t : ℝ) (w : ℂ) : ℂ :=
  gammaLaplaceGerm 1 w/(mellinPhi t:ℂ)

theorem gammaLaplace_uniform_ratio_disc :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ < gammaRate 0 ∧
      ∀ t : ℝ, 0 < t → ∀ w : ℂ, dist w (t:ℂ) ≤ δ →
        ‖gammaLaplaceRatio t w-1‖ ≤ 1/2 := by
  obtain ⟨δ,hδ,hδ₂,hRate,hM⟩ := gammaLaplace_small_exponential_moment
  refine ⟨δ,hδ,hδ₂,hRate,?_⟩
  intro t ht w hw
  have hPhi := mellinPhi_pos ht
  have hG := gammaLaplaceGerm_one_real ht
  have hBound := gammaLaplace_complex_shift_bound (h:=w-(t:ℂ)) ht hδ.le hRate
    (by simpa only [dist_eq_norm] using hw)
  rw [show (t:ℂ)+(w-(t:ℂ)) = w by ring] at hBound
  have hN : ‖gammaLaplaceGerm 1 w-gammaLaplaceGerm 1 (t:ℂ)‖ ≤ mellinPhi t/2 := by
    have h := mul_le_mul_of_nonneg_left (show mgf gammaTotal (gammaProduct 1) δ-1 ≤ (1/2:ℝ) by linarith only [hM]) hPhi.le
    exact hBound.trans (by linarith only [h])
  have hId : gammaLaplaceRatio t w-1 =
      (gammaLaplaceGerm 1 w-gammaLaplaceGerm 1 (t:ℂ))/(mellinPhi t:ℂ) := by
    rw [hG]
    unfold gammaLaplaceRatio
    field_simp [hPhi.ne']
  rw [hId,norm_div,Complex.norm_real,Real.norm_of_nonneg hPhi.le]
  exact (div_le_iff₀ hPhi).mpr (by linarith only [hN])

theorem gammaLaplaceRatio_re_pos {t : ℝ} {w : ℂ}
    (h : ‖gammaLaplaceRatio t w-1‖ ≤ (1/2:ℝ)) : 0 < (gammaLaplaceRatio t w).re := by
  have hRe := (Complex.abs_re_le_norm (gammaLaplaceRatio t w-1)).trans h
  simp only [Complex.sub_re,Complex.one_re] at hRe
  have hLow := (abs_le.mp hRe).1
  linarith only [hLow]

theorem gammaLaplaceRatio_log_bound {t : ℝ} {w : ℂ}
    (h : ‖gammaLaplaceRatio t w-1‖ ≤ (1/2:ℝ)) : ‖Complex.log (gammaLaplaceRatio t w)‖ ≤ 1 := by
  have hLog := Complex.norm_log_one_add_half_le_self h
  rw [add_sub_cancel] at hLog
  linarith only [hLog,h]

theorem jointPhiLog_ratio {t : ℝ} {w : ℂ} (ht : 0 < t)
    (h : ‖gammaLaplaceRatio t w-1‖ ≤ (1/2:ℝ)) :
    jointPhiLog w = (Real.log (mellinPhi t):ℂ)+Complex.log (gammaLaplaceRatio t w) := by
  have hPhi := mellinPhi_pos ht
  have hR : gammaLaplaceRatio t w ≠ 0 := by
    intro hz
    have hPos := gammaLaplaceRatio_re_pos h
    rw [hz,Complex.zero_re] at hPos
    exact (lt_irrefl (0:ℝ)) hPos
  unfold jointPhiLog
  have hId : gammaLaplaceGerm 1 w = (mellinPhi t:ℂ)*gammaLaplaceRatio t w := by
    unfold gammaLaplaceRatio
    field_simp [hPhi.ne']
  rw [hId,Complex.log_ofReal_mul hPhi hR]

theorem jointLaplaceCarrier_disc_bound {α w : ℂ} {z t ε M A : ℝ}
    (ht : 0 < t) (hα : ε ≤ α.re)
    (_hε : 0 < ε) (hM : ‖α‖ ≤ M) (_hA : 0 ≤ A)
    (hNoise : ‖complexMGF boseNoise boseNoiseMeasure (-(z:ℂ)*w)‖ ≤ A)
    (hRatio : ‖gammaLaplaceRatio t w-1‖ ≤ (1/2:ℝ)) :
    ‖jointLaplaceCarrier α z w‖ ≤ A*Real.exp M*(mellinPhi t)^ε := by
  letI := boseNoise_probability
  have hPhi := mellinPhi_pos ht
  have hLog := gammaLaplaceRatio_log_bound hRatio
  have hExpNorm : ‖Complex.exp (α*Complex.log (gammaLaplaceRatio t w))‖ ≤ Real.exp M := by
    have hRe : (α*Complex.log (gammaLaplaceRatio t w)).re ≤ M := by
      calc
        _ ≤ ‖α*Complex.log (gammaLaplaceRatio t w)‖ := Complex.re_le_norm _
        _ = ‖α‖*‖Complex.log (gammaLaplaceRatio t w)‖ := norm_mul _ _
        _ ≤ M*1 := mul_le_mul hM hLog (norm_nonneg _) ((norm_nonneg α).trans hM)
        _ = M := mul_one M
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hRe
  unfold jointLaplaceCarrier
  rw [jointPhiLog_ratio ht hRatio,mul_add,Complex.exp_add,norm_mul,norm_mul]
  have hReal : ‖Complex.exp (α*(Real.log (mellinPhi t):ℂ))‖ = (mellinPhi t)^α.re := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos hPhi]
    congr 1
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  rw [hReal]
  have hPow := Real.rpow_le_rpow_of_exponent_ge hPhi (mellinPhi_le_one ht) hα
  have h := mul_le_mul (mul_le_mul hPow hExpNorm (norm_nonneg _) (Real.rpow_nonneg hPhi.le _))
    hNoise (norm_nonneg _) (by positivity : 0 ≤ (mellinPhi t)^ε*Real.exp M)
  simpa only [mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using h

end ACS12.NativeCells

end JointLaplaceUniformDisc

section JointLaplaceDerivativeAnalytic

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter GammaMixture Metric
open scoped Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem jointLaplaceCarrier_joint_analytic {α w : ℂ} {z : ℝ} (hGamma : -w.re < gammaRate 0)
    (hNoiseRate : (-(z:ℂ)*w).re < gammaRate 0) (hSlit : gammaLaplaceGerm 1 w ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun a : ℂ × ℂ => jointLaplaceCarrier a.1 z a.2) (α,w) := by
  have hFst : AnalyticAt ℂ (fun a : ℂ × ℂ => a.1) (α,w) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hSnd : AnalyticAt ℂ (fun a : ℂ × ℂ => a.2) (α,w) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have hG : AnalyticAt ℂ (gammaLaplaceGerm 1) w := by
    have hMGF := gammaTotal_complexMGF_analytic zero_lt_one (z:=-w)
      (by simpa only [Complex.neg_re] using hGamma)
    exact hMGF.comp_of_eq' (by fun_prop : AnalyticAt ℂ (fun x : ℂ => -x) w) rfl
  have hLog : AnalyticAt ℂ (fun a : ℂ × ℂ => jointPhiLog a.2) (α,w) :=
    (hG.clog hSlit).comp_of_eq' hSnd rfl
  have hNoise := boseNoise_complexMGF_analytic hNoiseRate
  have hN : AnalyticAt ℂ (fun a : ℂ × ℂ => complexMGF boseNoise boseNoiseMeasure (-(z:ℂ)*a.2)) (α,w) :=
    hNoise.comp_of_eq' (by fun_prop) rfl
  exact ((hFst.mul hLog).cexp').mul hN

theorem jointLaplaceCarrier_joint_real_analytic (α : ℂ) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    AnalyticAt ℂ (fun a : ℂ × ℂ => jointLaplaceCarrier a.1 z a.2) (α,(t:ℂ)) := by
  apply jointLaplaceCarrier_joint_analytic
    (by simp only [Complex.ofReal_re]; linarith only [ht,gammaRate_pos 0])
    (by simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
        have h := mul_nonneg hz ht.le
        linarith only [h,gammaRate_pos 0])
  rw [gammaLaplaceGerm_one_real ht]
  exact Complex.ofReal_mem_slitPlane.mpr (mellinPhi_pos ht)

theorem jointLaplaceDerivative_shape_analytic {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t)
    (k : ℕ) (α : ℂ) :
    AnalyticAt ℂ (fun a => iteratedDeriv k (jointLaplaceCarrier a z) (t:ℂ)) α :=
  section_iteratedDeriv_analytic (jointLaplaceCarrier_joint_real_analytic α hz ht) k

theorem jointLaplaceDerivative_continuousOn {z : ℝ} (hz : 0 ≤ z) (k : ℕ) (α : ℂ) :
    ContinuousOn (fun t : ℝ => iteratedDeriv k (jointLaplaceCarrier α z) (t:ℂ)) (Ioi 0) := by
  let F (a : ℂ × ℂ) := jointLaplaceCarrier a.1 z a.2
  have hV : ContinuousOn (fun t : ℝ => verticalDerivative F k (α,(t:ℂ))) (Ioi 0) := by
    intro t ht
    have hArg : ContinuousAt (fun x : ℝ => (α,(x:ℂ))) t :=
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
    have hCont : ContinuousAt (fun x : ℝ => verticalDerivative F k (α,(x:ℂ))) t :=
      ContinuousAt.comp (g:=verticalDerivative F k) (f:=fun x : ℝ => (α,(x:ℂ)))
        (verticalDerivative_analytic (jointLaplaceCarrier_joint_real_analytic α hz ht) k).continuousAt hArg
    exact hCont.continuousWithinAt
  apply hV.congr
  intro t ht
  exact (verticalDerivative_eq (jointLaplaceCarrier_joint_real_analytic α hz ht) k).symm

end ACS12.NativeCells

end JointLaplaceDerivativeAnalytic

section JointLaplaceDerivativeBound

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter GammaMixture Metric
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem jointLaplaceDerivative_uniform_bound {z ε M : ℝ} (hz : 0 ≤ z) (hε : 0 < ε) (k : ℕ) :
    ∃ C > 0, ∀ α : ℂ, ε ≤ α.re → ‖α‖ ≤ M → ∀ t : ℝ, 0 < t →
      ‖iteratedDeriv k (jointLaplaceCarrier α z) (t:ℂ)‖ ≤ C*(mellinPhi t)^ε := by
  obtain ⟨R,hR,hR₂,hRRate,hRatio⟩ := gammaLaplace_uniform_ratio_disc
  have hRatePos := gammaRate_pos 0
  let δ := min R (gammaRate 0/(2*(z+1)))
  have hδ : 0 < δ := lt_min hR (by positivity)
  have hδR : δ ≤ R := min_le_left _ _
  have hδRate : δ < gammaRate 0 := hδR.trans_lt hRRate
  have hδCap : δ*(2*(z+1)) ≤ gammaRate 0 :=
    (le_div_iff₀ (by positivity : 0 < 2*(z+1))).mp (min_le_right _ _)
  let c := z*δ
  have hc₀ : 0 ≤ c := mul_nonneg hz hδ.le
  have hc : c < gammaRate 0 := by dsimp [c]; nlinarith only [hδCap,hδ,gammaRate_pos 0]
  let A := mgf boseNoise boseNoiseMeasure c
  letI := boseNoise_probability
  have hAE : Integrable (fun s => Real.exp (c*boseNoise s)) boseNoiseMeasure := boseNoise_integrableExpSet hc
  have hA : 0 < A := mgf_pos hAE
  let C := (k.factorial:ℝ)*(A*Real.exp M)/δ^k
  have hFact : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro α hα hM t ht
  have hDisc (w : ℂ) (hw : w ∈ closedBall (t:ℂ) δ) :
      -w.re < gammaRate 0 ∧ (-(z:ℂ)*w).re ≤ c ∧
        ‖gammaLaplaceRatio t w-1‖ ≤ (1/2:ℝ) := by
    have hDist := mem_closedBall.mp hw
    have hRe := (Complex.abs_re_le_norm (w-(t:ℂ))).trans
      (show ‖w-(t:ℂ)‖ ≤ δ by simpa only [dist_eq_norm] using hDist)
    simp only [Complex.sub_re,Complex.ofReal_re] at hRe
    have hLow : -δ ≤ w.re := by have h := (abs_le.mp hRe).1; linarith only [h,ht]
    refine ⟨by linarith only [hLow,hδRate],?_,hRatio t ht w (hDist.trans hδR)⟩
    have h := mul_le_mul_of_nonneg_left hLow hz
    dsimp [c]
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
    linarith only [h]
  have hNoise (w : ℂ) (hw : w ∈ closedBall (t:ℂ) δ) :
      ‖complexMGF boseNoise boseNoiseMeasure (-(z:ℂ)*w)‖ ≤ A := by
    have h := norm_complexMGF_le_mgf (X:=boseNoise) (μ:=boseNoiseMeasure) (z:=-(z:ℂ)*w)
    apply h.trans
    unfold mgf
    have hBound := integral_mono_of_nonneg (μ:=boseNoiseMeasure)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) hAE
      (boseNoise_ae_pos.mono fun s hs => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (hDisc w hw).2.1 hs.le))
    exact hBound
  have hAnalytic (w : ℂ) (hw : w ∈ closedBall (t:ℂ) δ) :
      AnalyticAt ℂ (jointLaplaceCarrier α z) w := by
    have hD := hDisc w hw
    have hG : 0 < (gammaLaplaceGerm 1 w).re := by
      have hRatioPos := gammaLaplaceRatio_re_pos hD.2.2
      have hPhi := mellinPhi_pos ht
      have hId : gammaLaplaceGerm 1 w = (mellinPhi t:ℂ)*gammaLaplaceRatio t w := by
        unfold gammaLaplaceRatio
        field_simp [hPhi.ne']
      rw [hId]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_pos hPhi hRatioPos
    have hJ := jointLaplaceCarrier_joint_analytic (α:=α) hD.1 (hD.2.1.trans_lt hc)
      (Complex.mem_slitPlane_iff.mpr (Or.inl hG))
    have hPair : AnalyticAt ℂ (fun x : ℂ => (α,x)) w := by fun_prop
    exact hJ.fun_comp_of_eq (f := fun x : ℂ => (α,x)) hPair rfl
  have hOn : DifferentiableOn ℂ (jointLaplaceCarrier α z) (closedBall (t:ℂ) δ) :=
    fun w hw => (hAnalytic w hw).differentiableAt.differentiableWithinAt
  have hBound (w : ℂ) (hw : w ∈ sphere (t:ℂ) δ) :
      ‖jointLaplaceCarrier α z w‖ ≤ A*Real.exp M*(mellinPhi t)^ε := by
    have hwC : w ∈ closedBall (t:ℂ) δ := sphere_subset_closedBall hw
    exact jointLaplaceCarrier_disc_bound ht hα hε hM hA.le (hNoise w hwC) (hDisc w hwC).2.2
  have hK := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ
    ((hOn.mono closure_ball_subset_closedBall).diffContOnCl) hBound
  convert hK using 1
  dsimp [C]
  ring

end ACS12.NativeCells

end JointLaplaceDerivativeBound

section ParameterDerivativeMeasurable

namespace ACS12
open MeasureTheory Filter Set
open scoped Topology

theorem aestronglyMeasurable_parameter_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℂ → Ω → ℂ} {x : ℂ} (hM : ∀ z, AEStronglyMeasurable (F z) μ)
    (hD : ∀ᵐ ω ∂μ, DifferentiableAt ℂ (fun z => F z ω) x) :
    AEStronglyMeasurable (fun ω => deriv (fun z => F z ω) x) μ := by
  let q (n : ℕ) : ℂ := 1/((n:ℂ)+1)
  let Q (n : ℕ) (ω : Ω) := (q n)⁻¹ • (F (x+q n) ω-F x ω)
  have hQ (n : ℕ) : AEStronglyMeasurable (Q n) μ := by
    exact ((hM (x+q n)).sub (hM x)).const_smul ((q n)⁻¹)
  have hq : Tendsto q atTop (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · apply Eventually.of_forall
      intro n
      change q n ≠ 0
      unfold q
      apply one_div_ne_zero
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.add_re,Complex.natCast_re,Complex.one_re,Complex.zero_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop
      (nhds (deriv (fun z => F z ω) x)) := by
    filter_upwards [hD] with ω hω
    exact hω.hasDerivAt.tendsto_slope_zero.comp hq
  exact aestronglyMeasurable_of_tendsto_ae atTop hQ hlim

end ACS12

end ParameterDerivativeMeasurable

section HolomorphicDominatedIntegral

namespace ACS12
open MeasureTheory Filter Set Metric
open scoped Topology

theorem differentiableAt_integral_of_holomorphic_dominated {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℂ → Ω → ℂ} {x₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hM : ∀ x, AEStronglyMeasurable (F x) μ) {G : Ω → ℝ} (hG : Integrable G μ)
    (hHol : ∀ᵐ ω ∂μ, ∀ x ∈ closedBall x₀ R, DifferentiableAt ℂ (fun z => F z ω) x)
    (hBound : ∀ᵐ ω ∂μ, ∀ x ∈ closedBall x₀ R, ‖F x ω‖ ≤ G ω) :
    DifferentiableAt ℂ (fun x => ∫ ω, F x ω ∂μ) x₀ := by
  have hHalf : 0 < R/2 := half_pos hR
  have hCenter : x₀ ∈ closedBall x₀ R := mem_closedBall_self hR.le
  have hI : Integrable (F x₀) μ := hG.mono' (hM x₀) (hBound.mono fun ω h => h x₀ hCenter)
  have hD₀ : AEStronglyMeasurable (fun ω => deriv (fun z => F z ω) x₀) μ :=
    aestronglyMeasurable_parameter_deriv hM (hHol.mono fun ω h => h x₀ hCenter)
  have hContain (x : ℂ) (hx : x ∈ ball x₀ (R/2)) (y : ℂ) (hy : y ∈ closedBall x (R/2)) :
      y ∈ closedBall x₀ R := by
    have hxD := mem_ball.mp hx
    have hyD := mem_closedBall.mp hy
    apply mem_closedBall.mpr
    have h := dist_triangle y x x₀
    linarith only [h,hxD,hyD]
  have hSmall (x : ℂ) (hx : x ∈ ball x₀ (R/2)) : x ∈ closedBall x₀ R := by
    apply mem_closedBall.mpr
    have h := mem_ball.mp hx
    linarith only [h,hR]
  have hDerivBound : ∀ᵐ ω ∂μ, ∀ x ∈ ball x₀ (R/2),
      ‖deriv (fun z => F z ω) x‖ ≤ G ω/(R/2) := by
    filter_upwards [hHol,hBound] with ω hH hB
    intro x hx
    have hd : DiffContOnCl ℂ (fun z => F z ω) (ball x (R/2)) :=
      ⟨fun y hy => (hH y (hContain x hx y (ball_subset_closedBall hy))).differentiableWithinAt,
       fun y hy => (hH y (hContain x hx y (closure_ball_subset_closedBall hy))).continuousAt.continuousWithinAt⟩
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hHalf hd
      (fun y hy => hB y (hContain x hx y (sphere_subset_closedBall hy)))
  have hDiff : ∀ᵐ ω ∂μ, ∀ x ∈ ball x₀ (R/2),
      HasDerivAt (fun z => F z ω) (deriv (fun z => F z ω) x) x :=
    hHol.mono fun ω h x hx => (h x (hSmall x hx)).hasDerivAt
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds x₀ hHalf)
    (Eventually.of_forall hM) hI hD₀ hDerivBound (hG.div_const (R/2)) hDiff
  exact h.2.differentiableAt

end ACS12

end HolomorphicDominatedIntegral

section JointDifferentiatedMellin

namespace ACS12.NativeCells
open MeasureTheory Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

noncomputable def jointDifferentiatedExponent (α : ℂ) : ℂ := (α-2)/2

@[simp] theorem jointDifferentiatedExponent_re (α : ℂ) :
    (jointDifferentiatedExponent α).re = (α.re-2)/2 := by
  simp [jointDifferentiatedExponent]

noncomputable def jointDifferentiatedKernel (z : ℝ) (k : ℕ) (α : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)^((k:ℂ)-jointDifferentiatedExponent α-1)*iteratedDeriv k (jointLaplaceCarrier α z) (t:ℂ)

noncomputable def jointDifferentiatedIntegral (z : ℝ) (k : ℕ) (α : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, jointDifferentiatedKernel z k α t

noncomputable def jointDifferentiatedMoment (z : ℝ) (k : ℕ) (α : ℂ) : ℂ :=
  (-1:ℂ)^k/Complex.Gamma ((k:ℂ)-jointDifferentiatedExponent α)*jointDifferentiatedIntegral z k α

theorem jointDifferentiatedKernel_analytic {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) (k : ℕ) (α : ℂ) :
    AnalyticAt ℂ (fun a => jointDifferentiatedKernel z k a t) α := by
  have hWeight : AnalyticAt ℂ (fun a => (t:ℂ)^((k:ℂ)-jointDifferentiatedExponent a-1)) α := by
    have hEq : (fun a => (t:ℂ)^((k:ℂ)-jointDifferentiatedExponent a-1)) =
        (fun a => Complex.exp (Complex.log (t:ℂ)*((k:ℂ)-jointDifferentiatedExponent a-1))) := by
      funext a
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')]
    rw [hEq]
    unfold jointDifferentiatedExponent
    fun_prop
  exact hWeight.mul (jointLaplaceDerivative_shape_analytic hz ht k α)

theorem jointDifferentiatedKernel_aestronglyMeasurable {z : ℝ} (hz : 0 ≤ z) (k : ℕ) (α : ℂ) :
    AEStronglyMeasurable (jointDifferentiatedKernel z k α) (volume.restrict (Ioi 0)) := by
  have hWeight : Measurable (fun t : ℝ => (t:ℂ)^((k:ℂ)-jointDifferentiatedExponent α-1)) := by fun_prop
  exact hWeight.aestronglyMeasurable.mul
    ((jointLaplaceDerivative_continuousOn hz k α).aestronglyMeasurable measurableSet_Ioi)

theorem jointDifferentiatedIntegral_differentiableAt {z : ℝ} {α₀ : ℂ} (hz : 0 ≤ z)
    (hα : 0 < α₀.re) (k : ℕ) (hStrip : (jointDifferentiatedExponent α₀).re < (k:ℝ)) :
    DifferentiableAt ℂ (jointDifferentiatedIntegral z k) α₀ := by
  let ε := α₀.re/2
  let M := ‖α₀‖+1
  let B := ((jointDifferentiatedExponent α₀).re+(k:ℝ))/2
  let R := min 1 (min (α₀.re/2) ((k:ℝ)-(jointDifferentiatedExponent α₀).re))
  have hε : 0 < ε := half_pos hα
  have hR : 0 < R := lt_min zero_lt_one (lt_min hε (sub_pos.mpr hStrip))
  have hB : B < (k:ℝ) := by dsimp [B]; linarith only [hStrip]
  have hDomain (a : ℂ) (ha : a ∈ closedBall α₀ R) : ε ≤ a.re ∧ ‖a‖ ≤ M ∧
      (jointDifferentiatedExponent a).re ≤ B := by
    have hNorm : ‖a-α₀‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using ha
    have hRe := (Complex.abs_re_le_norm (a-α₀)).trans hNorm
    simp only [Complex.sub_re] at hRe
    have hR₁ : R ≤ 1 := min_le_left _ _
    have hRα : R ≤ α₀.re/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hRβ : R ≤ (k:ℝ)-(jointDifferentiatedExponent α₀).re :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hLo := (abs_le.mp hRe).1
    have hHi := (abs_le.mp hRe).2
    refine ⟨by dsimp [ε]; linarith only [hLo,hRα],?_,?_⟩
    · calc
        ‖a‖ = ‖α₀+(a-α₀)‖ := by congr 1; ring
        _ ≤ ‖α₀‖+‖a-α₀‖ := norm_add_le _ _
        _ ≤ M := add_le_add_right (hNorm.trans hR₁) _
    · dsimp [B]
      rw [jointDifferentiatedExponent_re,jointDifferentiatedExponent_re]
      rw [jointDifferentiatedExponent_re] at hRβ
      linarith only [hHi,hRβ]
  obtain ⟨C,hC,hDerivative⟩ := jointLaplaceDerivative_uniform_bound (M:=M) hz hε k
  let G (t : ℝ) := if t ≤ 1 then C*t^((k:ℝ)-B-1) else
    (C*mellinFarConstant ε)*(t^((k:ℝ)+ε/2)*Real.exp (-(ε/2)*Real.sqrt t))
  have hNear : IntegrableOn G (Ioo 0 1) := by
    have hP : IntegrableOn (fun t : ℝ => t^((k:ℝ)-B-1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith only [hB])
    apply (hP.const_mul C).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [G,if_pos ht.2.le]
  have hFar : IntegrableOn G (Ioi 1) := by
    have hP := (integrableOn_rpow_exp_neg_sqrt (q:=(k:ℝ)+ε/2) (half_pos hε)).const_mul (C*mellinFarConstant ε)
    apply hP.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [G,if_neg (not_le.mpr (show 1 < t from ht))]
  have hG : IntegrableOn G (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1),integrableOn_union]
    exact ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (μ:=volume)).mpr hNear,hFar⟩
  apply differentiableAt_integral_of_holomorphic_dominated hR
    (fun a => jointDifferentiatedKernel_aestronglyMeasurable hz k a) hG
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro a _
    exact (jointDifferentiatedKernel_analytic hz ht k a).differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro a ha
    have ht₀ : 0 < t := ht
    obtain ⟨haRe,haNorm,haB⟩ := hDomain a ha
    have hD := hDerivative a haRe haNorm t ht₀
    have hPhi := mellinPhi_pos ht₀
    have hPhi₁ := mellinPhi_le_one ht₀
    have hNorm : ‖jointDifferentiatedKernel z k a t‖ =
        t^((k:ℝ)-(jointDifferentiatedExponent a).re-1)*
          ‖iteratedDeriv k (jointLaplaceCarrier a z) (t:ℂ)‖ := by
      unfold jointDifferentiatedKernel
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
      simp only [Complex.sub_re,Complex.natCast_re,Complex.one_re]
    rw [hNorm]
    by_cases ht₁ : t ≤ 1
    · have hWeight : t^((k:ℝ)-(jointDifferentiatedExponent a).re-1) ≤ t^((k:ℝ)-B-1) :=
        Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁ (by linarith only [haB])
      have hD₀ : ‖iteratedDeriv k (jointLaplaceCarrier a z) (t:ℂ)‖ ≤ C :=
        hD.trans (mul_le_of_le_one_right hC.le (Real.rpow_le_one hPhi.le hPhi₁ hε.le))
      dsimp [G]
      rw [if_pos ht₁]
      exact (mul_le_mul hWeight hD₀ (norm_nonneg _) (Real.rpow_nonneg ht₀.le _)).trans_eq (mul_comm _ _)
    · have htBig : 1 ≤ t := (lt_of_not_ge ht₁).le
      have haPos : 0 < a.re := hε.trans_le haRe
      have hWeight : t^((k:ℝ)-(jointDifferentiatedExponent a).re-1) ≤ t^(k:ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le htBig
        rw [jointDifferentiatedExponent_re]
        linarith only [haPos]
      have hDP := hD.trans (mul_le_mul_of_nonneg_left (mellinPhi_rpow_tail hε htBig) hC.le)
      have hWeightedBound := mul_le_mul hWeight hDP (norm_nonneg _) (Real.rpow_nonneg ht₀.le _)
      have hEq : t^(k:ℝ)*(C*(mellinFarConstant ε*t^(ε/2)*Real.exp (-(ε/2)*Real.sqrt t))) =
          (C*mellinFarConstant ε)*(t^((k:ℝ)+ε/2)*Real.exp (-(ε/2)*Real.sqrt t)) := by
        rw [Real.rpow_add ht₀]
        ring
      rw [hEq] at hWeightedBound
      dsimp [G]
      rw [if_neg ht₁]
      exact hWeightedBound

end ACS12.NativeCells

end JointDifferentiatedMellin

section JointDifferentiatedLaplace

namespace ACS12.NativeCells
open MeasureTheory Set Filter ProbabilityTheory
open GammaDeficit (gamma_exp_integral integrable_gamma_exp)
open scoped Topology
set_option maxHeartbeats 1200000

theorem nativeJoint_all_real_moments {p z q : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    Integrable (fun s => nativeJointEnergy z s^q) (nativeJointMeasure p) := by
  by_cases hq : 0 ≤ q
  · exact nativeJoint_all_positive_moments hp hz hq
  · have hr : 0 < -q := by linarith only [hq]
    simpa only [neg_neg] using (nativeJoint_all_negative_moments hp hz hr).1

noncomputable def jointComplexLaplace (p z : ℝ) (t : ℂ) : ℂ :=
  complexMGF (nativeJointEnergy z) (nativeJointMeasure p) (-t)

theorem jointComplexLaplace_iteratedDeriv {p z t : ℝ} (hp : 0 < p) (hz : 0 ≤ z)
    (ht : 0 < t) (k : ℕ) :
    iteratedDeriv k (jointComplexLaplace p z) (t:ℂ) =
      (-1:ℂ)^k*((∫ ω, nativeJointEnergy z ω^k*Real.exp (-t*nativeJointEnergy z ω)
        ∂nativeJointMeasure p:ℝ):ℂ) := by
  letI := nativeJoint_probability hp
  obtain ⟨c,hc,hExp⟩ := nativeJoint_exponential_moment hp hz
  have hMem : -t ∈ interior (integrableExpSet (nativeJointEnergy z) (nativeJointMeasure p)) := by
    have hSub : Iio c ⊆ integrableExpSet (nativeJointEnergy z) (nativeJointMeasure p) := by
      intro a ha
      apply hExp.mono' (((measurable_nativeJointEnergy z).const_mul a).exp.aestronglyMeasurable)
      filter_upwards [nativeJointEnergy_ae_pos hp hz] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le hω.le)
    exact interior_maximal hSub isOpen_Iio (show -t < c by linarith only [ht,hc])
  unfold jointComplexLaplace
  rw [iteratedDeriv_comp_neg,iteratedDeriv_complexMGF (by simpa using hMem)]
  simp only [smul_eq_mul]
  congr 1
  calc
    _ = ∫ ω, ((nativeJointEnergy z ω^k*Real.exp (-t*nativeJointEnergy z ω):ℝ):ℂ)
        ∂nativeJointMeasure p := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by
        push_cast
        simp only [←Complex.ofReal_mul,←Complex.ofReal_neg]
    _ = _ := integral_complex_ofReal

/-- Weighted ordinary Gamma integration; no Taylor compensation or pole subtraction. -/
theorem jointDifferentiatedLaplace_moment {p z β : ℝ} (hp : 0 < p) (hz : 0 ≤ z)
    (k : ℕ) (hβ : β < (k:ℝ)) :
    IntegrableOn (fun t : ℝ => t^((k:ℝ)-β-1)*
      (∫ ω, nativeJointEnergy z ω^k*Real.exp (-t*nativeJointEnergy z ω) ∂nativeJointMeasure p)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, t^((k:ℝ)-β-1)*
      (∫ ω, nativeJointEnergy z ω^k*Real.exp (-t*nativeJointEnergy z ω) ∂nativeJointMeasure p)) =
      Real.Gamma ((k:ℝ)-β)*(∫ ω, nativeJointEnergy z ω^β ∂nativeJointMeasure p) := by
  let μ := nativeJointMeasure p
  letI : IsProbabilityMeasure μ := nativeJoint_probability hp
  let ν := volume.restrict (Ioi (0:ℝ))
  let r : ℝ := (k:ℝ)-β
  let Y := nativeJointEnergy z
  let F (a : NativeJointSample × ℝ) := Y a.1^k*(a.2^(r-1)*Real.exp (-Y a.1*a.2))
  have hr : 0 < r := sub_pos.mpr hβ
  have hPos : ∀ᵐ ω ∂μ, 0 < Y ω := nativeJointEnergy_ae_pos hp hz
  have hMoment : Integrable (fun ω => Y ω^β) μ := by
    by_cases h : 0 ≤ β
    · exact nativeJoint_all_positive_moments hp hz h
    · have hβ₀ : 0 < -β := neg_pos.mpr (lt_of_not_ge h)
      simpa only [neg_neg] using (nativeJoint_all_negative_moments hp hz hβ₀).1
  have hM : Measurable F := by
    have hY : Measurable (fun a : NativeJointSample × ℝ => Y a.1) :=
      (measurable_nativeJointEnergy z).comp measurable_fst
    exact (hY.pow_const k).mul ((measurable_snd.pow_const _).mul ((hY.neg.mul measurable_snd).exp))
  have hRowI : ∀ᵐ ω ∂μ, Integrable (fun t => F (ω,t)) ν := by
    filter_upwards [hPos] with ω hω
    exact (integrable_gamma_exp hr hω).const_mul (Y ω^k)
  have hRow : ∀ᵐ ω ∂μ, (∫ t, F (ω,t) ∂ν) = Real.Gamma r*Y ω^β := by
    filter_upwards [hPos] with ω hω
    dsimp [F,ν]
    rw [integral_const_mul,gamma_exp_integral hr hω]
    have hPow : Y ω^k*Y ω^(-r) = Y ω^β := by
      rw [←Real.rpow_natCast,←Real.rpow_add hω]
      congr 1
      dsimp [r]; ring
    calc
      _ = Real.Gamma r*(Y ω^k*Y ω^(-r)) := by ring
      _ = _ := by rw [hPow]
  have hFI : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
    refine ⟨hRowI,?_⟩
    apply (hMoment.const_mul (Real.Gamma r)).congr
    filter_upwards [hPos,hRow] with ω hω hR
    have hNon : ∀ᵐ t ∂ν, 0 ≤ F (ω,t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht₀ : 0 < t := ht
      exact mul_nonneg (pow_nonneg hω.le k)
        (mul_nonneg (Real.rpow_nonneg ht₀.le _) (Real.exp_pos _).le)
    rw [show (∫ t, ‖F (ω,t)‖ ∂ν) = ∫ t, F (ω,t) ∂ν from
      integral_congr_ae (hNon.mono fun t ht => Real.norm_of_nonneg ht),hR]
  have hCol (t : ℝ) : (∫ ω, F (ω,t) ∂μ) =
      t^(r-1)*(∫ ω, Y ω^k*Real.exp (-t*Y ω) ∂μ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      dsimp [F]
      rw [show -Y ω*t = -t*Y ω by ring]
      ring
  constructor
  · apply hFI.integral_prod_right.congr
    exact Eventually.of_forall hCol
  · change (∫ t, t^(r-1)*(∫ ω, Y ω^k*Real.exp (-t*Y ω) ∂μ) ∂ν) = _
    calc
      _ = ∫ t, ∫ ω, F (ω,t) ∂μ ∂ν := by simp_rw [hCol]
      _ = ∫ a, F a ∂μ.prod ν := (integral_prod_symm F hFI).symm
      _ = ∫ ω, ∫ t, F (ω,t) ∂ν ∂μ := integral_prod F hFI
      _ = _ := by rw [integral_congr_ae hRow,integral_const_mul]

end ACS12.NativeCells

end JointDifferentiatedLaplace

section JointLaplaceRealDerivative

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem complex_germ_eq_of_positive_real {f g : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : AnalyticAt ℂ f (t:ℂ)) (hg : AnalyticAt ℂ g (t:ℂ))
    (hEq : ∀ x : ℝ, 0 < x → f (x:ℂ)=g (x:ℂ)) : f =ᶠ[𝓝 (t:ℂ)] g := by
  have hAccum : (t:ℂ) ∈ closure ({w : ℂ | f w=g w}\{(t:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x := t+ε/2
    have hx : 0 < x := by dsimp [x]; linarith only [ht,hε]
    refine ⟨(x:ℂ),⟨hEq x hx,?_⟩,?_⟩
    · intro h
      have h' : (x:ℂ)=(t:ℂ) := Set.mem_singleton_iff.mp h
      have h'' := congrArg Complex.re h'
      simp only [Complex.ofReal_re] at h''
      dsimp [x] at h''
      linarith only [h'',hε]
    · rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have hX : x-t=ε/2 := by dsimp [x]; ring
      rw [abs_sub_comm,hX,abs_of_pos (half_pos hε)]
      linarith only [hε]
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  rw [frequently_nhdsWithin_iff]
  exact (mem_closure_iff_frequently.mp hAccum).mono fun w hw => ⟨hw.1,hw.2⟩

theorem jointLaplaceCarrier_real_iteratedDeriv {p z t : ℝ} (hp : 0 < p) (hz : 0 ≤ z)
    (ht : 0 < t) (k : ℕ) :
    iteratedDeriv k (jointLaplaceCarrier (p:ℂ) z) (t:ℂ) =
      (-1:ℂ)^k*((∫ ω, nativeJointEnergy z ω^k*Real.exp (-t*nativeJointEnergy z ω)
        ∂nativeJointMeasure p:ℝ):ℂ) := by
  letI := nativeJoint_probability hp
  have hPair : AnalyticAt ℂ (fun w : ℂ => ((p:ℂ),w)) (t:ℂ) := by fun_prop
  have hF : AnalyticAt ℂ (jointLaplaceCarrier (p:ℂ) z) (t:ℂ) :=
    (jointLaplaceCarrier_joint_real_analytic (p:ℂ) hz ht).fun_comp_of_eq
      (f := fun w : ℂ => ((p:ℂ),w)) hPair rfl
  obtain ⟨c,hc,hExp⟩ := nativeJoint_exponential_moment hp hz
  have hMem : -t ∈ interior (integrableExpSet (nativeJointEnergy z) (nativeJointMeasure p)) := by
    have hSub : Iio c ⊆ integrableExpSet (nativeJointEnergy z) (nativeJointMeasure p) := by
      intro a ha
      apply hExp.mono' (((measurable_nativeJointEnergy z).const_mul a).exp.aestronglyMeasurable)
      filter_upwards [nativeJointEnergy_ae_pos hp hz] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le hω.le)
    exact interior_maximal hSub isOpen_Iio (by linarith only [ht,hc] : -t < c)
  have hG : AnalyticAt ℂ (jointComplexLaplace p z) (t:ℂ) := by
    have h := analyticAt_complexMGF (X:=nativeJointEnergy z) (μ:=nativeJointMeasure p)
      (z:=-(t:ℂ)) (by simpa only [Complex.neg_re,Complex.ofReal_re] using hMem)
    exact h.comp_of_eq' (by fun_prop : AnalyticAt ℂ (fun w : ℂ => -w) (t:ℂ)) rfl
  have hEq := complex_germ_eq_of_positive_real ht hF hG (fun x hx => by
    rw [jointLaplaceCarrier_real hp hz hx]
    unfold jointComplexLaplace
    rw [←Complex.ofReal_neg,complexMGF_ofReal]
    rfl)
  rw [hEq.iteratedDeriv_eq k]
  exact jointComplexLaplace_iteratedDeriv hp hz ht k

end ACS12.NativeCells

end JointLaplaceRealDerivative

section JointDifferentiatedMoment

namespace ACS12.NativeCells
open MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem jointDifferentiatedMoment_differentiableAt {z : ℝ} {α : ℂ} (hz : 0 ≤ z) (hα : 0 < α.re)
    (k : ℕ) (hStrip : (jointDifferentiatedExponent α).re < (k:ℝ)) :
    DifferentiableAt ℂ (jointDifferentiatedMoment z k) α := by
  have hPos : 0 < ((k:ℂ)-jointDifferentiatedExponent α).re := by
    simp only [Complex.sub_re,Complex.natCast_re]
    linarith only [hStrip]
  have hAvoid (n : ℕ) : (k:ℂ)-jointDifferentiatedExponent α ≠ -(n:ℂ) := by
    intro h
    have hR := congrArg Complex.re h
    simp only [Complex.neg_re,Complex.natCast_re] at hR
    linarith only [hR,hPos,Nat.cast_nonneg (α:=ℝ) n]
  have hGamma := (Complex.differentiableAt_Gamma _ hAvoid).comp α
    (by unfold jointDifferentiatedExponent; fun_prop :
      DifferentiableAt ℂ (fun a => (k:ℂ)-jointDifferentiatedExponent a) α)
  exact ((differentiableAt_const ((-1:ℂ)^k)).div hGamma
    (Complex.Gamma_ne_zero_of_re_pos hPos)).mul
      (jointDifferentiatedIntegral_differentiableAt hz hα k hStrip)

theorem jointDifferentiatedMoment_analytic {z : ℝ} {α : ℂ} (hz : 0 ≤ z) (hα : 0 < α.re)
    (k : ℕ) (hStrip : (jointDifferentiatedExponent α).re < (k:ℝ)) :
    AnalyticAt ℂ (jointDifferentiatedMoment z k) α := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hOpen : IsOpen {a : ℂ | 0 < a.re ∧ (jointDifferentiatedExponent a).re < (k:ℝ)} :=
    have h1 : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {a : ℂ | (jointDifferentiatedExponent a).re < (k:ℝ)} :=
      isOpen_lt (show Continuous (fun a : ℂ => (jointDifferentiatedExponent a).re) by unfold jointDifferentiatedExponent; fun_prop) continuous_const
    h1.inter h2
  filter_upwards [hOpen.mem_nhds ⟨hα,hStrip⟩] with a ha
  exact jointDifferentiatedMoment_differentiableAt hz ha.1 k ha.2

theorem jointDifferentiatedMoment_real {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z)
    (k : ℕ) (hβ : (p-2)/2 < (k:ℝ)) :
    jointDifferentiatedMoment z k (p:ℂ) =
      ((∫ ω, nativeJointEnergy z ω^((p-2)/2) ∂nativeJointMeasure p:ℝ):ℂ) := by
  let β := (p-2)/2
  have hMoment := jointDifferentiatedLaplace_moment hp hz k hβ
  have hPoint (t : ℝ) (ht : 0 < t) : jointDifferentiatedKernel z k (p:ℂ) t =
      (((-1:ℝ)^k*(t^((k:ℝ)-β-1)*
        (∫ ω, nativeJointEnergy z ω^k*Real.exp (-t*nativeJointEnergy z ω) ∂nativeJointMeasure p)):ℝ):ℂ) := by
    have hExp : (k:ℂ)-jointDifferentiatedExponent (p:ℂ)-1 = (((k:ℝ)-β-1:ℝ):ℂ) := by
      dsimp [jointDifferentiatedExponent,β]
      push_cast
      ring
    unfold jointDifferentiatedKernel
    rw [hExp,jointLaplaceCarrier_real_iteratedDeriv hp hz ht k,←Complex.ofReal_cpow ht.le]
    push_cast
    ring
  have hIntegral : jointDifferentiatedIntegral z k (p:ℂ) =
      (((-1:ℝ)^k*Real.Gamma ((k:ℝ)-β)*
        (∫ ω, nativeJointEnergy z ω^β ∂nativeJointMeasure p):ℝ):ℂ) := by
    unfold jointDifferentiatedIntegral
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hPoint t (mem_Ioi.mp ht)),integral_complex_ofReal,
      integral_const_mul,hMoment.2]
    push_cast
    ring
  have hGamma : Complex.Gamma ((k:ℂ)-jointDifferentiatedExponent (p:ℂ)) =
      (Real.Gamma ((k:ℝ)-β):ℂ) := by
    have hExp : (k:ℂ)-jointDifferentiatedExponent (p:ℂ) = (((k:ℝ)-β:ℝ):ℂ) := by
      dsimp [jointDifferentiatedExponent,β]
      push_cast
      ring
    rw [hExp,Complex.Gamma_ofReal]
  have hΓ : Real.Gamma ((k:ℝ)-β) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hβ)).ne'
  have hSign : (-1:ℂ)^k*(-1:ℂ)^k = 1 := by rw [←mul_pow]; norm_num
  unfold jointDifferentiatedMoment
  rw [hIntegral,hGamma]
  push_cast
  calc
    _ = ((-1:ℂ)^k*(-1:ℂ)^k)*((∫ ω, nativeJointEnergy z ω^β ∂nativeJointMeasure p:ℝ):ℂ) := by
      field_simp [hΓ]
    _ = _ := by rw [hSign,one_mul]

end ACS12.NativeCells

end JointDifferentiatedMoment

section JointInitialScale

namespace ACS12.NativeCells
open GammaDeficit

noncomputable def nativeJointScale (p : ℝ) : ℝ :=
  (4:ℝ)^((p-2)/2)/(3*Real.Gamma (p/2))

theorem nativeJointScale_pos {p : ℝ} (hp : 0 < p) : 0 < nativeJointScale p := by
  unfold nativeJointScale
  positivity

theorem nativeJoint_initial_scale {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    nativeGammaScale p*Real.Gamma (1-p/2)/(12*sineScale p) = nativeJointScale p := by
  let θ := Real.pi*p/2
  have hθ : 0 < θ := by unfold θ; positivity
  have hθπ : θ < Real.pi := by unfold θ; nlinarith [Real.pi_pos]
  have hS : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hC : 0 < Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> dsimp only [θ] <;> nlinarith [Real.pi_pos]
  have hSin : Real.sin (Real.pi*p) = 2*Real.sin θ*Real.cos θ := by
    rw [show Real.pi*p = 2*θ by unfold θ; ring,Real.sin_two_mul]
  have hP : Real.Gamma p*Real.Gamma (1-p)*(2*Real.sin θ*Real.cos θ) = Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub p
    rw [hSin] at h
    exact (eq_div_iff (by positivity : 2*Real.sin θ*Real.cos θ ≠ 0)).mp h
  have hHalf : Real.Gamma (p/2)*Real.Gamma (1-p/2)*Real.sin θ = Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (p/2)
    rw [show Real.pi*(p/2) = θ by unfold θ; ring] at h
    exact (eq_div_iff hS.ne').mp h
  have hG : Real.Gamma (p/2)*Real.Gamma (1-p/2) =
      2*Real.Gamma p*Real.Gamma (1-p)*Real.cos θ := by
    apply mul_right_cancel₀ hS.ne'
    nlinarith only [hHalf,hP]
  have h4 : (4:ℝ)^((p-2)/2) = (2:ℝ)^(p-2) := by
    rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  have hTwo : (2:ℝ)^(p-1) = (2:ℝ)^(p-2)*2 := by
    rw [← Real.rpow_add_one (by norm_num : (2:ℝ)≠0)]
    congr 1
    ring
  unfold nativeGammaScale nativeJointScale sineScale
  change _ = (4:ℝ)^((p-2)/2)/(3*Real.Gamma (p/2))
  rw [h4,hTwo]
  have hG₀ := Real.Gamma_pos_of_pos hp
  have hG₁ := Real.Gamma_pos_of_pos (sub_pos.mpr hp₁)
  have hG₂ := Real.Gamma_pos_of_pos (by positivity : 0<p/2)
  change (2:ℝ)^(p-2)*2/Real.Gamma p*Real.Gamma (1-p/2)/
    (12*(Real.Gamma (1-p)*Real.cos θ)) = (2:ℝ)^(p-2)/(3*Real.Gamma (p/2))
  field_simp [hG₀.ne',hG₁.ne',hG₂.ne',hC.ne']
  rw [show (2-p)/2 = 1-p/2 by ring]
  linear_combination 6*hG

end ACS12.NativeCells

end JointInitialScale
