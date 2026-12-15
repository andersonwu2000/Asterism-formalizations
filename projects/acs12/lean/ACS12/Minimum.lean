import ACS12.Incidence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Moving the minimum-mass cell to the reference scale. -/

section HighSlopeScaling

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure
open GammaDeficit (lineDensity)

theorem high_imageSlope_scaled_lower {p L t u : ℝ} (hp : 2 ≤ p)
    (hL : 0 < L) (ht : 0 < t) (htu : t ≤ u) :
    (t / u) ^ (p + 1) * imageSlope p L t ≤ imageSlope p L u := by
  let c := u / t
  have hp₀ : 0 < p := by linarith only [hp]
  have hu := ht.trans_le htu
  have hc : 0 < c := div_pos hu ht
  have hc₁ : 1 ≤ c := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using htu)
  let f (s : ℝ) := imageDensity p L s * s * Real.exp (-s * t)
  let g (s : ℝ) := imageDensity p L (s / c) * (s / c) * Real.exp (-s * t)
  have hEq (s : ℝ) : g (s * c) = imageDensity p L s * s * Real.exp (-s * u) := by
    dsimp only [g]
    rw [mul_div_cancel_right₀ _ hc.ne']
    have h : -(s * c) * t = -s * u := by dsimp only [c]; field_simp [ht.ne']
    rw [h]
  have hf : IntegrableOn f (Ioi 0) := imageSlope_integrable hp₀ hL ht
  have hg : IntegrableOn g (Ioi 0) := by
    have h : IntegrableOn (fun s => g (s * c)) (Ioi 0) :=
      (imageSlope_integrable hp₀ hL hu).congr (Eventually.of_forall fun s => (hEq s).symm)
    simpa only [zero_mul] using (integrableOn_Ioi_comp_mul_right_iff g 0 hc).mp h
  have hPoint (s : ℝ) (hs : 0 < s) : c ^ (-p) * f s ≤ g s := by
    have hd := div_pos hs hc
    have hLe := div_le_self hs.le hc₁
    have h := imageDensity_div_lineDensity_antitone hp hL (mem_Ioi.mpr hd) (mem_Ioi.mpr hs) hLe
    have hρ : lineDensity p (s / c) = c ^ (1 - p) * lineDensity p s := by
      unfold lineDensity
      rw [Real.div_rpow hs.le hc.le,show 1 - p = -(p - 1) by ring,Real.rpow_neg hc.le]
      ring
    have h' := (div_le_div_iff₀ (lineDensity_pos hp₀ hs) (lineDensity_pos hp₀ hd)).mp h
    rw [hρ] at h'
    have hW : c ^ (1 - p) * imageDensity p L s ≤ imageDensity p L (s / c) :=
      (mul_le_mul_iff_right₀ (lineDensity_pos hp₀ hs)).mp (by nlinarith only [h'])
    have hS := mul_le_mul_of_nonneg_right hW (show 0 ≤ (s / c) * Real.exp (-s * t) by positivity)
    have hPow : c ^ (1 - p) / c = c ^ (-p) := by
      rw [← Real.rpow_sub_one hc.ne',show 1 - p - 1 = -p by ring]
    calc
      _ = (c ^ (1 - p) / c) * (imageDensity p L s * s * Real.exp (-s * t)) := by rw [hPow]
      _ = (c ^ (1 - p) * imageDensity p L s) * (s / c * Real.exp (-s * t)) := by ring
      _ ≤ _ := hS.trans_eq (by unfold g; ring)
  have hC := setIntegral_mono_on (hf.const_mul (c ^ (-p))) hg measurableSet_Ioi hPoint
  rw [integral_const_mul] at hC
  have hI : imageSlope p L u = c⁻¹ * ∫ s : ℝ in Ioi 0, g s := by
    unfold imageSlope
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => (hEq s).symm),
      integral_comp_mul_right_Ioi g 0 hc,zero_mul,smul_eq_mul]
  have hPow : (t / u) ^ (p + 1) = c⁻¹ * c ^ (-p) := by
    have hFrac : t / u = c⁻¹ := by unfold c; rw [inv_div]
    rw [hFrac,Real.inv_rpow hc.le,Real.rpow_add hc,Real.rpow_one,mul_inv_rev,
      Real.rpow_neg hc.le]
  rw [hI,hPow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hc.le)

end ACS12.Pressure

end HighSlopeScaling

section HighPotentialScaling

namespace ACS12.Pressure

open Set MeasureTheory Filter CenteredCircle.AllN
open GammaMeasure

theorem high_imagePotential_scaled_upper {p L t u : ℝ} (hp : 2 ≤ p)
    (hL : 0 < L) (ht : 0 < t) (htu : t ≤ u) :
    imagePotential p L u ≤ (t / u) ^ 2 * imagePotential p L t := by
  let c := u / t
  have hp₀ := (by linarith only [hp] : 0 < p)
  have hu := ht.trans_le htu
  have hc : 0 < c := div_pos hu ht
  have hc₁ : 1 ≤ c := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using htu)
  let f (s : ℝ) := imageDensity p L s * Real.exp (-s * t)
  let g (s : ℝ) := imageDensity p L (s / c) * Real.exp (-s * t)
  have hEq (s : ℝ) : g (s * c) = imageDensity p L s * Real.exp (-s * u) := by
    dsimp only [g]
    rw [mul_div_cancel_right₀ _ hc.ne']
    congr 2
    dsimp only [c]
    field_simp [ht.ne']
  have hf : IntegrableOn f (Ioi 0) := imagePotential_integrable hp₀ hL ht
  have hg : IntegrableOn g (Ioi 0) := by
    have h : IntegrableOn (fun s => g (s * c)) (Ioi 0) :=
      (imagePotential_integrable hp₀ hL hu).congr (Eventually.of_forall fun s => (hEq s).symm)
    simpa only [zero_mul] using (integrableOn_Ioi_comp_mul_right_iff g 0 hc).mp h
  have hPoint (s : ℝ) (hs : 0 < s) : g s ≤ c⁻¹ * f s := by
    have hS := div_pos hs hc
    have h := imageDensity_div_monotone hp hL
      (mem_Ioi.mpr hS) (mem_Ioi.mpr hs) (div_le_self hs.le hc₁)
    have h' := (div_le_iff₀ hS).mp h
    have hW : imageDensity p L (s / c) ≤ c⁻¹ * imageDensity p L s := by
      have hE : imageDensity p L s / s * (s / c) = c⁻¹ * imageDensity p L s := by field_simp [hs.ne',hc.ne']
      rwa [hE] at h'
    simpa only [g,f,mul_assoc] using mul_le_mul_of_nonneg_right hW (Real.exp_pos (-s * t)).le
  have hCmp := setIntegral_mono_on hg (hf.const_mul (c⁻¹)) measurableSet_Ioi hPoint
  rw [integral_const_mul] at hCmp
  have hI : imagePotential p L u = c⁻¹ * ∫ s : ℝ in Ioi 0, g s := by
    unfold imagePotential
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => (hEq s).symm),
      integral_comp_mul_right_Ioi g 0 hc,zero_mul,smul_eq_mul]
  have hF : c⁻¹ * c⁻¹ = (t / u) ^ 2 := by
    rw [show t / u = c⁻¹ by unfold c; rw [inv_div],pow_two]
  rw [hI,← hF,mul_assoc]
  exact mul_le_mul_of_nonneg_left hCmp (inv_nonneg.mpr hc.le)

end ACS12.Pressure

end HighPotentialScaling

section HighLaplaceDerivative

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory CenteredCircle.AllN

theorem sourceLaplaceMoment_deriv {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) (j : ℕ) :
    HasDerivAt (sourceLaplaceMoment p L j) (-sourceLaplaceMoment p L (j + 1) t) t := by
  let c := t / 2
  let g (s : ℝ) := imageDensity p L s * s ^ j * Real.exp (-s * c)
  have hc : 0 < c := half_pos ht
  obtain ⟨C,hC,hB⟩ := Pressure.imageDensity_linear_exp_bound hp hL hc
  have hM : Measurable g := by unfold g; exact
    (((continuous_imageDensity hp hL).measurable.mul (measurable_id.pow_const j)).mul (by fun_prop))
  have hBound (s : ℝ) (hs : 0 < s) : |g s| ≤ C * s ^ (j + 1) := by
    have hExp : Real.exp (c * s) * Real.exp (-s * c) = 1 := by
      rw [← Real.exp_add,show c * s + -s * c = 0 by ring,Real.exp_zero]
    have h := mul_le_mul_of_nonneg_right (hB s hs)
      (show 0 ≤ s ^ j * Real.exp (-s * c) by positivity)
    have hg₀ : 0 ≤ g s := by
      unfold g
      exact mul_nonneg (mul_nonneg (imageDensity_pos hp hL hs).le (pow_nonneg hs.le _)) (Real.exp_pos _).le
    rw [abs_of_nonneg hg₀]
    calc
      _ ≤ (C * s * Real.exp (c * s)) * (s ^ j * Real.exp (-s * c)) := by simpa only [g,mul_assoc] using h
      _ = C * s ^ (j + 1) * (Real.exp (c * s) * Real.exp (-s * c)) := by rw [pow_succ]; ring
      _ = _ := by rw [hExp,mul_one]
  have h := hasDerivAt_weighted_laplace g C (j + 1) hM hC hBound
    (show 0 < t - c by unfold c; linarith only [ht])
  have hComp := h.comp t ((hasDerivAt_id t).sub_const c)
  have hFun (u : ℝ) :
      (∫ s : ℝ in Ioi 0, g s * Real.exp (-s * (u - c))) = sourceLaplaceMoment p L j u := by
    unfold sourceLaplaceMoment
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      have hE : Real.exp (-s * c) * Real.exp (-s * (u - c)) = Real.exp (-s * u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [g]
      rw [mul_assoc, hE]
  have hVal :
      (∫ s : ℝ in Ioi 0, s * g s * Real.exp (-s * (t - c))) =
        sourceLaplaceMoment p L (j + 1) t := by
    unfold sourceLaplaceMoment
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      have hE : Real.exp (-s * c) * Real.exp (-s * (t - c)) = Real.exp (-s * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [g]
      calc
        _ = imageDensity p L s * s ^ (j + 1) * (Real.exp (-s * c) * Real.exp (-s * (t - c))) := by rw [pow_succ]; ring
        _ = _ := by rw [hE]
  simp only [Function.comp_def,hFun,mul_one,hVal] at hComp
  exact hComp

end ACS12.GammaMeasure

end HighLaplaceDerivative

section PressureScaling

namespace ACS12.Pressure

open Set MeasureTheory Filter CenteredCircle.AllN
open GammaDeficit (lineDensity)
open GammaMeasure (imageDensity imageDensity_pos imageDensity_two imageDensity_div_lineDensity_strictMono
  lineDensity_pos imagePotential imagePotential_integrable imagePotential_pos imageSlope)

theorem imagePotential_scaled_upper {p L t u : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ht : 0 < t) (htu : t ≤ u) :
    imagePotential p L u ≤ (t / u) ^ p * imagePotential p L t := by
  let c := u / t
  have hp₀ := zero_lt_one.trans_le hp
  have hu := ht.trans_le htu
  have hc : 0 < c := div_pos hu ht
  have hc₁ : 1 ≤ c := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using htu)
  let f (s : ℝ) := imageDensity p L s * Real.exp (-s * t)
  let g (s : ℝ) := imageDensity p L (s / c) * Real.exp (-s * t)
  have hEq (s : ℝ) : g (s * c) = imageDensity p L s * Real.exp (-s * u) := by
    dsimp only [g]
    rw [mul_div_cancel_right₀ _ hc.ne']
    congr 2
    dsimp only [c]
    field_simp [ht.ne']
  have hf : IntegrableOn f (Ioi 0) := imagePotential_integrable hp₀ hL ht
  have hg : IntegrableOn g (Ioi 0) := by
    have h : IntegrableOn (fun s => g (s * c)) (Ioi 0) :=
      (imagePotential_integrable hp₀ hL hu).congr (Eventually.of_forall fun s => (hEq s).symm)
    simpa only [zero_mul] using (integrableOn_Ioi_comp_mul_right_iff g 0 hc).mp h
  have hRat : MonotoneOn (fun s => imageDensity p L s / lineDensity p s) (Ioi 0) := by
    rcases hp₂.eq_or_lt with rfl | hp₂'
    · intro s hs t ht h
      have h₂ (x : ℝ) : lineDensity 2 x = x := by norm_num [lineDensity,Real.Gamma_two]
      simp only [imageDensity_two hL hs,imageDensity_two hL ht,h₂,
        div_self (show 0 < s from hs).ne',div_self (show 0 < t from ht).ne',le_rfl]
    · exact (imageDensity_div_lineDensity_strictMono hp hp₂' hL).monotoneOn
  have hPoint (s : ℝ) (hs : 0 < s) : g s ≤ c ^ (1 - p) * f s := by
    have hS := div_pos hs hc
    have h := hRat (mem_Ioi.mpr hS) (mem_Ioi.mpr hs) (div_le_self hs.le hc₁)
    have hR : lineDensity p (s / c) = lineDensity p s * c ^ (1 - p) := by
      unfold lineDensity
      rw [Real.div_rpow hs.le hc.le,show 1 - p = -(p - 1) by ring,Real.rpow_neg hc.le]
      ring
    dsimp only at h
    have h' := (div_le_iff₀ (lineDensity_pos hp₀ hS)).mp h
    rw [hR,← mul_assoc,div_mul_cancel₀] at h'
    · simpa only [g,f,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_right h' (Real.exp_pos (-s * t)).le
    · exact (lineDensity_pos hp₀ hs).ne'
  have hCmp := setIntegral_mono_on hg (hf.const_mul (c ^ (1 - p))) measurableSet_Ioi hPoint
  rw [integral_const_mul] at hCmp
  have hI : imagePotential p L u = c⁻¹ * ∫ s : ℝ in Ioi 0, g s := by
    unfold imagePotential
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => (hEq s).symm),
      integral_comp_mul_right_Ioi g 0 hc,zero_mul,smul_eq_mul]
  have hF : c⁻¹ * c ^ (1 - p) = (t / u) ^ p := by
    rw [show t / u = c⁻¹ by unfold c; rw [inv_div],Real.inv_rpow hc.le,
      ← Real.rpow_neg hc.le,← Real.rpow_neg_one,← Real.rpow_add hc]
    congr 1
    ring
  rw [hI,← hF,mul_assoc]
  exact mul_le_mul_of_nonneg_left hCmp (inv_nonneg.mpr hc.le)

end ACS12.Pressure

end PressureScaling

section PressureInverseScale

namespace ACS12.Pressure

open Set MeasureTheory Filter CenteredCircle.AllN
open GammaMeasure (imageDensity_pos continuous_imageDensity imageDensity_linear_bound
  imagePotential imagePotential_pos imagePotential_integrable imageSlope imageSlope_integrable)

theorem imagePotential_deriv {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (imagePotential p L) (-imageSlope p L t) t := by
  obtain ⟨C,hC,hB⟩ := imageDensity_linear_bound hp hp₂ hL
  have h := hasDerivAt_weighted_laplace (GammaMeasure.imageDensity p L) C 1
    (continuous_imageDensity hp hL).measurable hC
    (fun s hs => by rw [abs_of_pos (imageDensity_pos hp hL hs),pow_one]; exact hB s hs) ht
  refine h.congr_deriv ?_
  unfold imageSlope
  congr 2
  funext u
  ring

theorem imagePotential_strictAnti {p L : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    StrictAntiOn (imagePotential p L) (Ioi 0) := by
  intro x hx y hy h
  have hx₀ : 0 < x := hx
  have hy₀ : 0 < y := hy
  have hp₀ := zero_lt_one.trans_le hp
  have hK := imagePotential_pos hp₀ hL hx₀
  have hR : (x / y) ^ p < 1 := by
    have hxy := div_lt_one hy₀ |>.mpr h
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (div_nonneg hx₀.le hy₀.le) hxy hp₀
  exact (imagePotential_scaled_upper hp hp₂ hL hx₀ h.le).trans_lt (mul_lt_of_lt_one_left hK hR)

theorem exists_imagePotential_eq {p L c : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L) (hc : 0 < c) :
    ∃ t > 0, imagePotential p L t = c := by
  let k := imagePotential p L
  let r := (k 1 / c) ^ (1 / p)
  let x := min 1 r
  let y := max 1 r
  have hp₀ := zero_lt_one.trans_le hp
  have hK := imagePotential_pos hp₀ hL zero_lt_one
  have hD : 0 < k 1 / c := div_pos hK hc
  have hr : 0 < r := Real.rpow_pos_of_pos hD _
  have hx : 0 < x := lt_min zero_lt_one hr
  have hy : 0 < y := zero_lt_one.trans_le (le_max_left _ _)
  have hPow : r ^ (-p) * k 1 = c := by
    unfold r
    rw [← Real.rpow_mul hD.le,show (1 / p) * (-p) = -1 by field_simp [hp₀.ne'],Real.rpow_neg_one,inv_div]
    exact div_mul_cancel₀ _ hK.ne'
  have hL₁ : r ^ (-p) * k 1 ≤ k x := by
    have hS := imagePotential_scaled_upper hp hp₂ hL hx (min_le_left 1 r)
    change k 1 ≤ (x / 1) ^ p * k x at hS
    rw [div_one] at hS
    have hX : x ^ (-p) * k 1 ≤ k x := by
      rw [Real.rpow_neg hx.le,← div_eq_inv_mul]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx p)).mpr (by simpa only [mul_comm] using hS)
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx (min_le_right 1 r) (neg_nonpos.mpr hp₀.le)) hK.le).trans hX
  have hL₂ : k y ≤ r ^ (-p) * k 1 := by
    have hS := imagePotential_scaled_upper hp hp₂ hL zero_lt_one (le_max_left 1 r)
    change k y ≤ (1 / y) ^ p * k 1 at hS
    rw [one_div,Real.inv_rpow hy.le,← Real.rpow_neg hy.le] at hS
    exact hS.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr (le_max_right 1 r) (neg_nonpos.mpr hp₀.le)) hK.le)
  rw [hPow] at hL₁ hL₂
  have hxy : x ≤ y := (min_le_left 1 r).trans (le_max_left _ _)
  have hCont : ContinuousOn k (Icc x y) := by
    intro t ht
    exact (imagePotential_deriv hp₀ hp₂ hL (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hEq⟩ := intermediate_value_Icc' hxy hCont ⟨hL₂,hL₁⟩
  exact ⟨t,hx.trans_le ht.1,hEq⟩

theorem imageSlope_mul_potential_le {p L t u : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htu : t ≤ u) :
    imageSlope p L u * imagePotential p L t ≤ imageSlope p L t * imagePotential p L u := by
  let A (x s : ℝ) := GammaMeasure.imageDensity p L s * Real.exp (-s * x)
  have hu := ht.trans_le htu
  have hI (x : ℝ) (hx : 0 < x) : IntegrableOn (A x) (Ioi 0) :=
    imagePotential_integrable hp hL hx
  have hS (x : ℝ) (hx : 0 < x) : IntegrableOn (fun s => A x s * s) (Ioi 0) := by
    simpa only [A,mul_right_comm] using imageSlope_integrable hp hL hx
  have hE (x : ℝ) : (∫ s : ℝ in Ioi 0, A x s * s) = imageSlope p L x := by
    simp only [A,imageSlope,mul_right_comm]
  have hRat : MonotoneOn (fun s => A t s / A u s) (Ioi 0) := by
    have hR (s : ℝ) (hs : 0 < s) : A t s / A u s = Real.exp ((u - t) * s) := by
      dsimp only [A]
      rw [mul_div_mul_left _ _ (imageDensity_pos hp hL hs).ne',← Real.exp_sub]
      congr 1
      ring
    intro s hs v hv h
    dsimp only
    rw [hR s hs,hR v hv]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr htu))
  have h := likelihood_test_mono (hI u hu) (hI t ht) (hS u hu) (hS t ht)
    (fun s hs => mul_pos (imageDensity_pos hp hL hs) (Real.exp_pos _)) hRat
    (show MonotoneOn (fun s : ℝ => s) (Ioi 0) by intro s hs v hv h; exact h)
  rw [hE,hE] at h
  exact h

theorem imageSlope_mul_le_double {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) (ht : 0 < t) :
    t * imageSlope p L t ≤ 2 * imagePotential p L t := by
  let A (s : ℝ) := GammaMeasure.imageDensity p L s * Real.exp (-s * t)
  let B (s : ℝ) := s * Real.exp (-s * t)
  have hA : IntegrableOn A (Ioi 0) := imagePotential_integrable hp hL ht
  have hA' : IntegrableOn (fun s => A s * s) (Ioi 0) := by
    simpa only [A,mul_right_comm] using imageSlope_integrable hp hL ht
  have hB : IntegrableOn B (Ioi 0) := by simpa only [B,pow_one] using integrable_power_exponential 1 t ht
  have hE (s : ℝ) : B s * s = s ^ 2 * Real.exp (-s * t) := by dsimp only [B]; ring
  have hB' : IntegrableOn (fun s => B s * s) (Ioi 0) := (integrable_power_exponential 2 t ht).congr
    (Eventually.of_forall fun s => (hE s).symm)
  have hRat : MonotoneOn (fun s => B s / A s) (Ioi 0) := by
    have hR (s : ℝ) : B s / A s = (GammaMeasure.imageDensity p L s / s)⁻¹ := by
      rw [inv_div]
      exact mul_div_mul_right _ _ (Real.exp_pos (-s * t)).ne'
    intro s hs u hu h
    dsimp only
    rw [hR,hR]
    exact (inv_le_inv₀ (div_pos (imageDensity_pos hp hL hs) hs)
      (div_pos (imageDensity_pos hp hL hu) hu)).mpr
        (GammaMeasure.imageDensity_div_antitone hp hp₂ hL hs hu h)
  have h := likelihood_test_mono hA hB hA' hB' (fun s hs => mul_pos (imageDensity_pos hp hL hs) (Real.exp_pos _)) hRat
    (show MonotoneOn (fun s : ℝ => s) (Ioi 0) by intro s hs v hv h; exact h)
  have hR : (∫ s : ℝ in Ioi 0, B s) = 1 / t ^ 2 := by
    simpa [B] using integral_power_exponential 1 t ht
  have hR' : (∫ s : ℝ in Ioi 0, B s * s) = 2 / t ^ 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hE s),integral_power_exponential 2 t ht]
    norm_num
  have hA'E : (∫ s : ℝ in Ioi 0, A s * s) = imageSlope p L t := by
    simp only [A,imageSlope,mul_right_comm]
  rw [hR,hR',hA'E] at h
  change imageSlope p L t * (1 / t ^ 2) ≤ (2 / t ^ 3) * imagePotential p L t at h
  have h' := mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 3)
  have h₁ : imageSlope p L t * (1 / t ^ 2) * t ^ 3 = t * imageSlope p L t := by field_simp [ht.ne']
  have h₂ : 2 / t ^ 3 * imagePotential p L t * t ^ 3 = 2 * imagePotential p L t := by field_simp [ht.ne']
  rwa [h₁,h₂] at h'

theorem imageSlope_pos {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    0 < imageSlope p L t := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  letI : NeZero μ := ⟨positiveHalfLine_ne_zero⟩
  have h := integral_strict_of_ae_lt μ (integrable_zero _ _ μ) (imageSlope_integrable hp hL ht) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_pos (mul_pos (imageDensity_pos hp hL hs) hs) (Real.exp_pos _))
  simpa only [imageSlope,Pi.zero_apply,integral_zero] using h

end ACS12.Pressure

end PressureInverseScale

section HighInverseScale

namespace ACS12.Pressure

open Set MeasureTheory Filter CenteredCircle.AllN
open GammaMeasure

theorem imagePotential_deriv_all {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (imagePotential p L) (-imageSlope p L t) t := by
  have h0 : sourceLaplaceMoment p L 0 = imagePotential p L := by
    funext u
    simp only [sourceLaplaceMoment,imagePotential,pow_zero,mul_one]
  have h := sourceLaplaceMoment_deriv hp hL ht 0
  rw [h0] at h
  simpa only [sourceLaplaceMoment,imageSlope,Nat.zero_add,pow_one] using h

theorem high_imagePotential_strictAnti {p L : ℝ} (hp : 2 ≤ p) (hL : 0 < L) :
    StrictAntiOn (imagePotential p L) (Ioi 0) := by
  intro x hx y hy h
  have hx₀ : 0 < x := hx
  have hy₀ : 0 < y := hy
  have hp₀ := (by linarith only [hp] : 0 < p)
  have hK := imagePotential_pos hp₀ hL hx₀
  have hR : (x / y) ^ 2 < 1 := by
    have hxy := div_lt_one hy₀ |>.mpr h
    simpa only [one_pow] using pow_lt_pow_left₀ hxy (div_nonneg hx₀.le hy₀.le) (by decide : (2 : ℕ) ≠ 0)
  exact (high_imagePotential_scaled_upper hp hL hx₀ h.le).trans_lt (mul_lt_of_lt_one_left hK hR)

theorem high_exists_imagePotential_eq {p L c : ℝ} (hp : 2 ≤ p) (hL : 0 < L) (hc : 0 < c) :
    ∃ t > 0, imagePotential p L t = c := by
  let k := imagePotential p L
  let r := (k 1 / c) ^ (1 / 2 : ℝ)
  let x := min 1 r
  let y := max 1 r
  have hp₀ := (by linarith only [hp] : 0 < p)
  have hK := imagePotential_pos hp₀ hL zero_lt_one
  have hD : 0 < k 1 / c := div_pos hK hc
  have hr : 0 < r := Real.rpow_pos_of_pos hD _
  have hx : 0 < x := lt_min zero_lt_one hr
  have hy : 0 < y := zero_lt_one.trans_le (le_max_left _ _)
  have hPow : r ^ (-(2 : ℝ)) * k 1 = c := by
    unfold r
    rw [← Real.rpow_mul hD.le,show (1 / 2 : ℝ) * (-(2 : ℝ)) = -1 by norm_num,Real.rpow_neg_one,inv_div]
    exact div_mul_cancel₀ _ hK.ne'
  have hL₁ : r ^ (-(2 : ℝ)) * k 1 ≤ k x := by
    have hS := high_imagePotential_scaled_upper hp hL hx (min_le_left 1 r)
    norm_num only [Real.rpow_two] at hS ⊢
    change k 1 ≤ (x / 1) ^ 2 * k x at hS
    rw [div_one] at hS
    have hX : x ^ (-(2 : ℝ)) * k 1 ≤ k x := by
      rw [Real.rpow_neg hx.le,← div_eq_inv_mul]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx 2)).mpr (by simpa only [mul_comm,Real.rpow_two] using hS)
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx (min_le_right 1 r) (by norm_num : -(2 : ℝ) ≤ 0)) hK.le).trans hX
  have hL₂ : k y ≤ r ^ (-(2 : ℝ)) * k 1 := by
    have hS := high_imagePotential_scaled_upper hp hL zero_lt_one (le_max_left 1 r)
    change k y ≤ (1 / y) ^ 2 * k 1 at hS
    rw [← Real.rpow_two (1 / y)] at hS
    rw [one_div,Real.inv_rpow hy.le,← Real.rpow_neg hy.le] at hS
    exact hS.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr (le_max_right 1 r) (by norm_num : -(2 : ℝ) ≤ 0)) hK.le)
  rw [hPow] at hL₁ hL₂
  have hxy : x ≤ y := (min_le_left 1 r).trans (le_max_left _ _)
  have hCont : ContinuousOn k (Icc x y) := by
    intro t ht
    exact (imagePotential_deriv_all hp₀ hL (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hEq⟩ := intermediate_value_Icc' hxy hCont ⟨hL₂,hL₁⟩
  exact ⟨t,hx.trans_le ht.1,hEq⟩

end ACS12.Pressure

end HighInverseScale

section PressureMinimumGeometry

namespace ACS12.Pressure

open Set CenteredCircle.AllN
open GammaMeasure (imagePotential imagePotential_pos imagePotential_samples_summable
  imageSlope imageSlope_samples_hasSum imageSelf imageSelf_eq_tail)

noncomputable def nonselfRayRow {n : ℕ} (L : ℝ) (m d : Fin n → ℝ) (i : Fin n)
    (K : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, m j * imageTail K L (d j)

theorem rayRow_split_self {n : ℕ} {L : ℝ} (m d : Fin n → ℝ) (i : Fin n) (K : ℝ → ℝ)
    (h : d i = L) :
    (∑ j, m j * imageTail K L (d j)) = nonselfRayRow L m d i K + m i * imageTail K L L := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),h]
  rfl

theorem original_nonself_rows {n : ℕ} {p : ℝ} (hp : 0 < p) (F : Configuration n p)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) (i : Fin n) :
    let S := C.source
    let L := S.period
    let C₀ := F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2)
    let R (d : Fin n → ℝ) (K : ℝ → ℝ) := nonselfRayRow L S.mass d i K
    R (S.forwardDistance i) (imagePotential p L) + R (fun j => S.forwardDistance j i) (imagePotential p L) = C₀ ∧
      R (S.forwardDistance i) (imageSlope p L) = R (fun j => S.forwardDistance j i) (imageSlope p L) := by
  let S := C.source
  let L := S.period
  have hR := F.chart_radial_images C hp i
  have hT := F.chart_torque_images C hp i
  unfold AnchoredCircleSource.forwardExterior AnchoredCircleSource.backwardExterior at hR hT
  have hF (K : ℝ → ℝ) := rayRow_split_self S.mass (S.forwardDistance i) i K (S.forwardDistance_self i)
  have hB (K : ℝ → ℝ) := rayRow_split_self S.mass (fun j => S.forwardDistance j i) i K (S.forwardDistance_self i)
  change (∑ j, S.mass j * imageTail (imagePotential p L) L (S.forwardDistance i j)) +
    (∑ j, S.mass j * imageTail (imagePotential p L) L (S.forwardDistance j i)) = _ at hR
  change (∑ j, S.mass j * imageTail (imageSlope p L) L (S.forwardDistance i j)) -
    (∑ j, S.mass j * imageTail (imageSlope p L) L (S.forwardDistance j i)) = _ at hT
  rw [hF,hB,imageSelf_eq_tail] at hR
  rw [hF,hB] at hT
  constructor
  · dsimp only
    linarith only [hR]
  · dsimp only
    linarith only [hT]

theorem nonselfRayRow_point_le {n : ℕ} {L : ℝ} (hL : 0 < L) (m d : Fin n → ℝ)
    (hm : ∀ j, 0 ≤ m j) (hd : ∀ j, 0 < d j) {i j : Fin n} (hj : j ≠ i) {K : ℝ → ℝ}
    (hK : ∀ x > 0, 0 ≤ K x) (hS : Summable (fun q : ℕ => K (d j + (q : ℝ) * L))) :
    m j * K (d j) ≤ nonselfRayRow L m d i K := by
  have hTerm : K (d j) ≤ imageTail K L (d j) := by
    have h := hS.le_tsum 0 (fun q _ =>
      hK _ (add_pos_of_pos_of_nonneg (hd j) (mul_nonneg (Nat.cast_nonneg q) hL.le)))
    simpa only [imageTail,Nat.cast_zero,zero_mul,add_zero] using h
  apply (mul_le_mul_of_nonneg_left hTerm (hm j)).trans
  apply Finset.single_le_sum _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  intro k _
  exact mul_nonneg (hm k) (tsum_nonneg fun q =>
    hK _ (add_pos_of_pos_of_nonneg (hd k) (mul_nonneg (Nat.cast_nonneg q) hL.le)))

theorem minimumTorque_gap_lower {n : ℕ} {p L t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (m d e : Fin n → ℝ) (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    {i j : Fin n} (hj : j ≠ i) (hMin : ∀ k, m i ≤ m k)
    (hR : nonselfRayRow L m d i (imagePotential p L) ≤ m i * imagePotential p L t)
    (hT : nonselfRayRow L m d i (imageSlope p L) = nonselfRayRow L m e i (imageSlope p L)) :
    (∀ k, k ≠ i → t ≤ d k) ∧ t * (m j / m i) ^ (1 / 3 : ℝ) ≤ e j := by
  let k := imagePotential p L
  let U := imageSlope p L
  let a := m i
  let r := m j
  let g := e j
  have hp₀ := zero_lt_one.trans_le hp
  have ha := hm i
  have hr := hm j
  have hg := he j
  have hK (x : ℝ) (hx : 0 < x) : 0 < k x := imagePotential_pos hp₀ hL hx
  have hU (x : ℝ) (hx : 0 < x) : 0 < U x := imageSlope_pos hp₀ hL hx
  have hD (l : Fin n) (hl : l ≠ i) : t ≤ d l := by
    have h := nonselfRayRow_point_le hL m d (fun j => (hm j).le) hd hl
      (fun x hx => (hK x hx).le) (imagePotential_samples_summable hp₀ hL (hd l))
    have hC := (mul_le_mul_of_nonneg_right (hMin l) (hK _ (hd l)).le).trans (h.trans hR)
    have hB := (mul_le_mul_iff_right₀ ha).mp hC
    by_contra! h'
    exact (imagePotential_strictAnti hp hp₂ hL (hd l) ht h').not_ge hB
  refine ⟨hD,?_⟩
  have hTS : nonselfRayRow L m d i U ≤ (U t / k t) * nonselfRayRow L m d i k := by
    unfold nonselfRayRow
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    rw [mul_left_comm (U t / k t)]
    apply mul_le_mul_of_nonneg_left _ (hm l).le
    unfold imageTail
    rw [← tsum_mul_left]
    apply (imageSlope_samples_hasSum hp₀ hL (hd l)).summable.tsum_le_tsum _
      ((imagePotential_samples_summable hp₀ hL (hd l)).mul_left _)
    intro q
    let x := d l + (q : ℝ) * L
    have hx : t ≤ x := (hD l (Finset.mem_erase.mp hl).1).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hL.le))
    have h := imageSlope_mul_potential_le hp₀ hL ht hx
    apply (mul_le_mul_iff_left₀ (hK t ht)).mp
    have hE : U t / k t * k x * k t = U t * k x := by field_simp [(hK t ht).ne']
    rw [hE]
    exact h
  have hOpp := nonselfRayRow_point_le hL m e (fun j => (hm j).le) he hj
    (fun x hx => (hU x hx).le) (imageSlope_samples_hasSum hp₀ hL hg).summable
  have hTermBound : r * U g ≤ a * U t := by
    have h := hOpp.trans (hT ▸ hTS)
    have h' := mul_le_mul_of_nonneg_left hR (div_nonneg (hU t ht).le (hK t ht).le)
    have hE : U t / k t * (a * k t) = a * U t := by field_simp [(hK t ht).ne']
    exact h.trans (h'.trans_eq hE)
  have htG : t ≤ g := by
    by_contra! h
    have hA := imageSlope_mul_potential_le hp₀ hL hg h.le
    have hB := imagePotential_strictAnti hp hp₂ hL hg ht h
    have hC := mul_lt_mul_of_pos_left hB (hU g hg)
    have hD := lt_of_mul_lt_mul_right (hA.trans_lt hC) (hK g hg).le
    exact ((mul_lt_mul_of_pos_left hD ha).trans_le (mul_le_mul_of_nonneg_right (hMin j) (hU g hg).le)).not_ge hTermBound
  have h := imageSlope_scaled_lower hp₀ hp₂ hL ht htG
  have h₁ := mul_le_mul_of_nonneg_left h hr.le
  have h₂ : r * (t / g) ^ 3 ≤ a := by
    apply (mul_le_mul_iff_left₀ (hU t ht)).mp
    linarith only [h₁,hTermBound]
  let u := (r / a) ^ (1 / 3 : ℝ)
  have hCube : u ^ 3 = r / a := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul (div_nonneg hr.le ha.le)]
    norm_num [r,a]
  change t * u ≤ g
  by_contra! hBad
  have hBad₃ := pow_lt_pow_left₀ hBad hg.le (by decide : (3 : ℕ) ≠ 0)
  rw [mul_pow,hCube] at hBad₃
  rw [div_pow] at h₂
  have h₂' : r * t ^ 3 ≤ a * g ^ 3 := by
    apply (div_le_iff₀ (pow_pos hg 3)).mp
    simpa only [mul_div_assoc] using h₂
  have hBad' := (lt_div_iff₀ ha).mp (show g ^ 3 < (t ^ 3 * r) / a by simpa only [mul_div_assoc] using hBad₃)
  nlinarith only [h₂',hBad']

end ACS12.Pressure

end PressureMinimumGeometry

section HighMinimumGeometry

namespace ACS12.Pressure

open Set CenteredCircle.AllN
open GammaMeasure

theorem high_minimumTorque_gap_lower {n : ℕ} {p L t : ℝ} (hp : 2 ≤ p) (hL : 0 < L)
    (ht : 0 < t) (m d e : Fin n → ℝ) (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    {i j : Fin n} (hj : j ≠ i) (hMin : ∀ k, m i ≤ m k)
    (hR : nonselfRayRow L m d i (imagePotential p L) ≤ m i * imagePotential p L t)
    (hT : nonselfRayRow L m d i (imageSlope p L) = nonselfRayRow L m e i (imageSlope p L)) :
    (∀ k, k ≠ i → t ≤ d k) ∧ t * (m j / m i) ^ (1 / (p + 1) : ℝ) ≤ e j := by
  let k := imagePotential p L
  let U := imageSlope p L
  let a := m i
  let r := m j
  let g := e j
  have hp₀ := (by linarith only [hp] : 0 < p)
  have ha := hm i
  have hr := hm j
  have hg := he j
  have hK (x : ℝ) (hx : 0 < x) : 0 < k x := imagePotential_pos hp₀ hL hx
  have hU (x : ℝ) (hx : 0 < x) : 0 < U x := imageSlope_pos hp₀ hL hx
  have hD (l : Fin n) (hl : l ≠ i) : t ≤ d l := by
    have h := nonselfRayRow_point_le hL m d (fun j => (hm j).le) hd hl
      (fun x hx => (hK x hx).le) (imagePotential_samples_summable hp₀ hL (hd l))
    have hC := (mul_le_mul_of_nonneg_right (hMin l) (hK _ (hd l)).le).trans (h.trans hR)
    have hB := (mul_le_mul_iff_right₀ ha).mp hC
    by_contra! h'
    exact (high_imagePotential_strictAnti hp hL (hd l) ht h').not_ge hB
  refine ⟨hD,?_⟩
  have hTS : nonselfRayRow L m d i U ≤ (U t / k t) * nonselfRayRow L m d i k := by
    unfold nonselfRayRow
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    rw [mul_left_comm (U t / k t)]
    apply mul_le_mul_of_nonneg_left _ (hm l).le
    unfold imageTail
    rw [← tsum_mul_left]
    apply (imageSlope_samples_hasSum hp₀ hL (hd l)).summable.tsum_le_tsum _
      ((imagePotential_samples_summable hp₀ hL (hd l)).mul_left _)
    intro q
    let x := d l + (q : ℝ) * L
    have hx : t ≤ x := (hD l (Finset.mem_erase.mp hl).1).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hL.le))
    have h := imageSlope_mul_potential_le hp₀ hL ht hx
    apply (mul_le_mul_iff_left₀ (hK t ht)).mp
    have hE : U t / k t * k x * k t = U t * k x := by field_simp [(hK t ht).ne']
    rw [hE]
    exact h
  have hOpp := nonselfRayRow_point_le hL m e (fun j => (hm j).le) he hj
    (fun x hx => (hU x hx).le) (imageSlope_samples_hasSum hp₀ hL hg).summable
  have hTermBound : r * U g ≤ a * U t := by
    have h := hOpp.trans (hT ▸ hTS)
    have h' := mul_le_mul_of_nonneg_left hR (div_nonneg (hU t ht).le (hK t ht).le)
    have hE : U t / k t * (a * k t) = a * U t := by field_simp [(hK t ht).ne']
    exact h.trans (h'.trans_eq hE)
  have htG : t ≤ g := by
    by_contra! h
    have hA := imageSlope_mul_potential_le hp₀ hL hg h.le
    have hB := high_imagePotential_strictAnti hp hL hg ht h
    have hC := mul_lt_mul_of_pos_left hB (hU g hg)
    have hD := lt_of_mul_lt_mul_right (hA.trans_lt hC) (hK g hg).le
    exact ((mul_lt_mul_of_pos_left hD ha).trans_le (mul_le_mul_of_nonneg_right (hMin j) (hU g hg).le)).not_ge hTermBound
  have h := high_imageSlope_scaled_lower hp hL ht htG
  have h₁ := mul_le_mul_of_nonneg_left h hr.le
  have h₂ : r * (t / g) ^ (p + 1) ≤ a := by
    apply (mul_le_mul_iff_left₀ (hU t ht)).mp
    linarith only [h₁,hTermBound]
  let u := (r / a) ^ (1 / (p + 1) : ℝ)
  have hP : 0 < p + 1 := by linarith only [hp]
  have hCube : u ^ (p + 1) = r / a := by
    unfold u
    rw [← Real.rpow_mul (div_nonneg hr.le ha.le),one_div_mul_cancel hP.ne',Real.rpow_one]
  change t * u ≤ g
  by_contra! hBad
  have hBad₃ := Real.rpow_lt_rpow hg.le hBad hP
  rw [Real.mul_rpow ht.le (Real.rpow_pos_of_pos (div_pos hr ha) _).le,hCube] at hBad₃
  rw [Real.div_rpow ht.le hg.le] at h₂
  have h₂' : r * t ^ (p + 1) ≤ a * g ^ (p + 1) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hg _)).mp
    simpa only [mul_div_assoc] using h₂
  have hBad' := (lt_div_iff₀ ha).mp
    (show g ^ (p + 1) < (t ^ (p + 1) * r) / a by simpa only [mul_div_assoc] using hBad₃)
  nlinarith only [h₂',hBad']

end ACS12.Pressure

end HighMinimumGeometry

section PressureMinimumTest

namespace ACS12.Pressure

open Set CenteredCircle.AllN

noncomputable def oppositeRayBose (r g s : ℝ) : ℝ :=
  Real.exp (-(g - r) * s) * pressureBose r s

noncomputable def minimumAtomTest (a r g s : ℝ) : ℝ := s * (a + oppositeRayBose r g s)

noncomputable def oppositeDeficit (r g s : ℝ) : ℝ := 1 / s - oppositeRayBose r g s

private noncomputable def boseForceSlope (r s : ℝ) : ℝ :=
  r ^ 2 * (Real.exp (r * s) / (Real.exp (r * s) - 1) ^ 2)

private theorem pressureBose_deriv_s {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    HasDerivAt (pressureBose r) (-boseForceSlope r s) s := by
  have hE := (Real.hasDerivAt_exp (r * s)).comp s ((hasDerivAt_id s).const_mul r)
  have h := (hasDerivAt_const s r).div (hE.sub_const 1) (expTail_den_pos (mul_pos hr hs)).ne'
  have hEq : pressureBose r =ᶠ[nhds s] (fun t => r / (Real.exp (r * t) - 1)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [pressureBose_eq hr ht,scaledExpTail,mul_comm]
  apply HasDerivAt.congr_of_eventuallyEq _ hEq
  refine h.congr_deriv ?_
  simp only [Function.comp_apply,mul_one,zero_mul,zero_sub,boseForceSlope]
  ring

private theorem pressureBose_le_mul_slope {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    pressureBose r s ≤ s * boseForceSlope r s := by
  have hX := mul_pos hr hs
  have hE := Real.exp_pos (r * s)
  have hD := expTail_den_pos hX
  have hExp : (Real.exp (r * s) - 1) ≤ (r * s) * Real.exp (r * s) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(r * s))) hE.le
    rw [add_mul,one_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith only [h]
  rw [pressureBose_eq hr hs,scaledExpTail,mul_comm s r,boseForceSlope]
  have h := mul_le_mul_of_nonneg_left hExp hr.le
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hD)).mp
  convert h using 1 <;> field_simp [hD.ne']

private theorem boseForceSlope_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    boseForceSlope r s ≤ 1 / s ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (bose_slope_le_inv_sq (mul_pos hr hs)) (sq_nonneg r)
  apply h.trans_eq
  field_simp [hr.ne',hs.ne']

private theorem scaledBoseForceSlope_le {r s d : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : 0 ≤ d) :
    Real.exp (-d * s) * (d * pressureBose r s + boseForceSlope r s) ≤ 1 / s ^ 2 := by
  let β := pressureBose r s
  let G := boseForceSlope r s
  let f (d : ℝ) := Real.exp (-d * s) * (d * β + G)
  have hD (d : ℝ) : HasDerivAt f
      (Real.exp (-d * s) * (β - s * G - s * d * β)) d := by
    have h₁ := (((hasDerivAt_id d).neg).mul_const s).exp
    have h₂ := ((hasDerivAt_id d).mul_const β).add_const G
    refine (h₁.mul h₂).congr_deriv ?_
    simp only [id_eq,Pi.neg_apply]
    ring
  have hAnti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx₀ : 0 ≤ x := interior_subset hx
      rw [(hD x).deriv]
      have h := pressureBose_le_mul_slope hr hs
      have hB : 0 ≤ s * x * β := mul_nonneg (mul_nonneg hs.le hx₀) (pressureBose_pos hr hs).le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [h,hB])
  have hC := hAnti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hd) hd
  have hG : f 0 = G := by simp only [f,neg_zero,zero_mul,Real.exp_zero,zero_add,one_mul]
  rw [hG] at hC
  exact hC.trans (boseForceSlope_le hr hs)

theorem oppositeDeficit_antitone {r g : ℝ} (hr : 0 < r) (hg : r ≤ g) :
    AntitoneOn (oppositeDeficit r g) (Ioi 0) := by
  let d := g - r
  have hd : 0 ≤ d := sub_nonneg.mpr hg
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt (oppositeDeficit r g)
      (-(1 / s ^ 2) + Real.exp (-d * s) * (d * pressureBose r s + boseForceSlope r s)) s := by
    have h₁ := (hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id s) hs.ne'
    have h₂ := ((((hasDerivAt_id s).const_mul (-d)).exp).mul (pressureBose_deriv_s hr hs))
    refine (h₁.sub h₂).congr_deriv ?_
    simp only [id_eq,mul_one,zero_mul,zero_sub]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun s hs => (hD s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs₀ : 0 < s := interior_subset hs
    rw [(hD s hs₀).deriv]
    linarith only [scaledBoseForceSlope_le hr hs₀ hd]

theorem minimumAtomTest_div_mono {a r g Z : ℝ} (hr : 0 < r) (hg : r ≤ g) (hZ : 1 ≤ Z) :
    MonotoneOn (fun s => (minimumAtomTest a r g s - Z) / s) (Ioi 0) := by
  have hE (s : ℝ) (hs : 0 < s) :
      (minimumAtomTest a r g s - Z) / s = a - oppositeDeficit r g s + (1 - Z) / s := by
    unfold minimumAtomTest oppositeDeficit
    field_simp [hs.ne']
    ring
  intro s hs t ht h
  dsimp only
  rw [hE s hs,hE t ht]
  have hA := oppositeDeficit_antitone hr hg hs ht h
  have h' := one_div_le_one_div_of_le hs h
  have hB := mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hZ)
  simp only [mul_one_div] at hB
  linarith only [hA,hB]

end ACS12.Pressure

end PressureMinimumTest

section PressureMinimumTransfer

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity_pos continuous_imageDensity imageDensity_div_antitone
  imagePotential imagePotential_integrable imageSlope_integrable)

theorem minimumAtomTest_bounds {a r g s : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hg : r ≤ g) (hs : 0 < s) :
    0 ≤ minimumAtomTest a r g s ∧ minimumAtomTest a r g s ≤ a * s + 1 := by
  have hB := (pressureBose_pos hr hs).le
  have hE := Real.exp_pos (-(g - r) * s)
  have hExp : Real.exp (-(g - r) * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hg)) hs.le)
  have hTail : s * pressureBose r s ≤ 1 := by
    rw [pressureBose_eq hr hs,scaledExpTail,← mul_div_assoc,← expTailFactor]
    exact (BoseShape.expTail_bounds (mul_pos hs hr)).2
  refine ⟨mul_nonneg hs.le (add_nonneg ha (mul_nonneg hE.le hB)),?_⟩
  have h := (mul_le_of_le_one_left (mul_nonneg hs.le hB) hExp).trans hTail
  unfold minimumAtomTest oppositeRayBose
  linarith only [h]

end ACS12.Pressure

end PressureMinimumTransfer

section HighMinimumReference

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure
open GammaDeficit (lineDensity lineDensity_exp_integrable lineDensity_exp_integral)

theorem pressureBose_midpoint {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s * pressureBose r s ≤ Real.exp (-(r * s) / 2) := by
  let u := r * s
  have hu : 0 < u := mul_pos hr hs
  have hSinh := Real.self_le_sinh_iff.mpr (show 0 ≤ u / 2 by positivity)
  rw [Real.sinh_eq] at hSinh
  have hE₁ : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hE₂ : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hS := mul_le_mul_of_nonneg_right hSinh (Real.exp_pos (-(u / 2))).le
  have hClear : u * Real.exp (-(u / 2)) ≤ 1 - Real.exp (-u) := by
    nlinarith only [hS,hE₁,hE₂]
  have hT := mul_le_mul_of_nonneg_right hClear (Real.exp_pos (-(u / 2))).le
  have hDen : 0 < 1 - Real.exp (-u) := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  unfold pressureBose periodicDen
  rw [show -s * r = -u by unfold u; ring]
  change s * (r * (Real.exp (-u) / (1 - Real.exp (-u)))) ≤ Real.exp (-u / 2)
  have hNum : s * (r * (Real.exp (-u) / (1 - Real.exp (-u)))) =
      u * Real.exp (-u) / (1 - Real.exp (-u)) := by
    calc
      _ = (r * s) * Real.exp (-u) / (1 - Real.exp (-u)) := by ring
      _ = _ := rfl
  rw [hNum]
  apply (div_le_iff₀ hDen).mpr
  rw [show -u / 2 = -(u / 2) by ring,← hE₂]
  rw [← hE₂] at hT
  nlinarith only [hT]

theorem minimumAtom_midpoint_bound {a r g s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    minimumAtomTest a r g s ≤ a * s + r * s * Real.exp (-g * s) + Real.exp (-(g + r / 2) * s) := by
  have hOpp : oppositeRayBose r g s = Real.exp (-g * s) * (r + pressureBose r s) := by
    have hE : Real.exp (-(g - r) * s) * Real.exp (-s * r) = Real.exp (-g * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hForm : oppositeRayBose r g s = r * Real.exp (-g * s) / periodicDen r s := by
      unfold oppositeRayBose pressureBose
      calc
        _ = r * (Real.exp (-(g - r) * s) * Real.exp (-s * r)) / periodicDen r s := by ring
        _ = _ := by rw [hE]
    have hD : 1 - Real.exp (-s * r) ≠ 0 := (periodicDen_pos hr hs).ne'
    have hId : (1 - Real.exp (-s * r))⁻¹ = 1 + Real.exp (-s * r) / (1 - Real.exp (-s * r)) := by
      apply (mul_right_cancel₀ hD)
      rw [inv_mul_cancel₀ hD,add_mul,one_mul,div_mul_cancel₀ _ hD]
      ring
    rw [hForm]
    unfold pressureBose periodicDen
    rw [div_eq_mul_inv, hId]
    ring
  have h := mul_le_mul_of_nonneg_left (pressureBose_midpoint hr hs) (Real.exp_pos (-g * s)).le
  have hE : Real.exp (-g * s) * Real.exp (-(r * s) / 2) = Real.exp (-(g + r / 2) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE] at h
  unfold minimumAtomTest
  rw [hOpp]
  nlinarith only [h]

noncomputable def highMinimumNeighborBound (p a r g t : ℝ) : ℝ :=
  p * a / t + p * r * t ^ p * (t + g) ^ (-(p + 1)) +
    t ^ p * (t + g + r / 2) ^ (-p)

theorem high_minimumAtom_reference_le {p a r g t : ℝ} (hp : 0 < p)
    (ha : 0 ≤ a) (hr : 0 < r) (hg : r ≤ g) (ht : 0 < t) :
    let Z := max 1 (highMinimumNeighborBound p a r g t)
    (∫ s : ℝ in Ioi 0, lineDensity p s * Real.exp (-s * t) * (minimumAtomTest a r g s - Z)) ≤ 0 := by
  let Z := max 1 (highMinimumNeighborBound p a r g t)
  let w (s : ℝ) := lineDensity p s * Real.exp (-s * t)
  let f (s : ℝ) := w s * minimumAtomTest a r g s
  let A (s : ℝ) := a * (lineDensity p s * s * Real.exp (-s * t))
  let B (s : ℝ) := r * (lineDensity p s * s * Real.exp (-s * (t + g)))
  let C (s : ℝ) := lineDensity p s * Real.exp (-s * (t + g + r / 2))
  have hT : 0 < t + g := add_pos ht (hr.trans_le hg)
  have hT' : 0 < t + g + r / 2 := by positivity
  have hG : Real.Gamma (p + 1) / Real.Gamma p = p := by
    rw [Real.Gamma_add_one hp.ne']
    field_simp [(Real.Gamma_pos_of_pos hp).ne']
  have hw : IntegrableOn w (Ioi 0) := lineDensity_exp_integrable hp ht
  have hwS : IntegrableOn (fun s => w s * s) (Ioi 0) := by
    simpa only [w,pow_one,mul_right_comm] using (lineDensity_moment hp ht 1).1
  have hf : IntegrableOn f (Ioi 0) := by
    have hM : Measurable f := by unfold f w lineDensity minimumAtomTest oppositeRayBose pressureBose periodicDen; fun_prop
    apply ((hwS.const_mul a).add hw).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hw₀ : 0 ≤ w s := mul_nonneg (lineDensity_pos hp hs₀).le (Real.exp_pos _).le
    obtain ⟨h0,h1⟩ := minimumAtomTest_bounds ha hr hg hs₀
    rw [Real.norm_of_nonneg (mul_nonneg hw₀ h0)]
    have h := mul_le_mul_of_nonneg_left h1 hw₀
    simp only [Pi.add_apply]
    linarith only [h]
  have hA : IntegrableOn A (Ioi 0) := by simpa only [IntegrableOn,A,pow_one] using (lineDensity_moment hp ht 1).1.const_mul a
  have hB : IntegrableOn B (Ioi 0) := by simpa only [IntegrableOn,B,pow_one] using (lineDensity_moment hp hT 1).1.const_mul r
  have hC : IntegrableOn C (Ioi 0) := lineDensity_exp_integrable hp hT'
  have hCmp := integral_mono_ae hf ((hA.add hB).add hC) ?_
  · have hAE : (∫ s : ℝ in Ioi 0, A s) = a * p * t ^ (-(p + 1)) := by
      unfold A
      rw [integral_const_mul]
      have h := (lineDensity_moment hp ht 1).2
      simp only [Nat.cast_one,pow_one,hG] at h
      rw [h,mul_assoc]
    have hBE : (∫ s : ℝ in Ioi 0, B s) = r * p * (t + g) ^ (-(p + 1)) := by
      unfold B
      rw [integral_const_mul]
      have h := (lineDensity_moment hp hT 1).2
      simp only [Nat.cast_one,pow_one,hG] at h
      rw [h,mul_assoc]
    have hCE : (∫ s : ℝ in Ioi 0, C s) = (t + g + r / 2) ^ (-p) := lineDensity_exp_integral hp hT'
    simp only [Pi.add_apply] at hCmp
    rw [integral_add (f := fun s => A s + B s) (g := C) (hA.add hB) hC,integral_add hA hB,hAE,hBE,hCE] at hCmp
    have hComparisonBound : a * p * t ^ (-(p + 1)) + r * p * (t + g) ^ (-(p + 1)) +
        (t + g + r / 2) ^ (-p) = highMinimumNeighborBound p a r g t * t ^ (-p) := by
      have hInv : t ^ p * t ^ (-p) = 1 := by rw [← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero]
      have hPow : t ^ (-(p + 1)) = t ^ (-p) / t := by
        rw [← Real.rpow_sub_one ht.ne',show -p - 1 = -(p + 1) by ring]
      unfold highMinimumNeighborBound
      rw [hPow]
      linear_combination -(p * r * (t + g) ^ (-(p + 1)) + (t + g + r / 2) ^ (-p)) * hInv
    rw [hComparisonBound] at hCmp
    have hZ : highMinimumNeighborBound p a r g t * t ^ (-p) ≤ Z * t ^ (-p) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
    have hInt : (∫ s : ℝ in Ioi 0, w s * (minimumAtomTest a r g s - Z)) =
        (∫ s : ℝ in Ioi 0, f s) - Z * t ^ (-p) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => f s - Z * w s)
        (fun s _ => by unfold f; ring),integral_sub hf (hw.const_mul Z),integral_const_mul]
      rw [show (∫ s : ℝ in Ioi 0, w s) = t ^ (-p) from lineDensity_exp_integral hp ht]
    change (∫ s : ℝ in Ioi 0, w s * (minimumAtomTest a r g s - Z)) ≤ 0
    rw [hInt]
    linarith only [hCmp,hZ]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have h := mul_le_mul_of_nonneg_left (minimumAtom_midpoint_bound (a := a) (g := g) hr hs₀)
      (mul_nonneg (lineDensity_pos hp hs₀).le (Real.exp_pos (-s * t)).le)
    have hE₁ : Real.exp (-s * t) * Real.exp (-g * s) = Real.exp (-s * (t + g)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hE₂ : Real.exp (-s * t) * Real.exp (-(g + r / 2) * s) = Real.exp (-s * (t + g + r / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hEq : w s * (a * s + r * s * Real.exp (-g * s) + Real.exp (-(g + r / 2) * s)) =
        A s + B s + C s := by
      unfold w A B C
      calc
        _ = a * (lineDensity p s * s * Real.exp (-s * t)) +
            r * (lineDensity p s * s * (Real.exp (-s * t) * Real.exp (-g * s))) +
            lineDensity p s * (Real.exp (-s * t) * Real.exp (-(g + r / 2) * s)) := by ring
        _ = _ := by rw [hE₁,hE₂]
    change f s ≤ A s + B s + C s
    exact h.trans_eq hEq

end ACS12.Pressure

end HighMinimumReference
