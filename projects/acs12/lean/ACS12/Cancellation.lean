import ACS12.Incidence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Cancellation of the force contributions from the common edge. -/

section PureCMoments

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity lineDensity_exp_integral)

noncomputable def pureZ (p : ℝ) : ℝ := p * powerTail (p + 1) 1

noncomputable def pureQ (p : ℝ) : ℝ := p * (p + 1) * powerTail (p + 2) 1

theorem pureIntegral_scale {p t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ s : ℝ in Ioi 0, lineDensity p s * f (t * s)) =
      t ^ (-p) * ∫ s : ℝ in Ioi 0, lineDensity p s * f s := by
  let g (s : ℝ) := lineDensity p s * f s
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      lineDensity p s * f (t * s) = t ^ (-(p - 1)) * g (s * t) := by
    have hs₀ : 0 < s := hs
    have hρ : lineDensity p (s * t) = t ^ (p - 1) * lineDensity p s := by
      unfold lineDensity
      rw [Real.mul_rpow hs₀.le ht.le]
      ring
    have hPow : t ^ (-(p - 1)) * t ^ (p - 1) = 1 := by
      rw [Real.rpow_neg ht.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne']
    dsimp only [g]
    rw [hρ, show f (s * t) = f (t * s) by rw [mul_comm s t]]
    calc
      _ = (t ^ (-(p - 1)) * t ^ (p - 1)) * (lineDensity p s * f (t * s)) := by rw [hPow, one_mul]
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
    integral_comp_mul_right_Ioi g 0 ht, zero_mul, smul_eq_mul, ← mul_assoc]
  have hPow : t ^ (-(p - 1)) * t⁻¹ = t ^ (-p) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub_one ht.ne', show -(p - 1) - 1 = -p by ring]
  rw [hPow]

theorem boseC_paired_eq {s : ℝ} (hs : 0 < s) :
    (1 - Real.exp (-s)) * BoseShape.C s =
      s * (Real.exp (-s) / (1 - Real.exp (-s))) - Real.exp (-s) := by
  have hd := (expHead_den_pos hs).ne'
  have he := (expTail_den_pos hs).ne'
  rw [Real.exp_neg] at hd ⊢
  unfold BoseShape.C
  field_simp [hd, he, (Real.exp_pos s).ne']
  ring

end ACS12.GammaMeasure

end PureCMoments

section PowerTailEstimates

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaDeficit (lineDensity lineDensity_exp_integrable lineDensity_exp_integral)

private theorem shiftedBose_inverse_integral {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    let f (s : ℝ) := lineDensity q s * Real.exp (-s * x) * s⁻¹
    IntegrableOn f (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, f s) = x ^ (1 - q) / (q - 1) := by
  let f (s : ℝ) := lineDensity q s * Real.exp (-s * x) * s⁻¹
  let g (s : ℝ) := lineDensity (q - 1) s * Real.exp (-s * x)
  have hq₀ := zero_lt_one.trans hq
  have hq₁ := sub_pos.mpr hq
  have hI : IntegrableOn g (Ioi 0) := lineDensity_exp_integrable hq₁ hx
  have hG : Real.Gamma q = (q - 1) * Real.Gamma (q - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one hq₁.ne'
  have hE (s : ℝ) (hs : 0 < s) : f s = (q - 1)⁻¹ * g s := by
    unfold f g lineDensity
    rw [hG,Real.rpow_sub_one hs.ne']
    field_simp [hs.ne',hq₁.ne',(Real.Gamma_pos_of_pos hq₁).ne']
    rw [← Real.rpow_two,← Real.rpow_add hs]
    congr 1
    ring
  refine ⟨(hI.const_mul (q - 1)⁻¹).congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hE s hs).symm
  · change (∫ s : ℝ in Ioi 0, f s) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hE s (mem_Ioi.mp hs)),integral_const_mul,lineDensity_exp_integral hq₁ hx,
      show -(q - 1) = 1 - q by ring,div_eq_mul_inv,mul_comm]

/-- The same pointwise bounds give both sides of every zeta estimate in §§7–8. -/
private theorem powerTail_bounds {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) :
    let x : ℝ := m
    let upper := x ^ (1 - q) / (q - 1) + x ^ (-q) / 2 + q * x ^ (-q - 1) / 12
    upper - q * (q + 1) * (q + 2) * x ^ (-q - 3) / 720 < powerTail q m ∧
      powerTail q m < upper := by
  let x : ℝ := m
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (s : ℝ) := lineDensity q s * Real.exp (-s * x)
  let A (s : ℝ) := F s * s⁻¹
  let B (s : ℝ) := F s * s
  let C (s : ℝ) := F s * s ^ 3
  let U (s : ℝ) := A s + (1 / 2) * F s + (1 / 12) * B s
  let D (s : ℝ) := F s * (1 - Real.exp (-s))⁻¹
  let E (s : ℝ) := U s - (1 / 720) * C s
  have hx₀ : 0 < x := Nat.cast_pos.mpr hm
  have hq₀ := zero_lt_one.trans hq
  have hF : Integrable F μ := lineDensity_exp_integrable hq₀ hx₀
  have hA : Integrable A μ := (shiftedBose_inverse_integral hq hx₀).1
  have hBC (k : ℕ) :
      Integrable (fun s => F s * s ^ k) μ ∧
        (∫ s : ℝ, F s * s ^ k ∂μ) =
          (Real.Gamma (q + k) / Real.Gamma q) * x ^ (-(q + k)) := by
    have h := lineDensity_moment hq₀ hx₀ k
    have hEq (s : ℝ) : F s * s ^ k = lineDensity q s * s ^ k * Real.exp (-s * x) := by unfold F; ring
    simpa only [IntegrableOn, hEq] using h
  have hB : Integrable B μ := by simpa only [B,pow_one] using (hBC 1).1
  have hC : Integrable C μ := (hBC 3).1
  have hU₀ : Integrable (fun s => A s + (1 / 2) * F s) μ := hA.add (hF.const_mul _)
  have hU : Integrable U μ := hU₀.add (hB.const_mul _)
  have hE : Integrable E μ := hU.sub (hC.const_mul _)
  have hDEq : D = fun s : ℝ => (Real.Gamma q)⁻¹ *
      (s ^ (q - 1) * (Real.exp (-s * m) / (1 - Real.exp (-s)))) := by
    funext s
    unfold D F lineDensity x
    ring
  have hDval : (∫ s : ℝ, D s ∂μ) = powerTail q m := by
    unfold μ
    rw [hDEq, integral_const_mul, boseMoment_integral (sub_pos.mpr hq) hm, sub_add_cancel,
      inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hq₀).ne']
  have hD : Integrable D μ := by
    rw [hDEq]
    exact (boseMoment_integrable (sub_pos.mpr hq) hm).const_mul _
  have hComp : ∀ᵐ s ∂μ, E s < D s ∧ D s < U s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hf : 0 < F s := mul_pos (lineDensity_pos hq₀ hs₀) (Real.exp_pos _)
    have hUp := mul_lt_mul_of_pos_left (bose_inverse_B2 hs₀) hf
    have hLow := mul_lt_mul_of_pos_left (bose_inverse_B4 hs₀) hf
    unfold E D U A B C
    constructor <;> linarith only [hUp,hLow]
  letI : NeZero μ := ⟨positiveHalfLine_ne_zero⟩
  have hUp := integral_strict_of_ae_lt μ hD hU (hComp.mono fun _ hs => hs.2)
  have hLow := integral_strict_of_ae_lt μ hE hD (hComp.mono fun _ hs => hs.1)
  have hG₁ : Real.Gamma (q + 1) / Real.Gamma q = q := by
    rw [Real.Gamma_add_one hq₀.ne']
    field_simp [(Real.Gamma_pos_of_pos hq₀).ne']
  have hG₃ : Real.Gamma (q + 3) / Real.Gamma q = q * (q + 1) * (q + 2) := by
    rw [show q + 3 = q + 1 + 1 + 1 by ring,Real.Gamma_add_one (by positivity : 0 < q + 1 + 1).ne',
      Real.Gamma_add_one (by positivity : 0 < q + 1).ne',Real.Gamma_add_one hq₀.ne']
    field_simp [(Real.Gamma_pos_of_pos hq₀).ne']
    ring
  have hBval : (∫ s : ℝ, B s ∂μ) = q * x ^ (-q - 1) := by
    simpa only [B,pow_one,Nat.cast_one,hG₁,show -(q + 1) = -q - 1 by ring] using (hBC 1).2
  have hCval : (∫ s : ℝ, C s ∂μ) = q * (q + 1) * (q + 2) * x ^ (-q - 3) := by
    simpa only [C,Nat.cast_ofNat,hG₃,show -(q + 3) = -q - 3 by ring] using (hBC 3).2
  have hUval : (∫ s : ℝ, U s ∂μ) =
      x ^ (1 - q) / (q - 1) + x ^ (-q) / 2 + q * x ^ (-q - 1) / 12 := by
    unfold U
    rw [integral_add hU₀ (hB.const_mul _),integral_add hA (hF.const_mul _),integral_const_mul,
      integral_const_mul,(shiftedBose_inverse_integral hq hx₀).2,lineDensity_exp_integral hq₀ hx₀,hBval]
    ring
  have hEval : (∫ s : ℝ, E s ∂μ) = (∫ s : ℝ, U s ∂μ) - (1 / 720) * ∫ s : ℝ, C s ∂μ := by
    unfold E
    rw [integral_sub hU (hC.const_mul _),integral_const_mul]
  rw [hEval,hUval,hCval,hDval] at hLow
  rw [hDval,hUval] at hUp
  exact ⟨by linarith only [hLow], hUp⟩

/-- A single enclosure, after removing only the first term, valid
for every zeta value used in the fixed-step and pressure estimates. -/
noncomputable def zetaFactor (c s : ℝ) : ℝ := 2 / (s - 1) + 1 / 2 + c * s / 24

theorem zeta_bracket {s : ℝ} (hs : 1 < s) (h4 : s ≤ 4) :
    (2:ℝ)^(-s) * zetaFactor (7/8) s < powerTail s 1 - 1 ∧
    powerTail s 1 - 1 < (2:ℝ)^(-s) * zetaFactor 1 s := by
  have hb := powerTail_bounds hs (m := 2) (by decide)
  have hstep := powerTail_shift hs 1
  norm_num at hstep
  simp only [Nat.cast_ofNat, hstep] at hb
  rw [show 1 - s = -s + 1 by ring, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_ofNat] at hb
  have hs₀ := zero_lt_one.trans hs
  have hc : (s + 1) * (s + 2) ≤ 30 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ s + 7 by positivity)]
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ s * (2:ℝ)^(-s) by positivity)
  unfold zetaFactor
  simp only [div_eq_mul_inv] at hb ⊢
  constructor
  · linarith only [hb.1, h]
  · linarith only [hb.2]

theorem zeta_bracket_scaled {s : ℝ} (hs : 1 < s) (h4 : s ≤ 4) :
    zetaFactor (7/8) s < (2:ℝ)^s * (powerTail s 1 - 1) ∧
    (2:ℝ)^s * (powerTail s 1 - 1) < zetaFactor 1 s := by
  obtain ⟨hl,hu⟩ := zeta_bracket hs h4
  have h := (show 0 < (2:ℝ)^s by positivity)
  have h₁ := mul_lt_mul_of_pos_left hl h
  have h₂ := mul_lt_mul_of_pos_left hu h
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), mul_inv_cancel_left₀ h.ne'] at h₁ h₂
  exact ⟨h₁,h₂⟩

end ACS12.GammaMeasure

end PowerTailEstimates

section IncidentGamma

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaDeficit (lineDensity lineDensity_exp_integrable lineDensity_exp_integral)

noncomputable def incidentGammaWeight (a s : ℝ) : ℝ := lineDensity a s * Real.exp (-s)

theorem incidentGammaWeight_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (incidentGammaWeight a) (Ioi 0) := by
  unfold incidentGammaWeight
  simpa only [mul_one] using lineDensity_exp_integrable ha zero_lt_one

theorem incidentGammaWeight_integral {a : ℝ} (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, incidentGammaWeight a s) = 1 := by
  simpa only [incidentGammaWeight,mul_one,Real.one_rpow] using lineDensity_exp_integral ha zero_lt_one

theorem incidentGammaWeight_pos {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    0 < incidentGammaWeight a s := mul_pos (lineDensity_pos ha hs) (Real.exp_pos _)

theorem gammaWeight_mul_correction_integrable {a u c : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    IntegrableOn (fun s => incidentGammaWeight a s * incidentCorrectionTest u c s) (Ioi 0) := by
  let w := incidentGammaWeight a
  have hw := incidentGammaWeight_integrable ha
  apply (hw.const_mul (1 + c)).mono'
    (hw.aestronglyMeasurable.mul (incidentCorrection_measurable u c).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖w s * incidentCorrectionTest u c s‖ ≤ (1 + c) * w s
  have hW := (incidentGammaWeight_pos ha hs).le
  have hT : 0 ≤ incidentCorrectionTest u c s := le_max_left _ _
  rw [Real.norm_of_nonneg (mul_nonneg hW hT),mul_comm (1 + c)]
  exact mul_le_mul_of_nonneg_left (incidentCorrection_le hs hu hc) hW

private theorem exp_three_gt_fifteen : (15 : ℝ) < Real.exp 3 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem incidentGammaCorrection_one_lt :
    (∫ s : ℝ in Ioi 0, incidentGammaWeight 1 s * incidentCorrectionTest (4 / 9) (8 / 27) s) < 35 / 81 := by
  have hCut : incidentCorrectionRaw (4 / 9) (8 / 27) 3 ≤ 0 := by
    have h := incidentCorrection_raw_le_poly (C := 1 / 27) (T := 3)
      (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num : (0 : ℝ) ≤ 8 / 27)
      (by norm_num) (by norm_num : (0 : ℝ) < 3) le_rfl
    linarith only [h]
  have h := incidentCorrection_integral_le_poly (C := 1 / 27) (T := 3)
    (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num : (0 : ℝ) ≤ 8 / 27)
    (by norm_num) (incidentGammaWeight_integrable zero_lt_one)
    (fun s hs => (incidentGammaWeight_pos zero_lt_one hs).le) (by norm_num) hCut (by norm_num) (by
      intro s hs
      have hSq := pow_le_pow_left₀ hs.1.le hs.2 2
      linarith only [hs.2,hSq])
  have hInt :
      (∫ s in (0 : ℝ)..3, incidentGammaWeight 1 s * (1 - 4 / 9 - (4 / 9 - 8 / 27) / 2 * s - (1 / 27) * s ^ 2)) =
        (11 + 10 * Real.exp (-3)) / 27 := by
    let F (s : ℝ) := Real.exp (-s) * (s ^ 2 + 4 * s - 11) / 27
    have hD (s : ℝ) : HasDerivAt F (incidentGammaWeight 1 s *
        (1 - 4 / 9 - (4 / 9 - 8 / 27) / 2 * s - (1 / 27) * s ^ 2)) s := by
      have hi := hasDerivAt_id s
      refine ((hi.neg.exp.mul (((hi.pow 2).add (hi.const_mul 4)).sub_const 11)).div_const 27).congr_deriv ?_
      simp only [incidentGammaWeight,lineDensity,sub_self,Real.rpow_zero,Real.Gamma_one,div_one,
        one_mul,Pi.neg_apply,Pi.pow_apply,Pi.add_apply,id_eq,mul_one]
      ring
    have hC : Continuous (fun s => incidentGammaWeight 1 s *
        (1 - 4 / 9 - (4 / 9 - 8 / 27) / 2 * s - (1 / 27) * s ^ 2)) := by
      simp only [incidentGammaWeight,lineDensity,sub_self,Real.rpow_zero,Real.Gamma_one,div_one,one_mul]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hC.intervalIntegrable _ _)]
    norm_num [F]
    ring
  rw [hInt] at h
  have hE : Real.exp (-3) < 1 / 15 := by
    rw [Real.exp_neg,one_div]
    exact inv_strictAnti₀ (by norm_num) exp_three_gt_fifteen
  linarith only [h,hE]

end ACS12.GammaMeasure

end IncidentGamma

section PressureIncident

namespace ACS12.Pressure

open Set MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity imageDensity_pos imagePotential imagePotential_pos imageSlope
  imageSelf imageA imageB imageMoment imageMoment_pos imageMoment_ratio_lower
  imageMoment_samples_summable imageTail_moment_zero_a imageTail_moment_zero_b
  imagePotential_integrable imageDensity_two imageDensity_div_lineDensity_strictMono
  imageSelf_pos incidentGammaWeight incidentGammaWeight_integrable incidentGammaWeight_integral
  incidentGammaWeight_pos gammaWeight_mul_correction_integrable
  incidentGammaCorrection_one_lt incidentCorrectionTest
  incidentCorrection_mono_coeff incidentCorrection_antitone incidentCorrectionIntegral incidentCorrectionIntegral_integrable)

private theorem rightExterior_ratio {n : ℕ} {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (S : AnchoredCircleSource (Fin n)) (hcap : S.HasCircularMassCaps) :
    ratioFloor (S.mass S.neighbor) * S.rightExterior (imageB p S.period) ≤
      S.rightExterior (imageA p S.period) := by
  let b := S.mass S.neighbor
  let L := S.period
  have hb : 0 < b := S.mass_pos _
  have hL : 0 < L := S.period_pos
  unfold AnchoredCircleSource.rightExterior
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (S.mass_pos i).le
  let t := S.rightDistance i
  have ht : 0 < t := S.rightDistance_pos i
  change ratioFloor b * imageTail (imageB p L) L t ≤ imageTail (imageA p L) L t
  rw [← imageTail_moment_zero_a hp hL ht,← imageTail_moment_zero_b hp hL ht]
  unfold imageTail
  rw [← tsum_mul_left]
  apply ((imageMoment_samples_summable hp hp₂ hL ht hL .b).mul_left _).tsum_le_tsum
    _ (imageMoment_samples_summable hp hp₂ hL ht hL .a)
  intro j
  let x := t + (j : ℝ) * L
  have hbx : b ≤ x := (S.rightDistance_ge_neighbor hcap i).trans (le_add_of_nonneg_right (by positivity))
  have hx := hb.trans_le hbx
  exact (mul_le_mul_of_nonneg_right (strictMonoOn_ratioFloor.monotoneOn hb hx hbx)
    (imageMoment_pos hp hp₂ hL hx .b 0).le).trans (imageMoment_ratio_lower hp hp₂ hL hx)

private theorem rightExterior_nonneg {n : ℕ} {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (S : AnchoredCircleSource (Fin n)) : 0 ≤ S.rightExterior (imageB p S.period) := by
  unfold AnchoredCircleSource.rightExterior
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (S.mass_pos i).le
  rw [← imageTail_moment_zero_b hp S.period_pos (S.rightDistance_pos i)]
  exact tsum_nonneg fun j => (imageMoment_pos hp hp₂ S.period_pos
    (add_pos_of_pos_of_nonneg (S.rightDistance_pos i)
      (mul_nonneg (Nat.cast_nonneg j) S.period_pos.le)) .b 0).le

private theorem incident_actualCorrection_le_gamma {p L u c : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hu : 0 ≤ u) (hc : 0 ≤ c) (hcu : c ≤ u) :
    incidentCorrectionIntegral p L u c ≤ imagePotential p L 1 *
      ∫ s : ℝ in Ioi 0, incidentGammaWeight 1 s * incidentCorrectionTest u c s := by
  let W := incidentGammaWeight 1
  let V (s : ℝ) := imageDensity p L s * Real.exp (-s)
  let T := incidentCorrectionTest u c
  have hp₀ := zero_lt_one.trans_le hp
  have hV : IntegrableOn V (Ioi 0) := by simpa only [V,mul_one] using imagePotential_integrable hp₀ hL zero_lt_one
  have hR : MonotoneOn (fun s => V s / W s) (Ioi 0) := by
    have hE (s : ℝ) : V s / W s = imageDensity p L s := by
      unfold V W incidentGammaWeight
      rw [mul_div_mul_right _ _ (Real.exp_ne_zero _)]
      simp [GammaDeficit.lineDensity]
    intro x hx y hy hxy
    change V x / W x ≤ V y / W y
    rw [hE x,hE y]
    rcases hp₂.eq_or_lt with rfl | hp₂'
    · rw [imageDensity_two hL hx, imageDensity_two hL hy]
      exact hxy
    · have hxy' := (imageDensity_div_lineDensity_strictMono hp hp₂' hL).monotoneOn hx hy hxy
      have hD : GammaDeficit.lineDensity p x ≤ GammaDeficit.lineDensity p y :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (le_of_lt hx) hxy (sub_nonneg.mpr hp))
          (Real.Gamma_pos_of_pos hp₀).le
      have hDx := GammaMeasure.lineDensity_pos hp₀ hx
      have hDy := GammaMeasure.lineDensity_pos hp₀ hy
      have h := mul_le_mul hxy' hD hDx.le (div_pos (imageDensity_pos hp₀ hL hy) hDy).le
      simpa only [div_mul_cancel₀ _ hDx.ne', div_mul_cancel₀ _ hDy.ne'] using h
  have h := likelihood_test_anti (incidentGammaWeight_integrable zero_lt_one) hV
    (gammaWeight_mul_correction_integrable zero_lt_one hu hc) (incidentCorrectionIntegral_integrable hp₀ hL hu hc)
    (fun _ hs => incidentGammaWeight_pos zero_lt_one hs) hR (incidentCorrection_antitone hc hcu)
  rw [incidentGammaWeight_integral zero_lt_one,mul_one] at h
  simpa only [incidentCorrectionIntegral,V,imagePotential,mul_one,mul_comm] using h

private theorem incident_neighbor_gt_of_correction {n : ℕ} {p u b₀ : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hu : 0 ≤ u) (hu₁ : u < 1) (hb₀ : 0 ≤ b₀) (hb₁ : b₀ ≤ 1)
    (hRatio : ∀ b, 0 < b → b ≤ b₀ → u * b ≤ ratioFloor b)
    (hCorrectionIntegral : (∫ s : ℝ in Ioi 0, incidentGammaWeight 1 s * incidentCorrectionTest u (u * b₀) s) <
      (1 - b₀) * (1 + u * b₀))
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    b₀ < C.source.mass C.source.neighbor := by
  let S := C.source
  let L := S.period
  let b := S.mass S.neighbor
  let K := imagePotential p L 1
  let D := K + imageSelf p L
  have hp₀ := zero_lt_one.trans_le hp
  have hL := S.period_pos
  have hb := S.mass_pos S.neighbor
  change b₀ < b
  by_contra! hB
  have hR := (mul_le_mul_of_nonneg_right (hRatio b hb hB) (rightExterior_nonneg hp₀ hp₂ S)).trans
    (rightExterior_ratio hp₀ hp₂ S C.circular_caps)
  have hNeed := F.selectedEdge_correction_required C hp₀ hu hu₁ hR
  change (1 - b) * (1 + u * b) * D < incidentCorrectionIntegral p L u (u * b) at hNeed
  have hC := mul_nonneg hu hb.le
  have hU := mul_nonneg hu hb₀
  have hCU : u * b ≤ u * b₀ := mul_le_mul_of_nonneg_left hB hu
  have hCb : u * b₀ ≤ u := mul_le_of_le_one_right hu hb₁
  have hActual := incident_actualCorrection_le_gamma hp hp₂ hL hu hC (hCU.trans hCb)
  have hMono := setIntegral_mono_on (gammaWeight_mul_correction_integrable zero_lt_one hu hC)
    (gammaWeight_mul_correction_integrable zero_lt_one hu hU) measurableSet_Ioi (fun s hs =>
      mul_le_mul_of_nonneg_left (incidentCorrection_mono_coeff hs hCU) (incidentGammaWeight_pos zero_lt_one hs).le)
  have hCost : (1 - b₀) * (1 + u * b₀) ≤ (1 - b) * (1 + u * b) := by
    have h := mul_nonneg (sub_nonneg.mpr hB)
      (show 0 ≤ 1 - u + u * (b₀ + b) from add_nonneg (sub_pos.mpr hu₁).le
        (mul_nonneg hu (add_nonneg hb₀ hb.le)))
    nlinarith only [h]
  have hK := imagePotential_pos hp₀ hL zero_lt_one
  have hD : K ≤ D := le_add_of_nonneg_right (imageSelf_pos hp₀ hL).le
  have hComparisonBound : 0 ≤ (1 - b) * (1 + u * b) :=
    mul_nonneg (sub_nonneg.mpr (hB.trans hb₁)) (by linarith only [hC])
  have hCharge := mul_le_mul hCost hD hK.le hComparisonBound
  exact hNeed.not_ge (hActual.trans ((mul_lt_mul_of_pos_left (hMono.trans_lt hCorrectionIntegral) hK).le.trans
    ((mul_comm K _).trans_le hCharge)))

private theorem ratio_of_endpoint {b u B : ℝ} (hb : 0 < b) (hB : b ≤ B) (hu : 0 ≤ u)
    (h0 : 2 * u ≤ 1) (h1 : u * ((B + 1) * (3 * B + 2)) ≤ 3 * B + 1) :
    u * b ≤ ratioFloor b := by
  have hD : 0 < (b + 1) * (3 * b + 2) := by positivity
  have hBn := hb.le.trans hB
  have hPoly : u * ((b + 1) * (3 * b + 2)) ≤ 3 * b + 1 := by
    have h := mul_le_mul_of_nonneg_left h1 hb.le
    have hA := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hB)
    have hC := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 3 * u by positivity) hb.le) hBn)
      (sub_nonneg.mpr hB)
    by_contra! hBad
    have hBad' := mul_lt_mul_of_pos_left hBad (hb.trans_le hB)
    nlinarith only [h,hA,hC,hBad']
  unfold ratioFloor
  apply (le_div_iff₀ hD).mpr
  have h := mul_le_mul_of_nonneg_left hPoly hb.le
  nlinarith only [h]

theorem incident_neighbor_gt_two_thirds {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    2 / 3 < C.source.mass C.source.neighbor := by
  apply incident_neighbor_gt_of_correction (u := 4 / 9) hp hp₂
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ F C
  · exact fun b hb hB => ratio_of_endpoint hb hB (by norm_num) (by norm_num) (by norm_num)
  · rw [show (4 / 9 : ℝ) * (2 / 3) = 8 / 27 by norm_num,
      show (1 - 2 / 3 : ℝ) * (1 + 8 / 27) = 35 / 81 by norm_num]
    exact incidentGammaCorrection_one_lt

end ACS12.Pressure

end PressureIncident
