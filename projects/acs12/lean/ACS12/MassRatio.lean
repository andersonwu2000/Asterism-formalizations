import ACS12.Dilation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! The mass floor from seven quarters to four. -/

section PressureElasticity

namespace ACS12.Pressure

open Set MeasureTheory
open GammaDeficit (lineDensity lineDensity_exp_integrable lineDensity_exp_integral)
open GammaMeasure (imageDensity imageDensity_pos imageDensity_two imageDensity_div_antitone
  imageDensity_div_lineDensity_strictMono lineDensity_pos
  imagePotential imagePotential_integrable imageSlope imageSlope_integrable imageSelf imageSelf_pos)

theorem imageSlope_elasticity {p L : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    p * imagePotential p L 1 ≤ imageSlope p L 1 ∧
    imageSlope p L 1 ≤ 2 * imagePotential p L 1 := by
  let d (s : ℝ) := imageDensity p L s * Real.exp (-s)
  let d₀ (a s : ℝ) := lineDensity a s * Real.exp (-s)
  have hp₀ := zero_lt_one.trans_le hp
  have hI : IntegrableOn d (Ioi 0) := by simpa only [d,mul_one] using imagePotential_integrable hp₀ hL zero_lt_one
  have hT : IntegrableOn (fun s => d s * s) (Ioi 0) := by
    simpa only [d,mul_one,mul_right_comm] using imageSlope_integrable hp₀ hL zero_lt_one
  have hD : (∫ s : ℝ in Ioi 0, d s) = imagePotential p L 1 := by unfold d imagePotential; simp only [mul_one]
  have hDT : (∫ s : ℝ in Ioi 0, d s * s) = imageSlope p L 1 := by
    unfold d imageSlope
    simp only [mul_one,mul_right_comm]
  have hRef {a : ℝ} (ha : 0 < a) :
      IntegrableOn (d₀ a) (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, d₀ a s) = 1 ∧
      IntegrableOn (fun s => d₀ a s * s) (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, d₀ a s * s) = a := by
    have hA : 0 < a + 1 := by positivity
    have hS (s : ℝ) (hs : 0 < s) : d₀ a s * s = a * d₀ (a + 1) s := by
      unfold d₀ lineDensity
      rw [add_sub_cancel_right,Real.Gamma_add_one ha.ne',
        show s ^ a = s ^ (a - 1) * s by rw [← Real.rpow_add_one hs.ne',sub_add_cancel]]
      field_simp [ha.ne',(Real.Gamma_pos_of_pos ha).ne']
    have hJ : IntegrableOn (fun s => d₀ a s * s) (Ioi 0) := by
      have hK : IntegrableOn (d₀ (a + 1)) (Ioi 0) := by
        simpa only [d₀,mul_one] using lineDensity_exp_integrable hA zero_lt_one
      apply (hK.const_mul a).congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hS s hs).symm
    have hM : (∫ s : ℝ in Ioi 0, d₀ a s * s) = a := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hS s (mem_Ioi.mp hs)),integral_const_mul]
      have hE : (∫ s : ℝ in Ioi 0, d₀ (a + 1) s) = 1 := by
        simpa only [d₀,mul_one,Real.one_rpow] using lineDensity_exp_integral hA zero_lt_one
      rw [hE,mul_one]
    exact ⟨by simpa only [d₀,mul_one] using lineDensity_exp_integrable ha zero_lt_one,
      by simpa only [d₀,mul_one,Real.one_rpow] using lineDensity_exp_integral ha zero_lt_one,
      by simpa only [d₀,mul_right_comm] using hJ,
      by simpa only [d₀,mul_right_comm] using hM⟩
  have hRatio (a s : ℝ) : d s / d₀ a s = imageDensity p L s / lineDensity a s := by
    unfold d d₀
    exact mul_div_mul_right _ _ (Real.exp_pos _).ne'
  have hRatioP : MonotoneOn (fun s => d s / d₀ p s) (Ioi 0) := by
    intro s hs t ht h
    dsimp only
    rw [hRatio,hRatio]
    rcases hp₂.eq_or_lt with rfl | hp₂'
    · have h₂ (x : ℝ) : lineDensity 2 x = x := by norm_num [lineDensity,Real.Gamma_two]
      rw [imageDensity_two hL hs,imageDensity_two hL ht,h₂,h₂,
        div_self (show 0 < s from hs).ne',div_self (show 0 < t from ht).ne']
    · exact (imageDensity_div_lineDensity_strictMono hp hp₂' hL).monotoneOn hs ht h
  have hRatioTwo : AntitoneOn (fun s => d s / d₀ 2 s) (Ioi 0) := by
    intro s hs t ht h
    dsimp only
    rw [hRatio,hRatio]
    have h₂ (x : ℝ) : lineDensity 2 x = x := by norm_num [lineDensity,Real.Gamma_two]
    rw [h₂,h₂]
    exact imageDensity_div_antitone hp₀ hp₂ hL hs ht h
  have hPos {a : ℝ} (ha : 0 < a) (s : ℝ) (hs : 0 < s) : 0 < d₀ a s :=
    mul_pos (lineDensity_pos ha hs) (Real.exp_pos _)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hRef hp₀
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hRef (by norm_num : (0 : ℝ) < 2)
  have hMono : MonotoneOn (fun s : ℝ => s) (Ioi 0) := by intro s hs t ht h; exact h
  have hP := likelihood_test_mono h₁ hI h₃ hT (hPos hp₀) hRatioP hMono
  have hPosD (s : ℝ) (hs : 0 < s) : 0 < d s :=
    mul_pos (imageDensity_pos hp₀ hL hs) (Real.exp_pos _)
  have hRatioInv : MonotoneOn (fun s => d₀ 2 s / d s) (Ioi 0) := by
    intro s hs t ht h
    dsimp only
    simpa only [inv_div] using (inv_le_inv₀ (div_pos (hPosD s hs) (hPos (a := 2) (by norm_num) s hs))
      (div_pos (hPosD t ht) (hPos (a := 2) (by norm_num) t ht))).mpr (hRatioTwo hs ht h)
  have hTwo := likelihood_test_mono hI h₅ hT h₇ hPosD hRatioInv hMono
  rw [h₂,h₄,hD,hDT,mul_one] at hP
  rw [h₆,h₈,hD,hDT,mul_one] at hTwo
  exact ⟨hP,hTwo⟩

end ACS12.Pressure

end PressureElasticity

section PressureMaximumRadial

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity_pos continuous_imageDensity imageDensity_linear_bound
  imagePotential imagePotential_pos imagePotential_samples_summable imageSelf imageSelf_pos
  hasSum_laplace_samples powerTail powerTail_summable)

private theorem boseRadial_integral {p L Q : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hQ : 0 < Q) :
    let f (s : ℝ) := GammaMeasure.imageDensity p L s * pressureBose Q s
    IntegrableOn f (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, f s) = Q * imageTail (imagePotential p L) Q Q := by
  let w := GammaMeasure.imageDensity p L
  let f (s : ℝ) := w s * pressureBose Q s
  obtain ⟨C,hC,hD⟩ := imageDensity_linear_bound hp hp₂ hL
  have hM : Measurable f := (continuous_imageDensity hp hL).measurable.mul
    (by unfold pressureBose periodicDen; fun_prop)
  have hI : IntegrableOn f (Ioi 0) := by
    have h₀ : IntegrableOn (fun s : ℝ => Real.exp (-s * Q)) (Ioi 0) := by
      simpa only [pow_zero,one_mul] using integrable_power_exponential 0 Q hQ
    have h₁ : IntegrableOn (fun s : ℝ => s * Real.exp (-s * Q)) (Ioi 0) := by
      simpa only [pow_one] using integrable_power_exponential 1 Q hQ
    apply (h₀.add (h₁.const_mul Q) |>.const_mul C).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hB := pressureBose_pos hQ hs₀
    have hF : 0 ≤ f s := mul_nonneg (imageDensity_pos hp hL hs₀).le hB.le
    rw [Real.norm_of_nonneg hF]
    have h := mul_le_mul_of_nonneg_right (hD s hs₀) hB.le
    have hE : s * pressureBose Q s = Real.exp (-s * Q) * expHeadFactor (s * Q) := by
      unfold pressureBose periodicDen expHeadFactor
      rw [neg_mul]
      ring
    have hHead : expHeadFactor (s * Q) ≤ 1 + s * Q := by
      rw [GammaMeasure.expHeadFactor_eq_add_expTail (mul_pos hs₀ hQ)]
      linarith only [(BoseShape.expTail_bounds (mul_pos hs₀ hQ)).2]
    have hU := mul_le_mul_of_nonneg_left hHead (show 0 ≤ C * Real.exp (-s * Q) by positivity)
    simp only [Pi.add_apply]
    change w s * pressureBose Q s ≤ _
    dsimp only [w] at h ⊢
    nlinarith only [h,hU,congrArg (C * ·) hE]
  let g (s : ℝ) := w s * (Real.exp (-s * Q) / periodicDen Q s)
  have hF (s : ℝ) : f s = Q * g s := by dsimp only [f,g,pressureBose]; ring
  have hg : IntegrableOn g (Ioi 0) := (hI.const_mul Q⁻¹).congr
    (Eventually.of_forall fun s => by
      change Q⁻¹ * f s = g s
      rw [hF,← mul_assoc,inv_mul_cancel₀ hQ.ne',one_mul])
  have hSum := hasSum_laplace_samples w (continuous_imageDensity hp hL).measurable
    (fun s hs => (imageDensity_pos hp hL hs).le) hQ hg
  have hG : imageTail (imagePotential p L) Q Q = ∫ s : ℝ in Ioi 0, g s := hSum.tsum_eq
  exact ⟨hI,by
    change (∫ s : ℝ in Ioi 0, f s) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hF s),integral_const_mul,hG]⟩

theorem original_maximum_radial_bound {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp₂ : p ≤ 2)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (i : Fin n) (hMax : ∀ j, C.source.mass j ≤ C.source.mass i) :
    let S := C.source
    let Q := S.mass i
    let L := S.period
    F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) + Q * imageSelf p L ≤
      2 * (Q * imagePotential p L Q) * powerTail p 1 := by
  let S := C.source
  let Q := S.mass i
  let L := S.period
  let k := imagePotential p L
  let A := leftRay S i
  let B := rightRay S i
  let w := GammaMeasure.imageDensity p L
  let h (s : ℝ) := w s * pressureBose Q s
  have hp₀ := zero_lt_one.trans hp
  have hL : 0 < L := S.period_pos
  have hQ : 0 < Q := S.mass_pos i
  obtain ⟨hAi,hA⟩ := ray_radial_integral hp₀ hL S.mass _ (fun j => S.forwardDistance_pos j i)
  obtain ⟨hBi,hB⟩ := ray_radial_integral hp₀ hL S.mass _ (S.forwardDistance_pos i)
  obtain ⟨hI,hE⟩ := boseRadial_integral hp₀ hp₂ hL hQ
  change IntegrableOn h (Ioi 0) at hI
  change (∫ s : ℝ in Ioi 0, h s) = _ at hE
  have hXA : (∫ s : ℝ in Ioi 0, w s * A s) ≤ ∫ s : ℝ in Ioi 0, h s := by
    apply setIntegral_mono_on hAi hI measurableSet_Ioi
    intro s hs
    exact mul_le_mul_of_nonneg_left (maximum_rays_le hn S C.circular_caps i hMax hs).1
      (imageDensity_pos hp₀ hL hs).le
  have hXB : (∫ s : ℝ in Ioi 0, w s * B s) ≤ ∫ s : ℝ in Ioi 0, h s := by
    apply setIntegral_mono_on hBi hI measurableSet_Ioi
    intro s hs
    exact mul_le_mul_of_nonneg_left (maximum_rays_le hn S C.circular_caps i hMax hs).2
      (imageDensity_pos hp₀ hL hs).le
  have hRad := F.chart_radial_images C hp₀ i
  change S.forwardExterior k i + S.backwardExterior k i = _ at hRad
  change (∫ s : ℝ in Ioi 0, w s * A s) = S.backwardExterior k i at hA
  change (∫ s : ℝ in Ioi 0, w s * B s) = S.forwardExterior k i at hB
  have hBound : imageTail k Q Q ≤ k Q * powerTail p 1 := by
    unfold imageTail powerTail
    rw [← tsum_mul_left]
    have hK : Summable (fun j : ℕ => k (Q + (j : ℝ) * Q)) := by
      have hS := hasSum_laplace_samples (t := Q) w (continuous_imageDensity hp₀ hL).measurable
        (fun s hs => (imageDensity_pos hp₀ hL hs).le) hQ
      have hI' : IntegrableOn (fun s => w s * (Real.exp (-s * Q) / (1 - Real.exp (-s * Q)))) (Ioi 0) :=
        (hI.const_mul Q⁻¹).congr (Eventually.of_forall fun s => by
          dsimp only [h,pressureBose,periodicDen]
          field_simp [hQ.ne'])
      exact (hS hI').summable
    apply hK.tsum_le_tsum _ ((powerTail_summable hp 1).mul_left (k Q))
    intro j
    have hT : Q ≤ Q + (j : ℝ) * Q := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hQ.le)
    have h := imagePotential_scaled_upper hp.le hp₂ hL hQ hT
    have hDiv : Q / (Q + (j : ℝ) * Q) = ((1 : ℝ) + j)⁻¹ := by
      have hE : Q + (j : ℝ) * Q = Q * (1 + j) := by ring
      rw [hE,div_mul_eq_div_div,div_self hQ.ne',one_div]
    rw [hDiv,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)] at h
    simpa only [k,Nat.cast_one,mul_comm] using h
  rw [hA,hE] at hXA
  rw [hB,hE] at hXB
  change _ ≤ 2 * (Q * k Q) * powerTail p 1
  nlinarith only [hXA,hXB,hRad,mul_le_mul_of_nonneg_left hBound hQ.le]

theorem chartLevel_gt_potential_one {n : ℕ} {p : ℝ} (hp : 0 < p) (F : Configuration n p)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    imagePotential p C.source.period 1 < F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) := by
  let S := C.source
  let L := S.period
  let k := imagePotential p L
  have hL : 0 < L := S.period_pos
  have hNe : S.root ≠ S.neighbor := fun h => S.root_neighbor_next.1.ne (congrArg S.coordinate h)
  have hD : S.forwardDistance S.root S.neighbor = 1 := by
    rw [S.forwardDistance_eq_sub S.root_neighbor_next.1,S.coordinate_root,S.coordinate_neighbor,sub_zero]
  have hFor := nonselfRayRow_point_le hL S.mass (S.forwardDistance S.neighbor) (fun j => (S.mass_pos j).le)
    (S.forwardDistance_pos S.neighbor) hNe (fun _ ht => (imagePotential_pos hp hL ht).le)
    (imagePotential_samples_summable hp hL (S.forwardDistance_pos S.neighbor S.root))
  have hBack := nonselfRayRow_point_le hL S.mass (fun j => S.forwardDistance j S.neighbor)
    (fun j => (S.mass_pos j).le) (fun j => S.forwardDistance_pos j S.neighbor) hNe
    (fun _ ht => (imagePotential_pos hp hL ht).le)
    (imagePotential_samples_summable hp hL (S.forwardDistance_pos S.root S.neighbor))
  have hRad := (original_nonself_rows hp F C S.neighbor).1
  have hK := imagePotential_pos hp hL (S.forwardDistance_pos S.neighbor S.root)
  change S.mass S.root * k (S.forwardDistance S.root S.neighbor) ≤ _ at hBack
  rw [hD,S.mass_root,one_mul] at hBack
  change S.mass S.root * k (S.forwardDistance S.neighbor S.root) ≤ _ at hFor
  rw [S.mass_root,one_mul] at hFor
  change k 1 < _
  linarith only [hRad,hBack,hFor,hK]

end ACS12.Pressure

end PressureMaximumRadial

section HighUnitPressure

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure

theorem high_pressure_unit_gt {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    let S := C.source
    let b := S.mass S.neighbor
    b * imageSlope p S.period 1 * (1 + b * (2 : ℝ) ^ (-(p + 1))) < pressureAt p S S.root := by
  have hp₀ : 0 < p := by linarith only [hp]
  let S := C.source
  let L := S.period
  let i := S.root
  let j := S.neighbor
  let b := S.mass j
  let W := pressureWeight p L
  let A := leftRay S i
  let B := rightRay S i
  let d (k : Fin n) := S.forwardDistance k i
  let e (k : Fin n) := S.forwardDistance i k
  have hL := S.period_pos
  have hb := S.mass_pos j
  have hD (k : Fin n) : 1 ≤ d k := by
    by_cases hk : k = i
    · subst k
      dsimp only [d]
      rw [S.forwardDistance_self]
      linarith only [S.period_ge_two]
    · have h := (S.forwardDistance_caps C.circular_caps hk).2
      change S.mass i ≤ d k at h
      simpa only [i,S.mass_root] using h
  have hA_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ A s := by
    unfold A leftRay rayWeight
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (S.mass_pos k).le (div_nonneg (Real.exp_pos _).le (periodicDen_pos hL hs).le)
  have hAi : IntegrableOn (fun s => W s * A s) (Ioi 0) := ray_integrable hp₀ hL S.mass d (fun k => S.forwardDistance_pos k i)
  have hBi : IntegrableOn (fun s => W s * B s) (Ioi 0) := ray_integrable hp₀ hL S.mass e (S.forwardDistance_pos i)
  have hAB : IntegrableOn (fun s => W s * (A s * B s)) (Ioi 0) :=
    rays_product_integrable_all hp₀ hL S.mass d e (fun k => S.forwardDistance_pos k i) (S.forwardDistance_pos i)
  have hShift : IntegrableOn (fun s => W s * (Real.exp (-s) * A s)) (Ioi 0) := by
    apply (ray_integrable hp₀ hL S.mass (fun k => d k + 1) (fun k => by have := hD k; positivity)).congr
    exact Eventually.of_forall fun s => by dsimp only [W,A,leftRay]; rw [shifted_ray_eq]
  have hAeq := ray_slope_integral hp₀ hL S.mass d (fun k => S.forwardDistance_pos k i)
  have hTor := ray_slope_torque_eq hp₀ F C i
  change (∫ s : ℝ in Ioi 0, W s * A s) = ∫ s : ℝ in Ioi 0, W s * B s at hTor
  let U := imageSlope p L
  have hShiftBound : ((2 : ℝ) ^ (-(p + 1))) * (∫ s : ℝ in Ioi 0, W s * A s) ≤
      ∫ s : ℝ in Ioi 0, W s * (Real.exp (-s) * A s) := by
    change ((2 : ℝ) ^ (-(p + 1))) * (∫ s : ℝ in Ioi 0, pressureWeight p L s * rayWeight L S.mass d s) ≤ _
    rw [hAeq, setIntegral_congr_fun measurableSet_Ioi (g := fun s =>
      pressureWeight p L s * rayWeight L S.mass (fun k => d k + 1) s)
      (fun s _ => by dsimp only [W,A,leftRay]; rw [shifted_ray_eq]),
      ray_slope_integral hp₀ hL S.mass _ (fun k => by have := hD k; positivity),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [show ((2 : ℝ) ^ (-(p + 1))) * (S.mass k * imageTail U L (d k)) = S.mass k * (((2 : ℝ) ^ (-(p + 1))) * imageTail U L (d k)) by ring]
    apply mul_le_mul_of_nonneg_left _ (S.mass_pos k).le
    have hI := (imageSlope_samples_hasSum hp₀ hL (S.forwardDistance_pos k i)).summable
    have hI' := (imageSlope_samples_hasSum hp₀ hL (show 0 < d k + 1 by have := hD k; positivity)).summable
    unfold imageTail
    rw [← tsum_mul_left]
    apply (hI.mul_left ((2 : ℝ) ^ (-(p + 1)))).tsum_le_tsum _ hI'
    intro n
    let t := d k + (n : ℝ) * L
    have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity) |>.trans' (hD k)
    have ht₀ := zero_lt_one.trans_le ht
    have hU₀ : 0 ≤ U t := by
      unfold U imageSlope
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (mul_nonneg (imageDensity_pos hp₀ hL hs).le (show 0 < s from hs).le) (Real.exp_pos _).le
    have hFrac : (1 / 2 : ℝ) ≤ t / (t + 1) := (le_div_iff₀ (by positivity)).mpr (by linarith only [ht])
    have hPow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hFrac
      (by linarith only [hp] : 0 ≤ p + 1)
    have h := (mul_le_mul_of_nonneg_right hPow hU₀).trans
      (high_imageSlope_scaled_lower hp hL ht₀ (by linarith : t ≤ t + 1))
    change ((2 : ℝ) ^ (-(p + 1))) * U t ≤ U (d k + 1 + (n : ℝ) * L)
    rw [show d k + 1 + (n : ℝ) * L = t + 1 by dsimp only [t]; ring]
    have hPowEq : (1 / 2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ (-(p + 1)) := by
      rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num)]
    rwa [hPowEq] at h
  have hTB : b * U 1 < ∫ s : ℝ in Ioi 0, W s * B s := root_right_slope_gt hp₀ S
  have hProd := setIntegral_mono_on (hShift.const_mul b) hAB measurableSet_Ioi (fun s hs => by
    have h := mul_le_mul_of_nonneg_left (root_rightRay_neighbor_lt S hs).le (hA_nonneg s hs)
    have hW : 0 ≤ W s := mul_nonneg (imageDensity_pos hp₀ hL hs).le (show 0 < s from hs).le
    linarith only [mul_le_mul_of_nonneg_left h hW])
  rw [integral_const_mul] at hProd
  have hPi : pressureAt p S i = (∫ s : ℝ in Ioi 0, W s * (A s * B s)) + ∫ s : ℝ in Ioi 0, W s * B s := by
    unfold pressureAt
    rw [show S.mass i = 1 from S.mass_root]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => W s * (A s * B s) + W s * B s)
      (fun s _ => by dsimp only [W,A,B]; ring),integral_add hAB hBi]
  have hS := mul_le_mul_of_nonneg_left hShiftBound hb.le
  rw [hTor] at hS
  have hT := mul_lt_mul_of_pos_left hTB (show 0 < 1 + b * (2 : ℝ) ^ (-(p + 1)) by positivity)
  change _ < pressureAt p S i
  rw [hPi]
  nlinarith only [hProd,hS,hT]

end ACS12.Pressure

end HighUnitPressure

section FloorEnvelope

namespace ACS12.Pressure

open Set

theorem floor_chord_bound {f : ℝ → ℝ} {R u v c d : ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0))
    (hR : 0 ≤ R) (hu : 0 ≤ u) (huv : u < v) (hRv : R ≤ v)
    (he : c = u - d) (hF : f u < c) (hL : f v < v - d) :
    f R < max c (R - d) := by
  by_cases h : R ≤ u
  · exact ((hm hR hu h).trans_lt hF).trans_le (le_max_left _ _)
  · let a := (v - R) / (v - u)
    let b := (R - u) / (v - u)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hRv) (sub_pos.mpr huv).le
    have hb : 0 < b := div_pos (sub_pos.mpr (lt_of_not_ge h)) (sub_pos.mpr huv)
    have hab : a + b = 1 := by dsimp [a,b]; field_simp [ne_of_gt (sub_pos.mpr huv)]; ring
    have hs : a * u + b * v = R := by
      dsimp [a,b]
      field_simp [ne_of_gt (sub_pos.mpr huv)]
      ring
    have hC := hf.2 hu (hu.trans huv.le) ha hb.le hab
    simp only [smul_eq_mul,hs] at hC
    have hLeft := mul_le_mul_of_nonneg_left hF.le ha
    have hRight := mul_lt_mul_of_pos_left hL hb
    have hLin : a * (u - d) + b * (v - d) = R - d := by
      calc
        _ = (a * u + b * v) - (a + b) * d := by ring
        _ = _ := by rw [hs,hab,one_mul]
    exact (show f R < R - d by linarith only [hC,hLeft,hRight,hLin,show a * c = a * (u-d) by rw [he]]).trans_le
      (le_max_right _ _)

noncomputable def floorEnvelope (e a b c d : ℝ) (R : ℝ) : ℝ :=
  R / 2 * max 1 (max (a + b * R ^ e) (c + d * R ^ e))

theorem floorEnvelope_convex {e a b c d : ℝ}
    (he : 0 < e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ConvexOn ℝ (Ici 0) (floorEnvelope e a b c d) := by
  have hLine (s : ℝ) (hs : 0 ≤ s) := (convexOn_id (convex_Ici (0 : ℝ))).smul hs
  have hPower (s : ℝ) (hs : 0 ≤ s) :=
    (convexOn_rpow (show (1 : ℝ) ≤ 1 + e by linarith)).smul hs
  have h0 := hLine (1 / 2) (by norm_num)
  have h1 := (hLine (a / 2) (by positivity)).add (hPower (b / 2) (by positivity))
  have h2 := (hLine (c / 2) (by positivity)).add (hPower (d / 2) (by positivity))
  apply (h0.sup (h1.sup h2)).congr
  intro R hR
  have hR₀ : 0 ≤ R := hR
  have hP : R * R ^ e = R ^ (1 + e) := by
    conv_lhs => left; rw [← Real.rpow_one R]
    rw [← Real.rpow_add' hR₀ (by positivity : (1 : ℝ) + e ≠ 0)]
  change max ((1 / 2) * R) (max ((a / 2) * R + (b / 2) * R ^ (1 + e))
    ((c / 2) * R + (d / 2) * R ^ (1 + e))) = _
  unfold floorEnvelope
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ R / 2),
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ R / 2), ← hP]
  have h0' : (1 / 2 : ℝ) * R = R / 2 * 1 := by ring
  have h1' : (a / 2) * R + (b / 2) * (R * R ^ e) = R / 2 * (a + b * R ^ e) := by ring
  have h2' : (c / 2) * R + (d / 2) * (R * R ^ e) = R / 2 * (c + d * R ^ e) := by ring
  rw [h0', h1', h2']

theorem floorEnvelope_mono {e a b c d : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    MonotoneOn (floorEnvelope e a b c d) (Ici 0) := by
  intro x hx y hy hxy
  have hp := Real.rpow_le_rpow hx hxy he
  unfold floorEnvelope
  exact mul_le_mul (by linarith) (max_le_max le_rfl (max_le_max
    (by gcongr) (by gcongr))) (zero_le_one.trans (le_max_left _ _))
    (div_nonneg hy (by norm_num))

noncomputable def floorReciprocal (R : ℝ) : ℝ := (R / 16) ^ (4 / 7 : ℝ)

noncomputable def floorLowMajorant (R : ℝ) : ℝ :=
  max (1 / 4 + (43 / 20) * floorReciprocal R) (7 / 40 + (947 / 400) * floorReciprocal R)

private theorem floorReciprocal_pow {R : ℝ} (hR : 0 ≤ R) :
    floorReciprocal R ^ 7 = (R / 16) ^ 4 := by
  unfold floorReciprocal
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ R / 16)]
  norm_num [Real.rpow_natCast]

private theorem floorReciprocal_first_lt : floorReciprocal (181 / 72) < 7 / 20 := by
  by_contra! h
  have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 20) h 7
  rw [floorReciprocal_pow (by norm_num)] at h'
  norm_num at h'

theorem floorReciprocal_last_lt : floorReciprocal 4 < 1 / 2 := by
  by_contra! h
  have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h 7
  rw [floorReciprocal_pow (by norm_num)] at h'
  norm_num at h'

private theorem floorLowEnvelope_first_lt :
    (181 / 72 : ℝ) / 2 * max 1 (floorLowMajorant (181 / 72)) < 91 / 72 := by
  unfold floorLowMajorant
  rw [mul_max_of_nonneg _ _ (by norm_num),mul_max_of_nonneg _ _ (by norm_num)]
  apply max_lt (by norm_num)
  apply max_lt <;> linarith only [floorReciprocal_first_lt]

private theorem floorLowEnvelope_last_lt :
    (4 : ℝ) / 2 * max 1 (floorLowMajorant 4) < 11 / 4 := by
  unfold floorLowMajorant
  rw [mul_max_of_nonneg _ _ (by norm_num),mul_max_of_nonneg _ _ (by norm_num)]
  apply max_lt (by norm_num)
  apply max_lt <;> linarith only [floorReciprocal_last_lt]

theorem floorLowEnvelope_lt {R : ℝ} (hR : 0 ≤ R) (hR₄ : R ≤ 4) :
    R / 2 * max 1 (floorLowMajorant R) < max (91 / 72) (R - 5 / 4) := by
  let k := (1 / 16 : ℝ) ^ (4 / 7 : ℝ)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let f := floorEnvelope (4 / 7) (1 / 4) (43 / 20 * k) (7 / 40) (947 / 400 * k)
  have hEq (r : ℝ) (hr : 0 ≤ r) : f r = r / 2 * max 1 (floorLowMajorant r) := by
    unfold f floorEnvelope floorLowMajorant floorReciprocal k
    rw [show r / 16 = (1 / 16) * r by ring, Real.mul_rpow (by norm_num) hr]
    congr 3 <;> ring
  rw [← hEq R hR]
  apply floor_chord_bound (floorEnvelope_convex (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (by positivity))
    (floorEnvelope_mono (by norm_num) (by positivity) (by positivity))
    hR (u := 181 / 72) (v := 4) (by norm_num) (by norm_num) hR₄ (by norm_num)
  · change f (181 / 72) < _
    rw [hEq _ (by norm_num)]
    exact floorLowEnvelope_first_lt
  · change f 4 < _
    rw [hEq _ (by norm_num)]
    norm_num
    simpa only [show (4 : ℝ) / 2 = 2 by norm_num] using floorLowEnvelope_last_lt

end ACS12.Pressure

end FloorEnvelope

section FloorLower

namespace ACS12.Pressure

open Set MeasureTheory CenteredCircle.AllN GammaMeasure
theorem floor_massPotential_le_unit {p L Q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (hQ : 1 ≤ Q) : Q * imagePotential p L Q ≤ imagePotential p L 1 := by
  have hQ₀ := zero_lt_one.trans_le hQ
  have hK := imagePotential_pos (zero_lt_one.trans_le hp) hL zero_lt_one
  have h := imagePotential_scaled_upper hp hp₂ hL zero_lt_one hQ
  rw [one_div,Real.inv_rpow hQ₀.le,← Real.rpow_neg hQ₀.le] at h
  have hP : Q * Q ^ (-p) ≤ 1 := by
    rw [mul_comm,← Real.rpow_add_one hQ₀.ne']
    exact (Real.rpow_le_rpow_of_exponent_le hQ (show -p + 1 ≤ 0 by linarith only [hp])).trans_eq (Real.rpow_zero Q)
  calc
    _ ≤ Q * (Q ^ (-p) * imagePotential p L 1) := mul_le_mul_of_nonneg_left h hQ₀.le
    _ = (Q * Q ^ (-p)) * imagePotential p L 1 := by ring
    _ ≤ _ := mul_le_of_le_one_left hK.le hP

theorem floor_inverseMinimum_reciprocal {p L a Q t R C : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ha : 0 < a) (hQ : 0 < Q) (ht : 0 < t) (hQsmall : a / Q ≤ 1 / 10)
    (hC : Q * imagePotential p L Q < C) (hT : imagePotential p L t = C / (2 * a))
    (hR : C ≤ R * (Q * imagePotential p L Q)) :
    (a / t) ^ p ≤ (a / Q) ^ (p - 1) * R / 2 := by
  let k := imagePotential p L
  have hK := imagePotential_pos (zero_lt_one.trans_le hp) hL hQ
  change k t = C / (2 * a) at hT
  change 0 < k Q at hK
  change Q * k Q < C at hC
  change C ≤ R * (Q * k Q) at hR
  have haQ := (div_le_iff₀ hQ).mp hQsmall
  have hQT : k Q < k t := by
    rw [hT]
    apply (lt_div_iff₀ (mul_pos (by norm_num) ha)).mpr
    rw [mul_comm (k Q)]
    exact (mul_lt_mul_of_pos_right (show 2 * a < Q by linarith only [haQ,hQ]) hK).trans hC
  have htQ : t ≤ Q := by
    by_contra! h
    exact (imagePotential_strictAnti hp hp₂ hL hQ ht h).not_ge hQT.le
  have h := imagePotential_scaled_upper hp hp₂ hL ht htQ
  change k Q ≤ (t / Q) ^ p * k t at h
  rw [hT] at h
  have hD : 0 < t / Q := div_pos ht hQ
  have hP := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) ha)).mp
    (show k Q ≤ ((t / Q) ^ p * C) / (2 * a) by simpa only [mul_div_assoc] using h)
  have hR' := mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hD.le p)
  have hTermBound : 2 * a ≤ (t / Q) ^ p * (R * Q) := by
    apply (mul_le_mul_iff_left₀ hK).mp
    linarith only [hP,hR']
  have hA : (a / t) ^ p = (a / Q) ^ p / (t / Q) ^ p := by
    rw [← Real.div_rpow (div_nonneg ha.le hQ.le) hD.le]
    congr 1
    field_simp [ht.ne',hQ.ne']
  rw [hA]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hD _)).mpr
  rw [Real.rpow_sub_one (div_pos ha hQ).ne']
  have hMul := mul_le_mul_of_nonneg_left hTermBound (show 0 ≤ (a / Q) ^ p / (2 * a) by positivity)
  convert hMul using 1 <;> field_simp [ha.ne',hQ.ne']

theorem floor_low_inverse_scale {p q R y : ℝ} (hp : 7 / 4 ≤ p) (hQ : 0 < q)
    (hQ₁ : q ≤ 1 / 16) (hR : 1 ≤ R) (hy : 0 ≤ y) (h : y ^ p ≤ q ^ (p - 1) * R / 2) :
    y ≤ floorReciprocal R := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hR₀ := zero_lt_one.trans_le hR
  let a : ℝ := 1 / 16
  let b : ℝ := 16 * R / 2
  have ha : 0 < a := by norm_num [a]
  have hb : 1 ≤ b := by dsimp only [b]; linarith only [hR]
  have hb₀ := zero_lt_one.trans_le hb
  have hQ' := Real.rpow_le_rpow hQ.le hQ₁ (by linarith only [hp] : 0 ≤ p - 1)
  have h' : y ^ p ≤ a ^ (p - 1) * (R / 2) := by
    exact h.trans (by dsimp only [a]; rw [← mul_div_assoc]; gcongr)
  have hPow : y ≤ a * b ^ (1 / p) := by
    have hC := Real.rpow_le_rpow (Real.rpow_nonneg hy _) h' (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hy,show p * (1 / p) = 1 by field_simp [hp₀.ne'],Real.rpow_one] at hC
    have hP : a ^ (p - 1) * (R / 2) = a ^ p * b := by
      rw [Real.rpow_sub_one ha.ne']
      dsimp only [a,b]
      ring
    rw [hP,Real.mul_rpow (Real.rpow_nonneg ha.le _) hb₀.le,
      ← Real.rpow_mul ha.le,show p * (1 / p) = 1 by field_simp [hp₀.ne'],Real.rpow_one] at hC
    exact hC
  have hpE : 1 / p ≤ 4 / 7 := (div_le_iff₀ hp₀).mpr (by linarith only [hp])
  have h := hPow.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb hpE) ha.le)
  have hEq : a * b ^ (4 / 7 : ℝ) = floorReciprocal R := by
    unfold a b floorReciprocal
    -- The two scale factors are 2^(-4) * 2^(12/7) = 2^(-16/7).
    rw [show 16 * R / 2 = (R/16) * (2:ℝ)^7 by ring,
      Real.mul_rpow (by positivity) (by norm_num),
      ← Real.rpow_natCast (2:ℝ) 7, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num [Real.rpow_natCast]
    ring
  exact h.trans_eq hEq

theorem floor_unit_low_gt {n : ℕ} {p : ℝ} (hp : 7 / 4 ≤ p) (hp₂ : p ≤ 2)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    {Q : ℝ} (hQ : 1 ≤ Q) :
    let S := C.source
    (91 / 72 : ℝ) * (Q * imagePotential p S.period Q) < pressureAt p S S.root := by
  let S := C.source
  let L := S.period
  let b := S.mass S.neighbor
  let k := imagePotential p L
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hp₀ := zero_lt_one.trans_le hp₁
  have hQ₀ := zero_lt_one.trans_le hQ
  have hK₁ : 0 < k 1 := imagePotential_pos hp₀ S.period_pos zero_lt_one
  have hB := incident_neighbor_gt_two_thirds hp₁ hp₂ F C
  change 2 / 3 < b at hB
  have hU := (imageSlope_elasticity hp₁ hp₂ S.period_pos).1
  have hPi := pressure_unit_gt hp₀ hp₂ F C
  change b * imageSlope p L 1 * (1 + b / 8) < pressureAt p S S.root at hPi
  have hK := imagePotential_scaled_upper hp₁ hp₂ S.period_pos zero_lt_one hQ
  change k Q ≤ (1 / Q) ^ p * k 1 at hK
  rw [one_div, Real.inv_rpow hQ₀.le, ← Real.rpow_neg hQ₀.le] at hK
  have hR : Q * Q ^ (-p) ≤ 1 := by
    rw [mul_comm,← Real.rpow_add_one hQ₀.ne']
    exact (Real.rpow_le_rpow_of_exponent_le hQ (show -p + 1 ≤ 0 by linarith only [hp₁])).trans_eq
      (Real.rpow_zero Q)
  have hK' : Q * k Q ≤ k 1 := by
    calc
      _ ≤ Q * (Q ^ (-p) * k 1) := mul_le_mul_of_nonneg_left hK hQ₀.le
      _ = (Q * Q ^ (-p)) * k 1 := by ring
      _ ≤ k 1 := mul_le_of_le_one_left hK₁.le hR
  have hBu : 0 < b := S.mass_pos _
  have hB' : 13 / 18 < b * (1 + b / 8) := by
    have h := mul_pos (sub_pos.mpr hB) (show 0 < 1 + (b + 2 / 3) / 8 by positivity)
    nlinarith only [h]
  have hC : 91 / 72 ≤ p * (b * (1 + b / 8)) := by
    calc
      _ ≤ (7 / 4) * (13 / 18) := by norm_num
      _ ≤ p * (b * (1 + b / 8)) := mul_le_mul hp hB'.le (by norm_num) hp₀.le
  calc
    _ ≤ (91 / 72) * k 1 := mul_le_mul_of_nonneg_left hK' (by norm_num)
    _ ≤ p * (b * (1 + b / 8)) * k 1 := mul_le_mul_of_nonneg_right hC hK₁.le
    _ ≤ b * imageSlope p L 1 * (1 + b / 8) := by
      have h := mul_le_mul_of_nonneg_left hU (show 0 ≤ b * (1 + b / 8) by positivity)
      linarith only [h]
    _ < _ := hPi

theorem floor_unit_high_gt {n : ℕ} {p Q : ℝ} (hp : 2 ≤ p) (hp₄ : p ≤ 4)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (hQ : 1 ≤ Q) :
    Q * imagePotential p C.source.period Q < pressureAt p C.source C.source.root := by
  let S := C.source
  let b := S.mass S.neighbor
  let k := imagePotential p S.period
  have hp₀ : 0 < p := by linarith only [hp]
  have hB : 1/2 < b := F.highIncident_neighbor_mass_gt hp hp₄ C
  have hU : 2 * k 1 ≤ imageSlope p S.period 1 := by
    simpa only [k, sourceLaplaceMoment, imagePotential, imageSlope, pow_zero, mul_one,
      pow_one, Nat.cast_zero, zero_add, one_mul] using
      (sourceLaplaceMoment_bounds hp S.period_pos zero_lt_one 0).1
  have hK := imagePotential_pos hp₀ S.period_pos zero_lt_one
  have hb : 0 < b := S.mass_pos _
  have hPi := high_pressure_unit_gt hp F C
  change b * imageSlope p S.period 1 * (1+b*(2:ℝ)^(-(p+1))) < _ at hPi
  have hS : 1 ≤ 1 + b * (2:ℝ)^(-(p+1)) :=
    le_add_of_nonneg_right (by positivity)
  have h1 : k 1 ≤ b * imageSlope p S.period 1 := by
    have h := mul_le_mul_of_nonneg_left hU hb.le
    have h' := mul_nonneg (show 0≤2*b-1 by linarith only [hB]) hK.le
    nlinarith only [h,h']
  have h2 : b * imageSlope p S.period 1 ≤
      b * imageSlope p S.period 1 * (1+b*(2:ℝ)^(-(p+1))) :=
    le_mul_of_one_le_right (mul_nonneg hb.le (imageSlope_pos hp₀ S.period_pos zero_lt_one).le) hS
  exact (high_massPotential_le_unit hp S.period_pos hQ).trans_lt (h1.trans_lt (h2.trans_lt hPi))

end ACS12.Pressure

end FloorLower

section FloorChart

namespace ACS12.Pressure

open Set MeasureTheory CenteredCircle.AllN GammaMeasure
theorem floor_chart_bound {n : ℕ} {p h N cap c₀ d₀ : ℝ}
    (hn : 5 ≤ n) (hp : 1 ≤ p) (hShape : (p ≤ 2 ∧ h=2) ∨ (2 ≤ p ∧ h=p))
    (hh : h ≤ 4) (hN : 10 ≤ N) (_hc₀ : 0 < c₀)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2*Real.pi))
    (B : ℝ → ℝ)
    (hMassPotential : ∀ Q ≥ 1,
      Q*imagePotential p C.source.period Q ≤ imagePotential p C.source.period 1)
    (hRadial : ∀ i : Fin n, (∀ j, C.source.mass j ≤ C.source.mass i) →
      let Q := C.source.mass i
      (F.chartRadialScale C * (2*F.coefficient*F.radius^2) + Q*imageSelf p C.source.period) /
        (Q*imagePotential p C.source.period Q) ≤ cap)
    (hUnit : ∀ Q ≥ 1, c₀*(Q*imagePotential p C.source.period Q) < pressureAt p C.source C.source.root)
    (hCorrectionBound : ∀ Q > 0, maximumCorrection p C.source.period Q <
      (Q*imagePotential p C.source.period Q)*d₀)
    (hComparisonBound : ∀ a Q t c R r g : ℝ,
      0 < a → 0 < Q → 0 < t → a/Q ≤ 1/N →
      Q*imagePotential p C.source.period Q < c →
      imagePotential p C.source.period t = c/(2*a) →
      c ≤ R*(Q*imagePotential p C.source.period Q) →
      1 ≤ R → R ≤ cap →
      a ≤ r → r/a ≤ p+1 → t*(r/a)^(1/(h+1)) ≤ g →
      highMinimumNeighborBound h a r g t ≤ B R)
    (hEnv : ∀ R ∈ Icc (0 : ℝ) cap, R/2*max 1 (B R) < max c₀ (R-d₀))
    (i j : Fin n) : C.source.mass j / N < C.source.mass i := by
  let S := C.source
  let L := S.period
  let k := imagePotential p L
  let c := F.chartRadialScale C * (2*F.coefficient*F.radius^2)
  let self := imageSelf p L
  have hn₂ : 2 ≤ n := by omega
  have hn₃ : 3 ≤ n := by omega
  have hp₀ := zero_lt_one.trans_le hp
  have hL := S.period_pos
  have hN₀ : 0 < N := by linarith only [hN]
  obtain ⟨imax,_,hMax'⟩ := Finset.univ.exists_max_image S.mass
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨i,Finset.mem_univ _⟩)
  obtain ⟨imin,_,hMin'⟩ := Finset.univ.exists_min_image S.mass
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨i,Finset.mem_univ _⟩)
  have hMax (j : Fin n) := hMax' j (Finset.mem_univ _)
  have hMin (j : Fin n) := hMin' j (Finset.mem_univ _)
  let Q := S.mass imax
  let a := S.mass imin
  let D := Q * k Q
  let R := (c + Q * self) / D
  let P := pressureAt p S imin
  have hQ := S.mass_pos imax
  have ha := S.mass_pos imin
  have hQ₁ : 1 ≤ Q := by rw [← S.mass_root]; exact hMax S.root
  have hD : 0 < D := mul_pos hQ (imagePotential_pos hp₀ hL hQ)
  have hS : 0 < self := imageSelf_pos hp₀ hL
  have hC : D < c := (hMassPotential Q hQ₁).trans_lt (chartLevel_gt_potential_one hp₀ F C)
  have hR : 1 < R := (one_lt_div hD).mpr (hC.trans (lt_add_of_pos_right c (mul_pos hQ hS)))
  have hRcap : R ≤ cap := hRadial imax hMax
  have hUnitP := hUnit Q hQ₁
  rw [pressure_constant_all hp₀ F C S.root imin] at hUnitP
  change c₀ * D < P at hUnitP
  have hCorrectionBoundP := hCorrectionBound Q hQ
  have hMaxP := pressure_maximum_gt hn₂ hp₀ F C C.circular_caps imax hMax
  change c + Q * self - maximumCorrection p L Q < pressureAt p S imax at hMaxP
  rw [pressure_constant_all hp₀ F C imax imin] at hMaxP
  change c + Q * self - maximumCorrection p L Q < P at hMaxP
  have hRD : R * D = c + Q*self := div_mul_cancel₀ _ hD.ne'
  have hMaxP' : (R-d₀)*D < P := by
    change maximumCorrection p L Q < D*d₀ at hCorrectionBoundP
    linarith only [hMaxP,hCorrectionBoundP,hRD]
  have hAQ : Q/N < a := by
    by_contra! hBad
    have hSmall : a/Q ≤ 1/N := by rw [div_le_div_iff₀ hQ hN₀]; linarith only [(le_div_iff₀ hN₀).mp hBad]
    have h10 : 1/N ≤ (1:ℝ)/10 := by
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hN
    have hSmall' := (div_le_iff₀ hQ).mp (hSmall.trans h10)
    obtain ⟨j',hj',_⟩ := exists_cyclic_nearest hn₂ S.forwardDistance imax
    have hQL : Q ≤ L := ((S.forwardDistance_caps C.circular_caps hj'.symm).1).trans
      (S.forwardDistance_lt_period hj'.symm).le
    have hPeriod : h*a ≤ L := by
      have hA := mul_le_mul_of_nonneg_right hh ha.le
      linarith only [hA,hSmall',hQL,hQ]
    have hc := hD.trans hC
    have hScale : ∃ t > 0, k t = c/(2*a) := by
      rcases hShape with ⟨hp₂,_⟩ | ⟨hp₂,_⟩
      · exact exists_imagePotential_eq hp hp₂ hL (div_pos hc (by positivity))
      · exact high_exists_imagePotential_eq hp₂ hL (div_pos hc (by positivity))
    obtain ⟨t,ht,hT⟩ := hScale
    obtain ⟨r,g,hr,hRat,_,hSeparationBound,hP⟩ :=
      floor_original_minimum_pressure_le hn₃ hp hShape F C imin hMin hPeriod ht hT
    have hCR : c ≤ R * D := by rw [hRD]; linarith only [mul_pos hQ hS]
    have hCap := max_le_max (le_refl (1:ℝ))
      (hComparisonBound a Q t c R r g ha hQ ht hSmall hC hT hCR hR.le hRcap hr hRat hSeparationBound)
    let V := max 1 (B R)
    have hV : 1 ≤ V := le_max_left _ _
    have hTermBound : P ≤ (R/2*V)*D := by
      change P ≤ c/2*max 1 (highMinimumNeighborBound h a r g t) + a*self at hP
      have hB := mul_le_mul_of_nonneg_left hCap (show 0 ≤ c/2 by positivity)
      have hA : a ≤ Q*V/2 := by
        have h := mul_le_mul_of_nonneg_left hV hQ.le
        linarith only [h,hSmall',hQ]
      have hA' := mul_le_mul_of_nonneg_right hA hS.le
      nlinarith only [hP,hB,hA',congrArg (fun x : ℝ => x*V/2) hRD]
    have hEnvelope := mul_lt_mul_of_pos_right (hEnv R ⟨by linarith only [hR],hRcap⟩) hD
    rw [max_mul_of_nonneg _ _ hD.le] at hEnvelope
    exact ((hEnvelope.trans (max_lt hUnitP hMaxP')).not_ge hTermBound)
  exact (div_le_div_of_nonneg_right (hMax j) hN₀.le).trans_lt (hAQ.trans_le (hMin i))

end ACS12.Pressure

end FloorChart

section FloorBound

namespace ACS12.Pressure

open Set

theorem floor_low_bound_le {a r g t Y : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hra : a ≤ r) (hRatio : r / a ≤ 3)
    (hGap : t * (r / a) ^ (1 / 3 : ℝ) ≤ g)
    (hyY : a / t ≤ Y) (hY : Y ≤ 1 / 2) :
    highMinimumNeighborBound 2 a r g t ≤ max (1 / 4 + 43 / 20 * Y) (7 / 40 + 947 / 400 * Y) := by
  let y := a / t
  let v := (r / a) ^ (1 / 3 : ℝ)
  let u : ℝ := 29 / 20
  have hr : 0 < r := ha.trans_le hra
  have hy : 0 < y := div_pos ha ht
  have hy₁ : y ≤ 1 / 2 := hyY.trans hY
  have hv : 1 ≤ v := by
    unfold v
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow zero_le_one ((one_le_div ha).mpr hra) (by norm_num : (0:ℝ) ≤ 1/3)
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have hv3 : v ^ 3 = r / a := by
    unfold v
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ r / a)]
    norm_num
  have hvu : v ≤ u := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by norm_num [u] : 0 ≤ u) (by decide : 3 ≠ 0)
    rw [hv3] at h'
    norm_num [u] at h'
    linarith only [h',hRatio]
  have hru : r = v ^ 3 * a := by rw [hv3,div_mul_cancel₀ _ ha.ne']
  have hyE : t * y = a := by dsimp [y]; field_simp [ht.ne']
  have hg : t * v ≤ g := hGap
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv₀
  have hs2 := Real.sq_sqrt hv₀.le
  have hVs : Real.sqrt v ≤ v := by
    by_contra! h
    have h1 := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt v + v by positivity)
    have h2 := mul_nonneg hv₀.le (sub_nonneg.mpr hv)
    nlinarith only [hs2,h1,h2]
  have hV3 : Real.sqrt v ≤ v ^ 3 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hv 2
    have h2 := mul_le_mul_of_nonneg_right h1 hv₀.le
    nlinarith only [h2,hVs]
  have hA : t * (2 * Real.sqrt v) ≤ t + g := by
    have h1 := mul_nonneg ht.le (sq_nonneg (Real.sqrt v - 1))
    nlinarith only [h1,hs2,hg,congrArg (t * ·) hs2]
  have hB : t * (Real.sqrt v * (2 + y/2)) ≤ t + g + r/2 := by
    have h1 := mul_le_mul_of_nonneg_right hV3 ha.le
    nlinarith only [hA,h1,hru,hyE,congrArg (Real.sqrt v * ·) hyE]
  have hG : 0 < t + g := (mul_pos ht (by positivity : 0 < 2 * Real.sqrt v)).trans_le hA
  have hG' : 0 < t + g + r/2 :=
    (mul_pos ht (mul_pos hs (by positivity : 0 < 2+y/2))).trans_le hB
  have hSqu : 0 < 2 + y / 2 := by positivity
  have h1 : 2 * r * t ^ 2 / (t + g)^3 ≤ (Real.sqrt v)^3 * y / 4 := by
    have hP := pow_le_pow_left₀ (show 0 ≤ t * (2 * Real.sqrt v) by positivity) hA 3
    calc
      _ ≤ 2 * r * t ^ 2 / (t * (2 * Real.sqrt v))^3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hP
      _ = _ := by
        rw [hru, ← hyE]
        nth_rw 1 [← hs2]
        field_simp [ht.ne',hs.ne']
        ring
  have h2 : t ^ 2 / (t + g + r/2)^2 ≤ 1 / (v * (2 + y/2)^2) := by
    have hP := pow_le_pow_left₀ (show 0 ≤ t * (Real.sqrt v * (2 + y/2)) by positivity) hB 2
    calc
      _ ≤ t ^ 2 / (t * (Real.sqrt v * (2 + y/2)))^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hP
      _ = _ := by nth_rw 2 [← hs2]; field_simp [ht.ne',hs.ne',hSqu.ne']
  have h3 : 1 / (2 + y/2)^2 ≤ 1 / 4 - y/10 := by
    apply (div_le_iff₀ (sq_pos_of_pos hSqu)).2
    have hQ := pow_le_pow_left₀ hy.le hy₁ 2
    have hS : 0 ≤ 1/10 - 11*y/80 - y^2/40 := by linarith only [hy₁,hQ]
    nlinarith only [mul_nonneg hy.le hS]
  have hComparisonBound : highMinimumNeighborBound 2 a r g t ≤
      2*y + (Real.sqrt v)^3 * y/4 + (1 / 4 - y/10)/v := by
    unfold highMinimumNeighborBound
    rw [show -(2 + 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hG.le, Real.rpow_neg hG'.le, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_two]
    have h4 := div_le_div_of_nonneg_right h3 hv₀.le
    rw [div_div, mul_comm ((2 + y / 2) ^ 2)] at h4
    change _ ≤ 2 * y + _ + _
    have hy' : 2 * a / t = 2 * y := by dsimp [y]; ring
    rw [hy']
    simp only [div_eq_mul_inv] at h1 h2 h4 ⊢
    linarith only [h1,h2,h4]
  let b := (v - 1) / (u - 1)
  let c := 1 - b
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hv) (by norm_num [u])
  have hb₁ : b ≤ 1 := (div_le_one (by norm_num [u])).2 (by linarith only [hvu])
  have hc : 0 ≤ c := sub_nonneg.mpr hb₁
  have hbc : c + b = 1 := by dsimp [c]; ring
  have hvE : c * 1 + b * u = v := by dsimp [b,c,u]; ring
  have hInv : 1 / v ≤ c + b / u := by
    apply (div_le_iff₀ hv₀).2
    have hF := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hvu)
    norm_num [b,c,u] at hF ⊢
    nlinarith only [hF]
  have hRoot (x : ℝ) (hx : 0 ≤ x) : x ^ (3/2 : ℝ) = (Real.sqrt x)^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hS : (Real.sqrt u)^3 ≤ 7/4 := by
    apply le_of_not_gt
    intro h
    have hQ := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 7/4) (by decide : 2 ≠ 0)
    have hE : ((Real.sqrt u)^3)^2 = u^3 := by
      rw [show ∀ x : ℝ, (x^3)^2 = (x^2)^3 from fun x => by ring, Real.sq_sqrt (by norm_num [u])]
    rw [hE] at hQ
    norm_num [u] at hQ
  have hH := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3/2)).2
    (show (1:ℝ) ∈ Ici 0 by norm_num) (show u ∈ Ici 0 by norm_num [u]) hc hb hbc
  simp only [smul_eq_mul,hvE,Real.one_rpow] at hH
  rw [hRoot v hv₀.le,hRoot u (by norm_num [u])] at hH
  have hC : 0 ≤ 1/4 - y/10 := by linarith only [hy₁]
  have hS' : Real.sqrt v ^ 3 ≤ c + b*(7/4) := by
    exact hH.trans (by simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hS hb) c)
  have hTerm := mul_le_mul_of_nonneg_right hS' (show 0 ≤ y/4 by positivity)
  have hTail := mul_le_mul_of_nonneg_right hInv hC
  have hI : (1/4-y/10)/u ≤ 7/10 * (1/4-y/10) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [u]) hC
  let M := max (1/4 + 43/20 * Y) (7/40 + 947/400 * Y)
  have hLeft : 2*y+y/4+(1/4-y/10) ≤ M := by
    exact (show 2*y+y/4+(1/4-y/10) ≤ 1/4+43/20*Y by linarith only [hyY]).trans (le_max_left _ _)
  have hRight : 2*y+(7/4)*(y/4)+(1/4-y/10)/u ≤ M := by
    exact (show 2*y+(7/4)*(y/4)+(1/4-y/10)/u ≤ 7/40+947/400*Y by
      linarith only [hyY,hI]).trans (le_max_right _ _)
  have hBlend := add_le_add (mul_le_mul_of_nonneg_left hLeft hc) (mul_le_mul_of_nonneg_left hRight hb)
  have hEq : c*M+b*M=M := by rw [← add_mul,hbc,one_mul]
  rw [hEq] at hBlend
  have hEq' : c*(2*y)+b*(2*y)=2*y := by rw [← add_mul,hbc,one_mul]
  change _ ≤ M
  have hTail' : (1 / 4 - y / 10) / v ≤ c*(1/4-y/10) + b*((1/4-y/10)/u) := by
    calc
      _ = 1/v * (1/4-y/10) := by ring
      _ ≤ _ := hTail
      _ = _ := by ring
  nlinarith only [hComparisonBound,hTerm,hTail',hBlend,hEq']

end ACS12.Pressure

end FloorBound

section FloorHalf

namespace ACS12.Pressure

private theorem floor_power_cap {p : ℝ} (hp : 2 ≤ p) : p^2*(p+1) < ((2:ℝ)^p)^2 := by
  have hp₀ : 0 < p := by linarith
  have h₂ : (0:ℝ)<2 := by norm_num
  have h₃ : (0:ℝ)<3 := by norm_num
  have h₄ : 3 < (2:ℝ)^2 := by norm_num
  have hP := Real.log_le_sub_one_of_pos (div_pos hp₀ h₂)
  have hQ := Real.log_le_sub_one_of_pos (div_pos (add_pos hp₀ zero_lt_one) h₃)
  have hR := Real.log_lt_log h₃ h₄
  rw [Real.log_div hp₀.ne' h₂.ne'] at hP
  rw [Real.log_div (add_pos hp₀ zero_lt_one).ne' h₃.ne'] at hQ
  rw [Real.log_pow] at hR
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_rpow h₂]
  norm_num at hR ⊢
  have hS := mul_nonneg (sub_nonneg.mpr hp) (by linarith only [ACS12.log_two_lower] :
    0 ≤ Real.log 2 - 2/3)
  linarith only [hP,hQ,hR,hS]

theorem floor_half_ratio {p κ : ℝ} (hp : 2 ≤ p) (hk : 0 < κ) (hk' : κ ≤ p+1) :
    p*κ/(1 + κ^(1/(p+1)))^(p+1) < 1/2 := by
  let v := κ^(1/(p+1))
  have hp₀ : 0 < p := by linarith
  have hv : 0 < v := by unfold v; positivity
  have hp₁ : 0 < p+1 := by positivity
  have hv' : v^(p+1) = κ := by
    unfold v
    rw [← Real.rpow_mul hk.le, one_div_mul_cancel hp₁.ne',Real.rpow_one]
  have hB : 4*v ≤ (1+v)^2 := by linarith only [sq_nonneg (1-v)]
  have hH := Real.rpow_le_rpow (by positivity : 0 ≤ 4*v) hB hp₁.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hv.le,hv',
    show (4:ℝ)=2^2 by norm_num,Real.rpow_add_one (by norm_num : (2:ℝ)^2 ≠ 0),
    ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) p,
    ← Real.rpow_pow_comm (by positivity : 0 ≤ 1+v) (p+1)] at hH
  have hk₂ := (mul_le_mul_of_nonneg_left hk' (sq_nonneg p)).trans_lt (floor_power_cap hp)
  apply (div_lt_iff₀ (by positivity)).mpr
  apply lt_of_pow_lt_pow_left₀ (n:=2) (by positivity)
  have hh : (p*κ)^2 < (1/(2:ℝ))^2 * ((1+v)^(p+1))^2 := by
    linarith only [hH, mul_lt_mul_of_pos_right hk₂ hk]
  rw [mul_pow (1/2:ℝ)]
  exact hh

noncomputable def floorSimpleUnit (p y : ℝ) : ℝ :=
  (p + 1 / 2) * y + (2 + y / 2) ^ (-p)

theorem floor_simple_le {p a r g t : ℝ} (hp : 2 ≤ p)
    (ha : 0 < a) (hr : a ≤ r) (hRatio : r / a ≤ p + 1)
    (ht : 0 < t) (hGap : t * (r / a) ^ (1 / (p + 1)) ≤ g) :
    highMinimumNeighborBound p a r g t ≤ floorSimpleUnit p (a / t) := by
  let ν := p + 1
  let κ := r / a
  let u := κ ^ (1 / ν)
  let y := a / t
  have hp₀ : 0 < p := by linarith only [hp]
  have hν : 0 < ν := by unfold ν; positivity
  have hr₀ : 0 < r := ha.trans_le hr
  have hκ : 0 < κ := div_pos hr₀ ha
  have hκ₁ : 1 ≤ κ := (one_le_div ha).mpr hr
  have hu : 0 < u := Real.rpow_pos_of_pos hκ _
  have hu₁ : 1 ≤ u := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hκ₁ (show 0 ≤ 1 / ν by positivity)
  have hy : 0 < y := div_pos ha ht
  have hR : r = κ * a := by unfold κ; rw [div_mul_cancel₀ _ ha.ne']
  have hG : t * (1 + u) ≤ t + g := by
    change t * u ≤ g at hGap
    linarith only [hGap]
  have hB : t * (2 + y / 2) ≤ t + g + r / 2 := by
    have hTermBound : t * y = a := by unfold y; field_simp [ht.ne']
    have hMinGap : t ≤ g := by
      have h := mul_le_mul_of_nonneg_left hu₁ ht.le
      change t * u ≤ g at hGap
      linarith only [h,hGap]
    nlinarith only [hTermBound,hMinGap,hr]
  have hTerm (q b : ℝ) (hb : 0 < b) :
      t ^ p * (t * b) ^ (-q) = (t ^ p * t ^ (-q)) * b ^ (-q) := by
    rw [Real.mul_rpow ht.le hb.le]
    ring
  have hPowers : t ^ p * t ^ (-ν) = t⁻¹ := by
    rw [← Real.rpow_add ht,show p + -ν = -1 by unfold ν; ring,Real.rpow_neg_one]
  have hSecond :
      p * r * t ^ p * (t + g) ^ (-(p + 1)) ≤
        (p * κ / (1 + u) ^ ν) * y := by
    have hT := Real.rpow_le_rpow_of_nonpos (show 0 < t * (1 + u) by positivity) hG (neg_nonpos.mpr hν.le)
    have h := mul_le_mul_of_nonneg_left hT (show 0 ≤ p * r * t ^ p by positivity)
    change p * r * t ^ p * (t + g) ^ (-ν) ≤ _
    calc
      _ ≤ p * r * t ^ p * (t * (1 + u)) ^ (-ν) := h
      _ = p * r * ((t ^ p * t ^ (-ν)) * (1 + u) ^ (-ν)) := by
        rw [← hTerm ν (1 + u) (by positivity)]
        ring
      _ = _ := by rw [hPowers,Real.rpow_neg (by positivity : 0 ≤ 1 + u),hR]; unfold y; ring
  have hThird :
      t ^ p * (t + g + r / 2) ^ (-p) ≤ (2 + y / 2) ^ (-p) := by
    have hT := Real.rpow_le_rpow_of_nonpos (show 0 < t * (2 + y / 2) by positivity) hB (neg_nonpos.mpr hp₀.le)
    have h := mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg ht.le p)
    calc
      _ ≤ t ^ p * (t * (2 + y / 2)) ^ (-p) := h
      _ = _ := by
        rw [hTerm p (2 + y / 2) (by positivity),← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero,one_mul]
  have hCoef := floor_half_ratio hp hκ hRatio
  change p * κ / (1 + u) ^ ν < 1 / 2 at hCoef
  have hSecond' := hSecond.trans (mul_le_mul_of_nonneg_right hCoef.le hy.le)
  unfold highMinimumNeighborBound floorSimpleUnit
  change p * a / t + p * r * t ^ p * (t + g) ^ (-(p + 1)) +
    t ^ p * (t + g + r / 2) ^ (-p) ≤ (p + 1 / 2) * y + (2 + y / 2) ^ (-p)
  have hA : p * a / t = p * y := by unfold y; ring
  rw [hA]
  linarith only [hSecond',hThird]

end ACS12.Pressure

end FloorHalf

section FloorHighComparisonBound

namespace ACS12.Pressure

open Set

noncomputable def floorHighMajorant (R : ℝ) : ℝ :=
  max ((5/2) * Real.sqrt (R / 20) + 1/4) ((9/2) * Real.sqrt (R / 40) + 1/16)

private theorem floorHighBranch_convex (R : ℝ) :
    ConvexOn ℝ (Icc (Real.sqrt 2) 2) (fun x => (x + 1/(2*x)) * Real.sqrt (R/10) + (2:ℝ)^(-(x^2))) := by
  let w := Real.sqrt (R / 10)
  let k := Real.log 2
  let E (x : ℝ) := Real.exp (-k*x^2)
  let f (x : ℝ) := (x+1/(2*x))*w+E x
  let f' (x : ℝ) := (1-1/(2*x^2))*w+(-2*k*x)*E x
  let f'' (x : ℝ) := (1/x^3)*w+2*k*(2*x^2*k-1)*E x
  have hk : 1 / 2 < k := by dsimp [k]; linarith only [ACS12.log_two_lower]
  have hx0 (x : ℝ) (hx : x ∈ Icc (Real.sqrt 2) 2) : 0 < x :=
    (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le hx.1
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt f (f' x) x := by
    have hI := hasDerivAt_id x
    have hE := (((hI.pow 2).const_mul (-k)).exp)
    have hInv := (hasDerivAt_const x (1:ℝ)).div (hI.const_mul 2) (by simpa only [id_eq] using (show 2*x ≠ 0 by positivity))
    refine (((hI.add hInv).mul_const w).add hE).congr_deriv ?_
    simp only [f',E,id_eq,Pi.pow_apply]
    norm_num
    field_simp [hx.ne']
    ring
  have hD' (x : ℝ) (hx : 0 < x) : HasDerivAt f' (f'' x) x := by
    have hI := hasDerivAt_id x
    have hE := (((hI.pow 2).const_mul (-k)).exp)
    have hInv := (hasDerivAt_const x (1:ℝ)).div ((hI.pow 2).const_mul 2)
      (by simpa only [id_eq,Pi.pow_apply] using (show 2*x^2 ≠ 0 by positivity))
    refine ((((hasDerivAt_const x (1:ℝ)).sub hInv).mul_const w).add
      ((hI.const_mul (-2*k)).mul hE)).congr_deriv ?_
    simp only [f'',E,id_eq,Pi.pow_apply]
    norm_num
    field_simp [hx.ne']
    ring
  have hF : ConvexOn ℝ (Icc (Real.sqrt 2) 2) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    · intro x hx
      exact (hD x (hx0 x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hD x (hx0 x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      exact (hD' x (hx0 x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      have hx' := hx0 x (interior_subset hx)
      have hX := pow_le_pow_left₀ (Real.sqrt_nonneg 2) (show Real.sqrt 2 ≤ x from
        (show x ∈ Icc (Real.sqrt 2) 2 from interior_subset hx).1) 2
      rw [Real.sq_sqrt (by norm_num)] at hX
      have hK := mul_le_mul_of_nonneg_left hk.le (sq_nonneg x)
      have hS : 0 ≤ 2*x^2*k-1 := by linarith only [hK,hX]
      unfold f''
      positivity
  apply hF.congr
  intro x hx
  unfold f E k w
  dsimp only
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2; ring

theorem floor_high_bound_le {p a r g t R : ℝ} (hp : 2 ≤ p) (hp₄ : p ≤ 4)
    (ha : 0 < a) (ht : 0 < t) (hra : a ≤ r) (hRatio : r / a ≤ p+1)
    (hGap : t * (r/a) ^ (1/(p+1)) ≤ g)
    (hR : 0 ≤ R) (hy : a / t ≤ Real.sqrt (R / (10*p))) :
    highMinimumNeighborBound p a r g t ≤ floorHighMajorant R := by
  let x := Real.sqrt p
  have hp₀ : 0 < p := by linarith only [hp]
  have hx : 0 < x := Real.sqrt_pos.2 hp₀
  have hx2 : x^2=p := Real.sq_sqrt hp₀.le
  have hlo : Real.sqrt 2 ≤ x := Real.sqrt_le_sqrt hp
  have hup : x ≤ 2 := by
    have h := Real.sqrt_le_sqrt hp₄
    norm_num at h
    exact h
  have h0 := floor_simple_le hp ha hra hRatio ht hGap
  have hTail : (2 + (a/t) / 2) ^ (-p) ≤ (2:ℝ)^(-p) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr hp₀.le)
  have hC : 0 ≤ p + 1/2 := by positivity
  have hY' : Real.sqrt (R / (10*p)) = Real.sqrt (R/10) / x := by
    rw [show R / (10*p) = R/10/p by ring, Real.sqrt_div (by positivity : 0 ≤ R/10)]
  have hF : highMinimumNeighborBound p a r g t ≤
      (x + 1/(2*x)) * Real.sqrt (R/10) + (2:ℝ)^(-(x^2)) := by
    unfold floorSimpleUnit at h0
    rw [hx2]
    rw [hY'] at hy
    have hM := mul_le_mul_of_nonneg_left hy hC
    have hB : (p+1/2)*(Real.sqrt (R/10)/x) = (x+1/(2*x))*Real.sqrt (R/10) := by
      rw [← hx2]
      field_simp [hx.ne']
    linarith only [h0,hTail,hM,hB]
  have hTwo : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  let hB (z : ℝ) : ℝ := (z+1/(2*z))*Real.sqrt (R/10)+(2:ℝ)^(-(z^2))
  have hE₁ : hB (Real.sqrt 2) = (5/2)*Real.sqrt (R/20)+1/4 := by
    have hEq : Real.sqrt (R/10) = Real.sqrt (R/20) * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ R/20), show R / 20 * 2 = R / 10 by ring]
    change (Real.sqrt 2+1/(2*Real.sqrt 2))*Real.sqrt (R/10)+(2:ℝ)^(-((Real.sqrt 2)^2))=_
    rw [hEq,hTwo,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_two]
    have hs : Real.sqrt (2:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
    field_simp [hs]
    nlinarith only [hTwo, congrArg (fun z : ℝ => z * Real.sqrt (R/20)) hTwo]
  have hE₂ : hB 2 = (9/2)*Real.sqrt (R/40)+1/16 := by
    have hEq : Real.sqrt (R/10) = 2*Real.sqrt (R/40) := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2), ← Real.sqrt_mul (by norm_num : (0:ℝ)≤2^2)]
      congr 1
      ring
    dsimp [hB]
    rw [hEq, show -(2:ℝ)^2 = -((4:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      Real.rpow_natCast]
    ring
  have hConv := floorHighBranch_convex R
  have hInterval : x ∈ Icc (Real.sqrt 2) 2 := ⟨hlo,hup⟩
  have hS : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  let b := (x - Real.sqrt 2)/(2-Real.sqrt 2)
  let a' := 1-b
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hS).le
  have hb' : b ≤ 1 := (div_le_one (sub_pos.mpr hS)).2 (by linarith only [hup])
  have ha' : 0 ≤ a' := sub_nonneg.mpr hb'
  have hab : a'+b=1 := sub_add_cancel 1 b
  have hX : a'*Real.sqrt 2+b*2=x := by dsimp [a',b]; field_simp [ne_of_gt (sub_pos.mpr hS)]; ring
  have hJ := hConv.2 (show Real.sqrt (2:ℝ) ∈ Icc (Real.sqrt 2) 2 from ⟨le_rfl,hS.le⟩)
    (show (2:ℝ) ∈ Icc (Real.sqrt 2) 2 from ⟨hS.le,le_rfl⟩) ha' hb hab
  simp only [smul_eq_mul,hX] at hJ
  change hB x ≤ a' * hB (Real.sqrt 2) + b * hB 2 at hJ
  change highMinimumNeighborBound p a r g t ≤ _
  apply hF.trans
  change hB x ≤ _
  apply hJ.trans
  rw [hE₁,hE₂]
  unfold floorHighMajorant
  calc
    _ ≤ a' * max _ _ + b * max _ _ := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha') (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = _ := by rw [← add_mul,hab,one_mul]

theorem floorHighEnvelope_lt {R : ℝ} (hR : 0 ≤ R) (hR₄ : R ≤ 33/10) :
    R / 2 * max 1 (floorHighMajorant R) < max 1 (R - 9/10) := by
  let f := floorEnvelope (1/2) (1/4) (5/2 * Real.sqrt (1/20))
    (1/16) (9/2 * Real.sqrt (1/40))
  have hEq (r : ℝ) (hr : 0 ≤ r) : f r = r/2*max 1 (floorHighMajorant r) := by
    unfold f floorEnvelope floorHighMajorant
    have h₁ : Real.sqrt (r/20) = Real.sqrt (1/20)*Real.sqrt r := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤1/20)]; congr 1; ring
    have h₂ : Real.sqrt (r/40) = Real.sqrt (1/40)*Real.sqrt r := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤1/40)]; congr 1; ring
    rw [← Real.sqrt_eq_rpow,h₁,h₂]
    congr 3 <;> ring
  rw [← hEq _ hR]
  apply floor_chord_bound (floorEnvelope_convex (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (by positivity)) (floorEnvelope_mono (by norm_num) (by positivity) (by positivity))
    hR (u := 19/10) (v := 33/10) (by norm_num) (by norm_num) hR₄ (by norm_num)
  · change f (19/10) < 1
    rw [hEq _ (by norm_num)]
    have hA : Real.sqrt (19/200) < 31/100 := by
      apply (Real.sqrt_lt' (by norm_num)).2
      norm_num
    have hB : Real.sqrt (19/400) < 219/1000 := by
      apply (Real.sqrt_lt' (by norm_num)).2
      norm_num
    unfold floorHighMajorant
    rw [show (19/10:ℝ)/20=19/200 by norm_num,show (19/10:ℝ)/40=19/400 by norm_num,
      mul_max_of_nonneg _ _ (by norm_num),mul_max_of_nonneg _ _ (by norm_num)]
    exact max_lt (by norm_num) (max_lt (by linarith only [hA]) (by linarith only [hB]))
  · change f (33/10) < _
    rw [hEq _ (by norm_num)]
    have hA : Real.sqrt (33/200) < 41/100 := by
      apply (Real.sqrt_lt' (by norm_num)).2
      norm_num
    have hB : Real.sqrt (33/400) < 29/100 := by
      apply (Real.sqrt_lt' (by norm_num)).2
      norm_num
    unfold floorHighMajorant
    rw [show (33/10:ℝ)/20=33/200 by norm_num,show (33/10:ℝ)/40=33/400 by norm_num,
      mul_max_of_nonneg _ _ (by norm_num),mul_max_of_nonneg _ _ (by norm_num)]
    exact max_lt (by norm_num) (max_lt (by linarith only [hA]) (by linarith only [hB]))

end ACS12.Pressure

end FloorHighComparisonBound

section Floor

namespace ACS12.Pressure

open Set MeasureTheory CenteredCircle.AllN GammaMeasure

theorem analytic_mass_floor_low {n : ℕ} {p : ℝ} (hn : 5 ≤ n)
    (hp : 7/4 ≤ p) (hp₂ : p ≤ 2) (F : Configuration n p) (i j : Fin n) :
    F.mass j / 16 < F.mass i := by
  obtain ⟨C⟩ := F.exists_normalized_chart (by omega)
  have hp₁ : 1 < p := by linarith only [hp]
  have hp₀ := zero_lt_one.trans hp₁
  let L := C.source.period
  let k := imagePotential p L
  have h := floor_chart_bound (h := 2) (N := 16) (cap := 4) (c₀ := 91/72) (d₀ := 5/4)
    hn hp₁.le (.inl ⟨hp₂,rfl⟩) (by norm_num) (by norm_num) (by norm_num) F C floorLowMajorant
    (fun Q hQ => floor_massPotential_le_unit hp₁.le hp₂ C.source.period_pos hQ)
    (fun j hMax => by
      let Q := C.source.mass j
      let D := Q*k Q
      have hD : 0 < D := mul_pos (C.source.mass_pos j) (imagePotential_pos hp₀ C.source.period_pos (C.source.mass_pos j))
      have hr := original_maximum_radial_bound (by omega) hp₁ hp₂ F C j hMax
      change _ ≤ 2*D*powerTail p 1 at hr
      apply (div_le_iff₀ hD).mpr
      linarith only [hr,mul_lt_mul_of_pos_left (floor_zeta_bounds hp hp₂).1 (show 0 < 2*D by positivity)])
    (fun Q hQ => floor_unit_low_gt hp hp₂ F C hQ)
    (fun Q hQ => (maximumCorrection_le_boseCorrection hp₁ hp₂ C.source.period_pos hQ).trans_lt
      (mul_lt_mul_of_pos_left (floor_zeta_bounds hp hp₂).2
        (mul_pos hQ (imagePotential_pos hp₀ C.source.period_pos hQ))))
    (fun a Q t c R r g ha hQ ht hs hc hT hCR hR hR₄ hr hratio hg => by
      have h1 := floor_inverseMinimum_reciprocal hp₁.le hp₂ C.source.period_pos ha hQ ht
        (hs.trans (by norm_num)) hc hT hCR
      have h2 := floor_low_inverse_scale hp (div_pos ha hQ) hs hR (div_nonneg ha.le ht.le) h1
      have hR₀ : 0 ≤ R := by linarith only [hR]
      have h3 : floorReciprocal R ≤ 1/2 := by
        refine (Real.rpow_le_rpow (by positivity : 0 ≤ R/16) (show R/16≤4/16 by linarith only [hR₄])
          (by norm_num : (0:ℝ)≤4/7)).trans floorReciprocal_last_lt.le
      exact floor_low_bound_le ha ht hr (hratio.trans (by linarith only [hp₂])) (by norm_num at hg; exact hg) h2 h3)
    (fun R hR => floorLowEnvelope_lt hR.1 hR.2) i j
  rw [C.mass_eq,C.mass_eq,div_right_comm] at h
  exact (div_lt_div_iff_of_pos_right (F.mass_pos C.source.root)).mp h

theorem analytic_mass_floor_high {n : ℕ} {p : ℝ} (hn : 5 ≤ n)
    (hp : 2 ≤ p) (hp₄ : p ≤ 4) (F : Configuration n p) (i j : Fin n) :
    F.mass j / (5*p) < F.mass i := by
  obtain ⟨C⟩ := F.exists_normalized_chart (by omega)
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : 1 ≤ p := by linarith only [hp]
  let L := C.source.period
  let k := imagePotential p L
  have h := floor_chart_bound (h := p) (N := 5*p) (cap := 33/10) (c₀ := 1) (d₀ := 9/10)
    hn hp₁ (.inr ⟨hp,rfl⟩) hp₄ (by linarith only [hp]) (by norm_num) F C floorHighMajorant
    (fun Q hQ => high_massPotential_le_unit hp C.source.period_pos hQ)
    (fun j hMax => by
      let Q := C.source.mass j
      let D := Q*k Q
      have hD : 0 < D := mul_pos (C.source.mass_pos j) (imagePotential_pos hp₀ C.source.period_pos (C.source.mass_pos j))
      have hr := high_original_maximum_radial_bound (by omega) hp F C j hMax
      change _ ≤ 2*D*powerTail 2 1 at hr
      apply (div_le_iff₀ hD).mpr
      linarith only [hr,mul_lt_mul_of_pos_left floor_zeta_two.1 (show 0 < 2*D by positivity)])
    (fun Q hQ => by simpa only [one_mul] using floor_unit_high_gt hp hp₄ F C hQ)
    (fun Q hQ => (floor_maximumCorrection_high_le hp C.source.period_pos hQ).trans_lt
      (mul_lt_mul_of_pos_left floor_zeta_two.2
        (mul_pos hQ (imagePotential_pos hp₀ C.source.period_pos hQ))))
    (fun a Q t c R r g ha hQ ht hs hc hT hCR hR hR₄ hr hratio hg => by
      let D := Q*k Q
      let x := c/D
      have hD : 0 < D := mul_pos hQ (imagePotential_pos hp₀ C.source.period_pos hQ)
      have hc' : 0 < c := hD.trans hc
      have hx : 0 ≤ x := div_nonneg hc'.le hD.le
      have hxR : x ≤ R := (div_le_iff₀ hD).mpr hCR
      have hN : (10:ℝ) ≤ 5*p := by linarith only [hp]
      have hs' := (div_le_iff₀ hQ).mp (hs.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) hN))
      have hTwo : 2*a < Q := by linarith only [hs',hQ]
      have hInv := high_inverseMinimum_square hp C.source.period_pos ha hQ ht hTwo hc hT
        (show c = x*(Q*k Q) from (div_mul_cancel₀ c hD.ne').symm)
      have hSq : (a/t)^2 ≤ R/(10*p) := by
        have h1 := mul_le_mul hs hxR hx (div_nonneg zero_le_one (by positivity : 0≤5*p))
        have hE : (1/(5*p))*R/2 = R/(10*p) := by ring
        rw [← hE]
        linarith only [hInv,h1]
      have hR₀ : 0 ≤ R := by linarith only [hR]
      have hY : a/t ≤ Real.sqrt (R/(10*p)) := by
        by_contra! h
        have h' := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
        rw [Real.sq_sqrt (by positivity : 0 ≤ R/(10*p))] at h'
        exact hSq.not_gt h'
      exact floor_high_bound_le hp hp₄ ha ht hr hratio hg (by linarith only [hR]) hY)
    (fun R hR => floorHighEnvelope_lt hR.1 hR.2) i j
  rw [C.mass_eq,C.mass_eq,div_right_comm] at h
  exact (div_lt_div_iff_of_pos_right (F.mass_pos C.source.root)).mp h

end ACS12.Pressure

end Floor
