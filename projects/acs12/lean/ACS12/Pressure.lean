import ACS12.LineBounds

/-! Pressure comparison, the inverse scale, and the two reference densities. -/

section PressureMaximum

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity imageDensity_pos imagePotential imageSelf imageTailIntegrand
  imageTailIntegrand_integrable imageTail_integral)

theorem ray_radial_integral {n : ℕ} {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (m d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    IntegrableOn (fun s => imageDensity p L s * rayWeight L m d s) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, imageDensity p L s * rayWeight L m d s) =
        ∑ i, m i * imageTail (imagePotential p L) L (d i) := by
  let f (i : Fin n) (s : ℝ) := m i * imageTailIntegrand p L (d i) s
  have hI (i : Fin n) : IntegrableOn (f i) (Ioi 0) :=
    (imageTailIntegrand_integrable hp hL (hd i)).const_mul (m i)
  have hEq (s : ℝ) : imageDensity p L s * rayWeight L m d s = ∑ i, f i s := by
    dsimp only [rayWeight,periodicDen,imageTailIntegrand,f]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  constructor
  · exact (integrable_finsetSum _ (fun i _ => hI i)).congr (Eventually.of_forall fun s => (hEq s).symm)
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hEq s),integral_finsetSum _ (fun i _ => hI i)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [integral_const_mul,← imageTail_integral hp hL (hd i)]

noncomputable def maximumCorrection (p L Q : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, pressureWeight p L s * pressureBose Q s ^ 2

theorem maximumCorrection_integrable {p L Q : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hQ : 0 < Q) :
    IntegrableOn (fun s => pressureWeight p L s * pressureBose Q s ^ 2) (Ioi 0) := by
  apply ((stressKernel_integrable_all hp hL hQ (show 0 < 2 * Q by positivity)).const_mul (Q ^ 2)).congr
  exact Eventually.of_forall fun s => by
    dsimp only [pressureWeight,pressureBose]
    rw [show -s * (2 * Q) = -s * Q + -s * Q by ring,Real.exp_add]
    ring

private theorem rayWeight_pos {n : ℕ} {L s : ℝ} (i : Fin n) (hL : 0 < L) (hs : 0 < s)
    (m d : Fin n → ℝ) (hm : ∀ j, 0 < m j) : 0 < rayWeight L m d s := by
  unfold rayWeight
  exact Finset.sum_pos (fun j _ => mul_pos (hm j) (div_pos (Real.exp_pos _) (periodicDen_pos hL hs)))
    ⟨i,Finset.mem_univ _⟩

theorem pressure_maximum_gt {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 < p)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (hCaps : C.source.HasCircularMassCaps) (i : Fin n) (hMax : ∀ j, C.source.mass j ≤ C.source.mass i) :
    let S := C.source
    let Q := S.mass i
    F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) + Q * imageSelf p S.period -
      maximumCorrection p S.period Q < pressureAt p S i := by
  let S := C.source
  let L := S.period
  let Q := S.mass i
  let A := leftRay S i
  let B := rightRay S i
  let W := pressureWeight p L
  let f (s : ℝ) := W s * ((A s + Q) * B s)
  let g (s : ℝ) := W s * (A s * (B s + Q))
  let H (s : ℝ) := W s * (A s * B s + (Q / 2) * (A s + B s))
  let k (s : ℝ) := imageDensity p L s * (A s + B s)
  let d (s : ℝ) := W s * pressureBose Q s ^ 2
  have hL := S.period_pos
  have hQ := S.mass_pos i
  have hA := ray_integrable hp hL S.mass _ (fun j => S.forwardDistance_pos j i)
  have hB := ray_integrable hp hL S.mass _ (S.forwardDistance_pos i)
  have hAB := rays_product_integrable_all hp hL S.mass _ _ (fun j => S.forwardDistance_pos j i)
    (S.forwardDistance_pos i)
  change IntegrableOn (fun s => W s * A s) (Ioi 0) at hA
  change IntegrableOn (fun s => W s * B s) (Ioi 0) at hB
  change IntegrableOn (fun s => W s * (A s * B s)) (Ioi 0) at hAB
  have hf : IntegrableOn f (Ioi 0) := (hAB.add (hB.const_mul Q)).congr
    (Eventually.of_forall fun s => by dsimp only [f,Pi.add_apply]; ring)
  have hg : IntegrableOn g (Ioi 0) := (hAB.add (hA.const_mul Q)).congr
    (Eventually.of_forall fun s => by dsimp only [g,Pi.add_apply]; ring)
  have hAvg (s : ℝ) : H s = (f s + g s) / 2 := by dsimp only [H,f,g]; ring
  have hH : IntegrableOn H (Ioi 0) := ((hf.add hg).div_const 2).congr
    (Eventually.of_forall fun s => (hAvg s).symm)
  have hPi : (∫ s : ℝ in Ioi 0, H s) = pressureAt p S i := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hAvg s),integral_div,integral_add hf hg]
    change (pressureAt p S i + pressureBefore p S i) / 2 = _
    rw [← pressureThroughSite_all hp F C i]
    ring
  obtain ⟨hAr,hArE⟩ := ray_radial_integral hp hL S.mass _ (fun j => S.forwardDistance_pos j i)
  obtain ⟨hBr,hBrE⟩ := ray_radial_integral hp hL S.mass _ (S.forwardDistance_pos i)
  change IntegrableOn (fun s => imageDensity p L s * A s) (Ioi 0) at hAr
  change IntegrableOn (fun s => imageDensity p L s * B s) (Ioi 0) at hBr
  have hEq (s : ℝ) : k s = imageDensity p L s * A s + imageDensity p L s * B s := by
    dsimp only [k]; ring
  have hk : IntegrableOn k (Ioi 0) := (hAr.add hBr).congr (Eventually.of_forall fun s => (hEq s).symm)
  have hRad : (∫ s : ℝ in Ioi 0, k s) =
      F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) + Q * imageSelf p L := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hEq s),integral_add hAr hBr]
    dsimp only [A,B,leftRay,rightRay]
    rw [hArE,hBrE,add_comm]
    exact F.chart_radial_images C hp i
  have hd : IntegrableOn d (Ioi 0) := maximumCorrection_integrable hp hL hQ
  have hPoint (s : ℝ) (hs : 0 < s) : k s - d s < H s := by
    obtain ⟨hA',hB'⟩ := maximum_rays_le hn S hCaps i hMax hs
    have hA₀ := rayWeight_pos i hL hs S.mass (fun j => S.forwardDistance j i) S.mass_pos
    have hB₀ := rayWeight_pos i hL hs S.mass (S.forwardDistance i) S.mass_pos
    change 0 < A s at hA₀
    change 0 < B s at hB₀
    have h := mul_lt_mul_of_pos_left (pressureBose_product_gt hQ hs hA₀ hB₀ hA' hB')
      (imageDensity_pos hp hL hs)
    dsimp only [k,d,H,W,pressureWeight]
    linarith only [h]
  let μ := volume.restrict (Ioi (0 : ℝ))
  let e (s : ℝ) := H s - (k s - d s)
  have he : Integrable e μ := hH.sub (hk.sub hd)
  have he₀ : ∀ᵐ s ∂μ, 0 ≤ e s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (sub_pos.mpr (hPoint s hs)).le
  have hSupp : Ioi (0 : ℝ) ⊆ Function.support e := fun s hs => (sub_pos.mpr (hPoint s hs)).ne'
  have hSuppPos : 0 < μ (Function.support e) := by
    apply lt_of_lt_of_le _ (measure_mono hSupp)
    rw [Measure.restrict_apply measurableSet_Ioi,inter_self]
    apply lt_of_lt_of_le _ (measure_mono (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1))
    rw [Real.volume_Ioo]
    norm_num
  have hInt := (integral_pos_iff_support_of_nonneg_ae he₀ he).mpr hSuppPos
  change 0 < ∫ s : ℝ in Ioi 0, H s - (k - d) s at hInt
  rw [integral_sub hH (hk.sub hd)] at hInt
  change 0 < (∫ s : ℝ in Ioi 0, H s) - ∫ s : ℝ in Ioi 0, k s - d s at hInt
  rw [integral_sub hk hd,hPi,hRad] at hInt
  exact sub_pos.mp hInt

end ACS12.Pressure

end PressureMaximum

section PressureLineCorrection

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (powerTail powerTail_summable powerTail_shift pureIntegral_scale)
open GammaDeficit (lineDensity lineDensity_exp_integral)

noncomputable def lineMaximumCorrection (p Q : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, lineDensity p s * (s * pressureBose Q s ^ 2)

noncomputable def boseCorrection (p : ℝ) : ℝ := p * (powerTail p 1 - powerTail (p + 1) 1)

private theorem geometric_square_tsum {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    (q / (1 - q)) ^ 2 = ∑' j : ℕ, ((j : ℝ) + 1) * q ^ (j + 2) := by
  let f (j : ℕ) := q ^ j
  have hF := hasSum_geometric_of_lt_one hq hq₁
  have hNorm : Summable (fun j => ‖f j‖) := by
    simpa only [f,Real.norm_of_nonneg (pow_nonneg hq _)] using hF.summable
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hNorm hNorm
  change (∑' j, q ^ j) * (∑' j, q ^ j) = _ at h
  rw [hF.tsum_eq,← pow_two] at h
  calc
    _ = q ^ 2 * ((1 - q)⁻¹ ^ 2) := by rw [div_eq_mul_inv,mul_pow]
    _ = q ^ 2 * ∑' n : ℕ, ∑ x ∈ Finset.antidiagonal n, f x.1 * f x.2 := by rw [h]
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      have hTerm (x : ℕ × ℕ) (hx : x ∈ Finset.antidiagonal j) : f x.1 * f x.2 = q ^ j := by
        dsimp only [f]
        rw [← pow_add,Finset.mem_antidiagonal.mp hx]
      rw [Finset.sum_congr rfl hTerm,Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one,pow_add q j 2]
      ring

private theorem lineMaximumCorrection_one_eq {p : ℝ} (hp : 1 < p) : lineMaximumCorrection p 1 = boseCorrection p := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f (j : ℕ) (s : ℝ) := p * (((j : ℝ) + 1) *
    (lineDensity (p + 1) s * Real.exp (-s * ((j : ℝ) + 2))))
  let G (j : ℕ) := p * (((j : ℝ) + 2) ^ (-p) - ((j : ℝ) + 2) ^ (-(p + 1)))
  have hp₀ := zero_lt_one.trans hp
  have hDensity {s : ℝ} (hs : 0 < s) : lineDensity p s * s = p * lineDensity (p + 1) s := by
    unfold lineDensity
    rw [Real.Gamma_add_one hp₀.ne',add_sub_cancel_right,Real.rpow_sub_one hs.ne']
    field_simp [hs.ne',hp₀.ne',(Real.Gamma_pos_of_pos hp₀).ne']
  have hI (j : ℕ) : Integrable (f j) μ := by
    have h := (GammaDeficit.lineDensity_exp_integrable (by positivity : 0 < p + 1)
      (by positivity : 0 < (j : ℝ) + 2)).const_mul (p * ((j : ℝ) + 1))
    apply h.congr
    exact Eventually.of_forall fun s => by dsimp only [f]; ring
  have hG (j : ℕ) : (∫ s : ℝ, f j s ∂μ) = G j := by
    dsimp only [f,G]
    rw [integral_const_mul,integral_const_mul,lineDensity_exp_integral (by positivity : 0 < p + 1)
      (by positivity : 0 < (j : ℝ) + 2),show -p = -(p + 1) + 1 by ring,
      Real.rpow_add_one (by positivity : (j : ℝ) + 2 ≠ 0)]
    ring
  have hGSum : Summable G := by
    have h := ((powerTail_summable hp 2).sub (powerTail_summable (by linarith : 1 < p + 1) 2)).mul_left p
    exact h.congr fun j => by dsimp only [G]; push_cast; ring_nf
  have hNorm (j : ℕ) : (∫ s : ℝ, ‖f j s‖ ∂μ) = ∫ s : ℝ, f j s ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    exact Real.norm_of_nonneg (by dsimp only [f,lineDensity]; positivity)
  have hSum : Summable (fun j => ∫ s : ℝ, ‖f j s‖ ∂μ) := by
    simp_rw [hNorm,hG]
    exact hGSum
  have hInt := integral_tsum_of_summable_integral_norm hI hSum
  simp_rw [hG] at hInt
  have hPoint (s : ℝ) (hs : 0 < s) : lineDensity p s * (s * pressureBose 1 s ^ 2) = ∑' j, f j s := by
    have hB := geometric_square_tsum (Real.exp_pos (-s)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
    have hB' : pressureBose 1 s = Real.exp (-s) / (1 - Real.exp (-s)) := by
      simp only [pressureBose,periodicDen,mul_one,one_mul]
    rw [hB',hB,← mul_assoc,hDensity hs,← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp only [f]
    rw [← Real.exp_nat_mul,show ((j + 2 : ℕ) : ℝ) * -s = -s * ((j : ℝ) + 2) by push_cast; ring]
    ring
  unfold lineMaximumCorrection
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hPoint s (mem_Ioi.mp hs))]
  change (∫ s : ℝ, ∑' j, f j s ∂μ) = _
  rw [← hInt]
  unfold G
  rw [tsum_mul_left]
  have hE (j : ℕ) : (j : ℝ) + 2 = ((2 : ℕ) : ℝ) + j := by push_cast; ring
  simp_rw [hE]
  rw [(powerTail_summable hp 2).tsum_sub (powerTail_summable (by linarith : 1 < p + 1) 2)]
  change p * (powerTail p 2 - powerTail (p + 1) 2) = boseCorrection p
  rw [powerTail_shift hp 1,powerTail_shift (by linarith : 1 < p + 1) 1,boseCorrection]
  simp only [Nat.cast_one,Real.one_rpow]
  ring

theorem lineMaximumCorrection_eq {p Q : ℝ} (hp : 1 < p) (hQ : 0 < Q) :
    lineMaximumCorrection p Q = Q ^ (1 - p) * boseCorrection p := by
  let g (s : ℝ) := s * pressureBose 1 s ^ 2
  have hB (s : ℝ) : pressureBose Q s = Q * pressureBose 1 (Q * s) := by
    simp only [pressureBose,periodicDen,one_mul,mul_one,neg_mul,mul_comm s Q]
  unfold lineMaximumCorrection
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => Q * (lineDensity p s * g (Q * s)))
    (fun s _ => by rw [hB]; dsimp only [g]; ring),integral_const_mul,pureIntegral_scale hQ]
  change Q * (Q ^ (-p) * lineMaximumCorrection p 1) = _
  rw [lineMaximumCorrection_one_eq hp,← mul_assoc]
  have hPow : Q * Q ^ (-p) = Q ^ (1 - p) := by
    nth_rw 1 [← Real.rpow_one Q]
    rw [← Real.rpow_add hQ]
    ring_nf
  rw [hPow]

theorem lineMaximumCorrection_integrable {p Q : ℝ} (hp : 1 < p) (hQ : 0 < Q) :
    IntegrableOn (fun s => lineDensity p s * (s * pressureBose Q s ^ 2)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  change lineMaximumCorrection p Q ≠ 0
  rw [lineMaximumCorrection_eq hp hQ]
  have hP : powerTail (p + 1) 1 < powerTail p 1 := by
    apply (powerTail_summable (by linarith : 1 < p + 1) 1).tsum_lt_tsum
      (fun i : ℕ => Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ (1 : ℕ) + (i : ℝ) by simpa only [Nat.cast_one] using le_add_of_nonneg_right (Nat.cast_nonneg i))
        (by linarith))
      (i := 1) _ (powerTail_summable hp 1)
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  exact (mul_pos (Real.rpow_pos_of_pos hQ _) (mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hP))).ne'

end ACS12.Pressure

end PressureLineCorrection

section ComparisonOfDensities

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity imageDensity_two imageDensity_pos imagePotential imagePotential_integrable
  imageDensity_div_lineDensity_strictMono lineDensity_pos)
open GammaDeficit (lineDensity lineDensity_exp_integral lineDensity_exp_integrable)

private noncomputable def expGap (x : ℝ) : ℝ := Real.exp x + Real.exp (-x) - 2

private theorem expGap_pos {x : ℝ} (hx : 0 < x) : 0 < expGap x := by
  have hE := Real.exp_pos x
  have hE' := Real.one_lt_exp_iff.mpr hx
  unfold expGap
  rw [Real.exp_neg]
  have hEq : Real.exp x + (Real.exp x)⁻¹ - 2 = (Real.exp x - 1) ^ 2 / Real.exp x := by
    field_simp [hE.ne']
    ring
  rw [hEq]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hE')) hE

private theorem expGap_slope_gt {x : ℝ} (hx : 0 < x) :
    expGap x < x * (Real.exp x - Real.exp (-x)) := by
  let f (x : ℝ) := x * (Real.exp x - Real.exp (-x)) - expGap x
  have hD (x : ℝ) : HasDerivAt f (x * (Real.exp x + Real.exp (-x))) x := by
    have h₁ := (Real.hasDerivAt_exp x).sub ((hasDerivAt_id x).neg.exp)
    have h₂ := ((Real.hasDerivAt_exp x).add ((hasDerivAt_id x).neg.exp)).sub_const 2
    refine (((hasDerivAt_id x).mul h₁).sub h₂).congr_deriv ?_
    simp only [id_eq,Pi.neg_apply,Pi.sub_apply,one_mul]
    ring
  have hM : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hD x).deriv]
      exact mul_pos hx (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have h := hM (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx.le) hx
  have h0 : f 0 = 0 := by norm_num [f,expGap]
  rw [h0] at h
  exact sub_pos.mp h

private noncomputable def pressureCorrectionTest (Q s : ℝ) : ℝ :=
  s * pressureBose Q s ^ 2 * Real.exp (s * Q)

private theorem pressureCorrectionTest_eq {Q s : ℝ} (hQ : 0 < Q) (hs : 0 < s) :
    pressureCorrectionTest Q s = Q ^ 2 / (expGap (Q * s) / s) := by
  have hX := mul_pos hs hQ
  have hA := Real.exp_pos (s * Q)
  have hB := expTail_den_pos hX
  have hG : expGap (s * Q) = (Real.exp (s * Q) - 1) ^ 2 / Real.exp (s * Q) := by
    unfold expGap
    rw [Real.exp_neg]
    field_simp [hA.ne']
    ring
  unfold pressureCorrectionTest
  rw [pressureBose_eq hQ hs,scaledExpTail,mul_comm Q s,hG]
  field_simp [hA.ne',hB.ne',pow_ne_zero 2 hB.ne',hs.ne']

private theorem pressureCorrectionTest_antitone {Q : ℝ} (hQ : 0 < Q) :
    AntitoneOn (pressureCorrectionTest Q) (Ioi 0) := by
  let f (s : ℝ) := expGap (Q * s) / s
  have hD (s : ℝ) (hs : 0 < s) :
      HasDerivAt f ((s * (Q * (Real.exp (Q * s) - Real.exp (-(Q * s)))) - expGap (Q * s)) / s ^ 2) s := by
    have hX := (hasDerivAt_id s).const_mul Q
    have h := ((hX.exp.add hX.neg.exp).sub_const 2).div (hasDerivAt_id s) hs.ne'
    refine h.congr_deriv ?_
    simp only [id_eq,Pi.neg_apply,Pi.add_apply,mul_one,expGap]
    ring
  have hM : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun s hs => (hD s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs₀ : 0 < s := interior_subset hs
      rw [(hD s hs₀).deriv]
      have hE := expGap_slope_gt (mul_pos hQ hs₀)
      exact div_nonneg (by nlinarith only [hE]) (sq_nonneg _)
  intro s hs t ht hst
  rw [pressureCorrectionTest_eq hQ hs,pressureCorrectionTest_eq hQ ht]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (div_pos (expGap_pos (mul_pos hQ hs)) hs) (hM hs ht hst)

/-- The comparison uses only the order of the two densities. -/
private theorem maximumCorrection_of_ratio {p q L Q : ℝ} (hp₀ : 0 < p) (hq : 1 < q)
    (hL : 0 < L) (hQ : 0 < Q)
    (hRat : MonotoneOn (fun s => imageDensity p L s / lineDensity q s) (Ioi 0)) :
    maximumCorrection p L Q ≤ Q * imagePotential p L Q * boseCorrection q := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let W := GammaMeasure.imageDensity p L
  let R := lineDensity q
  let E (s : ℝ) := Real.exp (-s * Q)
  let T := pressureCorrectionTest Q
  let f (s : ℝ) := R s * (s * pressureBose Q s ^ 2)
  let g (s : ℝ) := W s * E s
  let h (s : ℝ) := W s * (s * pressureBose Q s ^ 2)
  let k (s : ℝ) := R s * E s
  have hq₀ := zero_lt_one.trans hq
  have hf : Integrable f μ := lineMaximumCorrection_integrable hq hQ
  have hg : Integrable g μ := imagePotential_integrable hp₀ hL hQ
  have hh : Integrable h μ := (maximumCorrection_integrable hp₀ hL hQ).congr
    (Eventually.of_forall fun s => by dsimp only [h,W,pressureWeight]; ring)
  have hk : Integrable k μ := lineDensity_exp_integrable hq₀ hQ
  have hOrdered (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hST : s ≤ t) :
      0 ≤ f s * g t + f t * g s - h s * k t - h t * k s := by
    have hR₁ : 0 < R s := lineDensity_pos hq₀ hs
    have hR₂ : 0 < R t := lineDensity_pos hq₀ ht
    have hT := sub_nonneg.mpr (pressureCorrectionTest_antitone hQ hs ht hST)
    have hW := sub_nonneg.mpr (hRat hs ht hST)
    have hP : 0 ≤ R s * R t * E s * E t * (T s - T t) * (W t / R t - W s / R s) := by positivity
    have hE (x : ℝ) : E x * T x = x * pressureBose Q x ^ 2 := by
      have h : E x * Real.exp (x * Q) = 1 := by
        dsimp only [E]
        rw [← Real.exp_add,show -x * Q + x * Q = 0 by ring,Real.exp_zero]
      dsimp only [T,pressureCorrectionTest]
      linear_combination x * pressureBose Q x ^ 2 * h
    have hR : R s * R t * (W t / R t - W s / R s) = R s * W t - R t * W s := by
      field_simp [hR₁.ne',hR₂.ne']
    convert hP using 1
    calc
      _ = (R s * W t - R t * W s) *
          (E t * (s * pressureBose Q s ^ 2) - E s * (t * pressureBose Q t ^ 2)) := by
        dsimp only [f,g,h,k]
        ring
      _ = _ := by rw [← hR,← hE s,← hE t]; ring
  have hPair : ∀ᵐ s ∂μ, ∀ᵐ t ∂μ, 0 ≤ f s * g t + f t * g s - h s * k t - h t * k s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rcases le_total s t with hST | hTS
    · exact hOrdered s t hs ht hST
    · linarith only [hOrdered t s ht hs hTS]
  have hCmp := integral_product_comparison hf hg hh hk hPair
  have hH : (∫ s : ℝ, h s ∂μ) = maximumCorrection p L Q := by
    unfold maximumCorrection
    exact setIntegral_congr_fun measurableSet_Ioi (fun s _ => by dsimp only [h,W,pressureWeight]; ring)
  change _ * (∫ s : ℝ in Ioi 0, lineDensity q s * Real.exp (-s * Q)) ≤
    lineMaximumCorrection q Q * imagePotential p L Q at hCmp
  have hPow : Q ^ (1 - q) = Q * Q ^ (-q) := by
    rw [show 1 - q = 1 + -q by ring,Real.rpow_add hQ,Real.rpow_one]
  rw [hH,lineDensity_exp_integral hq₀ hQ,lineMaximumCorrection_eq hq hQ,hPow] at hCmp
  have hFinal : maximumCorrection p L Q * Q ^ (-q) ≤
      (Q * imagePotential p L Q * boseCorrection q) * Q ^ (-q) := hCmp.trans_eq (by ring)
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hQ (-q))).mp (by simpa only [mul_comm] using hFinal)

theorem maximumCorrection_le_boseCorrection {p L Q : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (hL : 0 < L) (hQ : 0 < Q) :
    maximumCorrection p L Q ≤ Q * imagePotential p L Q * boseCorrection p := by
  apply maximumCorrection_of_ratio (zero_lt_one.trans hp) hp hL hQ
  rcases hp₂.eq_or_lt with rfl | h₂
  · intro s hs t ht hst
    have hR (u : ℝ) : lineDensity 2 u = u := by
      norm_num [lineDensity,Real.Gamma_two]
    simp only [imageDensity_two hL hs,imageDensity_two hL ht,hR,
      div_self (show s ≠ 0 from (show 0 < s from hs).ne'),div_self (show t ≠ 0 from (show 0 < t from ht).ne'),le_rfl]
  · exact (imageDensity_div_lineDensity_strictMono hp.le h₂ hL).monotoneOn

end ACS12.Pressure

end ComparisonOfDensities

section FloorCorrection

namespace ACS12.Pressure

open Set
open GammaMeasure (powerTail zetaFactor zeta_bracket)

/-- Take the two sides of the same enclosure at consecutive
exponents to retain the cancellation in the pressure correction. -/
private theorem floor_pair {p : ℝ} (hp : 1 < p) (hP : p ≤ 2) :
    powerTail p 1 < 1 + (2:ℝ)^(-p) * zetaFactor 1 p ∧
    boseCorrection p < (2:ℝ)^(-p) * (1+2/(p-1)+p/4+p*(9*p-7)/384) := by
  have hu := (zeta_bracket hp (by linarith)).2
  have hl := (zeta_bracket (s := p+1) (by linarith) (by linarith)).1
  rw [show -(p+1) = -p-1 by ring, Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at hl
  have hp₀ := zero_lt_one.trans hp
  refine ⟨by linarith only [hu], ?_⟩
  unfold boseCorrection
  calc
    _ < p*((2:ℝ)^(-p) * zetaFactor 1 p - (2:ℝ)^(-p)/2 * zetaFactor (7/8) (p+1)) := by
      apply mul_lt_mul_of_pos_left _ hp₀
      linarith only [hu,hl]
    _ = _ := by
      unfold zetaFactor
      rw [add_sub_cancel_right]
      have hm : 0 < p-1 := sub_pos.mpr hp
      field_simp
      ring

theorem floor_zeta_bounds {p : ℝ} (hp : 7/4 ≤ p) (hP : p ≤ 2) :
    powerTail p 1 < 2 ∧ boseCorrection p < 5/4 := by
  have hp₁ : 1 < p := by linarith
  obtain ⟨hz,hd⟩ := floor_pair hp₁ hP
  have he : (2:ℝ)^(-p) < 3/10 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div]
    have h := (Line.pow_two_bracket (x := 3/4) (by norm_num) le_rfl).1
    have h7 : (10:ℝ)/3 < (2:ℝ)^(7/4:ℝ) := by
      rw [show (7/4:ℝ) = 3/4+1 by norm_num, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
      linarith only [h]
    apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^p)).mpr
    linarith only [h7,Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp]
  have h0 := sub_pos.mpr hp₁
  have hZ : zetaFactor 1 p ≤ 13/4 := by
    unfold zetaFactor
    have hb : 2/(p-1) ≤ 8/3 := (div_le_iff₀ h0).mpr (by linarith)
    linarith only [hb,hP]
  have hD : 1+2/(p-1)+p/4+p*(9*p-7)/384 ≤ 799/192 := by
    have h₁ : 2/(p-1)+p/4 ≤ 8/3+7/16 := by
      rw [← le_sub_iff_add_le, div_le_iff₀ h0]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 35 - 3*p by linarith)]
    have h₂ : p*(9*p-7) ≤ 22 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ 9*p+11 by linarith)]
    linarith only [h₁,h₂]
  have hw : 0 ≤ (2:ℝ)^(-p) := by positivity
  constructor
  · linarith only [hz, he, mul_le_mul_of_nonneg_left hZ hw]
  · linarith only [hd, he, mul_le_mul_of_nonneg_left hD hw]

theorem floor_zeta_two : powerTail 2 1 < 33/20 ∧ boseCorrection 2 < 9/10 := by
  obtain ⟨hz,hd⟩ := floor_pair (p := 2) (by norm_num) le_rfl
  norm_num [zetaFactor,Real.rpow_neg] at hz hd
  constructor <;> linarith only [hz,hd]

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity imageDensity_two imageDensity_pos imagePotential imagePotential_integrable
  imageDensity_div_lineDensity_strictMono lineDensity_pos)
open GammaDeficit (lineDensity lineDensity_exp_integral lineDensity_exp_integrable)

theorem floor_maximumCorrection_high_le {p L Q : ℝ} (hp : 2 ≤ p) (hL : 0 < L) (hQ : 0 < Q) :
    maximumCorrection p L Q ≤ Q * imagePotential p L Q * boseCorrection 2 := by
  apply maximumCorrection_of_ratio (zero_lt_two.trans_le hp) (by norm_num : (1 : ℝ) < 2) hL hQ
  have hR (u : ℝ) : lineDensity 2 u = u := by norm_num [lineDensity, Real.Gamma_two]
  simp only [hR]
  exact GammaMeasure.imageDensity_div_monotone hp hL

end ACS12.Pressure

end FloorCorrection
