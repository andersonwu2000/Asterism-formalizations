import ACS12.Balance
import ACS12.Mixture

/-! Cumulative comparison and the low-exponent rigidity theorem. -/

section GammaDefectSampling

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter
open CenteredCircle.AllN
open ACS12.GammaMeasure

set_option backward.isDefEq.respectTransparency false

private theorem imageMoment_density_sampling {p L b : ℝ}
    (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) (hb : 0 < b) (kind : CircleKernelKind) :
    IntegrableOn (fun s => imageDensity p L s * densityPolynomial kind s * scaledExpTail s b)
      (Ioi 0) ∧ samplingTail (imageMoment p L kind 0) 0 b =
        ∫ s : ℝ in Ioi 0, imageDensity p L s * densityPolynomial kind s * scaledExpTail s b := by
  let g (s : ℝ) := imageDensity p L s * densityPolynomial kind s
  have hg : Measurable g := ((continuous_imageDensity hp hL).mul
    (continuous_densityPolynomial kind)).measurable
  have hpos (s : ℝ) (hs : 0 < s) : 0 < g s :=
    mul_pos (imageDensity_pos hp hL hs) (densityPolynomial_pos kind hs)
  have hK : laplaceKernel (densityMeasure g) = imageMoment p L kind 0 := by
    funext t
    rw [laplace_density_integral g hg (fun s hs => (hpos s hs).le)]
    simp only [imageMoment, imageMomentWeight, pow_zero, one_mul, g]
  obtain ⟨C, hC₀, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  have hbound (s : ℝ) (hs : 0 < s) : g s ≤ C * s ^ 2 := by
    have hB : polyB s < s := by
      unfold polyB
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)]
    have hpoly : densityPolynomial kind s ≤ s := by
      cases kind
      · exact ((polyA_lt_polyB hs).trans hB).le
      · exact hB.le
    calc
      g s ≤ (C * s) * s := mul_le_mul (hC s hs) hpoly
        (densityPolynomial_pos kind hs).le ((imageDensity_pos hp hL hs).le.trans (hC s hs))
      _ = _ := by ring
  simpa only [hK, g] using density_sampling_formula g C hg hpos hbound hC₀ hb

private theorem mixedSampling {p L b : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hb : 0 < b) (kind other : CircleKernelKind) :
    let f := fun s : ℝ => imageDensity p L s *
      (densityPolynomial kind s - densityPolynomial other s / 4) * scaledExpTail s b
    IntegrableOn f (Ioi 0) ∧
      samplingTail (fun t => imageMoment p L kind 0 t - imageMoment p L other 0 t / 4) 0 b =
        ∫ s : ℝ in Ioi 0, f s := by
  dsimp only
  obtain ⟨hI₁, hS₁⟩ := imageMoment_density_sampling hp hp₂ hL hb kind
  obtain ⟨hI₂, hS₂⟩ := imageMoment_density_sampling hp hp₂ hL hb other
  have hE (s : ℝ) :
      imageDensity p L s * densityPolynomial kind s * scaledExpTail s b -
          imageDensity p L s * densityPolynomial other s * scaledExpTail s b / 4 =
        imageDensity p L s * (densityPolynomial kind s - densityPolynomial other s / 4) *
          scaledExpTail s b := by ring
  refine ⟨(hI₁.sub (hI₂.div_const 4)).congr (Eventually.of_forall hE), ?_⟩
  rw [samplingTail_sub_div _ _ _ _
    (imageMoment_samples_summable hp hp₂ hL hb hb kind)
    (imageMoment_samples_summable hp hp₂ hL hb hb other), hS₁, hS₂, ← integral_div]
  calc
    _ = ∫ s : ℝ in Ioi 0, imageDensity p L s * densityPolynomial kind s * scaledExpTail s b -
        imageDensity p L s * densityPolynomial other s * scaledExpTail s b / 4 :=
      (integral_sub hI₁ (hI₂.div_const 4)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hE)

theorem circleDefect_eq_integral {p L b : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (hb : 0 < b) :
    IntegrableOn (fun s => imageDensity p L s * defectCore b s) (Ioi 0) ∧
      circleDefect p L b = (∫ s : ℝ in Ioi 0, imageDensity p L s * defectCore b s) -
        defectConstant b * imageSelf p L := by
  let f (s : ℝ) := imageDensity p L s * leftMixPolynomial s * scaledExpTail s 1
  let g (s : ℝ) := imageDensity p L s * rightMixPolynomial s * scaledExpTail s b
  let u (s : ℝ) := (1 - b / 4) * (imageDensity p L s * s * Real.exp (-s))
  let k (s : ℝ) := defectConstant b * (imageDensity p L s * Real.exp (-s))
  obtain ⟨hf, hfS⟩ : IntegrableOn f (Ioi 0) ∧ samplingTail (imageLeftMoment p L 0) 0 1 =
      ∫ s : ℝ in Ioi 0, f s :=
    by
      have h := mixedSampling hp hp₂ hL zero_lt_one .a .b
      simp only [f, leftMixPolynomial, densityPolynomial] at h ⊢
      exact h
  obtain ⟨hg, hgS⟩ : IntegrableOn g (Ioi 0) ∧ samplingTail (imageRightMoment p L 0) 0 b =
      ∫ s : ℝ in Ioi 0, g s :=
    by
      have h := mixedSampling hp hp₂ hL hb .b .a
      simp only [g, rightMixPolynomial, densityPolynomial] at h ⊢
      exact h
  have hu : IntegrableOn u (Ioi 0) := by
    simpa only [IntegrableOn, u, mul_one] using (imageSlope_integrable hp hL zero_lt_one).const_mul (1 - b / 4)
  have hk : IntegrableOn k (Ioi 0) := by
    simpa only [IntegrableOn, k, mul_one] using (imagePotential_integrable hp hL zero_lt_one).const_mul (defectConstant b)
  have he (s : ℝ) (hs : 0 < s) : f s + g s - u s - k s = imageDensity p L s * defectCore b s := by
    dsimp only [f, g, u, k, defectCore, defectConstant, tailDifference]
    have h := congrArg (imageDensity p L s * ·) (polynomial_total_sample hs)
    linear_combination h
  have heAE : (fun s : ℝ => f s + g s - u s - k s) =ᵐ[volume.restrict (Ioi 0)]
      (fun s => imageDensity p L s * defectCore b s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact he s hs
  refine ⟨(((hf.add hg).sub hu).sub hk).congr heAE, ?_⟩
  have huI : (∫ s : ℝ in Ioi 0, u s) = (1 - b / 4) * imageSlope p L 1 := by
    simp only [u, imageSlope, mul_one, integral_const_mul]
  have hkI : (∫ s : ℝ in Ioi 0, k s) = defectConstant b * imagePotential p L 1 := by
    simp only [k, imagePotential, mul_one, integral_const_mul]
  have hi : (∫ s : ℝ in Ioi 0, f s + g s - u s - k s) =
      (∫ s : ℝ in Ioi 0, f s) + (∫ s : ℝ in Ioi 0, g s) -
        (∫ s : ℝ in Ioi 0, u s) - ∫ s : ℝ in Ioi 0, k s := by
    have hfg : (∫ s : ℝ in Ioi 0, (f + g) s) =
        (∫ s : ℝ in Ioi 0, f s) + ∫ s : ℝ in Ioi 0, g s := integral_add hf hg
    exact (integral_sub ((hf.add hg).sub hu) hk).trans
      (congrArg (fun x : ℝ => x - ∫ s : ℝ in Ioi 0, k s)
        ((integral_sub (hf.add hg) hu).trans
          (congrArg (fun x : ℝ => x - ∫ s : ℝ in Ioi 0, u s) hfg)))
  rw [circleDefect, hfS, hgS, ← integral_congr_ae heAE, hi, huI, hkI, defectConstant]
  ring

end ACS12.GammaDeficit

end GammaDefectSampling

section GammaDefectComparison

namespace ACS12.GammaDeficit

open MeasureTheory Set Filter
open scoped Topology
open ACS12.GammaMeasure

set_option backward.isDefEq.respectTransparency false

private theorem lineDefect_eq_integral {p b : ℝ} (hp : 0 < p) (hb : 2 / 3 ≤ b) (hb₁ : b ≤ 1) :
    IntegrableOn (fun s => lineDensity p s * defectCore b s) (Ioi 0) ∧
      LowScalar.lineValue p b / Real.Gamma p =
        ∫ s : ℝ in Ioi 0, lineDensity p s * defectCore b s := by
  have he (s : ℝ) : LowScalar.lineDensity p b s / Real.Gamma p = lineDensity p s * defectCore b s := by
    unfold LowScalar.lineDensity lineDensity defectCore tailDifference
    ring
  exact ⟨((LowScalar.lineDensity_integrable hp hb hb₁).div_const _).congr (Eventually.of_forall he),
    (integral_div (f := LowScalar.lineDensity p b) _).symm.trans
      (integral_congr_ae (Eventually.of_forall he))⟩

private theorem exp_test_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {τ : ℝ} (hτ : 0 ≤ τ) : IntegrableOn (fun s => f s * Real.exp (-s * τ)) (Ioi 0) := by
  have hm : Measurable (fun s : ℝ => Real.exp (-s * τ)) := by fun_prop
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg (f s))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mem_Ioi.mp hs).le) hτ))

private theorem tendsto_exp_test {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun τ : ℝ => ∫ s : ℝ in Ioi 0, f s * Real.exp (-s * τ))
      (𝓝[>] 0) (𝓝 (∫ s : ℝ in Ioi 0, f s)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖)
  · exact Eventually.of_forall fun τ => hf.aestronglyMeasurable.mul (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg (f s))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hτ.le))
  · exact hf.norm
  · exact Eventually.of_forall fun s => by
      have h : Continuous (fun τ : ℝ => f s * Real.exp (-s * τ)) := by fun_prop
      simpa only [mul_zero, Real.exp_zero, mul_one] using h.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))

private theorem positive_damped_defect {p L b τ : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hL : 0 < L)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hτ : 0 < τ)
    (hR : IntegrableOn (fun s => signedDensity p L s * defectCore b s) (Ioi 0)) :
    0 ≤ defectConstant b * (τ ^ (-p) - imagePotential p L τ) +
      ∫ s : ℝ in Ioi 0, (signedDensity p L s * defectCore b s) * Real.exp (-s * τ) := by
  let f (s : ℝ) := Real.exp (-s * τ) * defectWeight b s
  let e (s : ℝ) := signedDensity p L s * Real.exp (-s * τ)
  let r (s : ℝ) := (signedDensity p L s * defectCore b s) * Real.exp (-s * τ)
  have he : IntegrableOn e (Ioi 0) := signedDensity_exp_integrable hp hL hτ
  have hr : IntegrableOn r (Ioi 0) := exp_test_integrable hR hτ.le
  have hE (s : ℝ) (hs : 0 < s) :
      signedFirstDensity p L s * f s = defectConstant b * e s + r s := by
    rw [signedFirstDensity_eq hs]
    dsimp only [f, e, r, defectWeight]
    field_simp [hs.ne']
  have hAE : (fun s => signedFirstDensity p L s * f s) =ᵐ[volume.restrict (Ioi 0)]
      (fun s => defectConstant b * e s + r s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hE s hs
  have hI : IntegrableOn (fun s => signedFirstDensity p L s * f s) (Ioi 0) :=
    ((he.const_mul (defectConstant b)).add hr).congr hAE.symm
  have hExp : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-s * τ)) := by fun_prop
  have hSmooth : ContDiffOn ℝ 1 f (Ioi 0) := hExp.contDiffOn.mul (contDiffOn_defectWeight hb)
  have hnonneg (s : ℝ) (hs : 0 < s) : 0 ≤ f s :=
    mul_nonneg (Real.exp_pos _).le (defectWeight_bounds hb hb₁ hs).1
  have hAnti : AntitoneOn f (Ioi 0) := by
    intro s hs t ht hst
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (defectWeight_antitone hb hb₁ hs ht hst) (defectWeight_bounds hb hb₁ ht).1 (Real.exp_pos _).le
  have hB (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : |f s| ≤ 1 - b := by
    rw [abs_of_nonneg (hnonneg s hs.1)]
    exact (mul_le_of_le_one_left (defectWeight_bounds hb hb₁ hs.1).1
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans (defectWeight_bounds hb hb₁ hs.1).2
  have h := signedFirstDensity_test_nonneg hp hp₁ hL hSmooth hnonneg hAnti hB hI
  rw [integral_congr_ae hAE] at h
  have hi : (∫ s : ℝ in Ioi 0, defectConstant b * e s + r s) =
      defectConstant b * (τ ^ (-p) - imagePotential p L τ) + (∫ s : ℝ in Ioi 0, r s) := by
    calc
      _ = (∫ s : ℝ in Ioi 0, defectConstant b * e s) + ∫ s : ℝ in Ioi 0, r s :=
        integral_add (he.const_mul _) hr
      _ = _ := by rw [integral_const_mul, show (∫ s : ℝ in Ioi 0, e s) = _ from
        signedDensity_exp_integral hp hL hτ]
  rw [hi] at h
  exact h

/-- The finite circle defect is bounded by the actual line scalar expression. -/
theorem circleDefect_le_line {p L b : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hL : 0 < L)
    (hb : 2 / 3 ≤ b) (hb₁ : b ≤ 1) :
    circleDefect p L b ≤ LowScalar.lineValue p b / Real.Gamma p := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hp₂ : p ≤ 2 := hp₁.trans (by norm_num)
  obtain ⟨hw, hCircle⟩ := circleDefect_eq_integral hp hp₂ hL hb₀
  obtain ⟨hρ, hLine⟩ := lineDefect_eq_integral hp hb hb₁
  let R (s : ℝ) := signedDensity p L s * defectCore b s
  have hE (s : ℝ) : lineDensity p s * defectCore b s - imageDensity p L s * defectCore b s = R s := by
    dsimp only [R, signedDensity]
    ring
  have hR : IntegrableOn R (Ioi 0) := (hρ.sub hw).congr (Eventually.of_forall hE)
  have hlim := ((tendsto_line_sub_imagePotential hp hp₁ hL).const_mul (defectConstant b)).add
    (tendsto_exp_test hR)
  have h : 0 ≤ defectConstant b * imageSelf p L + (∫ s : ℝ in Ioi 0, R s) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact positive_damped_defect hp hp₁ hL hb₀ hb₁ hτ hR
  have hInt : (∫ s : ℝ in Ioi 0, lineDensity p s * defectCore b s) -
      (∫ s : ℝ in Ioi 0, imageDensity p L s * defectCore b s) = ∫ s : ℝ in Ioi 0, R s :=
    (integral_sub hρ hw).symm.trans (integral_congr_ae (Eventually.of_forall hE))
  rw [hCircle, hLine]
  linarith

end ACS12.GammaDeficit

end GammaDefectComparison

section LowClosedPhysical

namespace ACS12.LowScalar

open MeasureTheory Set Filter CenteredCircle.AllN
set_option backward.isDefEq.respectTransparency false
private theorem scaledTail_convex {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ (Ioi 0) (scaledExpTail s) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h : expTailFactor (a * (s * x) + b * (s * y)) ≤
      a * expTailFactor (s * x) + b * expTailFactor (s * y) :=
    expTail_convex.2 (mul_pos hs hx) (mul_pos hs hy) ha hb hab
  simp only [smul_eq_mul]
  simp only [scaledExpTail_eq_factor hs]
  rw [show s * (a * x + b * y) = a * (s * x) + b * (s * y) by ring]
  exact (div_le_div_of_nonneg_right h hs.le).trans_eq (by ring)

theorem low_closed_lineValue_neg {p b : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hb : 2 / 3 ≤ b) (hb1 : b < 1) :
    lineValue p b < 0 := by
  let u : ℝ := 3 * (1 - b)
  have hu : 0 < u := by dsimp only [u]; linarith
  have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
  have he : u * (2 / 3) + (1 - u) * 1 = b := by dsimp only [u]; ring
  have hI : IntegrableOn (lineDensity p b) (Ioi 0) := lineDensity_integrable hp hb hb1.le
  have hE : IntegrableOn (lineDensity p (2 / 3)) (Ioi 0) :=
    lineDensity_integrable hp le_rfl (by norm_num)
  have hpoint : lineDensity p b ≤ᵐ[volume.restrict (Ioi 0)] fun s => u * lineDensity p (2 / 3) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have h := (scaledTail_convex hs0).2 (by norm_num : (2 / 3 : ℝ) ∈ Ioi 0)
      (by norm_num : (1 : ℝ) ∈ Ioi 0) hu.le hu1 (by ring : u + (1 - u) = 1)
    simp only [smul_eq_mul, he] at h
    have hh := mul_le_mul_of_nonneg_left h
      (mul_nonneg (Real.rpow_nonneg hs0.le (p - 1)) (rightMixPolynomial_pos hs0).le)
    dsimp only [lineDensity, u] at hh ⊢
    linarith only [hh]
  have hcmp := integral_mono_ae hI (hE.const_mul u) hpoint
  rw [integral_const_mul] at hcmp
  have hNeg : (∫ s in Ioi (0 : ℝ), lineDensity p (2 / 3) s) < 0 := by
    have heq : (∫ s in Ioi (0 : ℝ), lineDensity p (2 / 3) s) =
        ∫ s in Ioi (0 : ℝ), mellinIntegrand p s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact lineDensity_endpoint hs
    rw [heq]
    exact actual_mellin_neg_of_endpoint hp hp1 newtonian_mellin_neg
  exact hcmp.trans_lt (mul_neg_of_pos_of_neg hu hNeg)

/-- The cubic and line inequalities force the incident scalar mass to one. -/
theorem low_closed_line_bounds_force_one {p b : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) (hcubic : 0 < massPolynomial p b)
    (hline : 0 ≤ lineValue p b) : b = 1 := by
  by_contra hne
  have hlow := two_thirds_lt_of_massPolynomial_pos hp1 hb hcubic
  exact (not_lt_of_ge hline) (low_closed_lineValue_neg hp hp1 hlow.le (lt_of_le_of_ne hb1 hne))

end ACS12.LowScalar
namespace ACS12

open GammaMeasure GammaDeficit

theorem Configuration.analytic_rigidity_low {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 0 < p) (hp₁ : p ≤ 1) : IsEqualMassRegular F := by
  obtain ⟨C⟩ := F.exists_normalized_chart hn
  let L := C.source.period
  let b := C.source.mass C.source.neighbor
  have hL : 0 < L := C.source.period_pos
  have hb : 0 < b := C.source.mass_pos _
  have hb₁ : b ≤ 1 := C.source.mass_neighbor_le_one
  have hp₂ : p ≤ 2 := hp₁.trans (by norm_num)
  apply F.regular_of_anchor_mass_one hn hp hp₂ C
  by_contra hne
  have hQ := F.anchored_massPolynomial_pos hp hp₂ C (imageSlope_le_corrected hp hp₁ hL)
  have hMass := LowScalar.two_thirds_lt_of_massPolynomial_pos hp₁ hb hQ
  have hCircle := F.circleDefect_nonneg hp hp₂ C
  have hCmp := circleDefect_le_line hp hp₁ hL hMass.le hb₁
  have hLine : 0 ≤ LowScalar.lineValue p b := by
    by_contra! hneg
    exact (not_lt_of_ge (hCircle.trans hCmp)) (div_neg_of_neg_of_pos hneg (Real.Gamma_pos_of_pos hp))
  exact hne (LowScalar.low_closed_line_bounds_force_one hp hp₁ hb hb₁ hQ hLine)

end ACS12

end LowClosedPhysical
