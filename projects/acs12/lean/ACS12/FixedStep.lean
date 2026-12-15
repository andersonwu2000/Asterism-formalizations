import ACS12.Cancellation

/-! The third mass at the edge of maximal mass-to-gap ratio. -/

section LeftMoments

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

theorem integrable_leftMoment {w g : ℝ → ℝ} {B D c : ℝ} (hc : 0 < c)
    (hw : Measurable w) (hg : Measurable g) (hwB : ∀ s > 0, |w s| ≤ B * s)
    (hgB : ∀ s > 0, |g s| ≤ D * (s + 1) * Real.exp (-s * c)) (a z : ℝ) :
    IntegrableOn (fun s => w s * leftMultiplier a z s * g s) (Ioi 0) := by
  let A := 1 + |a| + |z|
  have hM : Measurable (leftMultiplier a z) := by unfold leftMultiplier; fun_prop
  have h := (((expMoment_nat_integrable 3 hc).add (expMoment_nat_integrable 2 hc)).const_mul
    (B * A * D))
  refine h.mono' ((hw.mul hM).mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    _ ≤ B * s * (A * s) * (D * (s + 1) * Real.exp (-s * c)) := by
      exact mul_le_mul (mul_le_mul (hwB s hs) (leftMultiplier_abs_le a z hs) (abs_nonneg _)
        ((abs_nonneg _).trans (hwB s hs))) (hgB s hs) (abs_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans (hwB s hs)) (by dsimp [A]; positivity))
    _ = _ := by dsimp only [Pi.add_apply]; ring

theorem reference_second_integrable (a z : ℝ) :
    IntegrableOn (fun s => s * leftMultiplier a z s * BoseShape.C s) (Ioi 0) := by
  refine integrable_leftMoment (B := 1) (D := BoseShape.decayConstant) zero_lt_one measurable_id
    (by unfold BoseShape.C; fun_prop) (fun s hs => by simp [abs_of_pos hs]) ?_ a z
  intro s hs
  rw [abs_of_pos (BoseShape.C_pos hs), mul_one]
  exact BoseShape.C_le_decay hs

theorem reference_second_eq (a z : ℝ) :
    (∫ s : ℝ in Ioi 0, s * leftMultiplier a z s * BoseShape.C s) =
      2 * (1 - 2 * (a + z)) * powerTail 3 1 + 6 * z * powerTail 4 1 - 1 - 2 * z := by
  let P (s : ℝ) := s * leftMultiplier a z s
  let P' (s : ℝ) := (1 - Real.exp (-s)) - 2 * a * s +
    (1 - 2 * z) * s * Real.exp (-s) + z * s ^ 2 * Real.exp (-s)
  let β := expTailFactor
  have hD (s : ℝ) : HasDerivAt P (P' s) s := by
    have hE := (hasDerivAt_id s).neg.exp
    have hH := ((hE.const_sub 1).sub ((hasDerivAt_id s).const_mul a)).sub
      (((hasDerivAt_id s).const_mul z).mul hE)
    refine ((hasDerivAt_id s).mul hH).congr_deriv ?_
    simp only [P', id_eq, mul_one, one_mul, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  let A := 1 + |a| + |z|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP (s : ℝ) (hs : 0 < s) : |P s| ≤ A * s ^ 2 := by
    change |s * leftMultiplier a z s| ≤ _
    rw [abs_mul, abs_of_pos hs, mul_comm s, pow_two]
    exact (mul_le_mul_of_nonneg_right (leftMultiplier_abs_le a z hs) hs.le).trans_eq (mul_assoc _ _ _)
  have hZ : Tendsto (P * β) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun s : ℝ => A * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => A * s ^ 2) := by fun_prop
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨hb₀, hb₁⟩ := BoseShape.expTail_bounds hs
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hb₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb₁).trans (hP s hs)
  have hI : Tendsto (P * β) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let D := 1 - Real.exp (-1)
    have hd : 0 < D := expHead_den_pos zero_lt_one
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul (A / D)
    simp only [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs₀ := zero_lt_one.trans_le hs
    have hDen : D ≤ 1 - Real.exp (-s) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hs)) _
    have hb : β s ≤ s * Real.exp (-s) / D := by
      change expTailFactor s ≤ _
      rw [BoseShape.expTail_eq_decay hs₀]
      exact div_le_div_of_nonneg_left (by positivity) hd hDen
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (BoseShape.expTail_bounds hs₀).1]
    calc
      _ ≤ A * s ^ 2 * (s * Real.exp (-s) / D) :=
        mul_le_mul (hP s hs₀) hb (BoseShape.expTail_bounds hs₀).1 (by positivity)
      _ = _ := by ring
  let f (s : ℝ) := s ^ (1 : ℕ) * Real.exp (-s * 1)
  let g (s : ℝ) := s ^ (2 : ℕ) * (Real.exp (-s * (2 : ℕ)) / (1 - Real.exp (-s)))
  let h (s : ℝ) := s ^ (2 : ℕ) * (Real.exp (-s * (1 : ℕ)) / (1 - Real.exp (-s)))
  let k (s : ℝ) := s ^ (3 : ℕ) * (Real.exp (-s * (2 : ℕ)) / (1 - Real.exp (-s)))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hf : Integrable f μ := expMoment_nat_integrable 1 zero_lt_one
  have hg : Integrable g μ := boseMoment_nat_integrable (by decide : 0 < 2) (by decide : 0 < 2)
  have hh : Integrable h μ := boseMoment_nat_integrable (by decide : 0 < 2) (by decide : 0 < 1)
  have hk : Integrable k μ := boseMoment_nat_integrable (by decide : 0 < 3) (by decide : 0 < 2)
  have hE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      (P' * β) s = 1 * f s + (1 - 2 * z) * g s - (2 * a) * h s - (-z) * k s := by
    simp only [Pi.mul_apply, P', f, g, h, k, β, BoseShape.expTail_eq_decay hs,
      Nat.cast_ofNat, Nat.cast_one, pow_one, mul_one, one_mul, show -s * (2 : ℝ) = -s + -s by ring,
      Real.exp_add]
    field_simp [(expHead_den_pos hs).ne']
    ring
  have hInt : IntegrableOn (P' * β) (Ioi 0) := by
    apply (((hf.const_mul 1).add (hg.const_mul (1 - 2 * z))).sub
      (hh.const_mul (2 * a)) |>.sub (hk.const_mul (-z))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hE s hs).symm
  have hInt' : IntegrableOn (P * fun s => -BoseShape.C s) (Ioi 0) := by
    convert (reference_second_integrable a z).neg using 1
    ext s
    simp only [Pi.mul_apply, Pi.neg_apply, P]
    ring
  have hParts := integral_Ioi_mul_deriv_eq_deriv_mul (u := P) (u' := P')
    (v := β) (v' := fun s => -BoseShape.C s) (fun s _ => hD s)
    (fun s hs => BoseShape.expTail_derivative (mem_Ioi.mp hs)) hInt' hInt hZ hI
  have hV : (∫ s : ℝ in Ioi 0, s * leftMultiplier a z s * BoseShape.C s) =
      ∫ s : ℝ in Ioi 0, (P' * β) s := by
    simpa only [mul_neg, P, integral_neg, sub_zero, zero_sub, neg_inj, Pi.mul_apply] using hParts
  rw [hV, setIntegral_congr_fun measurableSet_Ioi hE,
    integral_four_terms hf hg hh hk]
  dsimp only [f, g, h, k, μ]
  rw [expMoment_nat_integral 1 zero_lt_one,
    boseMoment_nat_integral (by decide : 0 < 2) (by decide : 0 < 2),
    boseMoment_nat_integral (by decide : 0 < 2) (by decide : 0 < 1),
    boseMoment_nat_integral (by decide : 0 < 3) (by decide : 0 < 2)]
  norm_num [Nat.factorial]
  have h3 := powerTail_shift (q := 3) (by norm_num) 1
  have h4 := powerTail_shift (q := 4) (by norm_num) 1
  norm_num at h3 h4
  rw [h3, h4]
  ring

end ACS12.GammaMeasure

end LeftMoments

section MiddleScalar

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

noncomputable def unitSlopeTotal (p L : ℝ) : ℝ := samplingTail (imageSlope p L) 0 1

end ACS12.GammaMeasure

end MiddleScalar

section LawRightOrder

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity signedDensity)

theorem integral_antitone_product_nonpos {W Q R : ℝ → ℝ}
    (hW : IntegrableOn W (Ioi 0)) (hQ : IntegrableOn (fun s => W s * Q s) (Ioi 0))
    (hR : IntegrableOn (fun s => W s * R s) (Ioi 0))
    (hQR : IntegrableOn (fun s => W s * Q s * R s) (Ioi 0))
    (hWp : ∀ s > 0, 0 < W s) (hR₀ : ∀ s > 0, 0 ≤ R s)
    (hM : MonotoneOn Q (Ioi 0)) (hA : AntitoneOn R (Ioi 0))
    (hQ₀ : (∫ s : ℝ in Ioi 0, W s * Q s) ≤ 0) :
    (∫ s : ℝ in Ioi 0, W s * Q s * R s) ≤ 0 := by
  have h := integral_product_comparison hQ hR hQR hW ?_
  · have hPos : 0 < ∫ s : ℝ in Ioi 0, W s := by
      letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
      have hP := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ))) (integrable_zero ℝ ℝ _) hW ?_
      · simpa only [Pi.zero_apply, integral_zero] using hP
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact hWp s hs
    have hR₁ : 0 ≤ ∫ s : ℝ in Ioi 0, W s * R s := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (hWp s hs).le (hR₀ s hs)
    by_contra! hneg
    exact (not_lt_of_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hQ₀ hR₁))) (mul_pos hneg hPos)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hE : (W x * Q x) * (W y * R y) + (W y * Q y) * (W x * R x) -
        (W x * Q x * R x) * W y - (W y * Q y * R y) * W x =
        (W x * W y) * ((Q y - Q x) * (R x - R y)) := by ring
    rw [hE]
    apply mul_nonneg (mul_nonneg (hWp x hx).le (hWp y hy).le)
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (hM hx hy hxy)) (sub_nonneg.mpr (hA hx hy hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hM hy hx hyx))
        (sub_nonpos.mpr (hA hy hx hyx))

end ACS12.GammaMeasure

end LawRightOrder

section PureNativeBasics

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set
open GammaDeficit (lineDensity)

theorem lawUnitSlope_zero {p L : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    lawUnitSlope p L 0 = p * powerTail (p + 1) 1 := by
  have hp₀ := zero_lt_one.trans_le hp
  have hG := (Real.Gamma_pos_of_pos hp₀).ne'
  rw [(lawUnitSlope_integral hp hp₂ hL ⟨le_rfl, zero_le_one⟩).2]
  simp only [lawDensity, sub_zero, one_mul, zero_mul, add_zero]
  have hP (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      lineDensity p s * s * scaledExpTail s 1 =
        (Real.Gamma p)⁻¹ * (s ^ p * (Real.exp (-s * (1 : ℕ)) / (1 - Real.exp (-s)))) := by
    have hs₀ : 0 < s := hs
    have hβ := scaledExpTail_bridge hs₀ zero_lt_one
    have hB : scaledExpTail s 1 = Real.exp (-s) / (1 - Real.exp (-s)) := by
      apply (eq_div_iff (expHead_den_pos hs₀).ne').mpr
      simp only [mul_one] at hβ
      linear_combination -hβ
    have hPow : s ^ (p - 1) * s = s ^ p := by
      rw [Real.rpow_sub_one hs₀.ne', div_mul_cancel₀ _ hs₀.ne']
    unfold lineDensity
    rw [hB, Nat.cast_one, mul_one, show s ^ (p - 1) / Real.Gamma p * s =
      (s ^ (p - 1) * s) / Real.Gamma p by ring, hPow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hP, integral_const_mul,
    boseMoment_integral hp₀ (show (0 : ℕ) < 1 by decide), Real.Gamma_add_one hp₀.ne']
  field_simp [hG]

end ACS12.GammaMeasure

end PureNativeBasics

section ChartDescent

namespace ACS12

open CenteredCircle.AllN
open GammaMeasure

private theorem forwardDistance_neighbor_eq {ι : Type*} [DecidableEq ι]
    (S : AnchoredCircleSource ι) (j : ι) :
    S.forwardDistance S.neighbor j = S.rightDistance j := by
  by_cases hn : j = S.neighbor
  · simp [hn, AnchoredCircleSource.rightDistance, S.coordinate_neighbor]
  by_cases hr : j = S.root
  · have h : S.coordinate j < S.coordinate S.neighbor := by
      rw [hr, S.coordinate_root, S.coordinate_neighbor]
      norm_num
    rw [S.forwardDistance_eq_wrap h]
    simp [AnchoredCircleSource.rightDistance, hr, S.coordinate_root, S.coordinate_neighbor]
    ring
  · have h : S.coordinate S.neighbor < S.coordinate j := by
      rw [S.coordinate_neighbor]
      exact S.other_coordinate j hr hn
    rw [S.forwardDistance_eq_sub h]
    simp [AnchoredCircleSource.rightDistance, hr, hn, S.coordinate_neighbor]

theorem Configuration.next_gap_lt_one {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 2) (hNonregular : ¬IsEqualMassRegular F)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) {j : Fin n}
    (hj : C.source.IsNext C.source.neighbor j) :
    C.source.forwardDistance C.source.neighbor j < 1 := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let S := C.source
  let L := S.period
  let u := S.forwardDistance S.neighbor j
  let m := S.mass j
  let b := S.mass S.neighbor
  let A := imageMoment p L .a 0
  let B := imageMoment p L .b 0
  have hL : 0 < L := S.period_pos
  have hm : 0 < m := S.mass_pos _
  have hu : 0 < u := S.forwardDistance_pos _ _
  have hne : S.neighbor ≠ j := fun h => (lt_irrefl _) (h ▸ hj.1)
  have hmu : m ≤ u := (S.forwardDistance_caps C.circular_caps hne).2
  change u < 1
  by_contra! hu₁
  have hK := imageMoment_quadratureData hp hp₂ hL (by norm_num : 0 < (1 : ℝ)) .b
  have hRight := S.forwardExterior_le_head C.circular_caps (by norm_num : 0 < (1 : ℝ))
    hK S.neighbor j (hj.forward_le S) hu₁ hm (le_refl m)
  have hMono : samplingHead B u m ≤ samplingHead B u u :=
    hK.head_mono u hu₁ hm hu hmu
  have hAnti : samplingTail B 0 u ≤ samplingTail B 0 1 :=
    hK.boundary_anti (by simp) hu₁ hu₁
  rw [samplingTail_eq_shift, zero_add] at hAnti
  have hExt : S.forwardExterior B S.neighbor = S.rightExterior B := by
    simp only [AnchoredCircleSource.forwardExterior, AnchoredCircleSource.rightExterior,
      forwardDistance_neighbor_eq]
  rw [hExt] at hRight
  have hLeft := S.leftExterior_quadrature (imageMoment_quadratureData hp hp₂ hL
    (by norm_num : 0 < (1 : ℝ)) .a) C.circular_caps
  have hLA : S.leftExterior A = S.leftExterior (imageA p L) := by
    unfold AnchoredCircleSource.leftExterior
    exact Finset.sum_congr rfl fun k _ => by
      rw [imageTail_moment_zero_a hp hL (S.leftDistance_pos k)]
  have hRB : S.rightExterior B = S.rightExterior (imageB p L) := by
    unfold AnchoredCircleSource.rightExterior
    exact Finset.sum_congr rfl fun k _ => by
      rw [imageTail_moment_zero_b hp hL (S.rightDistance_pos k)]
  have hTel := imageMoment_unit_tail_sum hp hp₂ hL
  obtain ⟨hRow, _⟩ := F.anchored_image_balances hp C
  change S.leftExterior (imageA p L) + S.rightExterior (imageB p L) =
    imageSlope p L 1 + (1 - b) * (imagePotential p L 1 + imageSelf p L) at hRow
  rw [← hLA, ← hRB] at hRow
  have hBound := add_le_add hLeft ((hRight.trans hMono).trans hAnti)
  rw [hTel, hRow] at hBound
  have hD := add_pos (imagePotential_pos hp hL (show 0 < (1 : ℝ) by norm_num))
    (imageSelf_pos hp hL)
  have hb : b = 1 := by
    by_contra hb
    have hlt : b < 1 := lt_of_le_of_ne S.mass_neighbor_le_one hb
    linarith [mul_pos (sub_pos.mpr hlt) hD]
  exact hNonregular (F.regular_of_anchor_mass_one hn hp hp₂ C hb)

end ACS12

end ChartDescent

section FixedLine

namespace ACS12.GammaMeasure

noncomputable def fixedA (u : ℝ) : ℝ := 6 / 25 + (1 - u) / 15

noncomputable def fixedZ (u : ℝ) : ℝ := u - fixedA u

theorem fixedA_pos {u : ℝ} (hu : u ≤ 1) : 0 < fixedA u := by
  unfold fixedA
  linarith

theorem fixedA_lt {u : ℝ} (hu : 2 / 3 ≤ u) : fixedA u < 4 / 15 := by
  unfold fixedA
  linarith

theorem fixedA_lower {u : ℝ} (hu : u ≤ 1) : 6 / 25 * u ≤ fixedA u := by
  unfold fixedA
  linarith

theorem fixedA_upper {u : ℝ} (hu : 2 / 3 ≤ u) : fixedA u < 2 / 5 * u := by
  unfold fixedA
  linarith

@[simp] theorem fixedA_add_fixedZ (u : ℝ) : fixedA u + fixedZ u = u := by
  unfold fixedZ
  ring

theorem fixedZ_gt {u : ℝ} (hu : 2 / 3 ≤ u) : 3 / 5 * u < fixedZ u := by
  unfold fixedZ
  linarith only [fixedA_upper hu]

noncomputable def fixedA0 (u s : ℝ) : ℝ := 1 - (1 + fixedA u * s) * Real.exp (-s)

noncomputable def fixedRightDensity (u s : ℝ) : ℝ := fixedZ u * s - fixedA0 u s

noncomputable def lineG (p u t : ℝ) : ℝ :=
  fixedZ u * p * t ^ (-(p + 1)) + fixedA u * p * (t + 1) ^ (-(p + 1)) -
    t ^ (-p) + (t + 1) ^ (-p)

noncomputable def lineQ (p u r : ℝ) : ℝ := adjacentDiagonal p 1 0 u r

noncomputable def lineL (p u r : ℝ) : ℝ :=
  u * (1 + fixedA u * p - pureZ p) +
    r * ∑' j : ℕ, max 0 (lineG p u (u + (j : ℝ) * r))

end ACS12.GammaMeasure

end FixedLine

section FixedLaw

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity signedDensity)
open scoped Topology

theorem fixedRightDensity_eq {u s : ℝ} (hs : 0 < s) :
    fixedRightDensity u s = s * rightMultiplier (fixedA u) (fixedZ u) s := by
  unfold fixedRightDensity fixedA0 rightMultiplier
  field_simp [hs.ne']; ring

noncomputable def fixedLawRightDensity (p L θ u s : ℝ) : ℝ :=
  lawDensity p L θ s * fixedRightDensity u s

noncomputable def fixedLawRightTest (p L θ u : ℝ) : ℝ → ℝ :=
  signedLaplace (fixedLawRightDensity p L θ u)

theorem fixedLawRightDensity_measurable {p L θ u : ℝ} (hp : 0 < p) (hL : 0 < L) :
    Measurable (fixedLawRightDensity p L θ u) := by
  unfold fixedLawRightDensity fixedRightDensity fixedA0
  exact (lawDensity_measurable hp hL).mul (by fun_prop)

theorem fixedLawRightDensity_bound {p L θ u : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ B ≥ 0, ∀ s > 0, |fixedLawRightDensity p L θ u s| ≤ B * (s + s ^ 2) := by
  obtain ⟨B, hB, hW⟩ := lawDensity_linear_envelope hp hp₂ hL hθ
  let D := |fixedZ u| + |fixedA u| + 1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨B * D, mul_nonneg hB hD, ?_⟩
  intro s hs
  rw [fixedLawRightDensity, fixedRightDensity_eq hs, abs_mul, abs_mul, abs_of_pos hs]
  calc
    _ ≤ B * (1 + s) * (s * D) :=
      mul_le_mul (hW s hs) (mul_le_mul_of_nonneg_left (rightMultiplier_bound _ _ hs) hs.le)
        (mul_nonneg hs.le (abs_nonneg _)) (by positivity)
    _ = _ := by ring

theorem fixedLawRightDensity_integrable {p L θ u t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    IntegrableOn (fun s => fixedLawRightDensity p L θ u s * Real.exp (-s * t)) (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := fixedLawRightDensity_bound hp hp₂ hL hθ (u := u)
  have hM := fixedLawRightDensity_measurable (θ := θ) (u := u) (zero_lt_one.trans_le hp) hL
  refine (((expMoment_nat_integrable 1 ht).add (expMoment_nat_integrable 2 ht)).const_mul B).mono'
    (hM.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (hB s hs₀) (Real.exp_pos _).le).trans_eq ?_
  simp only [Pi.add_apply, pow_one]
  ring

theorem fixedLawRightTest_one {p L u t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    fixedLawRightTest p L 1 u t = rightTest p L (fixedA u) (fixedZ u) t := by
  rw [rightTest_eq_integral hp hL ht]
  unfold fixedLawRightTest signedLaplace
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [fixedLawRightDensity, lawDensity, sub_self, zero_mul, one_mul, zero_add,
    fixedRightDensity_eq hs, rightWeight]
  ring

theorem fixedLawRightTail_sampling {p L θ u t q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hq : 0 < q) :
    IntegrableOn (fun s => fixedLawRightDensity p L θ u s * Real.exp (-s * t) * scaledExpTail s q) (Ioi 0) ∧
      samplingTail (fixedLawRightTest p L θ u) t q =
        ∫ s : ℝ in Ioi 0, fixedLawRightDensity p L θ u s * Real.exp (-s * t) * scaledExpTail s q := by
  obtain ⟨B, _, hB⟩ := fixedLawRightDensity_bound hp hp₂ hL hθ (u := u)
  have hM := fixedLawRightDensity_measurable (θ := θ) (u := u) (zero_lt_one.trans_le hp) hL
  exact signedTail_sampling_of_majorant hM hq (signedTail_majorant_linearQuadratic hM hB ht hq)

theorem fixedLawRight_abs_samples_summable {p L θ u t q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hq : 0 < q) :
    Summable (fun j : ℕ => |fixedLawRightTest p L θ u (t + ((j + 1 : ℕ) : ℝ) * q)|) := by
  let g := fixedLawRightDensity p L θ u
  let f (s : ℝ) := |g s|
  obtain ⟨B, _, hB⟩ := fixedLawRightDensity_bound hp hp₂ hL hθ (u := u)
  have hM := fixedLawRightDensity_measurable (θ := θ) (u := u) (zero_lt_one.trans_le hp) hL
  have hf : Measurable f := by simpa only [f, g, Real.norm_eq_abs] using hM.norm
  have hfB (s : ℝ) (hs : 0 < s) : |f s| ≤ B * (s + s ^ 2) := by
    change abs (abs (g s)) ≤ B * (s + s ^ 2)
    rw [abs_abs]
    exact hB s hs
  have hS := (hasSum_signedTail_of_majorant hf hq
    (signedTail_majorant_linearQuadratic hf hfB ht hq)).summable
  have hS' : Summable (fun j : ℕ => signedLaplace f (t + ((j + 1 : ℕ) : ℝ) * q)) := by
    apply hS.congr
    intro j
    apply congrArg (signedLaplace f)
    push_cast
    ring
  apply hS'.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro j
  let x := t + ((j + 1 : ℕ) : ℝ) * q
  have h : |signedLaplace g x| ≤ ∫ s : ℝ in Ioi 0, ‖g s * Real.exp (-s * x)‖ := by
    rw [← Real.norm_eq_abs, signedLaplace]
    exact norm_integral_le_integral_norm _
  refine h.trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  change ‖g s * Real.exp (-s * x)‖ = f s * Real.exp (-s * x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem fixedLawRightTest_difference {p L θ₁ θ₂ u t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ht : 0 < t) :
    let R (s : ℝ) := fixedRightDensity u s * Real.exp (-s * t)
    IntegrableOn (fun s => signedDensity p L s * R s) (Ioi 0) ∧
      fixedLawRightTest p L θ₂ u t - fixedLawRightTest p L θ₁ u t =
        -(θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, signedDensity p L s * R s := by
  let R (s : ℝ) := fixedRightDensity u s * Real.exp (-s * t)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hρ : IntegrableOn (fun s => lineDensity p s * R s) (Ioi 0) := by
    simpa only [fixedLawRightDensity, lawDensity, sub_zero, one_mul, zero_mul, add_zero, R, mul_assoc] using
      fixedLawRightDensity_integrable (u := u) hp hp₂ hL h0 ht
  have hw : IntegrableOn (fun s => imageDensity p L s * R s) (Ioi 0) := by
    simpa only [fixedLawRightDensity, lawDensity, sub_self, zero_mul, one_mul, zero_add, R, mul_assoc] using
      fixedLawRightDensity_integrable (u := u) hp hp₂ hL h1 ht
  have hP (s : ℝ) : signedDensity p L s * R s = lineDensity p s * R s - imageDensity p L s * R s := by
    unfold signedDensity
    ring
  constructor
  · exact (hρ.sub hw).congr (Eventually.of_forall fun s => (hP s).symm)
  · have hLθ (θ : ℝ) : fixedLawRightTest p L θ u t = ∫ s : ℝ in Ioi 0, lawDensity p L θ s * R s := by
      simp only [fixedLawRightTest, signedLaplace, fixedLawRightDensity, R, mul_assoc]
    rw [hLθ, hLθ, lawIntegral_eq hρ hw, lawIntegral_eq hρ hw]
    change _ = -(θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, signedDensity p L s * R s
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hP s), integral_sub hρ hw]
    ring

theorem fixedLawRightTest_eq_moments {p L θ u t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    fixedLawRightTest p L θ u t =
      fixedZ u * lawMoment p L θ 1 t + fixedA u * lawMoment p L θ 1 (t + 1) -
        lawMoment p L θ 0 t + lawMoment p L θ 0 (t + 1) := by
  let w := lawDensity p L θ
  let f (s : ℝ) := w s * s * Real.exp (-s * t)
  let g (s : ℝ) := w s * s * Real.exp (-s * (t + 1))
  let h (s : ℝ) := w s * Real.exp (-s * t)
  let k (s : ℝ) := w s * Real.exp (-s * (t + 1))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have ht' := add_pos ht zero_lt_one
  have hf : Integrable f μ := by simpa only [pow_one, IntegrableOn] using lawMoment_integrable hp hp₂ hL hθ ht 1
  have hg : Integrable g μ := by simpa only [pow_one, IntegrableOn] using lawMoment_integrable hp hp₂ hL hθ ht' 1
  have hh : Integrable h μ := by simpa only [pow_zero, mul_one, IntegrableOn] using lawMoment_integrable hp hp₂ hL hθ ht 0
  have hk : Integrable k μ := by simpa only [pow_zero, mul_one, IntegrableOn] using lawMoment_integrable hp hp₂ hL hθ ht' 0
  have hE (s : ℝ) : fixedLawRightDensity p L θ u s * Real.exp (-s * t) =
      fixedZ u * f s + fixedA u * g s - 1 * h s - (-1) * k s := by
    simp only [fixedLawRightDensity, fixedRightDensity, fixedA0, f, g, h, k, w,
      show -s * (t + 1) = -s * t + -s by ring, Real.exp_add]
    ring
  simp only [fixedLawRightTest, signedLaplace, hE]
  rw [integral_four_terms hf hg hh hk]
  simp only [f, g, h, k, w, μ, lawMoment, pow_zero, pow_one, mul_one, one_mul, neg_one_mul, sub_neg_eq_add]

private theorem fixedLawRight_deficit_nonpos {p L θ u t : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (ha : fixedA u ≤ 1 / 2) (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (hG : fixedLawRightTest p L θ u t ≤ 0) :
    (∫ s : ℝ in Ioi 0, signedDensity p L s * (fixedRightDensity u s * Real.exp (-s * t))) ≤ 0 := by
  let w := lawDensity p L θ
  let e := signedDensity p L
  let W (s : ℝ) := w s * s * Real.exp (-s * t)
  let Q := rightMultiplier (fixedA u) (fixedZ u)
  let R (s : ℝ) := e s / w s
  let G (s : ℝ) := fixedLawRightDensity p L θ u s * Real.exp (-s * t)
  let F (s : ℝ) := e s * (fixedRightDensity u s * Real.exp (-s * t))
  have hp₀ := zero_lt_one.trans_le hp
  have hW : IntegrableOn W (Ioi 0) := by
    simpa only [W, w, pow_one] using lawMoment_integrable hp hp₂.le hL hθ ht 1
  have hGInt : IntegrableOn G (Ioi 0) := fixedLawRightDensity_integrable hp hp₂.le hL hθ ht
  have hF : IntegrableOn F (Ioi 0) :=
    (fixedLawRightTest_difference (θ₁ := 0) (θ₂ := 1) hp hp₂.le hL ht (u := u)).1
  have hρ : IntegrableOn (fun s => lineDensity p s * s * Real.exp (-s * t)) (Ioi 0) := by
    simpa only [lawDensity, sub_zero, one_mul, zero_mul, add_zero, pow_one] using
      lawMoment_integrable hp hp₂.le hL (θ := 0) ⟨le_rfl, zero_le_one⟩ ht 1
  have hw : IntegrableOn (fun s => imageDensity p L s * s * Real.exp (-s * t)) (Ioi 0) :=
    imageSlope_integrable hp₀ hL ht
  have hE : IntegrableOn (fun s => e s * s * Real.exp (-s * t)) (Ioi 0) := by
    refine (hρ.sub hw).congr (Eventually.of_forall fun s => ?_)
    dsimp only [e, signedDensity, Pi.sub_apply]
    ring
  have hEqQ (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : W s * Q s = G s := by
    simp only [W, Q, G, fixedLawRightDensity, w, fixedRightDensity_eq hs]
    ring
  have hEqR (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : W s * R s = e s * s * Real.exp (-s * t) := by
    dsimp only [W, R, w]
    field_simp [(lawDensity_pos hp₀ hL hθ hs).ne']
  have hEqQR (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : W s * Q s * R s = F s := by
    rw [mul_right_comm, hEqR s hs]
    simp only [Q, F, fixedRightDensity_eq hs]
    ring
  have hQ : IntegrableOn (fun s => W s * Q s) (Ioi 0) := hGInt.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hEqQ s hs).symm)
  have hR : IntegrableOn (fun s => W s * R s) (Ioi 0) := hE.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hEqR s hs).symm)
  have hQR : IntegrableOn (fun s => W s * Q s * R s) (Ioi 0) := hF.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hEqQR s hs).symm)
  have hP : (∫ s : ℝ in Ioi 0, W s * Q s) ≤ 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hEqQ]
    exact hG
  have h := integral_antitone_product_nonpos hW hQ hR hQR
    (fun s hs => mul_pos (mul_pos (lawDensity_pos hp₀ hL hθ hs) hs) (Real.exp_pos _))
    (fun s hs => (div_pos (signedDensity_pos hp hp₂ hL hs) (lawDensity_pos hp₀ hL hθ hs)).le)
    (rightMultiplier_mono ha)
    (signedDensity_div_lawDensity_antitone hp hp₂ hL hθ) hP
  rw [setIntegral_congr_fun measurableSet_Ioi hEqQR] at h
  exact h

noncomputable def fixedLawRightNegative (p L θ u t : ℝ) : ℝ := max 0 (-fixedLawRightTest p L θ u t)

theorem fixedLawRightNegative_antitone {p L u t : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (ha : fixedA u ≤ 1 / 2) (hL : 0 < L) (ht : 0 < t) :
    AntitoneOn (fun θ => fixedLawRightNegative p L θ u t) (Icc 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hθ
  by_cases h : 0 ≤ fixedLawRightTest p L θ₂ u t
  · change max 0 (-fixedLawRightTest p L θ₂ u t) ≤ max 0 (-fixedLawRightTest p L θ₁ u t)
    rw [max_eq_left (neg_nonpos.mpr h)]
    exact le_max_left _ _
  · have hI := fixedLawRight_deficit_nonpos hp hp₂ ha hL hθ₂ ht (le_of_not_ge h)
    have hE := (fixedLawRightTest_difference (θ₁ := θ₁) (θ₂ := θ₂) hp hp₂.le hL ht (u := u)).2
    have hG := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hθ)) hI
    have hD : fixedLawRightTest p L θ₁ u t ≤ fixedLawRightTest p L θ₂ u t := sub_nonneg.mp (hE.symm ▸ hG)
    exact max_le_max le_rfl (neg_le_neg hD)

theorem fixedLawRightNegative_tail_antitone {p L θ₁ θ₂ u t q : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (ha : fixedA u ≤ 1 / 2) (hL : 0 < L) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1) (hθ : θ₁ ≤ θ₂)
    (ht : 0 ≤ t) (hq : 0 < q) :
    samplingTail (fixedLawRightNegative p L θ₂ u) t q ≤ samplingTail (fixedLawRightNegative p L θ₁ u) t q := by
  have hSum (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      Summable (fun j : ℕ => fixedLawRightNegative p L θ u (t + ((j + 1 : ℕ) : ℝ) * q)) := by
    apply (fixedLawRight_abs_samples_summable hp hp₂.le hL hθ ht hq).of_nonneg_of_le
    · exact fun j => le_max_left _ _
    · exact fun j => max_le (abs_nonneg _) (neg_le_abs _)
  unfold samplingTail
  refine mul_le_mul_of_nonneg_left ((hSum θ₂ hθ₂).tsum_le_tsum ?_ (hSum θ₁ hθ₁)) hq.le
  intro j
  have hJ : 0 < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact fixedLawRightNegative_antitone hp hp₂ ha hL (add_pos_of_nonneg_of_pos ht (mul_pos hJ hq)) hθ₁ hθ₂ hθ

end ACS12.GammaMeasure

end FixedLaw

section FixedCoefficient

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity)

private theorem fixed_reference_bound {L u : ℝ} (hL : 0 < L) (hu : 0 < u) (hu₁ : u ≤ 1) :
    3 * fixedLawRightTest 2 L 0 u u ≤ u * lawMoment 2 L 0 1 u + lawMoment 2 L 0 0 u := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have ht := add_pos hu zero_lt_one
  let R := u / (u + 1)
  let a := fixedA u
  have hR : 0 < R := div_pos hu ht
  have hR₁ : R ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by linarith)
  have hR₂ : R ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hR.le hR₁ 2
    norm_num at h
    exact h
  have hR₃ : R ^ 3 ≤ 1 / 8 := by
    norm_num at *
    exact_mod_cast (by
      convert pow_le_pow_left₀ hR.le hR₁ 3 using 1; norm_num)
  have ha : 6 / 25 ≤ a / u := (le_div_iff₀ hu).mpr (fixedA_lower hu₁)
  have hProd := mul_le_mul (show 2 * (6 / 25) ≤ 2 * (a / u) by linarith)
    (show 7 / 8 ≤ 1 - R ^ 3 by linarith) (by norm_num : (0 : ℝ) ≤ 7 / 8)
    (show 0 ≤ 2 * (a / u) by linarith)
  have hSmall : 1 + R ^ 2 - 2 * (a / u) * (1 - R ^ 3) ≤ 1 := by
    linarith only [hR₂, hProd]
  have hA : u ^ 2 * fixedLawRightTest 2 L 0 u u =
      1 + R ^ 2 - 2 * (a / u) * (1 - R ^ 3) := by
    rw [fixedLawRightTest_eq_moments (by norm_num) le_rfl hL ⟨le_rfl, zero_le_one⟩ hu,
      lawMoment_zero_slope h2 hu, lawMoment_zero_slope h2 ht,
      lawMoment_zero_radial h2 hu, lawMoment_zero_radial h2 ht]
    have hE₂ (x : ℝ) (hx : 0 < x) : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
      rw [Real.rpow_neg hx.le, Real.rpow_two]
    have hE₃ (x : ℝ) (hx : 0 < x) : x ^ (-((2 : ℝ) + 1)) = (x ^ 3)⁻¹ := by
      rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_neg hx.le,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hE₂ _ hu, hE₂ _ ht, hE₃ _ hu, hE₃ _ ht]
    dsimp only [R, a, fixedZ]
    field_simp [hu.ne', ht.ne']
    ring
  have hB : u ^ 2 * (u * lawMoment 2 L 0 1 u + lawMoment 2 L 0 0 u) = 3 := by
    rw [lawMoment_zero_slope h2 hu, lawMoment_zero_radial h2 hu,
      show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_neg hu.le, Real.rpow_neg hu.le,
      Real.rpow_two, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hu.ne']; norm_num
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  nlinarith only [hA, hB, hSmall]

private noncomputable def fixedResidual (p L θ u c s : ℝ) : ℝ :=
  lawDensity p L θ s * (fixedRightDensity u s - c * (u * s + 1)) * Real.exp (-s * u)

private theorem fixedResidual_integral {p L θ u c : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) :
    IntegrableOn (fixedResidual p L θ u c) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, fixedResidual p L θ u c s) =
        fixedLawRightTest p L θ u u - c * (u * lawMoment p L θ 1 u + lawMoment p L θ 0 u) := by
  let w := lawDensity p L θ
  let f (s : ℝ) := fixedLawRightDensity p L θ u s * Real.exp (-s * u)
  let g (s : ℝ) := w s * s * Real.exp (-s * u)
  let h (s : ℝ) := w s * Real.exp (-s * u)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hf : Integrable f μ := fixedLawRightDensity_integrable hp hp₂ hL hθ hu
  have hg : Integrable g μ := by simpa only [pow_one, IntegrableOn] using lawMoment_integrable hp hp₂ hL hθ hu 1
  have hh : Integrable h μ := by simpa only [pow_zero, mul_one, IntegrableOn] using lawMoment_integrable hp hp₂ hL hθ hu 0
  have hI : Integrable (fun s => u * g s + h s) μ := (hg.const_mul u).add hh
  have hEq (s : ℝ) : fixedResidual p L θ u c s = f s - c * (u * g s + h s) := by
    simp only [fixedResidual, fixedLawRightDensity, f, g, h, w]
    ring
  constructor
  · exact (hf.sub (hI.const_mul c)).congr (Eventually.of_forall fun s => (hEq s).symm)
  · simp_rw [hEq]
    rw [integral_sub hf (hI.const_mul c), integral_const_mul, integral_add (hg.const_mul u) hh,
      integral_const_mul]
    simp only [f, g, h, w, μ, lawMoment, fixedLawRightTest, signedLaplace, pow_one, pow_zero, mul_one]

private theorem lawDensity_two_zero (L s : ℝ) : lawDensity 2 L 0 s = s := by
  have hG : Real.Gamma 2 = 1 := by convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  simp only [lawDensity, sub_zero, one_mul, zero_mul, add_zero, lineDensity,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hG, div_one]

theorem fixedLawRight_le {p L θ u : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (huL : 2 / 3 ≤ u) (hu₁ : u ≤ 1) :
    3 * max 0 (fixedLawRightTest p L θ u u) ≤ outerLawDenom p L θ u := by
  have hu : 0 < u := by linarith
  let c : ℝ := 1 / 3
  let W (s : ℝ) := s ^ 2 * Real.exp (-s * u)
  let Q (s : ℝ) := rightMultiplier (fixedA u) (fixedZ u) s - c * (u + s⁻¹)
  let R (s : ℝ) := lawDensity p L θ s / s
  have hp₀ := zero_lt_one.trans_le hp
  have hc : 0 ≤ c := by norm_num [c]
  obtain ⟨hRef, hRefEq⟩ := fixedResidual_integral (p := 2) (L := L) (θ := 0) (c := c)
    (by norm_num) le_rfl hL ⟨le_rfl, zero_le_one⟩ hu
  obtain ⟨hAct, hActEq⟩ := fixedResidual_integral (c := c) hp hp₂ hL hθ hu
  have hW : IntegrableOn W (Ioi 0) := expMoment_nat_integrable 2 hu
  have hE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : W s * Q s = fixedResidual 2 L 0 u c s := by
    simp only [W, Q, fixedResidual, lawDensity_two_zero, fixedRightDensity_eq hs]
    field_simp [(mem_Ioi.mp hs).ne']
  have hRE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      W s * R s = lawDensity p L θ s * s * Real.exp (-s * u) := by
    dsimp only [W, R]
    field_simp [(mem_Ioi.mp hs).ne']
  have hPE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : W s * Q s * R s = fixedResidual p L θ u c s := by
    simp only [W, Q, R, fixedResidual, fixedRightDensity_eq hs]
    field_simp [(mem_Ioi.mp hs).ne']
  have hQ : IntegrableOn (fun s => W s * Q s) (Ioi 0) := hRef.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hE s hs).symm)
  have hR : IntegrableOn (fun s => W s * R s) (Ioi 0) := by
    have h := lawMoment_integrable hp hp₂ hL hθ hu 1
    simp only [pow_one] at h
    exact h.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hRE s hs).symm)
  have hP : IntegrableOn (fun s => W s * Q s * R s) (Ioi 0) := hAct.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hPE s hs).symm)
  have hQ₀ : (∫ s : ℝ in Ioi 0, W s * Q s) ≤ 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hE, hRefEq]
    dsimp only [c]
    linarith only [fixed_reference_bound hL hu hu₁]
  have hQmono : MonotoneOn Q (Ioi 0) := by
    intro x hx y hy hxy
    have hx₀ : 0 < x := hx
    have hA := rightMultiplier_mono (z := fixedZ u) ((fixedA_lt huL).le.trans (by norm_num)) hx hy hxy
    have hInv : u + y⁻¹ ≤ u + x⁻¹ := add_le_add le_rfl (inv_anti₀ hx₀ hxy)
    have hB := mul_le_mul_of_nonneg_left hInv hc
    dsimp only [Q]
    exact sub_le_sub hA hB
  have h := integral_antitone_product_nonpos hW hQ hR hP
    (fun s hs => mul_pos (sq_pos_of_pos hs) (Real.exp_pos _))
    (fun s hs => (div_pos (lawDensity_pos hp₀ hL hθ hs) hs).le)
    hQmono (lawDensity_div_antitone hp₀ hp₂ hL hθ) hQ₀
  rw [setIntegral_congr_fun measurableSet_Ioi hPE, hActEq] at h
  have hS := mul_nonneg hc (lawSelf_nonneg hp₀ hL hθ)
  have hC : fixedLawRightTest p L θ u u ≤ c * outerLawDenom p L θ u := by
    unfold outerLawDenom
    nlinarith only [h, hS]
  have hDen := (outerLawDenom_pos hp hp₂ hL hθ hu).le
  obtain hG | hG := le_total 0 (fixedLawRightTest p L θ u u)
  · rw [max_eq_right hG]
    dsimp only [c] at hC
    linarith only [hC]
  · rw [max_eq_left hG]
    simpa only [mul_zero] using hDen

end ACS12.GammaMeasure

end FixedCoefficient

section FixedDensity

namespace ACS12.GammaMeasure

open CenteredCircle.AllN Set

noncomputable def fixedNativeResponse (u r s : ℝ) : ℝ :=
  (1 - u) * fixedA0 u s - fixedRightDensity u s *
    (Real.exp (-s * u) * adjacentBoseGap u r s - (scaledExpTail s u - scaledExpTail s 1))

private theorem fixedNative_lower_half {u s : ℝ} (hu : 2 / 3 ≤ u) (hu₁ : u ≤ 1) (hs : 0 < s) :
    (1 / 2) * (1 - Real.exp (-s * u)) <
      fixedA0 u s - Real.exp (-s * u) * fixedRightDensity u s := by
  let x := s * u
  let Y := Real.exp (-x)
  let X := Real.exp (-s)
  let a := fixedA u
  let z := fixedZ u
  have hu₀ : 0 < u := by linarith
  have hx : 0 < x := mul_pos hs hu₀
  have hY : 0 < Y := Real.exp_pos _
  have hXY : X ≤ Y := Real.exp_le_exp.mpr (by
    dsimp only [x]; linarith only [mul_le_mul_of_nonneg_left hu₁ hs.le])
  have ha : 0 ≤ a := (fixedA_pos hu₁).le
  have hA : a * s < x / 2 := by
    dsimp only [a, x]
    have h := mul_lt_mul_of_pos_right (fixedA_upper hu) hs
    linarith only [h, mul_pos hs hu₀]
  have haz : a + z = u := fixedA_add_fixedZ u
  have hAz : a * s * Y + z * s * Y = x * Y := by
    dsimp only [x]
    linear_combination s * Y * haz
  have hAY := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ 1 + a * s)) 1)
    (by positivity : 0 ≤ 1 + Y)
  have he : Real.exp x * Y = 1 := by
    dsimp only [Y]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hSin : x * Y ≤ (1 - Y ^ 2) / 2 := by
    have h := Real.self_lt_sinh_iff.mpr hx
    rw [Real.sinh_eq] at h
    change x < (Real.exp x - Y) / 2 at h
    nlinarith only [mul_lt_mul_of_pos_right h hY, he]
  have hExp : x * Y ≤ 1 - Y := by
    nlinarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) hY.le, he]
  have hExp' := mul_le_mul_of_nonneg_right hExp hY.le
  have hA' := mul_lt_mul_of_pos_right hA (sq_pos_of_pos hY)
  rw [show Real.exp (-s * u) = Y by dsimp only [Y, x]; congr 1; ring]
  change (1 / 2) * (1 - Y) <
    (1 - (1 + a * s) * X) - Y * (z * s - (1 - (1 + a * s) * X))
  nlinarith only [hSin, hExp', hA', hAY, hAz]

theorem fixed_density_pos {u r s lam : ℝ} (hu : 2 / 3 ≤ u) (hu₁ : u < 1)
    (hr : 0 < r) (hru : r ≤ u) (hrL : 2 * u - 1 ≤ r) (hs : 0 < s)
    (hl : 0 ≤ lam) (hl₁ : lam ≤ 1 / 3) :
    0 < fixedNativeResponse u r s - lam * adjacentSourceResponse u r s := by
  let x := u * s
  let Y := Real.exp (-s * u)
  let δ := 1 - u
  let D := adjacentBoseGap u r s
  let B := scaledExpTail s u - scaledExpTail s 1
  let A := fixedA0 u s
  let g := fixedRightDensity u s
  let z := fixedZ u
  have hu₀ : 0 < u := hr.trans_le hru
  have hx : 0 < x := mul_pos hu₀ hs
  have hδ : 0 < δ := sub_pos.mpr hu₁
  have hY : 0 < Y := Real.exp_pos _
  have hY₁ : 0 ≤ 1 - Y := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
    nlinarith only [mul_pos hs hu₀]))
  have hB : 0 ≤ B :=
    sub_nonneg.mpr ((scaledExpTail_strictAnti hs).antitoneOn hu₀
      (mem_Ioi.mpr zero_lt_one) hu₁.le)
  have hBc : B ≤ δ * BoseShape.C x := by
    simpa only [B, δ, x, mul_comm s u] using scaledExpTail_gap_le hs hu₀ hu₁.le
  have hBhalf : B ≤ δ / 2 := hBc.trans (by
    linarith only [mul_le_mul_of_nonneg_left (boseC_lt_half hx).le hδ.le])
  have hD := adjacentBoseGap_bounds hs hr hru
  have hD₀ : 0 ≤ D := hD.1
  have hD₁ : D ≤ δ := hD.2.trans (by dsimp only [δ]; linarith)
  have ha := (polyA_pos hx).le
  have hb := (polyB_pos hx).le
  have hb₁ : polyB x ≤ x := by
    unfold polyB
    linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)]
  have ha₁ := (polyA_lt_polyB hx).le.trans hb₁
  have hsrc : adjacentSourceResponse u r s = polyB x * B + polyA x * D := by
    unfold adjacentSourceResponse adjacentEffectiveMass outerSourceResponse
    dsimp only [x, B, D]
    ring
  rw [hsrc]
  change 0 < δ * A - g * (Y * D - B) - lam * (polyB x * B + polyA x * D)
  by_cases hg : g ≤ 0
  · have hQ : polyB x * B + polyA x * D ≤ (3 / 2) * δ * x := by
      have h1 := mul_le_mul hb₁ hBhalf hB hx.le
      have h2 := mul_le_mul ha₁ hD₁ hD₀ hx.le
      linarith only [h1, h2]
    have hN : δ * (z * s) ≤ δ * A - g * (Y * D - B) := by
      have hBD : 0 ≤ δ + Y * D - B := by
        linarith only [hBhalf, hδ, mul_nonneg hY.le hD₀]
      have he : g = z * s - A := rfl
      have hm := mul_nonneg (neg_nonneg.mpr hg) hBD
      rw [he] at hm ⊢
      nlinarith only [hm]
    have hQl := mul_le_mul_of_nonneg_left hQ hl
    have hMax := mul_le_mul_of_nonneg_right hl₁
      (show 0 ≤ (3 / 2) * δ * x by positivity)
    have hzs : x / 2 < z * s := by
      dsimp only [x, z]
      have h := mul_lt_mul_of_pos_right (fixedZ_gt hu) hs
      linarith only [h, mul_pos hs hu₀]
    nlinarith only [hN, hQl, hMax, mul_pos hδ (sub_pos.mpr hzs)]
  · have hg₀ : 0 ≤ g := (lt_of_not_ge hg).le
    have hQ : polyB x * B + polyA x * D ≤ δ * (polyA x + polyB x * BoseShape.C x) := by
      have h1 := mul_le_mul_of_nonneg_left hBc hb
      have h2 := mul_le_mul_of_nonneg_left hD₁ ha
      nlinarith only [h1, h2]
    have hN : δ * (A - Y * g) ≤ δ * A - g * (Y * D - B) := by
      have hYD : Y * D ≤ Y * δ := mul_le_mul_of_nonneg_left hD₁ hY.le
      have hmul := mul_nonneg hg₀ (show 0 ≤ Y * δ - Y * D + B by linarith)
      nlinarith only [hmul]
    have hHalf : (1 / 2) * (1 - Y) < A - Y * g := fixedNative_lower_half hu hu₁.le hs
    have hK := outerPeanoC_upper hx
    rw [show Real.exp (-x) = Y by dsimp only [x, Y]; congr 1; ring] at hK
    have hKlam := mul_le_mul_of_nonneg_left hK.le hl
    have hMax := mul_le_mul_of_nonneg_right hl₁
      (show 0 ≤ (3 / 2) * (1 - Y) by positivity)
    have hPos : 0 < δ * (A - Y * g - lam * (polyA x + polyB x * BoseShape.C x)) := by
      apply mul_pos hδ
      linarith only [hHalf, hKlam, hMax]
    nlinarith only [hN, mul_le_mul_of_nonneg_left hQ hl, hPos]

end ACS12.GammaMeasure

end FixedDensity

section FixedTails

namespace ACS12.GammaMeasure

theorem fixed_reference_zeta_three_lt : powerTail 3 1 < 77 / 64 := by
  have h := (zeta_bracket (s := 3) (by norm_num) (by norm_num)).2
  norm_num [zetaFactor, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_ofNat] at h
  linarith only [h]

theorem fixed_reference_zeta_four_gt : (277 / 256 : ℝ) < powerTail 4 1 := by
  have h := (zeta_bracket (s := 4) (by norm_num) (by norm_num)).1
  norm_num [zetaFactor, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_ofNat] at h
  linarith only [h]

end ACS12.GammaMeasure

end FixedTails

section FixedSigned

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

private theorem reference_first_integrable (a z : ℝ) :
    IntegrableOn (fun s => s * leftMultiplier a z s * (s * Real.exp (-s))) (Ioi 0) := by
  refine integrable_leftMoment (B := 1) (D := 1) zero_lt_one measurable_id (by fun_prop)
    (fun s hs => by simp [abs_of_pos hs]) ?_ a z
  intro s hs
  rw [abs_of_nonneg (mul_nonneg hs.le (Real.exp_pos _).le), mul_one, one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private theorem reference_first_eq (a z : ℝ) :
    (∫ s : ℝ in Ioi 0, s * leftMultiplier a z s * (s * Real.exp (-s))) =
      7 / 4 - 6 * a - 3 * z / 8 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f (s : ℝ) := s ^ 2 * Real.exp (-s * 1)
  let g (s : ℝ) := s ^ 2 * Real.exp (-s * 2)
  let h (s : ℝ) := s ^ 3 * Real.exp (-s * 1)
  let k (s : ℝ) := s ^ 3 * Real.exp (-s * 2)
  have hPoint (s : ℝ) : s * leftMultiplier a z s * (s * Real.exp (-s)) =
      1 * f s + (-1) * g s - a * h s - z * k s := by
    simp only [leftMultiplier, f, g, h, k, mul_one, show -s * (2 : ℝ) = -s + -s by ring,
      Real.exp_add]
    ring
  simp_rw [hPoint]
  rw [integral_four_terms (μ := μ) (expMoment_nat_integrable 2 zero_lt_one)
    (expMoment_nat_integrable 2 (by norm_num : (0 : ℝ) < 2)) (expMoment_nat_integrable 3 zero_lt_one)
    (expMoment_nat_integrable 3 (by norm_num : (0 : ℝ) < 2))]
  dsimp only [f, g, h, k, μ]
  rw [expMoment_nat_integral 2 zero_lt_one, expMoment_nat_integral 2 (by norm_num : (0 : ℝ) < 2),
    expMoment_nat_integral 3 zero_lt_one, expMoment_nat_integral 3 (by norm_num : (0 : ℝ) < 2)]
  norm_num [Nat.factorial]; ring

private theorem leftMoment_transfer {p L a z : ℝ} {g : ℝ → ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ha : 0 < a) (ha' : a < 1 / 2) (hz : 0 ≤ z) (haz : a + z ≤ 1)
    (hg : ∀ s > 0, 0 ≤ g s)
    (hRef : IntegrableOn (fun s => s * leftMultiplier a z s * g s) (Ioi 0))
    (hActual : IntegrableOn (fun s => imageDensity p L s * leftMultiplier a z s * g s) (Ioi 0))
    (hPos : 0 < ∫ s : ℝ in Ioi 0, s * leftMultiplier a z s * g s) :
    0 < ∫ s : ℝ in Ioi 0, imageDensity p L s * leftMultiplier a z s * g s := by
  obtain ⟨c, hc, hBefore, _, hAfter⟩ := leftMultiplier_one_cut ha (by linarith) hz haz
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      (s * leftMultiplier a z s * g s) * (imageDensity p L s / s) =
        imageDensity p L s * leftMultiplier a z s * g s := by
    field_simp [(mem_Ioi.mp hs).ne']
  have hW := hActual.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hEq s hs).symm)
  rw [← setIntegral_congr_fun measurableSet_Ioi hEq]
  exact positive_integral_of_one_cut hc hRef hW
    (fun s hs => mul_nonneg (mul_nonneg hs.1.le (hBefore s hs).le) (hg s hs.1))
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hc.trans hs).le (hAfter s hs).le) (hg s (hc.trans hs)))
    (imageDensity_div_antitone hp hp₂ hL) (div_pos (imageDensity_pos hp hL hc) hc) hPos

private theorem actual_left_moments_from_reference {p L a z : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ha : 0 < a) (ha' : a < 1 / 2) (hz : 0 ≤ z) (haz : a + z ≤ 1)
    (hFirst : 0 < ∫ s : ℝ in Ioi 0, s * leftMultiplier a z s * (s * Real.exp (-s)))
    (hSecond : 0 < ∫ s : ℝ in Ioi 0, s * leftMultiplier a z s * BoseShape.C s) :
    (0 < ∫ s : ℝ in Ioi 0, imageDensity p L s * leftMultiplier a z s * (s * Real.exp (-s))) ∧
    (0 < ∫ s : ℝ in Ioi 0, imageDensity p L s * leftMultiplier a z s * BoseShape.C s) := by
  obtain ⟨B, _, hB⟩ := imageDensity_linear_bound hp hp₂ hL
  have hW := (continuous_imageDensity hp hL).measurable
  have hBW (s : ℝ) (hs : 0 < s) : |imageDensity p L s| ≤ B * s := by
    rw [abs_of_pos (imageDensity_pos hp hL hs)]
    exact hB s hs
  constructor
  · apply leftMoment_transfer hp hp₂ hL ha ha' hz haz
      (fun s hs => mul_nonneg hs.le (Real.exp_pos _).le) (reference_first_integrable a z)
    · refine integrable_leftMoment (D := 1) zero_lt_one hW (by fun_prop) hBW ?_ a z
      intro s hs
      rw [abs_of_nonneg (mul_nonneg hs.le (Real.exp_pos _).le), mul_one, one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · exact hFirst
  · apply leftMoment_transfer hp hp₂ hL ha ha' hz haz (fun s hs => (BoseShape.C_pos hs).le)
      (reference_second_integrable a z)
    · refine integrable_leftMoment (D := BoseShape.decayConstant) zero_lt_one hW
        (by unfold BoseShape.C; fun_prop) hBW ?_ a z
      intro s hs
      rw [abs_of_pos (BoseShape.C_pos hs), mul_one]
      exact BoseShape.C_le_decay hs
    · exact hSecond

private theorem leftTest_summable {p L t q : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (hq : 0 < q) (a z : ℝ) :
    Summable (fun j : ℕ => leftTest p L a z (t + j * q)) := by
  obtain ⟨B, _, hB⟩ := leftDensity_bound hp hp₂ hL a z
  have h := (hasSum_signedTail (t := t) (q := q)
    (leftDensity_measurable hp hL a z) hB ht.le hq).summable
  apply (summable_nat_add_iff 1).mp
  refine h.congr fun j => ?_
  have hPos : 0 < t + q + (j : ℝ) * q := by positivity
  rw [← leftTest_eq_signedLaplace hp hL hPos]
  push_cast
  congr 1
  ring

private theorem antitone_product {f g : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0))
    (hg : AntitoneOn g (Ioi 0)) (hf₀ : ∀ s > 0, 0 ≤ f s) (hg₀ : ∀ s > 0, 0 ≤ g s) :
    AntitoneOn (fun s => f s * g s) (Ioi 0) := by
  intro x hx y hy hxy
  exact mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg₀ y hy) (hf₀ x hx)

private theorem inverse_antitone : AntitoneOn (fun s : ℝ => s⁻¹) (Ioi 0) := by
  intro x hx y _ hxy
  exact inv_anti₀ hx hxy

private theorem C_div_antitone {q : ℝ} (hq : 0 < q) :
    AntitoneOn (fun s => BoseShape.C (s * q) / s) (Ioi 0) := by
  simp only [div_eq_mul_inv]
  exact antitone_product (fun x hx y hy hxy => BoseShape.C_antitone
    (mul_pos hx hq) (mul_pos hy hq) (mul_le_mul_of_nonneg_right hxy hq.le)) inverse_antitone
    (fun s hs => (BoseShape.C_pos (mul_pos hs hq)).le) (fun _ hs => (inv_pos.mpr hs).le)

private theorem E_div_antitone {q : ℝ} (hq : 0 < q) :
    AntitoneOn (fun s => BoseShape.E (s * q) / s) (Ioi 0) := by
  have hEq (s : ℝ) (hs : 0 < s) :
      BoseShape.E (s * q) / s = q * (BoseShape.E (s * q) / (s * q)) := by
    field_simp [hs.ne', hq.ne']
  intro x hx y hy hxy
  change BoseShape.E (y * q) / y ≤ BoseShape.E (x * q) / x
  rw [hEq x hx, hEq y hy]
  exact mul_le_mul_of_nonneg_left (BoseShape.E_div_antitone
    (mul_pos hx hq) (mul_pos hy hq) (mul_le_mul_of_nonneg_right hxy hq.le)) hq.le

private theorem leftTilt_pos {p L a z t : ℝ} {ψ : ℝ → ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 1 ≤ t) (ha : 0 < a) (ha' : a < 1 / 2) (hz : 0 ≤ z) (haz : a + z ≤ 1)
    (hψ : ∀ s > 0, 0 < ψ s) (hAnti : AntitoneOn (fun s => ψ s / s) (Ioi 0))
    (hI : IntegrableOn (fun s => leftDensity p L a z s * Real.exp (-s * t) * ψ s) (Ioi 0))
    (hFirst : 0 < ∫ s : ℝ in Ioi 0, leftDensity p L a z s * (s * Real.exp (-s))) :
    0 < ∫ s : ℝ in Ioi 0, leftDensity p L a z s * Real.exp (-s * t) * ψ s := by
  let f (s : ℝ) := leftDensity p L a z s * (s * Real.exp (-s))
  let g (s : ℝ) := Real.exp (-s * (t - 1)) * (ψ s / s)
  obtain ⟨c, hc, hBefore, _, hAfter⟩ := leftMultiplier_one_cut ha (by linarith) hz haz
  have hF : IntegrableOn f (Ioi 0) := Integrable.of_integral_ne_zero hFirst.ne'
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      f s * g s = leftDensity p L a z s * Real.exp (-s * t) * ψ s := by
    dsimp only [f, g]
    rw [show -s * t = -s + -s * (t - 1) by ring, Real.exp_add]
    field_simp [(mem_Ioi.mp hs).ne']
  have hG := hI.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hEq s hs).symm)
  have hAntiG : AntitoneOn g (Ioi 0) := by
    refine antitone_product ?_ hAnti (fun s _ => (Real.exp_pos _).le)
      (fun s hs => (div_pos (hψ s hs) hs).le)
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hxy) (sub_nonneg.mpr ht)
  rw [← setIntegral_congr_fun measurableSet_Ioi hEq]
  exact positive_integral_of_one_cut hc hF hG
    (fun s hs => mul_nonneg (mul_nonneg (imageDensity_pos hp hL hs.1).le (hBefore s hs).le)
      (mul_nonneg hs.1.le (Real.exp_pos _).le))
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (imageDensity_pos hp hL (hc.trans hs)).le (hAfter s hs).le)
      (by have hs₀ := hc.trans hs; positivity))
    hAntiG (mul_pos (Real.exp_pos _) (div_pos (hψ c hc) hc)) hFirst

private theorem leftTail_derivative {p L a z t q : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ht : 0 ≤ t) (hq : 0 < q) :
    HasDerivAt (samplingTail (leftTest p L a z) t)
      (-(∫ s : ℝ in Ioi 0, leftDensity p L a z s * Real.exp (-s * t) * BoseShape.C (s * q))) q := by
  obtain ⟨B, _, hB⟩ := leftDensity_bound hp hp₂ hL a z
  apply (signedTail_derivative (leftDensity_measurable hp hL a z) hB ht hq).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with r hr
  unfold samplingTail
  apply congrArg (r * ·)
  apply tsum_congr
  intro j
  have hj : 0 < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact leftTest_eq_signedLaplace hp hL (add_pos_of_nonneg_of_pos ht (mul_pos hj hr)) a z

private theorem scaledC_integrable {p L a z q : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hq : 0 < q) :
    IntegrableOn (fun s => leftDensity p L a z s * BoseShape.C (s * q)) (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := imageDensity_linear_bound hp hp₂ hL
  refine integrable_leftMoment (B := B) (D := BoseShape.decayConstant * (q + 1)) hq
    (continuous_imageDensity hp hL).measurable (by unfold BoseShape.C; fun_prop) ?_ ?_ a z
  · intro s hs
    rw [abs_of_pos (imageDensity_pos hp hL hs)]
    exact hB s hs
  · intro s hs
    rw [abs_of_pos (BoseShape.C_pos (mul_pos hs hq))]
    refine (BoseShape.C_le_decay (mul_pos hs hq)).trans ?_
    simp only [neg_mul]
    have hArg : s * q + 1 ≤ (q + 1) * (s + 1) := by
      nlinarith only [hs, hq]
    calc
      _ ≤ BoseShape.decayConstant * ((q + 1) * (s + 1)) * Real.exp (-(s * q)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArg BoseShape.decayConstant_pos.le)
          (Real.exp_pos _).le
      _ = _ := by ring

private theorem leftBoundary_pos {p L a z q : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hq : 1 ≤ q) (ha : 0 < a) (ha' : a < 1 / 2) (hz : 0 ≤ z) (haz : a + z ≤ 1)
    (hSecond : 0 < ∫ s : ℝ in Ioi 0, leftDensity p L a z s * BoseShape.C s) :
    0 < ∫ s : ℝ in Ioi 0, leftDensity p L a z s * BoseShape.C (s * q) := by
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨c, hc, hBefore, _, hAfter⟩ := leftMultiplier_one_cut ha (by linarith) hz haz
  let f (s : ℝ) := leftDensity p L a z s * BoseShape.C s
  let g (s : ℝ) := BoseShape.C (s * q) / BoseShape.C s
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      f s * g s = leftDensity p L a z s * BoseShape.C (s * q) := by
    dsimp only [f, g]
    field_simp [(BoseShape.C_pos hs).ne']
  have hG := (scaledC_integrable (a := a) (z := z) hp hp₂ hL hq₀).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hEq s hs).symm)
  rw [← setIntegral_congr_fun measurableSet_Ioi hEq]
  exact positive_integral_of_one_cut hc (Integrable.of_integral_ne_zero hSecond.ne') hG
    (fun s hs => mul_nonneg (mul_nonneg (imageDensity_pos hp hL hs.1).le (hBefore s hs).le)
      (BoseShape.C_pos hs.1).le)
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (imageDensity_pos hp hL (hc.trans hs)).le (hAfter s hs).le)
      (BoseShape.C_pos (hc.trans hs)).le)
    (by simpa only [g, mul_comm q] using BoseShape.C_ratio_antitone hq)
    (div_pos (BoseShape.C_pos (mul_pos hc hq₀)) (BoseShape.C_pos hc)) hSecond

private theorem leftTest_quadratureData_from_moments {p L a z : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ha : 0 < a) (ha' : a < 1 / 2) (hz : 0 ≤ z) (haz : a + z ≤ 1)
    (hFirst : 0 < ∫ s : ℝ in Ioi 0, leftDensity p L a z s * (s * Real.exp (-s)))
    (hSecond : 0 < ∫ s : ℝ in Ioi 0, leftDensity p L a z s * BoseShape.C s) :
    QuadratureData (leftTest p L a z) 1 := by
  let g := leftDensity p L a z
  let f := leftTest p L a z
  obtain ⟨B, _, hB⟩ := imageDensity_linear_bound hp hp₂ hL
  have hI (t : ℝ) (ht : 0 < t) (ψ : ℝ → ℝ) (hm : Measurable ψ)
      (hψ : ∀ s > 0, 0 ≤ ψ s ∧ ψ s ≤ 1) :
      IntegrableOn (fun s => g s * Real.exp (-s * t) * ψ s) (Ioi 0) := by
    have hW (s : ℝ) (hs : 0 < s) : |imageDensity p L s| ≤ B * s := by
      rw [abs_of_pos (imageDensity_pos hp hL hs)]
      exact hB s hs
    have h := integrable_leftMoment (D := 1) ht (continuous_imageDensity hp hL).measurable
      ((show Measurable (fun s : ℝ => Real.exp (-s * t)) by fun_prop).mul hm) hW ?_ a z
    · refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, g, leftDensity, mul_assoc]
    · intro s hs
      obtain ⟨hψ₀, hψ₁⟩ := hψ s hs
      rw [Pi.mul_apply, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hψ₀, one_mul]
      have h := mul_le_of_le_one_right (Real.exp_pos (-s * t)).le hψ₁
      exact h.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  have hC (q : ℝ) (hq : 0 < q) (s : ℝ) (hs : 0 < s) :
      0 ≤ BoseShape.C (s * q) ∧ BoseShape.C (s * q) ≤ 1 :=
    ⟨(BoseShape.C_pos (mul_pos hs hq)).le, (BoseShape.C_lt_one (mul_pos hs hq)).le⟩
  have hE (q : ℝ) (hq : 0 < q) (s : ℝ) (hs : 0 < s) :
      0 ≤ BoseShape.E (s * q) ∧ BoseShape.E (s * q) ≤ 1 :=
    ⟨(BoseShape.E_pos (mul_pos hs hq)).le, sub_le_self _ (hC q hq s hs).1⟩
  have hCInt (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 0 < q) :=
    hI t ht (fun s => BoseShape.C (s * q)) (by unfold BoseShape.C; fun_prop) (hC q hq)
  have hEInt (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 0 < q) :=
    hI t ht (fun s => BoseShape.E (s * q)) (by unfold BoseShape.E BoseShape.C; fun_prop) (hE q hq)
  have hFInt (t : ℝ) (ht : 0 < t) :
      IntegrableOn (fun s => g s * Real.exp (-s * t)) (Ioi 0) := by
    simpa only [mul_one] using hI t ht (fun _ => 1) measurable_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  have hSum (t q : ℝ) (ht : 1 ≤ t) (hq : 0 < q) : Summable (fun j : ℕ => f (t + j * q)) :=
    leftTest_summable hp hp₂ hL (zero_lt_one.trans_le ht) hq a z
  have hHead (t q : ℝ) (ht : 1 ≤ t) (hq : 0 < q) :
      HasDerivAt (samplingHead f t)
        (∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * BoseShape.E (s * q)) q := by
    have ht₀ := zero_lt_one.trans_le ht
    have h := ((hasDerivAt_id q).mul_const (f t)).add
      (leftTail_derivative (a := a) (z := z) hp hp₂ hL ht₀.le hq)
    have hEq : f t + -(∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * BoseShape.C (s * q)) =
        ∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * BoseShape.E (s * q) := by
      rw [show f t = signedLaplace g t from leftTest_eq_signedLaplace hp hL ht₀ a z,
        signedLaplace, ← sub_eq_add_neg, ← integral_sub (hFInt t ht₀) (hCInt t ht₀ q hq)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      unfold BoseShape.E
      ring
    have h' : HasDerivAt (fun r => r * f t + samplingTail f t r)
        (f t + -(∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * BoseShape.C (s * q))) q := by
      exact h.congr_deriv (by rw [one_mul])
    rw [hEq] at h'
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with r hr
    exact samplingHead_split f t r (hSum t r ht hr)
  refine ⟨?_, hSum, ?_, ?_, ?_⟩
  · intro t ht
    rw [leftTest_eq_signedLaplace hp hL (zero_lt_one.trans_le ht), signedLaplace]
    exact (by
      simpa only [mul_one] using leftTilt_pos hp hL ht ha ha' hz haz
        (ψ := fun _ => 1) (fun _ _ => zero_lt_one)
        (by simpa only [one_div] using inverse_antitone)
        (by simpa only [mul_one] using hFInt t (zero_lt_one.trans_le ht)) hFirst :
      0 < ∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t)).le
  · intro t ht
    apply StrictMonoOn.monotoneOn
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun q hq => (hHead t q ht hq).continuousAt.continuousWithinAt
    · intro q hq
      have hq₀ : 0 < q := by simpa only [interior_Ioi, mem_Ioi] using hq
      rw [(hHead t q ht hq₀).deriv]
      exact leftTilt_pos hp hL ht ha ha' hz haz (fun s hs => BoseShape.E_pos (mul_pos hs hq₀))
        (E_div_antitone hq₀) (hEInt t (zero_lt_one.trans_le ht) q hq₀) hFirst
  · intro t ht
    have ht₀ := zero_lt_one.trans_le ht
    apply StrictAntiOn.antitoneOn
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun q hq => (leftTail_derivative hp hp₂ hL ht₀.le hq).continuousAt.continuousWithinAt
    · intro q hq
      have hq₀ : 0 < q := by simpa only [interior_Ioi, mem_Ioi] using hq
      rw [(leftTail_derivative hp hp₂ hL ht₀.le hq₀).deriv]
      exact neg_neg_of_pos (leftTilt_pos hp hL ht ha ha' hz haz
        (fun s hs => BoseShape.C_pos (mul_pos hs hq₀)) (C_div_antitone hq₀)
        (hCInt t ht₀ q hq₀) hFirst)
  · apply StrictAntiOn.antitoneOn
    apply strictAntiOn_of_deriv_neg (convex_Ici 1)
    · exact fun q hq => (leftTail_derivative hp hp₂ hL le_rfl
        (zero_lt_one.trans_le hq)).continuousAt.continuousWithinAt
    · intro q hq
      have hq₁ : 1 < q := by simpa only [interior_Ici, mem_Ioi] using hq
      rw [(leftTail_derivative hp hp₂ hL le_rfl (zero_lt_one.trans hq₁)).deriv]
      simp only [mul_zero, Real.exp_zero, mul_one]
      exact neg_neg_of_pos (leftBoundary_pos hp hp₂ hL hq₁.le ha ha' hz haz hSecond)

theorem fixedLeft_quadratureData {p L u : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (hu : 2 / 3 ≤ u) (hu₁ : u ≤ 1) :
    QuadratureData (leftTest p L (fixedA u) (fixedZ u)) 1 := by
  have ha := fixedA_pos hu₁
  have ha₂ : fixedA u < 1 / 2 := (fixedA_lt hu).trans (by norm_num)
  have hz : 0 ≤ fixedZ u := by
    have hz' := fixedZ_gt hu
    linarith
  have haz : fixedA u + fixedZ u ≤ 1 := by simpa using hu₁
  have hFirst : 0 < ∫ s : ℝ in Ioi 0, s * leftMultiplier (fixedA u) (fixedZ u) s *
      (s * Real.exp (-s)) := by
    rw [reference_first_eq]
    unfold fixedZ fixedA
    linarith
  have hSecond : 0 < ∫ s : ℝ in Ioi 0, s * leftMultiplier (fixedA u) (fixedZ u) s *
      BoseShape.C s := by
    rw [reference_second_eq, fixedA_add_fixedZ]
    have h3 := mul_le_mul_of_nonpos_left fixed_reference_zeta_three_lt.le
      (show 2 * (1 - 2 * u) ≤ 0 by linarith)
    have h4 := mul_le_mul_of_nonneg_left fixed_reference_zeta_four_gt.le
      (show 0 ≤ 6 * fixedZ u by positivity)
    unfold fixedZ fixedA at h4 ⊢
    linarith
  obtain ⟨h1, h2⟩ := actual_left_moments_from_reference hp hp₂ hL ha ha₂ hz haz hFirst hSecond
  exact leftTest_quadratureData_from_moments hp hp₂ hL ha ha₂ hz haz h1 h2

end ACS12.GammaMeasure

end FixedSigned

section FixedPhysical

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

private theorem unitSlopeTotal_eq {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    IntegrableOn (fun s => imageDensity p L s * s * scaledExpTail s 1) (Ioi 0) ∧
      unitSlopeTotal p L = ∫ s : ℝ in Ioi 0, imageDensity p L s * s * scaledExpTail s 1 := by
  let g (s : ℝ) := imageDensity p L s * s
  obtain ⟨B, _, hB⟩ := imageDensity_linear_bound hp hp₂ hL
  have hg : Measurable g := (continuous_imageDensity hp hL).measurable.mul measurable_id
  have hG (s : ℝ) (hs : 0 < s) : |g s| ≤ B * s ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (imageDensity_pos hp hL hs).le hs.le), pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB s hs) hs.le
  have h := signedTail_sampling (t := 0) hg hG le_rfl zero_lt_one
  have hS : imageSlope p L = signedLaplace g := rfl
  simpa only [unitSlopeTotal, hS, g, mul_zero, Real.exp_zero, mul_one] using h

theorem fixed_left_unit_sum {p L a z : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    samplingTail (leftTest p L a z) 0 1 =
      imagePotential p L 1 - (a + z) * unitSlopeTotal p L + z * imageSlope p L 1 := by
  obtain ⟨B, _, hB⟩ := leftDensity_bound hp hp₂ hL a z
  obtain ⟨_, hSum⟩ := signedTail_sampling (t := 0) (leftDensity_measurable hp hL a z) hB
    le_rfl zero_lt_one
  have hTail : samplingTail (leftTest p L a z) 0 1 =
      samplingTail (signedLaplace (leftDensity p L a z)) 0 1 := by
    unfold samplingTail
    apply congrArg (1 * ·)
    apply tsum_congr
    intro j
    exact leftTest_eq_signedLaplace hp hL (by positivity) a z
  rw [hTail, hSum]
  simp only [mul_zero, Real.exp_zero, mul_one]
  obtain ⟨hZ, hZE⟩ := unitSlopeTotal_eq hp hp₂ hL
  have hPot := imagePotential_integrable hp hL zero_lt_one
  have hSl := imageSlope_integrable hp hL zero_lt_one
  have hPoint (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      leftDensity p L a z s * scaledExpTail s 1 =
        imageDensity p L s * Real.exp (-s) - (a + z) * (imageDensity p L s * s * scaledExpTail s 1) +
        z * (imageDensity p L s * s * Real.exp (-s)) := by
    have hBose : (1 - Real.exp (-s)) * scaledExpTail s 1 = Real.exp (-s) := by
      have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      unfold scaledExpTail
      field_simp [(expTail_den_pos hs).ne']
      nlinarith only [he]
    unfold leftDensity leftMultiplier
    linear_combination imageDensity p L s * (1 + z * s) * hBose
  rw [setIntegral_congr_fun measurableSet_Ioi hPoint]
  have hP : IntegrableOn (fun s => imageDensity p L s * Real.exp (-s)) (Ioi 0) := by
    simpa only [mul_one] using hPot
  have hS : IntegrableOn (fun s => imageDensity p L s * s * Real.exp (-s)) (Ioi 0) := by
    simpa only [mul_one] using hSl
  have hPZ : IntegrableOn (fun s => imageDensity p L s * Real.exp (-s) -
      (a + z) * (imageDensity p L s * s * scaledExpTail s 1)) (Ioi 0) := hP.sub (hZ.const_mul (a + z))
  rw [integral_add hPZ (hS.const_mul z),
    integral_sub hP (hZ.const_mul (a + z)), integral_const_mul, integral_const_mul, hZE,
    imagePotential, imageSlope]
  simp only [mul_one]

noncomputable def circleBase (p L u : ℝ) : ℝ :=
  u * (imagePotential p L 1 + fixedA u * imageSlope p L 1 - unitSlopeTotal p L) -
    (1 - u) * imageSelf p L

noncomputable def circleL (p L u r : ℝ) : ℝ :=
  circleBase p L u + samplingHead (rightClip p L (fixedA u) (fixedZ u)) u r

noncomputable def circleQ (p L u r : ℝ) : ℝ := adjacentDiagonal p L 1 u r

theorem _root_.ACS12.Configuration.fixed_circle_receiver {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) {j k : Fin n}
    (hj : C.source.IsNext C.source.neighbor j) (hk : C.source.IsNext j k)
    (huL : 2 / 3 ≤ C.source.forwardDistance C.source.neighbor j)
    (hu₁ : C.source.forwardDistance C.source.neighbor j ≤ 1) :
    let S := C.source
    0 ≤ circleL p S.period (S.forwardDistance S.neighbor j) (S.mass j) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let S := C.source
  let L := S.period
  let u := S.forwardDistance S.neighbor j
  let v := S.forwardDistance j k
  let a := fixedA u
  let z := fixedZ u
  let b := S.mass S.neighbor
  let m := S.mass j
  let J := rightClip p L a z
  have hp₀ := zero_lt_one.trans_le hp
  have hL : 0 < L := S.period_pos
  have hu : 0 < u := S.forwardDistance_pos _ _
  have hm : 0 < m := S.mass_pos _
  have ha : a ≤ 1 / 2 := (fixedA_lt huL).le.trans (by norm_num)
  have hj' : S.neighbor ≠ j := fun he => (lt_irrefl _) (he ▸ hj.1)
  have hk' : j ≠ k := fun he => (lt_irrefl _) (he ▸ hk.1)
  have hb := (S.forwardDistance_caps C.circular_caps hj').1
  have hCap := S.forwardDistance_caps C.circular_caps hk'
  have hK := fixedLeft_quadratureData hp₀ hp₂ hL huL hu₁
  have hK' : QuadratureData (leftTest p L a z) (S.mass S.root) := by
    rw [S.mass_root]
    exact hK
  have hLeft := S.backwardExterior_le_tail C.circular_caps S.root hK'
  rw [S.mass_root, fixed_left_unit_sum hp₀ hp₂ hL] at hLeft
  have hRight := F.rightExterior_le_clipped hn hp₀ hp₂ C hj hk a z ha
  have hTail := clipHead_le_tail (a := a) (z := z) hp₀ hp₂ hL ha hu hm
    (S.mass_pos k) hCap.1 hCap.2
  have hRow := F.exact_middle_covector hp₀ C a z
  have hPack := rightClip_quadratureData (z := z) hp₀ hp₂ hL ha hu
  change S.forwardExterior (rightTest p L a z) S.neighbor ≤
    m * rightTest p L a z u + samplingHead J (u + v) (S.mass k) at hRight
  have hClip : m * rightTest p L a z u ≤ m * J u :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le
  have hShift := samplingHead_split J u m (hPack.summable u m le_rfl hm)
  have hBound : S.forwardExterior (rightTest p L a z) S.neighbor ≤ samplingHead J u m := by
    rw [hShift]
    exact hRight.trans (add_le_add hClip hTail)
  have hSlope : 0 ≤ imageSlope p L 1 := by
    unfold imageSlope
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (mul_nonneg (imageDensity_pos hp₀ hL hs).le hs.le) (Real.exp_pos _).le
  have hCoef : 0 ≤ imagePotential p L 1 + a * imageSlope p L 1 + imageSelf p L :=
    add_nonneg (add_nonneg (imagePotential_pos hp₀ hL zero_lt_one).le
      (mul_nonneg (fixedA_pos hu₁).le hSlope)) (imageSelf_pos hp₀ hL).le
  have hMono := mul_le_mul_of_nonneg_right (show b ≤ u from hb) hCoef
  change S.backwardExterior (leftTest p L a z) S.root ≤
    imagePotential p L 1 - (a + z) * unitSlopeTotal p L + z * imageSlope p L 1 at hLeft
  have hAZ : a + z = u := fixedA_add_fixedZ u
  rw [hAZ] at hLeft
  change 0 ≤ u * (imagePotential p L 1 + a * imageSlope p L 1 - unitSlopeTotal p L) -
    (1 - u) * imageSelf p L + samplingHead J u m
  linarith only [hLeft, hBound, hRow, hMono]

theorem _root_.ACS12.Configuration.fixed_circle_source {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) {j k : Fin n}
    (hj : C.source.IsNext C.source.neighbor j) (hk : C.source.IsNext j k) :
    let S := C.source
    0 ≤ circleQ p S.period (S.forwardDistance S.neighbor j) (S.mass j) := by
  let S := C.source
  let L := S.period
  let u := S.forwardDistance S.neighbor j
  let v := S.forwardDistance j k
  let m := S.mass j
  let q := S.mass k
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hu : 0 < u := S.forwardDistance_pos _ _
  have hv : 0 < v := S.forwardDistance_pos _ _
  have hm : 0 < m := S.mass_pos _
  have hL : 0 < L := S.period_pos
  have hk' : j ≠ k := fun he => (lt_irrefl _) (he ▸ hk.1)
  have hCap := S.forwardDistance_caps C.circular_caps hk'
  have h := (F.adjacentSourceLaw_nonneg hn hp hp₂ C hj hk).trans
    (adjacentSourceLaw_mono_r hp hp₂ hL h1 hu hv (S.mass_pos k) hv hCap.2)
  change 0 ≤ adjacentSourceLaw p L 1 u v m v at h
  change 0 ≤ adjacentSourceLaw p L 1 u m m m
  rcases lt_or_eq_of_le (show m ≤ v from hCap.1) with hmv | hmv
  · exact h.trans (adjacentSourceLaw_advance_lt (m := m) hp hp₂ hL h1 hu hm hmv hm hv
      (by linarith only [hmv])).le
  · simpa only [hmv] using h

theorem _root_.ACS12.Configuration.exists_fixed_circle {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hN : ¬IsEqualMassRegular F) :
    ∃ L u m : ℝ, 0 < L ∧ 2 / 3 < u ∧ u < 1 ∧ 0 < m ∧ m ≤ u ∧
      0 ≤ circleL p L u m ∧ 0 ≤ circleQ p L u m := by
  obtain ⟨C⟩ := F.exists_normalized_chart (by omega)
  obtain ⟨j, hj⟩ := C.source.exists_third (by simpa using (show 3 ≤ n by omega))
  obtain ⟨k, hk⟩ := C.source.exists_fourth (by simpa using (show 4 ≤ n by omega)) hj
  let S := C.source
  let u := S.forwardDistance S.neighbor j
  have hj' : S.neighbor ≠ j := fun he => (lt_irrefl _) (he ▸ hj.1)
  have hCap := S.forwardDistance_caps C.circular_caps hj'
  have huL : 2 / 3 < u := (ACS12.Pressure.incident_neighbor_gt_two_thirds hp hp₂ F C).trans_le hCap.1
  have hu₁ := F.next_gap_lt_one (by omega) (zero_lt_one.trans_le hp) hp₂ hN C hj
  exact ⟨S.period, u, S.mass j, S.period_pos, huL, hu₁, S.mass_pos j, hCap.2,
    F.fixed_circle_receiver (by omega) hp hp₂ C hj hk huL.le hu₁.le,
    F.fixed_circle_source (by omega) hp hp₂ C hj hk⟩

end ACS12.GammaMeasure

end FixedPhysical

section FixedMotion

namespace ACS12.GammaMeasure

open CenteredCircle.AllN Set

theorem fixed_circle_motion {p L u m r : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (huL : 2 / 3 ≤ u) (hu₁ : u ≤ 1) (hm : 0 < m) (hr : 0 < r)
    (hM : 0 ≤ circleL p L u m) (hQ : 0 ≤ circleQ p L u m) :
    0 ≤ circleL p L u r + max 0 (circleQ p L u r) / 3 := by
  have hp₀ := zero_lt_one.trans_le hp
  have hu : 0 < u := by linarith
  have ha : fixedA u ≤ 1 / 2 := (fixedA_lt huL).le.trans (by norm_num)
  let J := rightClip p L (fixedA u) (fixedZ u)
  have hPack : QuadratureData J u := rightClip_quadratureData hp₀ hp₂ hL ha hu
  rcases le_or_gt m r with h | h
  · have hMono := hPack.head_mono u le_rfl hm hr h
    change 0 ≤ circleBase p L u + samplingHead J u m at hM
    exact (hM.trans (add_le_add le_rfl hMono)).trans
      (le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (by norm_num)))
  · have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    let D := outerLawDenom p L 1 u
    have hCorrectionBound : (m - r) * D ≤ circleQ p L u r := by
      have hD := adjacentDiagonal_secant_lt hp hp₂ hL h1 hu hr h
      change circleQ p L u m < circleQ p L u r - (m - r) * D at hD
      linarith only [hD, hQ]
    have hJ := fixedLawRight_le hp hp₂ hL h1 huL hu₁
    rw [fixedLawRightTest_one hp₀ hL hu] at hJ
    change 3 * J u ≤ D at hJ
    have hGain := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr h.le)
    have hTail := hPack.tail_anti u le_rfl hr hm h.le
    change 0 ≤ circleBase p L u + samplingHead J u m at hM
    change 0 ≤ circleBase p L u + samplingHead J u r + max 0 (circleQ p L u r) / 3
    rw [samplingHead_split J u m (hPack.summable u m le_rfl hm)] at hM
    rw [samplingHead_split J u r (hPack.summable u r le_rfl hr)]
    linarith only [hM, hCorrectionBound, hGain, hTail, le_max_right 0 (circleQ p L u r)]

end ACS12.GammaMeasure

end FixedMotion

section FixedTransfer

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity signedDensity)

noncomputable def fixedLawBase (p L θ u : ℝ) : ℝ :=
  u * (lawMoment p L θ 0 1 + fixedA u * lawMoment p L θ 1 1 - lawUnitSlope p L θ) -
    (1 - u) * lawSelf p L θ

noncomputable def fixedLawSignedValue (p L θ u m : ℝ) : ℝ :=
  fixedLawBase p L θ u + m * fixedLawRightTest p L θ u u +
    samplingTail (fixedLawRightTest p L θ u) u m

noncomputable def fixedNativeDensity (u m s : ℝ) : ℝ :=
  u * ((1 + fixedA u * s) * Real.exp (-s) - s * scaledExpTail s 1) +
    m * fixedRightDensity u s * Real.exp (-s * u) +
    fixedRightDensity u s * Real.exp (-s * u) * scaledExpTail s m

theorem fixedLawSignedValue_integral {p L θ u m : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hm : 0 < m) :
    IntegrableOn (fun s => lawDensity p L θ s * fixedNativeDensity u m s) (Ioi 0) ∧
      fixedLawSignedValue p L θ u m =
        (∫ s : ℝ in Ioi 0, lawDensity p L θ s * fixedNativeDensity u m s) -
          (1 - u) * lawSelf p L θ := by
  let w := lawDensity p L θ
  let a := fixedA u
  let F₀ (s : ℝ) := w s * Real.exp (-s)
  let F₁ (s : ℝ) := w s * s * Real.exp (-s)
  let f (s : ℝ) := F₀ s + a * F₁ s
  let g (s : ℝ) := w s * s * scaledExpTail s 1
  let h (s : ℝ) := fixedLawRightDensity p L θ u s * Real.exp (-s * u)
  let k (s : ℝ) := h s * scaledExpTail s m
  let μ := volume.restrict (Ioi (0 : ℝ))
  have h0 : Integrable F₀ μ := by
    simpa only [pow_zero, mul_one, IntegrableOn] using (lawMoment_integrable hp hp₂ hL hθ zero_lt_one 0)
  have h1 : Integrable F₁ μ := by
    simpa only [pow_one, mul_one, IntegrableOn] using (lawMoment_integrable hp hp₂ hL hθ zero_lt_one 1)
  have hf : Integrable f μ := h0.add (h1.const_mul a)
  obtain ⟨hg, hgE⟩ := lawUnitSlope_integral hp hp₂ hL hθ
  have hg' : Integrable g μ := hg
  have hh : Integrable h μ := fixedLawRightDensity_integrable hp hp₂ hL hθ hu
  obtain ⟨hk, hkE⟩ := fixedLawRightTail_sampling hp hp₂ hL hθ hu.le hm (u := u)
  have hk' : Integrable k μ := hk
  have hI : Integrable (fun s => u * f s + m * h s - u * g s - (-1) * k s) μ :=
    ((((hf.const_mul u).add (hh.const_mul m)).sub (hg'.const_mul u)).sub (hk'.const_mul (-1)))
  have hEq (s : ℝ) : w s * fixedNativeDensity u m s = u * f s + m * h s - u * g s - (-1) * k s := by
    simp only [f, g, h, k, F₀, F₁, fixedLawRightDensity, w, a, fixedNativeDensity]
    ring
  constructor
  · exact hI.congr (Eventually.of_forall fun s => (hEq s).symm)
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hEq s),
      integral_four_terms hf hh hg' hk', fixedLawSignedValue, fixedLawBase, hgE, hkE]
    have hF : (∫ s : ℝ in Ioi 0, f s) = lawMoment p L θ 0 1 + a * lawMoment p L θ 1 1 := by
      change (∫ s : ℝ, F₀ s + a * F₁ s ∂μ) = _
      rw [integral_add h0 (h1.const_mul a), integral_const_mul]
      simp only [F₀, F₁, μ, w, lawMoment, pow_zero, pow_one, mul_one]
    rw [hF]
    simp only [h, g, k, μ, w, a, fixedLawRightTest, signedLaplace, neg_one_mul, sub_neg_eq_add]
    ring

private theorem fixedNativeResponse_eq {u m s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    fixedNativeResponse u m s = fixedNativeDensity u m s + (1 - u) := by
  let Y := Real.exp (-s * u)
  let g := fixedRightDensity u s
  let A := fixedA0 u s
  have hY : Y * (u + scaledExpTail s u) = scaledExpTail s u := by
    have h := scaledExpTail_bridge hs hu
    dsimp only [Y]
    linear_combination h
  have hX := scaledExpTail_bridge hs zero_lt_one
  simp only [mul_one] at hX
  have hB : (u * s - g) * scaledExpTail s 1 = 1 - A := by
    dsimp only [g, A, fixedRightDensity, fixedA0, fixedZ]
    linear_combination -(1 + fixedA u * s) * hX
  have hA : (1 + fixedA u * s) * Real.exp (-s) = 1 - A := by
    dsimp only [A, fixedA0]
    ring
  unfold fixedNativeResponse fixedNativeDensity adjacentBoseGap
  change (1 - u) * A - g * (Y * (u - m + scaledExpTail s u - scaledExpTail s m) -
    (scaledExpTail s u - scaledExpTail s 1)) =
    u * ((1 + fixedA u * s) * Real.exp (-s) - s * scaledExpTail s 1) +
      m * g * Y + g * Y * scaledExpTail s m + (1 - u)
  rw [hA]
  linear_combination -g * hY + hB

theorem fixedLawSignedValue_difference {p L θ₁ θ₂ u m : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hL : 0 < L) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hm : 0 < m) :
    let e := signedDensity p L
    let f := fixedNativeResponse u m
    IntegrableOn (fun s => e s * f s) (Ioi 0) ∧
      fixedLawSignedValue p L θ₂ u m - fixedLawSignedValue p L θ₁ u m =
        -(θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, e s * f s := by
  let e := signedDensity p L
  let P := fixedNativeDensity u m
  let R := fixedNativeResponse u m
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hρ : IntegrableOn (fun s => lineDensity p s * P s) (Ioi 0) := by
    simpa only [lawDensity, sub_zero, one_mul, zero_mul, add_zero] using
      (fixedLawSignedValue_integral (m := m) hp hp₂.le hL h0 hu hm).1
  have hw : IntegrableOn (fun s => imageDensity p L s * P s) (Ioi 0) := by
    simpa only [lawDensity, sub_self, zero_mul, one_mul, zero_add] using
      (fixedLawSignedValue_integral (m := m) hp hp₂.le hL h1 hu hm).1
  obtain ⟨he, heE⟩ := signedDensity_total hp hp₂ hL
  have hPE (s : ℝ) : e s * P s = lineDensity p s * P s - imageDensity p L s * P s := by
    dsimp only [e, signedDensity]
    ring
  have hEInt : IntegrableOn (fun s => e s * P s) (Ioi 0) :=
    (hρ.sub hw).congr (Eventually.of_forall fun s => (hPE s).symm)
  have hRE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : e s * R s = e s * P s + (1 - u) * e s := by
    change e s * fixedNativeResponse u m s = _
    rw [fixedNativeResponse_eq hu hs]
    ring
  constructor
  · apply (hEInt.add (he.const_mul (1 - u))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hRE s hs).symm
  · rw [(fixedLawSignedValue_integral hp hp₂.le hL hθ₂ hu hm).2,
      (fixedLawSignedValue_integral hp hp₂.le hL hθ₁ hu hm).2,
      lawIntegral_eq hρ hw, lawIntegral_eq hρ hw]
    change _ = -(θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, e s * R s
    rw [setIntegral_congr_fun measurableSet_Ioi hRE, integral_add hEInt (he.const_mul (1 - u)),
      integral_const_mul, heE, setIntegral_congr_fun measurableSet_Ioi (fun s _ => hPE s), integral_sub hρ hw]
    unfold lawSelf
    ring

noncomputable def fixedLawValue (p L θ u r : ℝ) : ℝ :=
  fixedLawBase p L θ u + samplingHead (fun t => max 0 (fixedLawRightTest p L θ u t)) u r

private theorem fixedLawValue_eq {p L θ u r : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hr : 0 < r) :
    fixedLawValue p L θ u r = fixedLawSignedValue p L θ u r +
      r * fixedLawRightNegative p L θ u u + samplingTail (fixedLawRightNegative p L θ u) u r := by
  let G := fixedLawRightTest p L θ u
  let J := fun t => max 0 (G t)
  let F := fixedLawRightNegative p L θ u
  have hAbs := fixedLawRight_abs_samples_summable hp hp₂ hL hθ hu.le hr (u := u)
  have hS : Summable (fun j : ℕ => G (u + ((j + 1 : ℕ) : ℝ) * r)) := hAbs.of_abs
  have hF : Summable (fun j : ℕ => F (u + ((j + 1 : ℕ) : ℝ) * r)) :=
    hAbs.of_nonneg_of_le (fun _ => le_max_left _ _) (fun _ => max_le (abs_nonneg _) (neg_le_abs _))
  have he (t : ℝ) : J t = G t + F t := by
    dsimp only [J, G, F, fixedLawRightNegative]
    rcases le_total 0 (fixedLawRightTest p L θ u t) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), add_neg_cancel]
  have hJ : Summable (fun j : ℕ => J (u + (j : ℝ) * r)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [he] using hS.add hF
  have hTail : samplingTail J u r = samplingTail G u r + samplingTail F u r := by
    unfold samplingTail
    simp_rw [he]
    rw [hS.tsum_add hF]
    ring
  unfold fixedLawValue fixedLawSignedValue
  change fixedLawBase p L θ u + samplingHead J u r =
    fixedLawBase p L θ u + r * G u + samplingTail G u r + r * F u + samplingTail F u r
  rw [samplingHead_split J u r hJ, he u, hTail]
  ring

theorem fixedLawValue_transfer {p L u r lam : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hL : 0 < L) (huL : 2 / 3 ≤ u) (hu₁ : u < 1) (hr : 0 < r) (hru : r ≤ u)
    (hrL : 2 * u - 1 ≤ r) (hl : 0 ≤ lam) (hl₁ : lam ≤ 1 / 3) :
    fixedLawValue p L 1 u r + lam * adjacentDiagonal p L 1 u r ≤
      fixedLawValue p L 0 u r + lam * adjacentDiagonal p L 0 u r := by
  have hu : 0 < u := hr.trans_le hru
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ha : fixedA u ≤ 1 / 2 := (fixedA_lt huL).le.trans (by norm_num)
  obtain ⟨hIR, hRE⟩ := fixedLawSignedValue_difference hp hp₂ hL h0 h1 hu hr
  obtain ⟨hIQ, hQE⟩ := adjacentDiagonal_law_difference hp hp₂ hL h0 h1 hu hr
  let e := signedDensity p L
  let A (s : ℝ) := e s * fixedNativeResponse u r s
  let B (s : ℝ) := e s * adjacentSourceResponse u r s
  have hP : 0 ≤ ∫ s : ℝ in Ioi 0, A s - lam * B s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h := mul_nonneg (signedDensity_pos hp hp₂ hL hs).le
      (fixed_density_pos huL hu₁ hr hru hrL hs hl hl₁).le
    change (0 : ℝ) ≤ A s - lam * B s
    dsimp only [A, B, e]
    nlinarith only [h]
  have hA : IntegrableOn A (Ioi 0) := hIR
  have hB : IntegrableOn B (Ioi 0) := hIQ
  have hSplit : (∫ s : ℝ in Ioi 0, A s - lam * B s) =
      (∫ s : ℝ in Ioi 0, A s) - ∫ s : ℝ in Ioi 0, lam * B s :=
    integral_sub hA (hB.const_mul lam)
  rw [hSplit, integral_const_mul] at hP
  simp only [sub_zero, one_mul, neg_mul] at hRE hQE
  have hHead := mul_le_mul_of_nonneg_left
    (fixedLawRightNegative_antitone hp hp₂ ha hL hu h0 h1 zero_le_one) hr.le
  have hTail := fixedLawRightNegative_tail_antitone hp hp₂ ha hL h0 h1 zero_le_one hu.le hr
  rw [fixedLawValue_eq hp hp₂.le hL h1 hu hr, fixedLawValue_eq hp hp₂.le hL h0 hu hr]
  dsimp only [A, B, e] at hP
  linarith only [hP, hHead, hTail, hRE, congrArg (lam * ·) hQE]

end ACS12.GammaMeasure

end FixedTransfer

section FixedStep

namespace ACS12.GammaMeasure

open CenteredCircle.AllN Set

private theorem fixedLawValue_one {p L u r : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hu : 0 < u) (hr : 0 < r) : fixedLawValue p L 1 u r = circleL p L u r := by
  have hZ : lawUnitSlope p L 1 = unitSlopeTotal p L := by
    unfold lawUnitSlope unitSlopeTotal
    rw [funext (lawMoment_one_slope p L)]
  unfold fixedLawValue fixedLawBase circleL circleBase
  rw [lawMoment_one_radial, lawMoment_one_slope, lawSelf, one_mul, hZ]
  congr 1
  unfold samplingHead
  apply congrArg (r * ·)
  apply tsum_congr
  intro j
  change max 0 (fixedLawRightTest p L 1 u (u + (j : ℝ) * r)) = _
  rw [fixedLawRightTest_one hp hL (by positivity)]
  rfl

private theorem fixedLawValue_zero {p L u r : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hu : 0 < u) (hr : 0 < r) : fixedLawValue p L 0 u r = lineL p u r := by
  have hp₀ := zero_lt_one.trans_le hp
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  unfold fixedLawValue fixedLawBase lineL
  rw [lawMoment_zero_radial hp₀ zero_lt_one, lawMoment_zero_slope hp₀ zero_lt_one,
    lawUnitSlope_zero hp hp₂ hL]
  simp only [Real.one_rpow, mul_one, lawSelf, zero_mul, mul_zero, sub_zero, pureZ]
  congr 1
  unfold samplingHead
  apply congrArg (r * ·)
  apply tsum_congr
  intro j
  have ht : 0 < u + (j : ℝ) * r := by positivity
  change max 0 (fixedLawRightTest p L 0 u (u + (j : ℝ) * r)) = _
  rw [fixedLawRightTest_eq_moments hp hp₂ hL h0 ht,
    lawMoment_zero_slope hp₀ ht, lawMoment_zero_slope hp₀ (by positivity),
    lawMoment_zero_radial hp₀ ht, lawMoment_zero_radial hp₀ (by positivity)]
  unfold lineG
  congr 1
  ring

private theorem adjacentDiagonal_zero_eq (p L u r : ℝ) :
    adjacentDiagonal p L 0 u r = lineQ p u r := by
  have hK (kind : CircleKernelKind) :
      lawPeanoKernel p L 0 u kind = lawPeanoKernel p 1 0 u kind := by
    unfold lawPeanoKernel
    congr 1
    funext s
    simp only [lawPeanoDensity, lawDensity, sub_zero, one_mul, zero_mul, add_zero]
  simp only [lineQ, adjacentDiagonal, adjacentSourceLaw, lawSelf, zero_mul, hK,
    lawMoment, lawDensity, sub_zero, one_mul, add_zero]

theorem fixed_step {p L u m r : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2) (hL : 0 < L)
    (huL : 2 / 3 < u) (hu₁ : u < 1) (hm : 0 < m)
    (hM : 0 ≤ circleL p L u m) (hQ : 0 ≤ circleQ p L u m)
    (hr : r ∈ Icc (2 * u - 1) u) :
    0 ≤ lineL p u r + max 0 (lineQ p u r) / 3 := by
  have hu : 0 < u := by linarith
  have hr₀ : 0 < r := by linarith only [huL, hr.1]
  have hC := fixed_circle_motion hp hp₂.le hL huL.le hu₁.le hm hr₀ hM hQ
  have hTr (lam : ℝ) (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1 / 3) :
      circleL p L u r + lam * circleQ p L u r ≤ lineL p u r + lam * lineQ p u r := by
    have h := fixedLawValue_transfer hp hp₂ hL huL.le hu₁ hr₀ hr.2 hr.1 h₀ h₁
    rw [fixedLawValue_one (zero_lt_one.trans_le hp) hL hu hr₀,
      fixedLawValue_zero hp hp₂.le hL hu hr₀, adjacentDiagonal_zero_eq] at h
    exact h
  rcases le_total (circleQ p L u r) 0 with h | h
  · rw [max_eq_left h, zero_div, add_zero] at hC
    have h' := hTr 0 (by norm_num) (by norm_num)
    simp only [zero_mul, add_zero] at h'
    exact (hC.trans h').trans (le_add_of_nonneg_right
      (div_nonneg (le_max_left _ _) (by norm_num)))
  · rw [max_eq_right h] at hC
    have h' := hTr (1 / 3) (by norm_num) le_rfl
    linarith only [hC, h', le_max_right 0 (lineQ p u r)]

theorem _root_.ACS12.Configuration.exists_fixed_step {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 1 ≤ p) (hP : p ≤ 7 / 4) (hN : ¬IsEqualMassRegular F) :
    ∃ u ∈ Ioo (2 / 3 : ℝ) 1, ∀ r ∈ Icc (2 * u - 1) u,
      0 ≤ lineL p u r + max 0 (lineQ p u r) / 3 := by
  have hp₂ : p < 2 := hP.trans_lt (by norm_num)
  obtain ⟨L, u, m, hL, hu, hu₁, hm, _, hM, hQ⟩ := F.exists_fixed_circle hn hp hp₂.le hN
  exact ⟨u, ⟨hu, hu₁⟩, fun _ hr => fixed_step hp hp₂ hL hu hu₁ hm hM hQ hr⟩

end ACS12.GammaMeasure

end FixedStep

section FixedRigidity

namespace ACS12

open GammaMeasure Set

theorem Configuration.fixed_rigidity_of_line {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 1 ≤ p) (hP : p ≤ 7 / 4)
    (hLine : ∀ u ∈ Ioo (2 / 3 : ℝ) 1, ∃ r ∈ Icc (2 * u - 1) u,
      lineQ p u r ≤ 0 ∧ lineL p u r < 0) : IsEqualMassRegular F := by
  have hp₀ := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hn with rfl | hn
  · exact F.two_sites_regular hp₀.le
  rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn
  · exact F.three_sites_regular hp₀.le
  rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hn
  · exact F.four_sites_regular hp₀
  by_contra hN
  obtain ⟨u, hu, hStep⟩ := F.exists_fixed_step (by omega) hp hP hN
  obtain ⟨r, hr, hQ, hL⟩ := hLine u hu
  have h := hStep r hr
  rw [max_eq_left hQ, zero_div, add_zero] at h
  exact hL.not_ge h

end ACS12

end FixedRigidity
