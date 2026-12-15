import ACS12.Images
import Mathlib.Data.Fintype.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two exterior rays and the corrected balances. -/

section DensityRatios

namespace CenteredCircle.AllN

open Set

theorem exp_pair_gt_quadratic {u : ℝ} (hu : 0 < u) :
    u ^ 2 + 2 < Real.exp u + Real.exp (-u) := by
  have hh : 0 < u / 2 := by positivity
  have hs := Real.self_lt_sinh_iff.mpr hh
  have hsp := Real.sinh_pos_iff.mpr hh
  have hc := Real.cosh_two_mul (u / 2)
  rw [show 2 * (u / 2) = u by ring, Real.cosh_sq, Real.cosh_eq] at hc
  have hp := mul_pos (sub_pos.mpr hs) (add_pos hsp hh)
  nlinarith

noncomputable def densityRatio (u : ℝ) : ℝ := polyA u / polyB u

theorem hasDerivAt_densityRatio {u : ℝ} (hu : 0 < u) :
    HasDerivAt densityRatio
      (((u * Real.exp (-u)) * polyB u - polyA u * (1 - Real.exp (-u))) / (polyB u) ^ 2) u :=
  (hasDerivAt_polyA u).div (hasDerivAt_polyB u) (ne_of_gt (polyB_pos hu))

theorem densityRatio_derivative_negative {u : ℝ} (hu : 0 < u) :
    ((u * Real.exp (-u)) * polyB u - polyA u * (1 - Real.exp (-u))) / (polyB u) ^ 2 < 0 := by
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (polyB_pos hu))
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hb := exp_pair_gt_quadratic hu
  have hneg : u ^ 2 + 2 - Real.exp u - Real.exp (-u) < 0 := by linarith
  have hp := mul_neg_of_neg_of_pos hneg (Real.exp_pos (-u))
  dsimp [polyA, polyB]
  nlinarith

theorem strictAntiOn_densityRatio : StrictAntiOn densityRatio (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro u hu
    exact (hasDerivAt_densityRatio hu).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : 0 < u := by simpa using hu
    rw [(hasDerivAt_densityRatio hu').deriv]
    exact densityRatio_derivative_negative hu'

theorem density_polynomial_cross_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v) :
    0 ≤ polyA u * polyB v - polyA v * polyB u := by
  have h := strictAntiOn_densityRatio.antitoneOn hu hv huv
  change polyA v / polyB v ≤ polyA u / polyB u at h
  have hc := (div_le_div_iff₀ (polyB_pos hv) (polyB_pos hu)).mp h
  linarith

end CenteredCircle.AllN

end DensityRatios

section MixedMoments

namespace CenteredCircle.AllN

open MeasureTheory Set Filter

private theorem corner_weight_cross_nonneg {m : ℕ} (hm : m ≤ 2)
    {t u v : ℝ} (ht : 1 ≤ t) (hu : 0 < u) (huv : u ≤ v) :
    0 ≤ (u ^ (m + 1) * Real.exp (-u * t)) * (v ^ 3 * Real.exp (-v)) -
      (v ^ (m + 1) * Real.exp (-v * t)) * (u ^ 3 * Real.exp (-u)) := by
  -- Tilting by an increasing function gives the weight at m = 2 and t = 1.
  let weight (x : ℝ) := x ^ (m + 1) * Real.exp (-x * t)
  let tilt (x : ℝ) := x ^ (2 - m) * Real.exp (x * (t - 1))
  have hcorner (x : ℝ) : weight x * tilt x = x ^ 3 * Real.exp (-x) := by
    have hdegree : m + 1 + (2 - m) = 3 := by omega
    have hexponent : -x * t + x * (t - 1) = -x := by ring
    calc
      weight x * tilt x =
          (x ^ (m + 1) * x ^ (2 - m)) *
            (Real.exp (-x * t) * Real.exp (x * (t - 1))) := by
        unfold weight tilt
        ring
      _ = _ := by rw [← pow_add, hdegree, ← Real.exp_add, hexponent]
  have htilt : tilt u ≤ tilt v := by
    unfold tilt
    exact mul_le_mul (pow_le_pow_left₀ hu.le huv _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right huv (sub_nonneg.mpr ht)))
      (Real.exp_pos _).le (pow_nonneg (hu.le.trans huv) _)
  have hweight (x : ℝ) (hx : 0 ≤ x) : 0 ≤ weight x :=
    mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le
  change 0 ≤ weight u * _ - weight v * _
  rw [← hcorner v, ← hcorner u]
  calc
    0 ≤ weight u * weight v * (tilt v - tilt u) :=
      mul_nonneg (mul_nonneg (hweight u hu.le) (hweight v (hu.le.trans huv)))
        (sub_nonneg.mpr htilt)
    _ = _ := by ring

theorem polynomial_mixed_moment_pos (m : ℕ) (hm : m ≤ 2) {t : ℝ} (ht : 1 ≤ t) :
    0 < (∫ u : ℝ in Ioi 0, (u ^ (m + 1) * polyA u) * Real.exp (-u * t)) -
      (∫ u : ℝ in Ioi 0, (u ^ (m + 1) * polyB u) * Real.exp (-u * t)) / 4 := by
  have htpos : 0 < t := by linarith
  have hOne : (0 : ℝ) < 1 := zero_lt_one
  have hcmp := integral_product_comparison
    (densityPolynomial_moment_integrable .a (m + 1) htpos)
    (densityPolynomial_moment_integrable .b 3 hOne)
    (densityPolynomial_moment_integrable .a 3 hOne)
    (densityPolynomial_moment_integrable .b (m + 1) htpos) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      let cross := fun u v : ℝ => polyA u * polyB v - polyA v * polyB u
      let weightCross := fun u v : ℝ =>
        (u ^ (m + 1) * Real.exp (-u * t)) * (v ^ 3 * Real.exp (-v * 1)) -
        (v ^ (m + 1) * Real.exp (-v * t)) * (u ^ 3 * Real.exp (-u * 1))
      have hprod : 0 ≤ cross u v * weightCross u v := by
        rcases le_total u v with huv | hvu
        · exact mul_nonneg (density_polynomial_cross_nonneg hu hv huv)
            (by simpa only [weightCross, mul_one] using corner_weight_cross_nonneg hm ht hu huv)
        · have hswap : 0 ≤ cross v u * weightCross v u :=
            mul_nonneg (density_polynomial_cross_nonneg hv hu hvu)
              (by simpa only [weightCross, mul_one] using corner_weight_cross_nonneg hm ht hv hvu)
          convert hswap using 1; dsimp [cross, weightCross]; ring
      convert hprod using 1; dsimp [cross, weightCross, densityPolynomial]; ring)
  -- The reference ratio at the corner is (39 / 8) / (147 / 8) = 13 / 49.
  have ha : (∫ u : ℝ in Ioi 0, (u ^ 3 * polyA u) * Real.exp (-u * 1)) = 39 / 8 := by
    rw [integral_polyA_moment 3 hOne]
    norm_num [Nat.factorial]
  have hb : (∫ u : ℝ in Ioi 0, (u ^ 3 * polyB u) * Real.exp (-u * 1)) = 147 / 8 := by
    rw [integral_polyB_moment 3 hOne]
    norm_num [Nat.factorial]
  simp only [densityPolynomial] at hcmp
  rw [ha, hb] at hcmp
  have hpos := densityPolynomial_moment_pos .b (m + 1) htpos
  simp only [densityPolynomial] at hpos
  linarith

end CenteredCircle.AllN

end MixedMoments

section ImageRowDecomposition

namespace CenteredCircle.AllN

open scoped BigOperators

theorem sum_with_anchor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (c : ℝ) (f : ι → ℝ) :
    (∑ i, if i = a then c else f i) = c + ∑ i ∈ Finset.univ.erase a, f i := by
  have hs := Finset.add_sum_erase Finset.univ (fun i => if i = a then c else f i)
    (Finset.mem_univ a)
  have hr : (∑ i ∈ Finset.univ.erase a, if i = a then c else f i) =
      ∑ i ∈ Finset.univ.erase a, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact if_neg (Finset.mem_erase.mp hi).1
  simpa only [if_pos rfl, ite_true, hr] using hs.symm

namespace AnchoredCircleSource

variable {ι : Type*} [DecidableEq ι] (F : AnchoredCircleSource ι)

theorem root_image_atom (K : ℝ → ℝ) (ε : ℝ)
    (hs : Summable (fun j : ℕ => K (1 + j * F.period))) (i : ι) :
    ε * imageTail K F.period (F.leftDistance i) +
      imageTail K F.period (F.rightDistance i + 1) + (if i = F.neighbor then K 1 else 0) =
      if i = F.root then (1 + ε) * imageTail K F.period F.period
      else imageTail K F.period (F.coordinate i) +
        ε * imageTail K F.period (F.period - F.coordinate i) := by
  have hsplit := imageTail_split K F.period 1 hs
  by_cases hi : i = F.root
  · subst i
    simp only [rightDistance, leftDistance, F.coordinate_root, zero_add,
      sub_zero, sub_add_cancel, true_or, ite_true, F.root_ne_neighbor, ite_false]
    ring
  · by_cases hj : i = F.neighbor
    · subst i
      simp only [rightDistance, leftDistance, F.coordinate_neighbor, or_true,
        ite_true, hi, ite_false]
      rw [show 1 + F.period - 1 + 1 = 1 + F.period by ring]
      linarith
    · simp only [rightDistance, leftDistance, hi, hj, false_or, ite_false,
        sub_add_cancel, add_zero]
      ring

theorem neighbor_image_atom (K : ℝ → ℝ) (ε : ℝ)
    (hs : Summable (fun j : ℕ => K (1 + j * F.period))) (i : ι) :
    ε * imageTail K F.period (F.leftDistance i + 1) +
      imageTail K F.period (F.rightDistance i) + (if i = F.root then ε * K 1 else 0) =
      if i = F.neighbor then (1 + ε) * imageTail K F.period F.period
      else imageTail K F.period (F.rightDistance i) +
        ε * imageTail K F.period (F.period - F.rightDistance i) := by
  have hsplit := imageTail_split K F.period 1 hs
  by_cases hi : i = F.neighbor
  · subst i
    have hne := Ne.symm F.root_ne_neighbor
    simp only [rightDistance, leftDistance, F.coordinate_neighbor, or_true,
      ite_true, hne, ite_false, add_zero]
    rw [show F.period - 1 + 1 = F.period by ring,
      show 1 + F.period - 1 = F.period by ring]
    ring
  · by_cases hj : i = F.root
    · subst i
      simp only [rightDistance, leftDistance, F.coordinate_root, true_or,
        ite_true, hi, ite_false, sub_zero, zero_add]
      rw [show F.period - (F.period - 1) = 1 by ring,
        show F.period + 1 = 1 + F.period by ring]
      nlinarith [congrArg (fun z : ℝ => ε * z) hsplit]
    · simp only [rightDistance, leftDistance, hi, hj, false_or, ite_false, add_zero]
      rw [show F.period - (F.coordinate i - 1) = F.period - F.coordinate i + 1 by ring]
      ring

end AnchoredCircleSource

end CenteredCircle.AllN

end ImageRowDecomposition

section CorrectedRows

namespace CenteredCircle.AllN

open scoped BigOperators

theorem weighted_sum_with_anchor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (c : ℝ) (q f : ι → ℝ) :
    (∑ i, q i * (if i = a then c else f i)) =
      q a * c + ∑ i ∈ Finset.univ.erase a, q i * f i := by
  rw [← sum_with_anchor a (q a * c) (fun i => q i * f i)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = a <;> simp [h]

namespace AnchoredCircleSource

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : AnchoredCircleSource ι)

theorem root_image_decomposition (K : ℝ → ℝ) (ε : ℝ)
    (hs : Summable (fun j : ℕ => K (1 + j * F.period))) :
    ε * F.leftExterior K + F.rightExterior (fun t => K (t + 1)) + F.mass F.neighbor * K 1 =
      (1 + ε) * imageTail K F.period F.period +
        ∑ i ∈ Finset.univ.erase F.root, F.mass i *
          (imageTail K F.period (F.coordinate i) +
            ε * imageTail K F.period (F.period - F.coordinate i)) := by
  calc
    _ = ∑ i, F.mass i * (ε * imageTail K F.period (F.leftDistance i) +
        imageTail K F.period (F.rightDistance i + 1) +
          (if i = F.neighbor then K 1 else 0)) := by
      simp only [leftExterior, rightExterior, imageTail_shift, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.mul_sum, mul_left_comm]
    _ = ∑ i, F.mass i * (if i = F.root then (1 + ε) * imageTail K F.period F.period
        else imageTail K F.period (F.coordinate i) +
          ε * imageTail K F.period (F.period - F.coordinate i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [F.root_image_atom K ε hs i]
    _ = _ := by rw [weighted_sum_with_anchor, F.mass_root, one_mul]

theorem neighbor_image_decomposition (K : ℝ → ℝ) (ε : ℝ)
    (hs : Summable (fun j : ℕ => K (1 + j * F.period))) :
    ε * F.leftExterior (fun t => K (t + 1)) + F.rightExterior K + ε * K 1 =
      F.mass F.neighbor * ((1 + ε) * imageTail K F.period F.period) +
        ∑ i ∈ Finset.univ.erase F.neighbor, F.mass i *
          (imageTail K F.period (F.rightDistance i) +
            ε * imageTail K F.period (F.period - F.rightDistance i)) := by
  calc
    _ = ∑ i, F.mass i * (ε * imageTail K F.period (F.leftDistance i + 1) +
        imageTail K F.period (F.rightDistance i) +
          (if i = F.root then ε * K 1 else 0)) := by
      simp only [leftExterior, rightExterior, imageTail_shift, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.mul_sum, F.mass_root, one_mul,
        mul_left_comm]
    _ = ∑ i, F.mass i * (if i = F.neighbor then (1 + ε) * imageTail K F.period F.period
        else imageTail K F.period (F.rightDistance i) +
          ε * imageTail K F.period (F.period - F.rightDistance i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [F.neighbor_image_atom K ε hs i]
    _ = _ := weighted_sum_with_anchor _ _ _ _

end AnchoredCircleSource

end CenteredCircle.AllN

end CorrectedRows

section ExteriorGeometry

namespace CenteredCircle.AllN

namespace AnchoredCircleSource

variable {ι : Type*} (F : AnchoredCircleSource ι) [DecidableEq ι]

omit [DecidableEq ι] in
theorem leftDistance_le_period (i : ι) : F.leftDistance i ≤ F.period := by
  dsimp [leftDistance]
  linarith [F.coordinate_nonneg i]

theorem rightDistance_le_period (i : ι) : F.rightDistance i ≤ F.period := by
  by_cases hi : i = F.neighbor
  · simp [rightDistance, hi, F.coordinate_neighbor]
  · exact (F.rightDistance_lt_period hi).le

theorem leftDistance_mass_le (hcaps : F.HasCircularMassCaps) (i : ι) :
    F.mass i ≤ F.leftDistance i := by
  by_cases hi : i = F.root
  · rw [hi, F.mass_root]
    exact F.leftDistance_ge_one hcaps F.root
  · have h := (hcaps i F.root hi).2
    rw [F.coordinate_root, zero_sub, abs_neg, abs_of_nonneg (F.coordinate_nonneg i)] at h
    exact h

theorem rightDistance_mass_le (hcaps : F.HasCircularMassCaps) (i : ι) :
    F.mass i ≤ F.rightDistance i := by
  by_cases hir : i = F.root
  · simp only [hir, rightDistance, true_or, ite_true, F.mass_root, F.coordinate_root, zero_add]
    linarith [F.period_ge_two]
  · by_cases hin : i = F.neighbor
    · rw [hin]
      exact F.rightDistance_ge_neighbor hcaps F.neighbor
    · have h := (hcaps i F.neighbor hin).1
      have hp : 0 ≤ F.coordinate i - 1 := by linarith [F.other_coordinate i hir hin]
      rw [F.coordinate_neighbor, abs_sub_comm, abs_of_nonneg hp] at h
      simpa only [rightDistance, hir, hin, false_or, ite_false] using h

omit [DecidableEq ι] in
theorem leftDistance_circular_caps (hcaps : F.HasCircularMassCaps) (i j : ι) (hij : i ≠ j) :
    F.mass i ≤ |F.leftDistance j - F.leftDistance i| ∧
    F.mass i ≤ F.period - |F.leftDistance j - F.leftDistance i| := by
  have he : |F.leftDistance j - F.leftDistance i| = |F.coordinate j - F.coordinate i| := by
    rw [show F.leftDistance j - F.leftDistance i = -(F.coordinate j - F.coordinate i) by
      dsimp [leftDistance]; ring, abs_neg]
  rw [he]
  exact hcaps i j hij

theorem rightDistance_circular_abs (i j : ι) :
    |F.rightDistance j - F.rightDistance i| = |F.coordinate j - F.coordinate i| ∨
    |F.rightDistance j - F.rightDistance i| = F.period - |F.coordinate j - F.coordinate i| := by
  have hsmall (k : ι) (hk : k = F.root ∨ k = F.neighbor) : F.coordinate k ≤ 1 := by
    rcases hk with rfl | rfl
    · rw [F.coordinate_root]; norm_num
    · rw [F.coordinate_neighbor]
  have hlarge (k : ι) (hk : ¬(k = F.root ∨ k = F.neighbor)) : 1 < F.coordinate k :=
    F.other_coordinate k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))
  by_cases hi : i = F.root ∨ i = F.neighbor
  · by_cases hj : j = F.root ∨ j = F.neighbor
    · left
      simp only [rightDistance, if_pos hi, if_pos hj]
      congr 1
      ring
    · right
      simp only [rightDistance, if_pos hi, if_neg hj]
      rw [abs_of_nonpos (by linarith [F.coordinate_nonneg i, F.coordinate_lt_period j]),
        abs_of_nonneg (by linarith [hsmall i hi, hlarge j hj])]
      ring
  · by_cases hj : j = F.root ∨ j = F.neighbor
    · right
      simp only [rightDistance, if_neg hi, if_pos hj]
      rw [abs_of_nonneg (by linarith [F.coordinate_nonneg j, F.coordinate_lt_period i]),
        abs_of_nonpos (by linarith [hlarge i hi, hsmall j hj])]
      ring
    · left
      simp only [rightDistance, if_neg hi, if_neg hj]
      congr 1
      ring

theorem rightDistance_circular_caps (hcaps : F.HasCircularMassCaps) (i j : ι) (hij : i ≠ j) :
    F.mass i ≤ |F.rightDistance j - F.rightDistance i| ∧
    F.mass i ≤ F.period - |F.rightDistance j - F.rightDistance i| := by
  have h := hcaps i j hij
  rcases F.rightDistance_circular_abs i j with he | he
  · rw [he]
    exact h
  · rw [he]
    constructor
    · exact h.2
    · linarith [h.1]

omit [DecidableEq ι] in
theorem leftDistance_injective : Function.Injective F.leftDistance := by
  intro i j h
  apply F.coordinate_injective
  dsimp [leftDistance] at h
  linarith

theorem rightDistance_injective (hcaps : F.HasCircularMassCaps) :
    Function.Injective F.rightDistance := by
  intro i j he
  by_contra hij
  have hp := (F.rightDistance_circular_caps hcaps i j hij).1
  rw [he, sub_self, abs_zero] at hp
  linarith [F.mass_pos i]

variable [Fintype ι]

theorem leftExterior_quadrature {K : ℝ → ℝ} (hK : QuadratureData K 1)
    (hcaps : F.HasCircularMassCaps) : F.leftExterior K ≤ samplingTail K 0 1 := by
  exact periodic_source_quadrature hK (by norm_num) F.period_pos F.leftDistance F.mass
    F.leftDistance_le_period (F.leftDistance_ge_one hcaps) F.leftDistance_injective
    (fun i => (F.mass_pos i).le) (F.leftDistance_mass_le hcaps)
    (F.leftDistance_circular_caps hcaps)

theorem rightExterior_quadrature {K : ℝ → ℝ} (hK : QuadratureData K (F.mass F.neighbor))
    (hcaps : F.HasCircularMassCaps) :
    F.rightExterior K ≤ samplingTail K 0 (F.mass F.neighbor) := by
  exact periodic_source_quadrature hK (F.mass_pos _) F.period_pos F.rightDistance F.mass
    F.rightDistance_le_period (F.rightDistance_ge_neighbor hcaps) (F.rightDistance_injective hcaps)
    (fun i => (F.mass_pos i).le) (F.rightDistance_mass_le hcaps)
    (F.rightDistance_circular_caps hcaps)

end AnchoredCircleSource

end CenteredCircle.AllN

end ExteriorGeometry

section GammaBalances

namespace ACS12.GammaMeasure

open Set
open scoped BigOperators
open CenteredCircle.AllN (AnchoredCircleSource NormalizedCircleChart imageTail)

noncomputable def imageA (p L t : ℝ) : ℝ :=
  imagePotential p L t - imagePotential p L (t + 1) - imageSlope p L (t + 1)

noncomputable def imageB (p L t : ℝ) : ℝ :=
  imageSlope p L t - (imagePotential p L t - imagePotential p L (t + 1))

private theorem imageTail_imageA {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    imageTail (imageA p L) L t =
      imageTail (imagePotential p L) L t -
      imageTail (fun x => imagePotential p L (x + 1)) L t -
      imageTail (fun x => imageSlope p L (x + 1)) L t := by
  have hk := imagePotential_samples_summable hp hL ht
  have hk' : Summable (fun j : ℕ => imagePotential p L (t + (j : ℝ) * L + 1)) := by
    simpa only [add_right_comm] using
      imagePotential_samples_summable hp hL (show 0 < t + 1 by linarith)
  have hu' : Summable (fun j : ℕ => imageSlope p L (t + (j : ℝ) * L + 1)) := by
    simpa only [add_right_comm] using
      (imageSlope_samples_hasSum hp hL (show 0 < t + 1 by linarith)).summable
  simp only [imageTail, imageA, (hk.sub hk').tsum_sub hu', hk.tsum_sub hk']

private theorem imageTail_imageB {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    imageTail (imageB p L) L t =
      imageTail (imageSlope p L) L t -
      (imageTail (imagePotential p L) L t -
        imageTail (fun x => imagePotential p L (x + 1)) L t) := by
  have hu := (imageSlope_samples_hasSum hp hL ht).summable
  have hk := imagePotential_samples_summable hp hL ht
  have hk' : Summable (fun j : ℕ => imagePotential p L (t + (j : ℝ) * L + 1)) := by
    simpa only [add_right_comm] using
      imagePotential_samples_summable hp hL (show 0 < t + 1 by linarith)
  simp only [imageTail, imageB, hu.tsum_sub (hk.sub hk'), hk.tsum_sub hk']

private theorem weighted_imageA {ι : Type*} [Fintype ι] {p L : ℝ}
    (hp : 0 < p) (hL : 0 < L) (q d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (∑ i, q i * imageTail (imageA p L) L (d i)) =
      (∑ i, q i * imageTail (imagePotential p L) L (d i)) -
      (∑ i, q i * imageTail (fun x => imagePotential p L (x + 1)) L (d i)) -
      (∑ i, q i * imageTail (fun x => imageSlope p L (x + 1)) L (d i)) := by
  simp_rw [imageTail_imageA hp hL (hd _), mul_sub, Finset.sum_sub_distrib]

private theorem weighted_imageB {ι : Type*} [Fintype ι] {p L : ℝ}
    (hp : 0 < p) (hL : 0 < L) (q d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (∑ i, q i * imageTail (imageB p L) L (d i)) =
      (∑ i, q i * imageTail (imageSlope p L) L (d i)) -
      ((∑ i, q i * imageTail (imagePotential p L) L (d i)) -
       (∑ i, q i * imageTail (fun x => imagePotential p L (x + 1)) L (d i))) := by
  simp_rw [imageTail_imageB hp hL (hd _), mul_sub, Finset.sum_sub_distrib]

private theorem radialRow_from_images {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p L : ℝ} (hp : 0 < p) (hL : 0 < L) (q d : ι → ℝ) (a : ι)
    (hd : ∀ i, i ≠ a → 0 < d i ∧ d i < L) :
    (∑ i ∈ Finset.univ.erase a, q i *
      (imageTail (imagePotential p L) L (d i) +
        imageTail (imagePotential p L) L (L - d i))) =
      ∑ i ∈ Finset.univ.erase a, q i * circlePower p L (d i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := hd i (Finset.mem_erase.mp hi).1
  rw [imagePotential_pair hp hL h.1 h.2]

private theorem torqueRow_from_images {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p L : ℝ} (hp : 0 < p) (hL : 0 < L) (q d : ι → ℝ) (a : ι)
    (hd : ∀ i, i ≠ a → 0 < d i ∧ d i < L) :
    (∑ i ∈ Finset.univ.erase a, q i *
      (imageTail (imageSlope p L) L (d i) -
        imageTail (imageSlope p L) L (L - d i))) =
      p * (Real.pi / L) ^ (p + 1) *
        ∑ i ∈ Finset.univ.erase a, q i * circleTorque p L (d i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hd i (Finset.mem_erase.mp hi).1
  rw [imageSlope_pair hp hL h.1 h.2]
  ring

/-- The positive-power A/B balances at the two actual anchors. The radial
row keeps the positive self-image term and the signed self torque cancels. -/
theorem _root_.ACS12.Configuration.anchored_image_balances {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hp : 0 < p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    let S := C.source
    let L := S.period
    let b := S.mass S.neighbor
    let D := imagePotential p L 1 + imageSelf p L
    (S.leftExterior (imageA p L) + S.rightExterior (imageB p L) =
        imageSlope p L 1 + (1 - b) * D) ∧
      (S.leftExterior (imageB p L) + S.rightExterior (imageA p L) =
        b * imageSlope p L 1 - (1 - b) * D) := by
  let S := C.source
  let L := S.period
  let k := imagePotential p L
  let u := imageSlope p L
  have hL : 0 < L := S.period_pos
  have hSelf : 2 * imageTail k L L = imageSelf p L := by
    unfold imageTail imageSelf
    refine congrArg (fun z : ℝ => 2 * z) ?_
    apply tsum_congr
    intro j
    change imagePotential p L (L + (j : ℝ) * L) = imagePotential p L (((j : ℝ) + 1) * L)
    congr 1
    ring
  have rootRange (i : Fin n) (hi : i ≠ S.root) : 0 < S.coordinate i ∧ S.coordinate i < L :=
    ⟨S.coordinate_pos_of_ne_root hi, S.coordinate_lt_period i⟩
  have neighborRange (i : Fin n) (hi : i ≠ S.neighbor) :
      0 < S.rightDistance i ∧ S.rightDistance i < L :=
    ⟨S.rightDistance_pos i, S.rightDistance_lt_period hi⟩
  have hk := imagePotential_samples_summable hp hL (show 0 < (1 : ℝ) by norm_num)
  have hu := (imageSlope_samples_hasSum hp hL (show 0 < (1 : ℝ) by norm_num)).summable
  have hr₀ := S.root_image_decomposition k 1 hk
  have hr₁ := S.neighbor_image_decomposition k 1 hk
  have ht₀ := S.root_image_decomposition u (-1) hu
  have ht₁ := S.neighbor_image_decomposition u (-1) hu
  simp only [one_mul, one_add_one_eq_two] at hr₀ hr₁
  simp only [neg_one_mul, add_neg_cancel, zero_mul, zero_add, mul_zero, ← sub_eq_add_neg] at ht₀ ht₁
  have hrad := F.anchored_radial_eq C
  obtain ⟨hroot, hneighbor⟩ := F.anchored_torque_eq_zero C
  rw [hSelf, radialRow_from_images hp hL S.mass S.coordinate S.root rootRange, hrad] at hr₀
  rw [hSelf, radialRow_from_images hp hL S.mass S.rightDistance S.neighbor neighborRange] at hr₁
  rw [torqueRow_from_images hp hL S.mass S.coordinate S.root rootRange, hroot, mul_zero] at ht₀
  rw [torqueRow_from_images hp hL S.mass S.rightDistance S.neighbor neighborRange,
    hneighbor, mul_zero] at ht₁
  have hLA : S.leftExterior (imageA p L) = S.leftExterior k -
      S.leftExterior (fun x => k (x + 1)) - S.leftExterior (fun x => u (x + 1)) :=
    weighted_imageA hp hL S.mass S.leftDistance S.leftDistance_pos
  have hRA : S.rightExterior (imageA p L) = S.rightExterior k -
      S.rightExterior (fun x => k (x + 1)) - S.rightExterior (fun x => u (x + 1)) :=
    weighted_imageA hp hL S.mass S.rightDistance S.rightDistance_pos
  have hLB : S.leftExterior (imageB p L) = S.leftExterior u -
      (S.leftExterior k - S.leftExterior (fun x => k (x + 1))) :=
    weighted_imageB hp hL S.mass S.leftDistance S.leftDistance_pos
  have hRB : S.rightExterior (imageB p L) = S.rightExterior u -
      (S.rightExterior k - S.rightExterior (fun x => k (x + 1))) :=
    weighted_imageB hp hL S.mass S.rightDistance S.rightDistance_pos
  change (S.leftExterior (imageA p L) + S.rightExterior (imageB p L) =
      u 1 + (1 - S.mass S.neighbor) * (k 1 + imageSelf p L)) ∧
    (S.leftExterior (imageB p L) + S.rightExterior (imageA p L) =
      S.mass S.neighbor * u 1 - (1 - S.mass S.neighbor) * (k 1 + imageSelf p L))
  rw [hLA, hRA, hLB, hRB]
  constructor <;> nlinarith

end ACS12.GammaMeasure

end GammaBalances

section GammaMoments

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology
open CenteredCircle.AllN (CircleKernelKind densityPolynomial densityPolynomial_pos
  densityPolynomial_lt_quadratic continuous_densityPolynomial polyA polyB polyA_lt_polyB
  integral_strict_of_ae_lt positiveHalfLine_ne_zero
  integrable_weighted_exponential_of_abs_bound hasDerivAt_weighted_laplace)

noncomputable def imageMomentWeight (p L : ℝ) (kind : CircleKernelKind)
    (j : ℕ) (s : ℝ) : ℝ :=
  s ^ j * (imageDensity p L s * densityPolynomial kind s)

noncomputable def imageMoment (p L : ℝ) (kind : CircleKernelKind) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, imageMomentWeight p L kind j s * Real.exp (-s * t)

private theorem continuous_imageMomentWeight {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (kind : CircleKernelKind) (j : ℕ) : Continuous (imageMomentWeight p L kind j) :=
  (continuous_id.pow j).mul ((continuous_imageDensity hp hL).mul
    (continuous_densityPolynomial kind))

private theorem imageMomentWeight_bound {p L C s : ℝ} (hp : 0 < p) (hL : 0 < L) (hs : 0 < s)
    (hC : ∀ s > 0, imageDensity p L s ≤ C * s) (kind : CircleKernelKind) (j : ℕ) :
    |imageMomentWeight p L kind j s| ≤ (C / 2) * s ^ (j + 3) := by
  have hw : 0 ≤ imageDensity p L s := (imageDensity_pos hp hL hs).le
  have hd : 0 ≤ densityPolynomial kind s := (densityPolynomial_pos kind hs).le
  have hCs : 0 ≤ C * s := hw.trans (hC s hs)
  rw [imageMomentWeight, abs_of_nonneg (by positivity)]
  calc
    _ ≤ s ^ j * ((C * s) * (s ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hC s hs) (densityPolynomial_lt_quadratic kind hs).le hd hCs)
        (pow_nonneg hs.le j)
    _ = _ := by rw [pow_add, show s ^ (3 : ℕ) = s ^ 3 by rfl]; ring

theorem imageMoment_integrable {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (kind : CircleKernelKind) (j : ℕ) :
    IntegrableOn (fun s : ℝ => imageMomentWeight p L kind j s * Real.exp (-s * t)) (Ioi 0) := by
  obtain ⟨C, hC₀, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  exact integrable_weighted_exponential_of_abs_bound _ (C / 2) t (j + 3)
    (continuous_imageMomentWeight hp hL kind j).measurable
    (fun s hs => imageMomentWeight_bound hp hL hs hC kind j) ht

theorem imageMoment_pos {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (kind : CircleKernelKind) (j : ℕ) : 0 < imageMoment p L kind j t := by
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  have h := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ))) (integrable_zero ℝ ℝ _)
    (imageMoment_integrable hp hp₂ hL ht kind j) ?_
  · simpa only [imageMoment, Pi.zero_apply, integral_zero] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    exact mul_pos (mul_pos (pow_pos hs _) (mul_pos (imageDensity_pos hp hL hs)
      (densityPolynomial_pos kind hs))) (Real.exp_pos _)

theorem imageMoment_a_lt_b {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (j : ℕ) : imageMoment p L .a j t < imageMoment p L .b j t := by
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  apply integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ)))
    (imageMoment_integrable hp hp₂ hL ht .a j) (imageMoment_integrable hp hp₂ hL ht .b j)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (polyA_lt_polyB hs) (imageDensity_pos hp hL hs))
    (pow_pos hs _)) (Real.exp_pos _)

theorem hasDerivAt_imageMoment {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (kind : CircleKernelKind) (j : ℕ) :
    HasDerivAt (imageMoment p L kind j) (-imageMoment p L kind (j + 1) t) t := by
  obtain ⟨C, hC₀, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  have h := hasDerivAt_weighted_laplace (imageMomentWeight p L kind j) (C / 2) (j + 3)
    (continuous_imageMomentWeight hp hL kind j).measurable (by positivity)
    (fun s hs => imageMomentWeight_bound hp hL hs hC kind j) ht
  refine h.congr_deriv ?_
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [imageMomentWeight, pow_succ]
  ring

theorem imageMoment_zero_a {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    imageMoment p L .a 0 t = imageA p L t := by
  have hkt := imagePotential_integrable hp hL ht
  have ht' : 0 < t + 1 := by linarith
  have hks := imagePotential_integrable hp hL ht'
  have hus := imageSlope_integrable hp hL ht'
  have hk : IntegrableOn (fun s => imageDensity p L s * Real.exp (-s * t) -
      imageDensity p L s * Real.exp (-s * (t + 1))) (Ioi 0) := hkt.sub hks
  unfold imageA imagePotential imageSlope imageMoment
  rw [← integral_sub hkt hks, ← integral_sub hk hus]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [imageMomentWeight, densityPolynomial, polyA, pow_zero, one_mul,
    show -s * (t + 1) = -s * t + -s by ring, Real.exp_add]
  ring

theorem imageMoment_zero_b {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    imageMoment p L .b 0 t = imageB p L t := by
  have hut := imageSlope_integrable hp hL ht
  have hkt := imagePotential_integrable hp hL ht
  have ht' : 0 < t + 1 := by linarith
  have hks := imagePotential_integrable hp hL ht'
  have hk : IntegrableOn (fun s => imageDensity p L s * Real.exp (-s * t) -
      imageDensity p L s * Real.exp (-s * (t + 1))) (Ioi 0) := hkt.sub hks
  unfold imageB imagePotential imageSlope imageMoment
  rw [← integral_sub hkt hks, ← integral_sub hut hk]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [imageMomentWeight, densityPolynomial, polyB, pow_zero, one_mul,
    show -s * (t + 1) = -s * t + -s by ring, Real.exp_add]
  ring

theorem imageMoment_comparison {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (j : ℕ) :
    (∫ s : ℝ in Ioi 0, (s ^ (j + 1) * polyA s) * Real.exp (-s * t)) *
        imageMoment p L .b j t ≤
      imageMoment p L .a j t *
        (∫ s : ℝ in Ioi 0, (s ^ (j + 1) * polyB s) * Real.exp (-s * t)) := by
  unfold imageMoment
  apply CenteredCircle.AllN.integral_product_comparison
    (imageMoment_integrable hp hp₂ hL ht .a j)
    (CenteredCircle.AllN.densityPolynomial_moment_integrable .b (j + 1) ht)
    (CenteredCircle.AllN.densityPolynomial_moment_integrable .a (j + 1) ht)
    (imageMoment_integrable hp hp₂ hL ht .b j)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  change 0 < u at hu
  change 0 < v at hv
  have hw (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
      0 ≤ imageDensity p L x * y - imageDensity p L y * x :=
    sub_nonneg.mpr ((div_le_div_iff₀ hy hx).mp ((imageDensity_div_antitone hp hp₂ hL) hx hy hxy))
  have hpair : 0 ≤ (polyA u * polyB v - polyA v * polyB u) *
      (imageDensity p L u * v - imageDensity p L v * u) := by
    rcases le_total u v with huv | hvu
    · exact mul_nonneg (CenteredCircle.AllN.density_polynomial_cross_nonneg hu hv huv)
        (hw u v hu hv huv)
    · have h := mul_nonneg (CenteredCircle.AllN.density_polynomial_cross_nonneg hv hu hvu)
        (hw v u hv hu hvu)
      nlinarith
  have h := mul_nonneg (by positivity :
    0 ≤ u ^ j * v ^ j * Real.exp (-u * t) * Real.exp (-v * t)) hpair
  convert h using 1
  simp only [imageMomentWeight, densityPolynomial, pow_succ]
  ring

theorem imageMoment_ratio_lower {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) :
    CenteredCircle.AllN.ratioFloor t * imageMoment p L .b 0 t ≤ imageMoment p L .a 0 t := by
  have h := imageMoment_comparison hp hp₂ hL ht 0
  simp only [zero_add, pow_one] at h
  rw [CenteredCircle.AllN.polynomial_first_moment_ratio ht] at h
  have hb : 0 < ∫ s : ℝ in Ioi 0, (s * polyB s) * Real.exp (-s * t) := by
    simpa only [pow_one, densityPolynomial] using
      CenteredCircle.AllN.densityPolynomial_moment_pos .b 1 ht
  nlinarith

noncomputable def imageLeftMoment (p L : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  imageMoment p L .a j t - imageMoment p L .b j t / 4

noncomputable def imageRightMoment (p L : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  imageMoment p L .b j t - imageMoment p L .a j t / 4

theorem imageLeftMoment_pos {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 1 ≤ t) (j : ℕ) (hj : j ≤ 2) : 0 < imageLeftMoment p L j t := by
  have htp : 0 < t := by linarith
  have hcmp := imageMoment_comparison hp hp₂ hL htp j
  have hline := CenteredCircle.AllN.polynomial_mixed_moment_pos j hj ht
  have hB := imageMoment_pos hp hp₂ hL htp .b j
  have hprod := mul_pos hline hB
  have hb : 0 < ∫ s : ℝ in Ioi 0, (s ^ (j + 1) * polyB s) * Real.exp (-s * t) :=
    CenteredCircle.AllN.densityPolynomial_moment_pos .b (j + 1) htp
  apply (mul_pos_iff_of_pos_right hb).mp
  dsimp [imageLeftMoment]
  nlinarith

theorem imageRightMoment_pos {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (j : ℕ) : 0 < imageRightMoment p L j t := by
  have ha := imageMoment_pos hp hp₂ hL ht .a j
  have hlt := imageMoment_a_lt_b hp hp₂ hL ht j
  dsimp [imageRightMoment]
  linarith

theorem hasDerivAt_imageLeftMoment {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (j : ℕ) :
    HasDerivAt (imageLeftMoment p L j) (-imageLeftMoment p L (j + 1) t) t := by
  refine ((hasDerivAt_imageMoment hp hp₂ hL ht .a j).sub
    ((hasDerivAt_imageMoment hp hp₂ hL ht .b j).div_const 4)).congr_deriv ?_
  simp only [imageLeftMoment]
  ring

theorem hasDerivAt_imageRightMoment {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (j : ℕ) :
    HasDerivAt (imageRightMoment p L j) (-imageRightMoment p L (j + 1) t) t := by
  refine ((hasDerivAt_imageMoment hp hp₂ hL ht .b j).sub
    ((hasDerivAt_imageMoment hp hp₂ hL ht .a j).div_const 4)).congr_deriv ?_
  simp only [imageRightMoment]
  ring

private theorem imageMoment_zero_le_quartic {p L C t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ht : 0 < t) (hC : ∀ s > 0, imageDensity p L s ≤ C * s)
    (kind : CircleKernelKind) :
    imageMoment p L kind 0 t ≤ 3 * C / t ^ 4 := by
  calc
    imageMoment p L kind 0 t ≤
        ∫ s : ℝ in Ioi 0, (C / 2) * (s ^ (3 : ℕ) * Real.exp (-s * t)) := by
      apply integral_mono_ae (imageMoment_integrable hp hp₂ hL ht kind 0)
        ((CenteredCircle.AllN.integrable_power_exponential 3 t ht).const_mul (C / 2))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have h := imageMomentWeight_bound hp hL hs hC kind 0
      calc
        _ ≤ |imageMomentWeight p L kind 0 s| * Real.exp (-s * t) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [integral_const_mul, CenteredCircle.AllN.integral_power_exponential 3 t ht]
      norm_num
      ring

theorem imageMoment_samples_summable {p L t s : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ht : 0 < t) (hs : 0 < s) (kind : CircleKernelKind) :
    Summable (fun j : ℕ => imageMoment p L kind 0 (t + (j : ℝ) * s)) := by
  obtain ⟨C, hC₀, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  exact CenteredCircle.AllN.summable_of_power_decay
    (imageMoment p L kind 0) (3 * C) t s 4 (by norm_num) (by positivity) ht hs
    (fun t ht => (imageMoment_pos hp hp₂ hL ht kind 0).le)
    (fun t ht => imageMoment_zero_le_quartic hp hp₂ hL ht hC kind)

private theorem quadratureData_of_moment_family {p L d : ℝ}
    (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) (hd : 0 < d)
    (M : ℕ → ℝ → ℝ) (kind : CircleKernelKind)
    (hder : ∀ j t, 0 < t → HasDerivAt (M j) (-M (j + 1) t) t)
    (hpos : ∀ j ≤ 2, ∀ t, d ≤ t → 0 < M j t)
    (hupper : ∀ t, 0 < t → M 0 t ≤ imageMoment p L kind 0 t) :
    CenteredCircle.AllN.QuadratureData (M 0) d := by
  obtain ⟨C, hC₀, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  have hc : StrictConvexOn ℝ (Ici d) (M 0) := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ici d)
    · exact fun t ht => (hder 0 t (hd.trans_le ht)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : d ≤ t := ht
      have ht₀ : 0 < t := hd.trans_le ht'
      have he : deriv (M 0) =ᶠ[𝓝 t] fun x => -M 1 x := by
        filter_upwards [Ioi_mem_nhds ht₀] with x hx
        exact (hder 0 x hx).deriv
      have h := ((hder 1 t ht₀).neg).congr_of_eventuallyEq he
      change 0 < deriv (deriv (M 0)) t
      rw [h.deriv, neg_neg]
      exact hpos 2 le_rfl t ht'
  apply CenteredCircle.AllN.convex_cubic_quadratureData (C := 3 * C / d) hd (by positivity)
    hc.convexOn
  · exact fun x hx => (hpos 0 (by norm_num) x hx).le
  · exact fun x hx => (hder 0 x (hd.trans_le hx)).differentiableAt
  · intro x hx
    have hx₀ : 0 < x := hd.trans_le hx
    have hpow : d * x ^ 3 ≤ x ^ 4 := by
      rw [show x ^ (4 : ℕ) = x * x ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    calc
      M 0 x ≤ 3 * C / x ^ 4 :=
        (hupper x hx₀).trans (imageMoment_zero_le_quartic hp hp₂ hL hx₀ hC kind)
      _ ≤ 3 * C / (d * x ^ 3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = _ := (div_div _ _ _).symm
  · intro x s hx hs
    have hsum := imageMoment_samples_summable hp hp₂ hL (hd.trans_le hx) hs kind
    have hxj (j : ℕ) : d ≤ x + (j : ℝ) * s := hx.trans (le_add_of_nonneg_right (by positivity))
    exact Summable.of_nonneg_of_le
      (fun j => (hpos 0 (by norm_num) _ (hxj j)).le)
      (fun j => hupper _ (hd.trans_le (hxj j))) hsum

theorem imageLeft_quadratureData {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    CenteredCircle.AllN.QuadratureData (imageLeftMoment p L 0) 1 := by
  apply quadratureData_of_moment_family hp hp₂ hL zero_lt_one (imageLeftMoment p L) .a
  · exact fun j _ ht => hasDerivAt_imageLeftMoment hp hp₂ hL ht j
  · exact fun j hj _ ht => imageLeftMoment_pos hp hp₂ hL ht j hj
  · intro t ht
    have h := imageMoment_pos hp hp₂ hL ht .b 0
    unfold imageLeftMoment
    linarith

theorem imageRight_quadratureData {p L d : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hd : 0 < d) :
    CenteredCircle.AllN.QuadratureData (imageRightMoment p L 0) d := by
  apply quadratureData_of_moment_family hp hp₂ hL hd (imageRightMoment p L) .b
  · exact fun j _ ht => hasDerivAt_imageRightMoment hp hp₂ hL ht j
  · exact fun j _ _ ht => imageRightMoment_pos hp hp₂ hL (hd.trans_le ht) j
  · intro t ht
    have h := imageMoment_pos hp hp₂ hL ht .a 0
    unfold imageRightMoment
    linarith

end ACS12.GammaMeasure

end GammaMoments

section GammaLowSource

namespace ACS12.GammaMeasure

open MeasureTheory Set
open scoped BigOperators
open CenteredCircle.AllN (CircleKernelKind imageTail samplingTail NormalizedCircleChart
  ratioFloor ratioFloor_bounds strictMonoOn_ratioFloor integral_strict_of_ae_lt positiveHalfLine_ne_zero)

private theorem imageTail_moment_sub {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ht : 0 < t) (k₁ k₂ : CircleKernelKind) :
    imageTail (fun x => imageMoment p L k₁ 0 x - imageMoment p L k₂ 0 x / 4) L t =
      imageTail (imageMoment p L k₁ 0) L t - imageTail (imageMoment p L k₂ 0) L t / 4 := by
  have ha := imageMoment_samples_summable hp hp₂ hL ht hL k₁
  have hb := imageMoment_samples_summable hp hp₂ hL ht hL k₂
  simp only [imageTail, ha.tsum_sub (hb.div_const 4), tsum_div_const]

private theorem weighted_imageTail_moment_sub {ι : Type*} [Fintype ι] {p L : ℝ}
    (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) (q d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (k₁ k₂ : CircleKernelKind) :
    (∑ i, q i * imageTail (fun x => imageMoment p L k₁ 0 x - imageMoment p L k₂ 0 x / 4) L (d i)) =
      (∑ i, q i * imageTail (imageMoment p L k₁ 0) L (d i)) -
        (∑ i, q i * imageTail (imageMoment p L k₂ 0) L (d i)) / 4 := by
  simp_rw [imageTail_moment_sub hp hp₂ hL (hd _), mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib,
    Finset.sum_div]

theorem imageTail_moment_zero_a {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    imageTail (imageMoment p L .a 0) L t = imageTail (imageA p L) L t := by
  apply tsum_congr
  intro j
  exact imageMoment_zero_a hp hL (by positivity)

theorem imageTail_moment_zero_b {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    imageTail (imageMoment p L .b 0) L t = imageTail (imageB p L) L t := by
  apply tsum_congr
  intro j
  exact imageMoment_zero_b hp hL (by positivity)

noncomputable def circleDefect (p L b : ℝ) : ℝ :=
  samplingTail (imageLeftMoment p L 0) 0 1 +
    samplingTail (imageRightMoment p L 0) 0 b -
    (1 - b / 4) * imageSlope p L 1 -
    (5 / 4) * (1 - b) * (imagePotential p L 1 + imageSelf p L)

/-- The mixed quadrature comparison uses both exterior rays of the original
force source at its attained normalization. -/
theorem _root_.ACS12.Configuration.circleDefect_nonneg {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hp : 0 < p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    0 ≤ circleDefect p C.source.period (C.source.mass C.source.neighbor) := by
  let S := C.source
  let L := S.period
  let b := S.mass S.neighbor
  have hL : 0 < L := S.period_pos
  have hb : 0 < b := S.mass_pos _
  have hleft := S.leftExterior_quadrature (imageLeft_quadratureData hp hp₂ hL) C.circular_caps
  have hright := S.rightExterior_quadrature (imageRight_quadratureData hp hp₂ hL hb) C.circular_caps
  have hLmix : S.leftExterior (imageLeftMoment p L 0) =
      S.leftExterior (imageA p L) - S.leftExterior (imageB p L) / 4 := by
    have h := weighted_imageTail_moment_sub hp hp₂ hL S.mass S.leftDistance S.leftDistance_pos .a .b
    simp_rw [imageTail_moment_zero_a hp hL (S.leftDistance_pos _),
      imageTail_moment_zero_b hp hL (S.leftDistance_pos _)] at h
    exact h
  have hRmix : S.rightExterior (imageRightMoment p L 0) =
      S.rightExterior (imageB p L) - S.rightExterior (imageA p L) / 4 := by
    have h := weighted_imageTail_moment_sub hp hp₂ hL S.mass S.rightDistance S.rightDistance_pos .b .a
    simp_rw [imageTail_moment_zero_a hp hL (S.rightDistance_pos _),
      imageTail_moment_zero_b hp hL (S.rightDistance_pos _)] at h
    exact h
  rw [hLmix] at hleft
  rw [hRmix] at hright
  obtain ⟨hA, hB⟩ := F.anchored_image_balances hp C
  change 0 ≤ circleDefect p L b
  unfold circleDefect
  linarith

private theorem imageTail_moment_pos {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) (kind : CircleKernelKind) : 0 < imageTail (imageMoment p L kind 0) L t := by
  have hs := imageMoment_samples_summable hp hp₂ hL ht hL kind
  apply hs.tsum_pos (fun j => (imageMoment_pos hp hp₂ hL (by positivity) kind 0).le) 0
  simpa only [Nat.cast_zero, zero_mul, add_zero] using imageMoment_pos hp hp₂ hL ht kind 0

private theorem imageTail_moment_a_lt_b {p L t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (ht : 0 < t) :
    imageTail (imageMoment p L .a 0) L t < imageTail (imageMoment p L .b 0) L t := by
  apply (imageMoment_samples_summable hp hp₂ hL ht hL .a).tsum_lt_tsum
    (fun j => (imageMoment_a_lt_b hp hp₂ hL (by positivity) 0).le) (i := 0)
    (by simpa only [Nat.cast_zero, zero_mul, add_zero] using imageMoment_a_lt_b hp hp₂ hL ht 0)
    (imageMoment_samples_summable hp hp₂ hL ht hL .b)

private theorem imageTail_moment_ratio {p L t b : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hb : 0 < b) (hbt : b ≤ t) :
    ratioFloor b * imageTail (imageMoment p L .b 0) L t ≤
      imageTail (imageMoment p L .a 0) L t := by
  have ht := hb.trans_le hbt
  have hB := imageMoment_samples_summable hp hp₂ hL ht hL .b
  have hA := imageMoment_samples_summable hp hp₂ hL ht hL .a
  rw [imageTail, imageTail, ← tsum_mul_left]
  apply (hB.mul_left (ratioFloor b)).tsum_le_tsum _ hA
  intro j
  have hj : b ≤ t + (j : ℝ) * L := hbt.trans (le_add_of_nonneg_right (by positivity))
  have hj₀ := hb.trans_le hj
  exact (mul_le_mul_of_nonneg_right (strictMonoOn_ratioFloor.monotoneOn hb hj₀ hj)
      (imageMoment_pos hp hp₂ hL hj₀ .b 0).le).trans
    (imageMoment_ratio_lower hp hp₂ hL hj₀)

private theorem massPolynomial_pos_of_row {p b U D : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hU : 0 < U) (hD : 0 < D) (hUD : U ≤ p * D)
    (hrow : ratioFloor b * (U + (1 - b) * D) < b * U - (1 - b) * D) :
    0 < LowScalar.massPolynomial p b := by
  have hc := ratioFloor_bounds hb
  have hcost : 0 ≤ (1 - b) * (1 + ratioFloor b) :=
    mul_nonneg (sub_nonneg.mpr hb₁) (by linarith [hc.1])
  have hd : 0 < b - ratioFloor b := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hU.le, mul_nonneg hcost hD.le]
  have hineq : (1 - b) * (1 + ratioFloor b) < p * (b - ratioFloor b) := by
    refine lt_of_mul_lt_mul_right ?_ hD.le
    nlinarith [mul_le_mul_of_nonneg_left hUD hd.le]
  have hden : 0 < (b + 1) * (3 * b + 2) := by positivity
  have hpoly := mul_lt_mul_of_pos_right hineq hden
  unfold ratioFloor at hpoly
  field_simp [hden.ne'] at hpoly
  unfold LowScalar.massPolynomial
  nlinarith

theorem _root_.ACS12.Configuration.anchored_massPolynomial_pos {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hp : 0 < p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (hUD : imageSlope p C.source.period 1 ≤
      p * (imagePotential p C.source.period 1 + imageSelf p C.source.period)) :
    0 < LowScalar.massPolynomial p (C.source.mass C.source.neighbor) := by
  let S := C.source
  let L := S.period
  let b := S.mass S.neighbor
  have hL : 0 < L := S.period_pos
  have hb : 0 < b := S.mass_pos _
  have hb₁ : b ≤ 1 := S.mass_neighbor_le_one
  have hC := ratioFloor_bounds hb
  have hLA : ratioFloor b * S.leftExterior (imageA p L) < S.leftExterior (imageB p L) := by
    unfold CenteredCircle.AllN.AnchoredCircleSource.leftExterior
    rw [Finset.mul_sum]
    have hstrict (i : Fin n) : ratioFloor b * imageTail (imageA p L) L (S.leftDistance i) <
        imageTail (imageB p L) L (S.leftDistance i) := by
      have h := imageTail_moment_a_lt_b hp hp₂ hL (S.leftDistance_pos i)
      rw [imageTail_moment_zero_a hp hL (S.leftDistance_pos i),
        imageTail_moment_zero_b hp hL (S.leftDistance_pos i)] at h
      have hpos := imageTail_moment_pos hp hp₂ hL (S.leftDistance_pos i) .a
      rw [imageTail_moment_zero_a hp hL (S.leftDistance_pos i)] at hpos
      exact (mul_le_of_le_one_left hpos.le hC.2.le).trans_lt h
    apply Finset.sum_lt_sum
    · intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hstrict i).le (S.mass_pos i).le
    · refine ⟨S.root, Finset.mem_univ _, ?_⟩
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left (hstrict S.root) (S.mass_pos S.root)
  have hRA : ratioFloor b * S.rightExterior (imageB p L) ≤ S.rightExterior (imageA p L) := by
    unfold CenteredCircle.AllN.AnchoredCircleSource.rightExterior
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := imageTail_moment_ratio hp hp₂ hL hb (S.rightDistance_ge_neighbor C.circular_caps i)
    rw [imageTail_moment_zero_a hp hL (S.rightDistance_pos i),
      imageTail_moment_zero_b hp hL (S.rightDistance_pos i)] at h
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (S.mass_pos i).le
  have hU : 0 < imageSlope p L 1 := by
    letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
    have h := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ))) (integrable_zero ℝ ℝ _)
      (imageSlope_integrable hp hL (by norm_num : 0 < (1 : ℝ))) ?_
    · simpa only [imageSlope, Pi.zero_apply, integral_zero] using h
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_pos (mul_pos (imageDensity_pos hp hL hs) hs) (Real.exp_pos _)
  have hD : 0 < imagePotential p L 1 + imageSelf p L :=
    add_pos (imagePotential_pos hp hL (by norm_num)) (imageSelf_pos hp hL)
  apply massPolynomial_pos_of_row hb hb₁ hU hD hUD
  have h := add_lt_add_of_lt_of_le hLA hRA
  rw [← mul_add] at h
  obtain ⟨h₁, h₂⟩ := F.anchored_image_balances hp C
  change _ * (S.leftExterior (imageA p L) + S.rightExterior (imageB p L)) <
    S.leftExterior (imageB p L) + S.rightExterior (imageA p L) at h
  rw [h₁, h₂] at h
  exact h

end ACS12.GammaMeasure

end GammaLowSource

section PeriodicEnumeration

namespace CenteredCircle.AllN

open scoped BigOperators

def periodicEnumeration (n : ℕ) [NeZero n] : ℕ ≃ Fin n × ℕ :=
  (Nat.divModEquiv n).trans (Equiv.prodComm ℕ (Fin n))

noncomputable def periodicPosition {n : ℕ} [NeZero n] (L : ℝ) (a : Fin n → ℝ) (j : ℕ) : ℝ :=
  a (Fin.ofNat n j) + (j / n : ℕ) * L

noncomputable def periodicMass {n : ℕ} [NeZero n] (q : Fin n → ℝ) (j : ℕ) : ℝ :=
  q (Fin.ofNat n j)

theorem periodicPosition_first_period {n : ℕ} [NeZero n] (L : ℝ) (a : Fin n → ℝ) (i : Fin n) :
    periodicPosition L a i = a i := by
  have he : Fin.ofNat n i.val = i := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  simp only [periodicPosition, he, Nat.div_eq_of_lt i.isLt, Nat.cast_zero, zero_mul, add_zero]

theorem periodicMass_first_period {n : ℕ} [NeZero n] (q : Fin n → ℝ) (i : Fin n) :
    periodicMass q i = q i := by
  have he : Fin.ofNat n i.val = i := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  exact congrArg q he

theorem periodicPosition_zero {n : ℕ} [NeZero n] (L : ℝ) (a : Fin n → ℝ) :
    periodicPosition L a 0 = a 0 := by
  simpa only [Fin.val_zero] using periodicPosition_first_period L a (0 : Fin n)

theorem strictMono_periodicPosition {n : ℕ} [NeZero n] {L : ℝ} {a : Fin n → ℝ}
    (hL : 0 < L) (ha : ∀ i, 0 < a i) (haL : ∀ i, a i ≤ L) (hm : StrictMono a) :
    StrictMono (periodicPosition L a) := by
  intro j k hjk
  have hquot : j / n ≤ k / n := Nat.div_le_div_right hjk.le
  rcases eq_or_lt_of_le hquot with hq | hq
  · have hr : j % n < k % n := by
      have hj := Nat.div_add_mod j n
      have hk := Nat.div_add_mod k n
      rw [hq] at hj
      omega
    have he : Fin.ofNat n j < Fin.ofNat n k := by exact hr
    have hh := hm he
    simp only [periodicPosition, hq]
    linarith
  · change a (Fin.ofNat n j) + (j / n : ℕ) * L < a (Fin.ofNat n k) + (k / n : ℕ) * L
    have hreal : ((j / n : ℕ) : ℝ) + 1 ≤ ((k / n : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hq
    nlinarith [ha (Fin.ofNat n k), haL (Fin.ofNat n j)]

noncomputable def orderedGap (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => t 0
  | j + 1 => t (j + 1) - t j

theorem orderedGap_geometry {t : ℕ → ℝ} (ht : StrictMono t) (hstart : 1 ≤ t 0) :
    (∀ i, 0 < orderedGap t i) ∧ (∀ i, 0 < t i) ∧
    1 ≤ orderedGap t 0 ∧ t 0 = orderedGap t 0 ∧
    ∀ i, t (i + 1) = t i + orderedGap t (i + 1) := by
  have hp : 0 < t 0 := by linarith
  refine ⟨?_, ?_, hstart, rfl, ?_⟩
  · intro i
    cases i with
    | zero => exact hp
    | succ i => exact sub_pos.mpr (ht (Nat.lt_succ_self i))
  · intro i
    exact lt_of_lt_of_le hp (ht.monotone (Nat.zero_le i))
  · intro i
    dsimp [orderedGap]
    ring

theorem periodicMass_gap_caps {n : ℕ} [NeZero n] {L : ℝ} {a q : Fin n → ℝ}
    (hL : 0 < L) (ha : ∀ i, 0 < a i) (haL : ∀ i, a i ≤ L) (hmono : StrictMono a)
    (hmass : ∀ i, q i ≤ a i)
    (hcaps : ∀ i j, i ≠ j → q i ≤ |a j - a i| ∧ q i ≤ L - |a j - a i|) :
    ∀ j, periodicMass q j ≤ min (orderedGap (periodicPosition L a) j)
      (orderedGap (periodicPosition L a) (j + 1)) := by
  have ht := strictMono_periodicPosition hL ha haL hmono
  have hp (j k : ℕ) (hjk : j < k) :
      periodicMass q j ≤ periodicPosition L a k - periodicPosition L a j ∧
      periodicMass q k ≤ periodicPosition L a k - periodicPosition L a j := by
    exact periodic_lift_exclusion hL ha haL hmass hcaps
      (periodicEnumeration n j) (periodicEnumeration n k) (ht hjk)
  intro j
  apply le_min
  · cases j with
    | zero =>
      simpa only [orderedGap, periodicPosition, periodicMass, Nat.zero_div,
        Nat.cast_zero, zero_mul, add_zero] using hmass (Fin.ofNat n 0)
    | succ j => exact (hp j (j + 1) (Nat.lt_succ_self j)).2
  · exact (hp j (j + 1) (Nat.lt_succ_self j)).1

theorem exists_sorted_equiv {ι : Type*} [Fintype ι] (a : ι → ℝ) (hinj : Function.Injective a) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (a ∘ e) := by
  letI : LinearOrder ι := LinearOrder.lift' a hinj
  let e := monoEquivOfFin ι rfl
  exact ⟨e.toEquiv, e.strictMono⟩

end CenteredCircle.AllN

end PeriodicEnumeration

section GammaPacking

namespace ACS12.GammaMeasure

open MeasureTheory Set
open scoped BigOperators
open CenteredCircle.AllN (CircleKernelKind densityPolynomial densityPolynomial_pos
  continuous_densityPolynomial polyA polyB polyA_lt_polyB
  densityMeasure densityMeasure_ne_zero densityMeasure_positive_support laplaceKernel
  laplace_density_integral integrable_exp_density samplingHead samplingTail
  strictMonoOn_samplingHead_laplace strictAntiOn_samplingTail_laplace QuadratureData
  imageTail NormalizedCircleChart AnchoredCircleSource)

private theorem imageMoment_strict_sampling {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (kind : CircleKernelKind) :
    (∀ t, 0 < t → StrictMonoOn (samplingHead (imageMoment p L kind 0) t) (Ioi 0)) ∧
      (∀ t, 0 ≤ t → StrictAntiOn (samplingTail (imageMoment p L kind 0) t) (Ioi 0)) := by
  let g (s : ℝ) := imageDensity p L s * densityPolynomial kind s
  let μ := densityMeasure g
  have hg : Measurable g := ((continuous_imageDensity hp hL).mul
    (continuous_densityPolynomial kind)).measurable
  have hpos (s : ℝ) (hs : 0 < s) : 0 < g s :=
    mul_pos (imageDensity_pos hp hL hs) (densityPolynomial_pos kind hs)
  letI : NeZero μ := ⟨densityMeasure_ne_zero g hg hpos⟩
  have hae := densityMeasure_positive_support g hg
  have heq : laplaceKernel μ = imageMoment p L kind 0 := by
    funext t
    rw [laplace_density_integral g hg (fun s hs => (hpos s hs).le)]
    simp only [imageMoment, imageMomentWeight, pow_zero, one_mul, g]
  obtain ⟨C, _, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  have hb (s : ℝ) (hs : 0 < s) : g s ≤ C * s ^ 2 := by
    have he : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
    have hB : polyB s < s := by unfold polyB; linarith
    have hpoly : densityPolynomial kind s ≤ s := by
      cases kind
      · exact ((polyA_lt_polyB hs).trans hB).le
      · exact hB.le
    have h := mul_le_mul (hC s hs) hpoly (densityPolynomial_pos kind hs).le
      ((imageDensity_pos hp hL hs).le.trans (hC s hs))
    dsimp only [g]
    convert h using 1
    ring
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun u : ℝ => Real.exp (-u * t)) μ :=
    integrable_exp_density g C t hg (fun s hs => (hpos s hs).le) hb ht
  have hsum (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
      Summable (fun j : ℕ => laplaceKernel μ (t + (j : ℝ) * s)) := by
    simp_rw [heq]
    exact imageMoment_samples_summable hp hp₂ hL ht hs kind
  constructor
  · intro t ht
    rw [← heq]
    exact strictMonoOn_samplingHead_laplace μ t ht hae hi (fun s hs => hsum t s ht hs)
  · intro t ht
    rw [← heq]
    exact strictAntiOn_samplingTail_laplace μ t ht hae hi hsum

theorem imageMoment_quadratureData {p L d : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hd : 0 < d) (kind : CircleKernelKind) :
    QuadratureData (imageMoment p L kind 0) d := by
  obtain ⟨hh, ht⟩ := imageMoment_strict_sampling hp hp₂ hL kind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => (imageMoment_pos hp hp₂ hL (hd.trans_le hx) kind 0).le
  · exact fun x s hx hs => imageMoment_samples_summable hp hp₂ hL (hd.trans_le hx) hs kind
  · exact fun x hx => (hh x (hd.trans_le hx)).monotoneOn
  · exact fun x hx => (ht x (hd.le.trans hx)).antitoneOn
  · exact (ht 0 le_rfl).antitoneOn.mono (fun x hx => hd.trans_le hx)

private theorem periodic_kernel_hasSum {n : ℕ} [NeZero n] {L : ℝ} (hL : 0 < L)
    (K : ℝ → ℝ) (a q : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 ≤ q i)
    (hK : ∀ x, 0 < x → 0 ≤ K x)
    (hsum : ∀ t, 0 < t → Summable (fun j : ℕ => K (t + (j : ℝ) * L))) :
    HasSum (fun j => CenteredCircle.AllN.periodicMass q j *
      K (CenteredCircle.AllN.periodicPosition L a j)) (∑ i, q i * imageTail K L (a i)) := by
  let f : Fin n × ℕ → ℝ := fun p => q p.1 * K (a p.1 + (p.2 : ℝ) * L)
  have hs : Summable f := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hq p.1)
      (hK _ (add_pos_of_pos_of_nonneg (ha p.1) (mul_nonneg (Nat.cast_nonneg p.2) hL.le))))).mpr
    exact ⟨fun i => (hsum (a i) (ha i)).mul_left (q i), (hasSum_fintype _).summable⟩
  have he : (∑' p, f p) = ∑ i, q i * imageTail K L (a i) := by
    rw [hs.tsum_prod]
    simp only [f, tsum_fintype, tsum_mul_left, imageTail]
  have h := (CenteredCircle.AllN.periodicEnumeration n).hasSum_iff.mpr hs.hasSum
  rw [he] at h
  exact h

private theorem imageMoment_left_saturated {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (S : AnchoredCircleSource ι) {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hcaps : S.HasCircularMassCaps)
    (hSat : S.leftExterior (imageMoment p S.period .a 0) =
      samplingTail (imageMoment p S.period .a 0) 0 1) :
    ∀ i, S.mass i = 1 := by
  letI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨e, he⟩ := CenteredCircle.AllN.exists_sorted_equiv S.leftDistance S.leftDistance_injective
  let L := S.period
  let K := imageMoment p L .a 0
  let a := S.leftDistance ∘ e
  let q := S.mass ∘ e
  let t := CenteredCircle.AllN.periodicPosition L a
  let s := CenteredCircle.AllN.orderedGap t
  have hL : 0 < L := S.period_pos
  have ha (i : Fin (Fintype.card ι)) : 0 < a i := S.leftDistance_pos (e i)
  have haL (i : Fin (Fintype.card ι)) : a i ≤ L := S.leftDistance_le_period (e i)
  have hfirst : 1 ≤ t 0 := by
    dsimp only [t]
    rw [CenteredCircle.AllN.periodicPosition_zero]
    exact S.leftDistance_ge_one hcaps (e 0)
  obtain ⟨hs, ht, hs₀, hs₁, hnext⟩ := CenteredCircle.AllN.orderedGap_geometry
    (CenteredCircle.AllN.strictMono_periodicPosition hL ha haL he) hfirst
  have hcap := CenteredCircle.AllN.periodicMass_gap_caps hL ha haL he
    (fun i => S.leftDistance_mass_le hcaps (e i))
    (fun i j hij => S.leftDistance_circular_caps hcaps (e i) (e j) (e.injective.ne hij))
  have hsum := periodic_kernel_hasSum hL K a q ha (fun i => (S.mass_pos (e i)).le)
    (fun t ht => (imageMoment_pos hp hp₂ hL ht .a 0).le)
    (fun t ht => imageMoment_samples_summable hp hp₂ hL ht hL .a)
  have hrewrite : (∑ i, q i * imageTail K L (a i)) = S.leftExterior K := by
    unfold AnchoredCircleSource.leftExterior
    exact Equiv.sum_comp e (fun i => S.mass i * imageTail K L (S.leftDistance i))
  rw [hrewrite, hSat] at hsum
  obtain ⟨hh, htail⟩ := imageMoment_strict_sampling hp hp₂ hL .a
  have hr := CenteredCircle.AllN.half_source_rigid K t s (CenteredCircle.AllN.periodicMass q)
    (fun x hx => imageMoment_pos hp hp₂ hL hx .a 0) hs ht hs₀ hs₁ hnext hcap
    (fun x step hx hstep => imageMoment_samples_summable hp hp₂ hL hx hstep .a) hh htail hsum
  intro i
  let j := e.symm i
  have hj := (hr j.val).2.2
  rw [CenteredCircle.AllN.periodicMass_first_period q j] at hj
  simpa [q, j] using hj

private theorem imageSlope_unit_summable {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) : Summable (fun j : ℕ => imageSlope p L ((j : ℝ) + 1)) := by
  obtain ⟨C, hC₀, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  have hnonneg (t : ℝ) (_ : 0 < t) : 0 ≤ imageSlope p L t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (mul_nonneg (imageDensity_pos hp hL hs).le hs.le) (Real.exp_pos _).le
  have hbound (t : ℝ) (ht : 0 < t) : imageSlope p L t ≤ 2 * C / t ^ 3 := by
    calc
      imageSlope p L t ≤ ∫ s : ℝ in Ioi 0, C * (s ^ (2 : ℕ) * Real.exp (-s * t)) := by
        apply integral_mono_ae (imageSlope_integrable hp hL ht)
          ((CenteredCircle.AllN.integrable_power_exponential 2 t ht).const_mul C)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change 0 < s at hs
        calc
          _ ≤ ((C * s) * s) * Real.exp (-s * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC s hs) hs.le)
              (Real.exp_pos _).le
          _ = _ := by ring
      _ = _ := by
        rw [integral_const_mul, CenteredCircle.AllN.integral_power_exponential 2 t ht]
        norm_num
        ring
  simpa only [mul_one, add_comm] using CenteredCircle.AllN.summable_of_cubic_decay
    (imageSlope p L) (2 * C) 1 1 (by positivity) zero_lt_one zero_lt_one hnonneg hbound

theorem imageMoment_unit_tail_sum {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) :
    samplingTail (imageMoment p L .a 0) 0 1 + samplingTail (imageMoment p L .b 0) 0 1 =
      imageSlope p L 1 := by
  have hOne : 0 < (1 : ℝ) := by norm_num
  have ha : Summable (fun j : ℕ => imageMoment p L .a 0 ((j : ℝ) + 1)) := by
    simpa only [mul_one, add_comm] using imageMoment_samples_summable hp hp₂ hL hOne hOne .a
  have hb : Summable (fun j : ℕ => imageMoment p L .b 0 ((j : ℝ) + 1)) := by
    simpa only [mul_one, add_comm] using imageMoment_samples_summable hp hp₂ hL hOne hOne .b
  have hu := imageSlope_unit_summable hp hp₂ hL
  have hpair (j : ℕ) :
      imageMoment p L .a 0 ((j : ℝ) + 1) + imageMoment p L .b 0 ((j : ℝ) + 1) =
        imageSlope p L ((j : ℝ) + 1) - imageSlope p L ((j : ℝ) + 1 + 1) := by
    rw [imageMoment_zero_a hp hL (by positivity), imageMoment_zero_b hp hL (by positivity),
      imageA, imageB]
    ring
  have hu' : Summable (fun j : ℕ => imageSlope p L ((j : ℝ) + 1 + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hu
  have htel := hu.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at htel
  simp only [samplingTail, zero_add, mul_one, one_mul, Nat.cast_add, Nat.cast_one]
  rw [← ha.tsum_add hb]
  simp_rw [hpair]
  rw [hu.tsum_sub hu']
  linarith

/-- Equality of the two anchor masses forces all the original masses equal.
The proof uses the undivided exterior balances and strict packing. -/
theorem _root_.ACS12.Configuration.regular_of_anchor_mass_one {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hn : 2 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (hb : C.source.mass C.source.neighbor = 1) :
    IsEqualMassRegular F := by
  let S := C.source
  let L := S.period
  letI : Nonempty (Fin n) := ⟨S.root⟩
  have hL : 0 < L := S.period_pos
  have hLeft : S.leftExterior (imageMoment p L .a 0) = S.leftExterior (imageA p L) := by
    unfold AnchoredCircleSource.leftExterior
    apply Finset.sum_congr rfl
    intro i _
    rw [imageTail_moment_zero_a hp hL (S.leftDistance_pos i)]
  have hRight : S.rightExterior (imageMoment p L .b 0) = S.rightExterior (imageB p L) := by
    unfold AnchoredCircleSource.rightExterior
    apply Finset.sum_congr rfl
    intro i _
    rw [imageTail_moment_zero_b hp hL (S.rightDistance_pos i)]
  obtain ⟨hA, _⟩ := F.anchored_image_balances hp C
  change S.leftExterior (imageA p L) + S.rightExterior (imageB p L) =
    imageSlope p L 1 + (1 - S.mass S.neighbor) * (imagePotential p L 1 + imageSelf p L) at hA
  rw [← hLeft, ← hRight, hb, sub_self, zero_mul, add_zero] at hA
  have hqL := S.leftExterior_quadrature (imageMoment_quadratureData hp hp₂ hL (by norm_num) .a)
    C.circular_caps
  have hqR := S.rightExterior_quadrature (imageMoment_quadratureData hp hp₂ hL (S.mass_pos _) .b)
    C.circular_caps
  rw [hb] at hqR
  have hsum := imageMoment_unit_tail_sum hp hp₂ hL
  have hSat : S.leftExterior (imageMoment p L .a 0) = samplingTail (imageMoment p L .a 0) 0 1 := by
    linarith
  have hmass := imageMoment_left_saturated S hp hp₂ C.circular_caps hSat
  apply F.equal_mass_regular hn hp.le (F.mass_pos S.root)
  intro i
  have hi := C.mass_eq i
  rw [hmass i] at hi
  simpa only [one_mul] using (div_eq_iff (F.mass_pos S.root).ne').mp hi.symm

end ACS12.GammaMeasure

end GammaPacking
