import ACS12.Mellin
import ACS12.Chord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Positive image densities, reflection, and the two endpoint equations. -/

section PeriodicSourceQuadrature

namespace CenteredCircle.AllN

open Set
open scoped BigOperators

theorem periodic_lift_index_le {ι : Type*} {L : ℝ} {a : ι → ℝ}
    (hL : 0 < L) (ha : ∀ i, 0 < a i) (haL : ∀ i, a i ≤ L)
    {i j : ι} {k l : ℕ}
    (h : a i + k * L ≤ a j + l * L) : k ≤ l := by
  by_contra hn
  have hnat : l + 1 ≤ k := by omega
  have hreal : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
  nlinarith [ha i, haL j]

theorem periodic_lift_injective {ι : Type*} {L : ℝ} {a : ι → ℝ}
    (hL : 0 < L) (ha : ∀ i, 0 < a i) (haL : ∀ i, a i ≤ L)
    (hinj : Function.Injective a) :
    Function.Injective (fun p : ι × ℕ => a p.1 + p.2 * L) := by
  intro p r he
  dsimp only at he
  have hkl := periodic_lift_index_le hL ha haL he.le
  have hlk := periodic_lift_index_le hL ha haL he.ge
  have hnat : p.2 = r.2 := le_antisymm hkl hlk
  have hi : p.1 = r.1 := hinj (by rw [hnat] at he; linarith)
  exact Prod.ext hi hnat

theorem periodic_lift_exclusion {ι : Type*} {L : ℝ} {a q : ι → ℝ}
    (hL : 0 < L) (ha : ∀ i, 0 < a i) (haL : ∀ i, a i ≤ L)
    (hmass : ∀ i, q i ≤ a i)
    (hcaps : ∀ i j, i ≠ j → q i ≤ |a j - a i| ∧ q i ≤ L - |a j - a i|)
    (p r : ι × ℕ) (hpr : a p.1 + p.2 * L < a r.1 + r.2 * L) :
    q p.1 ≤ (a r.1 + r.2 * L) - (a p.1 + p.2 * L) ∧
    q r.1 ≤ (a r.1 + r.2 * L) - (a p.1 + p.2 * L) := by
  have hkl := periodic_lift_index_le hL ha haL hpr.le
  by_cases he : p.1 = r.1
  · have hne : p.2 ≠ r.2 := by intro h; rw [he, h] at hpr; exact lt_irrefl _ hpr
    have hstep : p.2 + 1 ≤ r.2 := by omega
    have hr : (p.2 : ℝ) + 1 ≤ (r.2 : ℝ) := by exact_mod_cast hstep
    have hp : q p.1 ≤ L := (hmass p.1).trans (haL p.1)
    rw [← he]
    constructor <;> nlinarith
  · have hp := hcaps p.1 r.1 he
    have hr := hcaps r.1 p.1 (Ne.symm he)
    rw [abs_sub_comm (a p.1) (a r.1)] at hr
    rcases eq_or_lt_of_le hkl with hk | hk
    · have had : 0 ≤ a r.1 - a p.1 := by rw [hk] at hpr; linarith
      rw [abs_of_nonneg had] at hp hr
      rw [hk]
      constructor <;> linarith
    · have hstep : (p.2 : ℝ) + 1 ≤ (r.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      have habs : a p.1 - a r.1 ≤ |a r.1 - a p.1| := by
        simpa only [neg_sub] using neg_le_abs (a r.1 - a p.1)
      constructor <;> nlinarith [hp.2, hr.2]

theorem periodic_source_quadrature {ι : Type*} [Fintype ι]
    {K : ℝ → ℝ} {L d : ℝ} (hK : QuadratureData K d) (hd : 0 < d) (hL : 0 < L)
    (a q : ι → ℝ) (haL : ∀ i, a i ≤ L) (hdom : ∀ i, d ≤ a i)
    (hinj : Function.Injective a) (hq : ∀ i, 0 ≤ q i) (hmass : ∀ i, q i ≤ a i)
    (hcaps : ∀ i j, i ≠ j → q i ≤ |a j - a i| ∧ q i ≤ L - |a j - a i|) :
    (∑ i, q i * imageTail K L (a i)) ≤ samplingTail K 0 d := by
  classical
  have ha (i : ι) : 0 < a i := lt_of_lt_of_le hd (hdom i)
  have hlift (p : ι × ℕ) : d ≤ a p.1 + p.2 * L :=
    le_trans (hdom p.1) (le_add_of_nonneg_right (by positivity))
  have hsum : Summable (fun p : ι × ℕ => q p.1 * K (a p.1 + p.2 * L)) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hq p.1) (hK.nonneg _ (hlift p)))).mpr
    exact ⟨fun i => (hK.summable _ _ (hdom i) hL).mul_left (q i), (hasSum_fintype _).summable⟩
  have hb := countable_source_quadrature hK hd
    (fun p : ι × ℕ => a p.1 + p.2 * L) (fun p => q p.1) hlift
    (periodic_lift_injective hL ha haL hinj)
    (fun p => le_trans (hmass p.1) (le_add_of_nonneg_right (by positivity)))
    (periodic_lift_exclusion hL ha haL hmass hcaps) hsum
  have he : (∑' p : ι × ℕ, q p.1 * K (a p.1 + p.2 * L)) =
      ∑ i, q i * imageTail K L (a i) := by
    rw [hsum.tsum_prod]
    simp only [tsum_fintype, tsum_mul_left, imageTail]
  rw [he] at hb
  exact hb

end CenteredCircle.AllN

end PeriodicSourceQuadrature

section GammaArgumentCore

namespace ACS12.GammaMeasure
set_option backward.isDefEq.respectTransparency false

noncomputable def gammaArgument (q t : ℝ) : ℂ :=
  (q : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem gammaArgument_re (q t : ℝ) : (gammaArgument q t).re = q := by
  simp [gammaArgument, Complex.mul_re]

noncomputable def gammaNormalizedRatio (q x : ℝ) : ℝ :=
  (‖Complex.Gamma (gammaArgument q x)‖ / ‖Complex.Gamma (gammaArgument q 0)‖) ^ 2 /
    (‖Complex.Gamma (gammaArgument 1 x)‖ / ‖Complex.Gamma (gammaArgument 1 0)‖) ^ 2

theorem norm_gamma_argument_ne {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ‖Complex.Gamma (gammaArgument q x)‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa only [gammaArgument_re] using hq))

end ACS12.GammaMeasure

end GammaArgumentCore

section GammaUnitReflection

namespace ACS12.GammaMeasure

theorem gammaUnit_norm_sq {t : ℝ} (ht : 0 < t) :
    ‖Complex.Gamma (gammaArgument 1 t)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
  let z := (t : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = (Real.sinh (Real.pi * t) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * Complex.I by dsimp [z]; push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hc : 1 - z = star (gammaArgument 1 t) := by
    simp [gammaArgument, z, Complex.conj_I, sub_eq_add_neg]
  have hprod : Complex.Gamma (gammaArgument 1 t) * Complex.Gamma (1 - z) =
      z * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
    rw [show gammaArgument 1 t = z + 1 by simp [gammaArgument, z, add_comm],
      Complex.Gamma_add_one z hz, mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
  have h := (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).ne'
  rw [hc, Complex.star_def, Complex.Gamma_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hsin] at hprod
  have hr : z * ((Real.pi : ℂ) / ((Real.sinh (Real.pi * t) : ℂ) * Complex.I)) =
      ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr h]
  rw [hr] at hprod
  exact Complex.ofReal_injective hprod

end ACS12.GammaMeasure

end GammaUnitReflection

section GammaOrder

namespace ACS12.GammaMeasure

open Set Filter
open scoped Topology BigOperators

theorem norm_gammaArgument_add (q t : ℝ) (j : ℕ) :
    ‖gammaArgument q t + (j : ℂ)‖ ^ 2 = (q + (j : ℝ)) ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [gammaArgument, Complex.mul_re, Complex.mul_im]
  ring

/-- At the endpoint p = 2 the exact image law is linear. -/
theorem imageDensity_two {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    imageDensity 2 L s = s := by
  have hΓ : Real.Gamma 2 = 1 := by norm_num
  have ht : 0 < L * s / (2 * Real.pi) := by positivity
  rw [imageDensity_eq_spectral 2 hL, gammaDensity]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hΓ, mul_one]
  rw [show ((2 / 2 : ℝ) : ℂ) + ((L * s / (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
    gammaArgument 1 (L * s / (2 * Real.pi)) by norm_num [gammaArgument],
    gammaUnit_norm_sq ht,
    show Real.pi * (L * s / (2 * Real.pi)) = L * s / 2 by field_simp [Real.pi_ne_zero]]
  field_simp [hL.ne', Real.pi_ne_zero, (Real.sinh_pos_iff.mpr (by positivity : 0 < L * s / 2)).ne']

theorem norm_GammaSeq {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) :
    ‖Complex.GammaSeq (gammaArgument q t) n‖ =
      ((n : ℝ) ^ q * (n.factorial : ℝ)) /
        ∏ j ∈ Finset.range (n + 1), ‖gammaArgument q t + (j : ℂ)‖ := by
  rw [Complex.GammaSeq, norm_div, norm_mul, norm_prod, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_nonneg (Nat.cast_nonneg n) (by simpa using hq.ne'),
    gammaArgument_re, Complex.norm_natCast]

private theorem gammaSeq_norm_ratio {q : ℝ} (hq : 0 < q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq (gammaArgument q t) n‖ / ‖Complex.GammaSeq (gammaArgument 1 t) n‖ =
      ((n : ℝ) ^ q / (n : ℝ)) *
        ∏ j ∈ Finset.range (n + 1), ‖gammaArgument 1 t + (j : ℂ)‖ /
          ‖gammaArgument q t + (j : ℂ)‖ := by
  have hpos (q : ℝ) (hq : 0 < q) (j : ℕ) : 0 < ‖gammaArgument q t + (j : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp (q : ℝ) (hq : 0 < q) :
      0 < ∏ j ∈ Finset.range (n + 1), ‖gammaArgument q t + (j : ℂ)‖ :=
    Finset.prod_pos fun j _ => hpos q hq j
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [norm_GammaSeq hq, norm_GammaSeq zero_lt_one, Real.rpow_one, Finset.prod_div_distrib]
  field_simp [hf, hn', (hp q hq).ne', (hp 1 zero_lt_one).ne']

private theorem norm_gamma_factor_decreases {q x y : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    ‖gammaArgument 1 y + (j : ℂ)‖ / ‖gammaArgument q y + (j : ℂ)‖ ≤
      ‖gammaArgument 1 x + (j : ℂ)‖ / ‖gammaArgument q x + (j : ℂ)‖ := by
  have hqj : 0 < q + (j : ℝ) := by positivity
  have h1j : 0 < 1 + (j : ℝ) := by positivity
  have hyy : x ^ 2 ≤ y ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : 0 ≤ y + x)]
  have hqq : (q + (j : ℝ)) ^ 2 ≤ (1 + (j : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (by linarith : 0 ≤ 1 + (j : ℝ) + (q + (j : ℝ)))]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [div_pow, norm_gammaArgument_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hqq) (sub_nonneg.mpr hyy)]

private theorem gamma_ratio_antitone {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    AntitoneOn (fun t : ℝ => ‖Complex.Gamma (gammaArgument q t)‖ /
      ‖Complex.Gamma (gammaArgument 1 t)‖) (Ici 0) := by
  have hlim (t : ℝ) :
      Tendsto (fun n => ‖Complex.GammaSeq (gammaArgument q t) n‖ /
        ‖Complex.GammaSeq (gammaArgument 1 t) n‖) atTop
          (𝓝 (‖Complex.Gamma (gammaArgument q t)‖ / ‖Complex.Gamma (gammaArgument 1 t)‖)) :=
    (Complex.GammaSeq_tendsto_Gamma _).norm.div (Complex.GammaSeq_tendsto_Gamma _).norm
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp)))
  intro x hx y _ hxy
  apply le_of_tendsto_of_tendsto (hlim y) (hlim x)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [gammaSeq_norm_ratio hq y (by omega), gammaSeq_norm_ratio hq x (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.prod_le_prod₀ (fun j _ => by positivity)
    (fun j _ => norm_gamma_factor_decreases hq hq1 hx hxy j)

theorem imageDensity_div_eq_ratio {p L s : ℝ} (hp : 0 < p) (hL : 0 < L) (hs : 0 < s) :
    imageDensity p L s / s =
      ((Real.pi / L) ^ (p - 1) * (2 : ℝ) ^ (p - 1) /
        (Real.Gamma p * (Real.pi / L) * 2)) *
      (‖Complex.Gamma (gammaArgument (p / 2) (L * s / (2 * Real.pi)))‖ /
        ‖Complex.Gamma (gammaArgument 1 (L * s / (2 * Real.pi)))‖) ^ 2 := by
  let t := L * s / (2 * Real.pi)
  have hΓ : Real.Gamma 2 = 1 := by norm_num
  have hg : ‖Complex.Gamma (gammaArgument 1 t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp))
  calc
    _ = imageDensity p L s / imageDensity 2 L s := by rw [imageDensity_two hL hs]
    _ = _ := by
      rw [imageDensity_eq_spectral p hL, imageDensity_eq_spectral 2 hL]
      simp only [gammaDensity, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        hΓ, mul_one, show (2 : ℝ) / 2 = 1 by norm_num]
      change ((Real.pi / L) ^ (p - 1) *
          ((2 : ℝ) ^ (p - 1) * ‖Complex.Gamma (gammaArgument (p / 2) t)‖ ^ 2 /
            (Real.pi * Real.Gamma p)) * Real.sinh (L * s / 2)) /
          ((Real.pi / L) * (2 * ‖Complex.Gamma (gammaArgument 1 t)‖ ^ 2 / Real.pi) *
            Real.sinh (L * s / 2)) =
        ((Real.pi / L) ^ (p - 1) * (2 : ℝ) ^ (p - 1) /
          (Real.Gamma p * (Real.pi / L) * 2)) *
          (‖Complex.Gamma (gammaArgument (p / 2) t)‖ /
            ‖Complex.Gamma (gammaArgument 1 t)‖) ^ 2
      rw [div_pow]
      field_simp [Real.pi_ne_zero, hL.ne', (Real.Gamma_pos_of_pos hp).ne', hg,
        (Real.sinh_pos_iff.mpr (by positivity : 0 < L * s / 2)).ne']

/-- The exact density divided by the Laplace variable is antitone up to and
including the endpoint p = 2. -/
theorem imageDensity_div_antitone {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    AntitoneOn (fun s => imageDensity p L s / s) (Ioi 0) := by
  intro x hx y hy hxy
  change imageDensity p L y / y ≤ imageDensity p L x / x
  rw [imageDensity_div_eq_ratio hp hL hy, imageDensity_div_eq_ratio hp hL hx]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity) _ 2
  exact gamma_ratio_antitone (by positivity : 0 < p / 2) (by linarith)
    (by change 0 ≤ L * x / (2 * Real.pi); exact div_nonneg (mul_nonneg hL.le hx.le) (by positivity))
    (by change 0 ≤ L * y / (2 * Real.pi); exact div_nonneg (mul_nonneg hL.le hy.le) (by positivity))
    (by gcongr)

theorem imageDensity_linear_bound {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s > 0, imageDensity p L s ≤ C * s := by
  let A := (Real.pi / L) ^ (p - 1) * (2 : ℝ) ^ (p - 1) /
    (Real.Gamma p * (Real.pi / L) * 2)
  let C := A * (‖Complex.Gamma (gammaArgument (p / 2) 0)‖ /
    ‖Complex.Gamma (gammaArgument 1 0)‖) ^ 2
  refine ⟨C, by dsimp [C, A]; positivity, fun s hs => (div_le_iff₀ hs).mp ?_⟩
  rw [imageDensity_div_eq_ratio hp hL hs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity) _ 2
  have ht : 0 ≤ L * s / (2 * Real.pi) := by positivity
  exact gamma_ratio_antitone (by positivity : 0 < p / 2) (by linarith) (by simp) ht ht

end ACS12.GammaMeasure

end GammaOrder

section GammaTorque

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology

noncomputable def imageSlope (p L t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, imageDensity p L s * s * Real.exp (-s * t)

private theorem weighted_exp_le {s d x : ℝ} (hs : 0 < s) (hd : 0 < d) (hx : 2 * d ≤ x) :
    s * Real.exp (-s * x) ≤ d⁻¹ * Real.exp (-s * d) := by
  have hs' : s ≤ d⁻¹ * Real.exp (s * d) := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hd).mpr (by linarith [Real.add_one_le_exp (s * d)])
  calc
    _ ≤ (d⁻¹ * Real.exp (s * d)) * Real.exp (-s * x) :=
      mul_le_mul_of_nonneg_right hs' (Real.exp_pos _).le
    _ = d⁻¹ * Real.exp (s * d + -s * x) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hd.le)

theorem imageSlope_integrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => imageDensity p L s * s * Real.exp (-s * t)) (Ioi 0) := by
  have hd : 0 < t / 2 := by positivity
  refine ((imagePotential_integrable hp hL hd).const_mul (t / 2)⁻¹).mono' ?_ ?_
  · exact (((continuous_imageDensity hp hL).mul continuous_id).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hw := (imageDensity_pos hp hL hs).le
    change 0 < s at hs
    rw [Real.norm_of_nonneg (by positivity), mul_assoc,
      mul_left_comm ((t / 2)⁻¹) (imageDensity p L s)]
    exact mul_le_mul_of_nonneg_left (weighted_exp_le hs hd (by linarith)) hw

noncomputable def imageSlopeIntegrand (p L t s : ℝ) : ℝ :=
  imageDensity p L s * s *
    ((Real.exp (-s * t) - Real.exp (-s * (L - t))) / (1 - Real.exp (-s * L)))

private theorem hasDerivAt_imageRowIntegrand (p L s x : ℝ) :
    HasDerivAt (fun t => imageRowIntegrand p L t s) (-imageSlopeIntegrand p L x s) x := by
  have h₁ := ((hasDerivAt_id x).const_mul (-s)).exp
  have h₂ := (((hasDerivAt_const x L).sub (hasDerivAt_id x)).const_mul (-s)).exp
  have h := (((h₁.add h₂).div_const (1 - Real.exp (-s * L))).const_mul (imageDensity p L s))
  refine h.congr_deriv ?_
  simp only [imageSlopeIntegrand, Pi.add_apply, Pi.sub_apply, id_eq]
  ring

private theorem norm_imageSlopeIntegrand_le {p L s d x : ℝ} (hp : 0 < p) (hL : 0 < L) (hs : 0 < s)
    (hd : 0 < d) (hx : 2 * d ≤ x) (hx' : 2 * d ≤ L - x) :
    ‖imageSlopeIntegrand p L x s‖ ≤ (2 * d⁻¹) * imageRowIntegrand p L d s := by
  let w := imageDensity p L s
  let B := 1 - Real.exp (-s * L)
  have hw : 0 ≤ w := (imageDensity_pos hp hL hs).le
  have hB : 0 < B := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  change ‖w * s * ((Real.exp (-s * x) - Real.exp (-s * (L - x))) / B)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hw hs.le), abs_div, abs_of_pos hB]
  calc
    _ = (w / B) * (s * |Real.exp (-s * x) - Real.exp (-s * (L - x))|) := by ring
    _ ≤ (w / B) * (s * (Real.exp (-s * x) + Real.exp (-s * (L - x)))) := by
      gcongr
      apply abs_le.mpr
      constructor <;> linarith [Real.exp_pos (-s * x), Real.exp_pos (-s * (L - x))]
    _ = (w / B) * (s * Real.exp (-s * x) + s * Real.exp (-s * (L - x))) := by rw [mul_add]
    _ ≤ (w / B) * (2 * (d⁻¹ * Real.exp (-s * d))) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hw hB.le)
      linarith [weighted_exp_le hs hd hx, weighted_exp_le hs hd hx']
    _ ≤ _ := by
      change _ ≤ 2 * d⁻¹ * (w * ((Real.exp (-s * d) + Real.exp (-s * (L - d))) / B))
      rw [show (w / B) * (2 * (d⁻¹ * Real.exp (-s * d))) =
        2 * d⁻¹ * (w * (Real.exp (-s * d) / B)) by ring]
      gcongr
      exact le_add_of_nonneg_right (Real.exp_pos _).le

private theorem continuous_imageRowIntegrand {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (x : ℝ) :
    AEStronglyMeasurable (imageRowIntegrand p L x) (volume.restrict (Ioi 0)) := by
  unfold imageRowIntegrand
  exact ((continuous_imageDensity hp hL).measurable.mul
    ((by fun_prop : Measurable (fun s : ℝ => Real.exp (-s * x) + Real.exp (-s * (L - x)))).div
      (by fun_prop))).aestronglyMeasurable

private theorem measurable_imageSlopeIntegrand {p L : ℝ} (hp : 0 < p) (hL : 0 < L) (x : ℝ) :
    Measurable (imageSlopeIntegrand p L x) := by
  unfold imageSlopeIntegrand
  exact ((continuous_imageDensity hp hL).measurable.mul measurable_id).mul
    ((by fun_prop : Measurable (fun s : ℝ => Real.exp (-s * x) - Real.exp (-s * (L - x)))).div
      (by fun_prop))

private theorem hasDerivAt_imageRowIntegral {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    HasDerivAt (fun x => ∫ s : ℝ in Ioi 0, imageRowIntegrand p L x s)
      (-(∫ s : ℝ in Ioi 0, imageSlopeIntegrand p L t s)) t := by
  let d := min t (L - t) / 4
  have hd : 0 < d := div_pos (lt_min ht (sub_pos.mpr htL)) (by norm_num)
  have hd₁ : 4 * d ≤ t := by dsimp [d]; linarith [min_le_left t (L - t)]
  have hd₂ : 4 * d ≤ L - t := by dsimp [d]; linarith [min_le_right t (L - t)]
  have hdL : d < L := by linarith
  have hn : Ioo (2 * d) (L - 2 * d) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hbound : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ∀ x ∈ Ioo (2 * d) (L - 2 * d),
      ‖-imageSlopeIntegrand p L x s‖ ≤ (2 * d⁻¹) * imageRowIntegrand p L d s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro x hx
    rw [norm_neg]
    exact norm_imageSlopeIntegrand_le hp hL hs hd hx.1.le (by linarith [hx.2])
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) hn
    (Eventually.of_forall fun x => continuous_imageRowIntegrand hp hL x)
    (imageRowIntegrable hp hL ht htL)
    ((measurable_imageSlopeIntegrand hp hL t).neg.aestronglyMeasurable)
    hbound ((imageRowIntegrable hp hL hd hdL).const_mul (2 * d⁻¹))
    (Eventually.of_forall fun s x _ => hasDerivAt_imageRowIntegrand p L s x)
  simpa only [integral_neg] using h.2

/-- The signed image integral is exactly the physical torque, with the
scale of the original radial derivative. -/
theorem imageSlopeIntegral {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    (∫ s : ℝ in Ioi 0, imageSlopeIntegrand p L t s) =
      p * (Real.pi / L) ^ (p + 1) * circleTorque p L t := by
  have heq : circlePower p L =ᶠ[𝓝 t]
      (fun x => ∫ s : ℝ in Ioi 0, imageRowIntegrand p L x s) := by
    filter_upwards [Ioo_mem_nhds ht htL] with x hx
    exact (imageRowIntegral hp hL hx.1 hx.2).symm
  have h₁ := (hasDerivAt_imageRowIntegral hp hL ht htL).congr_of_eventuallyEq heq
  have h₂ := hasDerivAt_circlePower p hL ht htL
  have h := h₁.unique h₂
  linarith

theorem imageSlopeTail_integrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => imageDensity p L s * s *
      (Real.exp (-s * t) / (1 - Real.exp (-s * L)))) (Ioi 0) := by
  let d := min (t / 2) (L / 2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdL : d < L := (min_le_right _ _).trans_lt (by linarith)
  have hdt : 2 * d ≤ t := by dsimp [d]; linarith [min_le_left (t / 2) (L / 2)]
  refine ((imageRowIntegrable hp hL hd hdL).const_mul d⁻¹).mono' ?_ ?_
  · exact (((continuous_imageDensity hp hL).measurable.mul measurable_id).mul
      ((by fun_prop : Measurable (fun s : ℝ => Real.exp (-s * t))).div
        (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    let w := imageDensity p L s
    let B := 1 - Real.exp (-s * L)
    have hw : 0 ≤ w := (imageDensity_pos hp hL hs).le
    have hB : 0 < B := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    change ‖w * s * (Real.exp (-s * t) / B)‖ ≤ d⁻¹ *
      (w * ((Real.exp (-s * d) + Real.exp (-s * (L - d))) / B))
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ = (w / B) * (s * Real.exp (-s * t)) := by ring
      _ ≤ (w / B) * (d⁻¹ * Real.exp (-s * d)) :=
        mul_le_mul_of_nonneg_left (weighted_exp_le hs hd hdt) (div_nonneg hw hB.le)
      _ = d⁻¹ * (w * (Real.exp (-s * d) / B)) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem imageSlope_samples_hasSum {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    HasSum (fun j : ℕ => imageSlope p L (t + (j : ℝ) * L))
      (∫ s : ℝ in Ioi 0, imageDensity p L s * s *
        (Real.exp (-s * t) / (1 - Real.exp (-s * L)))) := by
  exact hasSum_laplace_samples (fun s => imageDensity p L s * s)
    ((continuous_imageDensity hp hL).measurable.mul measurable_id)
    (fun s hs => mul_nonneg (imageDensity_pos hp hL hs).le hs.le)
    hL (imageSlopeTail_integrable hp hL ht)

theorem imageSlope_pair {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (htL : t < L) :
    CenteredCircle.AllN.imageTail (imageSlope p L) L t -
      CenteredCircle.AllN.imageTail (imageSlope p L) L (L - t) =
        p * (Real.pi / L) ^ (p + 1) * circleTorque p L t := by
  rw [CenteredCircle.AllN.imageTail, CenteredCircle.AllN.imageTail,
    (imageSlope_samples_hasSum hp hL ht).tsum_eq,
    (imageSlope_samples_hasSum hp hL (sub_pos.mpr htL)).tsum_eq,
    ← integral_sub (imageSlopeTail_integrable hp hL ht)
      (imageSlopeTail_integrable hp hL (sub_pos.mpr htL)),
    ← imageSlopeIntegral hp hL ht htL]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  unfold imageSlopeIntegrand
  ring

end ACS12.GammaMeasure

end GammaTorque

section GammaPeano

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open CenteredCircle.AllN

noncomputable def peanoDensity (p L h : ℝ) (kind : CircleKernelKind) (s : ℝ) : ℝ :=
  imageDensity p L s * densityPolynomial kind (h * s)

noncomputable def peanoKernel (p L h : ℝ) (kind : CircleKernelKind) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, peanoDensity p L h kind s * Real.exp (-s * t)

private theorem densityPolynomial_le_id {s : ℝ} (hs : 0 < s) (kind : CircleKernelKind) :
    densityPolynomial kind s ≤ s := by
  have hb : polyB s < s := by
    unfold polyB
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)]
  cases kind
  · exact ((polyA_lt_polyB hs).trans hb).le
  · exact hb.le

private theorem peanoDensity_properties {p L h : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hh : 0 < h) (kind : CircleKernelKind) :
    Measurable (peanoDensity p L h kind) ∧ (∀ s > 0, 0 < peanoDensity p L h kind s) ∧
      ∃ C ≥ 0, ∀ s > 0, peanoDensity p L h kind s ≤ C * s ^ 2 := by
  obtain ⟨C, hC₀, hC⟩ := imageDensity_linear_bound hp hp₂ hL
  refine ⟨?_, fun s hs => mul_pos (imageDensity_pos hp hL hs)
    (densityPolynomial_pos kind (mul_pos hh hs)), C * h, by positivity, ?_⟩
  · exact ((continuous_imageDensity hp hL).mul ((continuous_densityPolynomial kind).comp
      (continuous_const.mul continuous_id))).measurable
  · intro s hs
    calc
      _ ≤ (C * s) * (h * s) := mul_le_mul (hC s hs) (densityPolynomial_le_id (mul_pos hh hs) kind)
        (densityPolynomial_pos kind (mul_pos hh hs)).le ((imageDensity_pos hp hL hs).le.trans (hC s hs))
      _ = _ := by ring

private theorem laplace_peanoDensity {p L h : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hh : 0 < h) (kind : CircleKernelKind) :
    laplaceKernel (densityMeasure (peanoDensity p L h kind)) = peanoKernel p L h kind := by
  obtain ⟨hm, hpos, _⟩ := peanoDensity_properties hp hp₂ hL hh kind
  funext t
  exact laplace_density_integral _ hm (fun s hs => (hpos s hs).le) t

theorem peanoKernel_quadratureData {p L h d : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hh : 0 < h) (hd : 0 < d) (kind : CircleKernelKind) :
    QuadratureData (peanoKernel p L h kind) d := by
  obtain ⟨hm, hpos, C, hC, hbound⟩ := peanoDensity_properties hp hp₂ hL hh kind
  let g := peanoDensity p L h kind
  let μ := densityMeasure g
  have hg₀ (s : ℝ) (hs : 0 < s) : 0 ≤ g s := (hpos s hs).le
  have hae := densityMeasure_positive_support g hm
  letI : NeZero μ := ⟨densityMeasure_ne_zero g hm hpos⟩
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun s : ℝ => Real.exp (-s * t)) μ :=
    integrable_exp_density g C t hm hg₀ hbound ht
  have hsum (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
      Summable (fun j : ℕ => laplaceKernel μ (t + j * s)) :=
    summable_laplace_density g C t s hm hg₀ hbound hC ht hs
  rw [← laplace_peanoDensity hp hp₂ hL hh kind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact integral_nonneg fun s => (Real.exp_pos (-s * t)).le
  · exact fun t s ht hs => hsum t s (hd.trans_le ht) hs
  · exact fun t ht => (strictMonoOn_samplingHead_laplace μ t (hd.trans_le ht) hae hi
      (fun s hs => hsum t s (hd.trans_le ht) hs)).monotoneOn
  · exact fun t ht => (strictAntiOn_samplingTail_laplace μ t (hd.le.trans ht) hae hi hsum).antitoneOn
  · exact (strictAntiOn_samplingTail_laplace μ 0 le_rfl hae hi hsum).antitoneOn.mono
      (fun t ht => hd.trans_le ht)

theorem peanoKernel_a_eq {p L h t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hh : 0 < h) (ht : 0 < t) :
    peanoKernel p L h .a t = imagePotential p L t - imagePotential p L (t + h) -
      h * imageSlope p L (t + h) := by
  have h₁ := imagePotential_integrable hp hL ht
  have h₂ := imagePotential_integrable hp hL (add_pos ht hh)
  have h₃ := imageSlope_integrable hp hL (add_pos ht hh)
  unfold peanoKernel imagePotential imageSlope
  rw [← integral_const_mul, ← integral_sub h₁ h₂]
  refine Eq.trans ?_ (integral_sub (h₁.sub h₂) (h₃.const_mul h))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp [Pi.sub_apply, peanoDensity, densityPolynomial, polyA]
  rw [show -s * (t + h) = -s * t + -(h * s) by ring, Real.exp_add]
  ring

theorem peanoKernel_b_eq {p L h t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hh : 0 < h) (ht : 0 < t) :
    peanoKernel p L h .b t = h * imageSlope p L t -
      (imagePotential p L t - imagePotential p L (t + h)) := by
  have h₁ := imagePotential_integrable hp hL ht
  have h₂ := imagePotential_integrable hp hL (add_pos ht hh)
  have h₃ := imageSlope_integrable hp hL ht
  unfold peanoKernel imagePotential imageSlope
  rw [← integral_const_mul, ← integral_sub h₁ h₂]
  refine Eq.trans ?_ (integral_sub (h₃.const_mul h) (h₁.sub h₂))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp [Pi.sub_apply, peanoDensity, densityPolynomial, polyB]
  rw [show -s * (t + h) = -s * t + -(h * s) by ring, Real.exp_add]
  ring

end ACS12.GammaMeasure

end GammaPeano

section GammaBoundary

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology
open CenteredCircle.AllN (imageTail imageTail_split periodic_angle_sin_pos)

noncomputable def imageTailIntegrand (p L t s : ℝ) : ℝ :=
  imageDensity p L s * (Real.exp (-s * t) / (1 - Real.exp (-s * L)))

theorem imageTailIntegrand_integrable {p L t : ℝ} (hp : 0 < p)
    (hL : 0 < L) (ht : 0 < t) : IntegrableOn (imageTailIntegrand p L t) (Ioi 0) := by
  let d := min t (L / 2)
  have hd : 0 < d := lt_min ht (by positivity)
  have hdL : d < L := (min_le_right _ _).trans_lt (by linarith)
  have hdt : d ≤ t := min_le_left _ _
  refine (imageRowIntegrable hp hL hd hdL).mono' ?_ ?_
  · unfold imageTailIntegrand
    exact ((continuous_imageDensity hp hL).measurable.mul
      ((by fun_prop : Measurable (fun s : ℝ => Real.exp (-s * t))).div
        (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    have hw := (imageDensity_pos hp hL hs).le
    have hden : 0 < 1 - Real.exp (-s * L) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    rw [imageTailIntegrand, Real.norm_of_nonneg (by positivity), imageRowIntegrand]
    apply mul_le_mul_of_nonneg_left _ hw
    apply div_le_div_of_nonneg_right _ hden.le
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem imageTail_integral {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    imageTail (imagePotential p L) L t = ∫ s : ℝ in Ioi 0, imageTailIntegrand p L t s :=
  (hasSum_laplace_samples (imageDensity p L) (continuous_imageDensity hp hL).measurable
    (fun _ hs => (imageDensity_pos hp hL hs).le) hL
    (imageTailIntegrand_integrable hp hL ht)).tsum_eq

private theorem continuousAt_imageTail {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) :
    ContinuousAt (imageTail (imagePotential p L) L) t := by
  have hd : 0 < t / 2 := by positivity
  have ht2 : t / 2 < t := by linarith
  have hpos : ∀ᶠ x : ℝ in 𝓝 t, 0 < x := Ioi_mem_nhds ht
  have hlim : Tendsto (fun x => ∫ s : ℝ in Ioi 0, imageTailIntegrand p L x s) (𝓝 t)
      (𝓝 (∫ s : ℝ in Ioi 0, imageTailIntegrand p L t s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (imageTailIntegrand p L (t / 2))
    · exact Eventually.of_forall fun x => by
        unfold imageTailIntegrand
        exact ((continuous_imageDensity hp hL).measurable.mul
          ((by fun_prop : Measurable (fun s : ℝ => Real.exp (-s * x))).div
            (by fun_prop))).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds ht2] with x hx
      change t / 2 < x at hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change 0 < s at hs
      have hw := (imageDensity_pos hp hL hs).le
      have hden : 0 < 1 - Real.exp (-s * L) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      simp only [imageTailIntegrand, Real.norm_of_nonneg
        (mul_nonneg hw (div_nonneg (Real.exp_pos _).le hden.le))]
      apply mul_le_mul_of_nonneg_left _ hw
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hden.le
    · exact imageTailIntegrand_integrable hp hL hd
    · exact Eventually.of_forall fun s =>
        (by unfold imageTailIntegrand; fun_prop : Continuous
          (fun x => imageTailIntegrand p L x s)).continuousAt.tendsto
  rw [← imageTail_integral hp hL ht] at hlim
  refine hlim.congr' ?_
  exact hpos.mono fun x hx => (imageTail_integral hp hL hx).symm

theorem imageSelf_eq_tail (p L : ℝ) :
    imageSelf p L = 2 * imageTail (imagePotential p L) L L := by
  unfold imageSelf imageTail
  refine congrArg (fun z : ℝ => 2 * z) ?_
  apply tsum_congr
  intro j
  congr 1
  ring

private theorem circlePower_difference_bound {p L t : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    (hL : 0 < L) (ht : 0 < t) (htL : t < L) (hsmall : (Real.pi / L) * t ≤ 1) :
    |t ^ (-p) - circlePower p L t| ≤ (2 * (Real.pi / L) ^ 2) * t ^ (2 - p) := by
  let k := Real.pi / L
  let x := k * t
  have hk : 0 < k := div_pos Real.pi_pos hL
  have hx : 0 < x := mul_pos hk ht
  have hx₁ : x ≤ 1 := hsmall
  have hArg : Real.pi * t / L = x := by dsimp [x, k]; ring
  have hs : 0 < Real.sin x := hArg ▸ periodic_angle_sin_pos hL ht htL
  have hsx : Real.sin x ≤ x := by
    simpa only [abs_of_pos hs, abs_of_pos hx] using (Real.abs_sin_le_abs (x := x))
  have hsin := Real.sin_gt_sub_cube hx
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
  have hhalf : x / 2 ≤ Real.sin x := by
    have h := mul_le_mul_of_nonneg_left hx2 hx.le
    nlinarith
  have hfac : circlePower p L t = t ^ (-p) * (x / Real.sin x) ^ p := by
    unfold circlePower
    rw [hArg, Real.rpow_neg ht.le, Real.div_rpow hx.le hs.le]
    change k ^ p / Real.sin x ^ p = (t ^ p)⁻¹ * ((k * t) ^ p / Real.sin x ^ p)
    rw [Real.mul_rpow hk.le ht.le]
    field_simp [(Real.rpow_pos_of_pos ht p).ne', (Real.rpow_pos_of_pos hs p).ne']
  have hratio : 1 ≤ x / Real.sin x :=
    (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hsx)
  have hpow : 1 ≤ (x / Real.sin x) ^ p := Real.one_le_rpow hratio hp.le
  have hpow' : (x / Real.sin x) ^ p ≤ (x / Real.sin x) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hratio hp₂.le).trans_eq (Real.rpow_two _)
  have hratio₂ : x / Real.sin x ≤ 2 := (div_le_iff₀ hs).mpr (by linarith)
  have hgap : x / Real.sin x - 1 ≤ x ^ 2 / 2 := by
    calc
      _ = (x - Real.sin x) / Real.sin x := by field_simp [hs.ne']
      _ ≤ (x ^ 3 / 4) / Real.sin x := div_le_div_of_nonneg_right (by linarith) hs.le
      _ ≤ (x ^ 3 / 4) / (x / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = _ := by field_simp [hx.ne']; norm_num
  have hgap₂ : (x / Real.sin x) ^ 2 - 1 ≤ 2 * x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr hratio₂), sq_nonneg x]
  have htpos := (Real.rpow_pos_of_pos ht (-p)).le
  have hnonpos : t ^ (-p) - circlePower p L t ≤ 0 := by
    rw [hfac]
    linarith [mul_le_mul_of_nonneg_left hpow htpos]
  rw [abs_of_nonpos hnonpos, neg_sub, hfac]
  calc
    _ = t ^ (-p) * ((x / Real.sin x) ^ p - 1) := by ring
    _ ≤ t ^ (-p) * (2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub_right hpow' 1).trans hgap₂) htpos
    _ = (2 * k ^ 2) * (t ^ (-p) * t ^ (2 : ℕ)) := by dsimp [x]; ring
    _ = _ := by rw [← Real.rpow_two t, ← Real.rpow_add ht, show -p + 2 = 2 - p by ring]

private theorem tendsto_circlePower_difference {p L : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    (hL : 0 < L) :
    Tendsto (fun t : ℝ => t ^ (-p) - circlePower p L t) (𝓝[>] 0) (𝓝 0) := by
  let k := Real.pi / L
  have hk : 0 < k := div_pos Real.pi_pos hL
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < L :=
    (show ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < L from Iio_mem_nhds hL).filter_mono
      nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), k * t ≤ 1 := by
    have hcont : ContinuousAt (fun t : ℝ => k * t) 0 := by fun_prop
    have h := hcont.tendsto
    simp only [mul_zero] at h
    exact ((h.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hx => hx.le).filter_mono
      nhdsWithin_le_nhds
  have hpow : 0 < 2 - p := by linarith
  have h := (Real.continuousAt_rpow_const 0 (2 - p) (Or.inr hpow.le)).tendsto.const_mul (2 * k ^ 2)
  simp only [Real.zero_rpow hpow.ne', mul_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h.mono_left nhdsWithin_le_nhds)
  filter_upwards [hpos, hlt, hsmall] with t ht htL htS
  simpa only [Real.norm_eq_abs] using circlePower_difference_bound hp hp₂ hL ht htL htS

/-- The line-minus-image potential tends to the radial self-image term.
The limit is taken on the positive side of the singular point. -/
theorem tendsto_line_sub_imagePotential_of_lt_two {p L : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    (hL : 0 < L) :
    Tendsto (fun t : ℝ => t ^ (-p) - imagePotential p L t) (𝓝[>] 0) (𝓝 (imageSelf p L)) := by
  have hplus : Tendsto (fun t : ℝ => t + L) (𝓝[>] 0) (𝓝 L) := by
    have h : ContinuousAt (fun t : ℝ => t + L) 0 := by fun_prop
    simpa only [zero_add] using h.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hminus : Tendsto (fun t : ℝ => L - t) (𝓝[>] 0) (𝓝 L) := by
    have h : ContinuousAt (fun t : ℝ => L - t) 0 := by fun_prop
    simpa only [sub_zero] using h.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hTail := (continuousAt_imageTail hp hL hL).tendsto
  have h := ((tendsto_circlePower_difference hp hp₂ hL).add (hTail.comp hplus)).add
    (hTail.comp hminus)
  simp only [zero_add, ← two_mul, ← imageSelf_eq_tail] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < L from Iio_mem_nhds hL).filter_mono
      nhdsWithin_le_nhds] with t ht htL
  have ht₀ : 0 < t := ht
  have htL' : t < L := htL
  have hpair := imagePotential_pair hp hL ht₀ htL'
  rw [imageTail_split _ _ _ (imagePotential_samples_summable hp hL ht₀)] at hpair
  change t ^ (-p) - circlePower p L t + imageTail (imagePotential p L) L (t + L) +
    imageTail (imagePotential p L) L (L - t) = t ^ (-p) - imagePotential p L t
  linarith

theorem tendsto_line_sub_imagePotential {p L : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hL : 0 < L) :
    Tendsto (fun t : ℝ => t ^ (-p) - imagePotential p L t) (𝓝[>] 0) (𝓝 (imageSelf p L)) :=
  tendsto_line_sub_imagePotential_of_lt_two hp (hp₁.trans_lt (by norm_num)) hL

end ACS12.GammaMeasure

end GammaBoundary

section GammaEdgeRows

namespace ACS12.Configuration

open CenteredCircle.AllN
open ACS12.GammaMeasure
open scoped BigOperators

variable {n : ℕ} {p : ℝ} (F : Configuration n p)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))

theorem chart_radial_images (hp : 0 < p) (i : Fin n) :
    C.source.forwardExterior (imagePotential p C.source.period) i +
      C.source.backwardExterior (imagePotential p C.source.period) i =
    F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) +
      C.source.mass i * imageSelf p C.source.period := by
  let S := C.source
  let L := S.period
  let K := imagePotential p L
  have hE : S.forwardExterior K i + S.backwardExterior K i =
      ∑ j, S.mass j *
        (imageTail K L (S.forwardDistance i j) + imageTail K L (S.forwardDistance j i)) := by
    simp only [AnchoredCircleSource.forwardExterior, AnchoredCircleSource.backwardExterior,
      mul_add, Finset.sum_add_distrib, L]
  rw [hE, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), S.forwardDistance_self,
    ← two_mul, ← imageSelf_eq_tail]
  congr 1
  rw [← F.chart_forward_radial_eq C i]
  apply Finset.sum_congr rfl
  intro j hj
  have hij := (Finset.mem_erase.mp hj).1.symm
  rw [S.forwardDistance_flip hij,
    imagePotential_pair hp S.period_pos (S.forwardDistance_pos i j) (S.forwardDistance_lt_period hij)]

theorem chart_torque_images (hp : 0 < p) (i : Fin n) :
    C.source.forwardExterior (imageSlope p C.source.period) i -
      C.source.backwardExterior (imageSlope p C.source.period) i = 0 := by
  let S := C.source
  let L := S.period
  let U := imageSlope p L
  have hE : S.forwardExterior U i - S.backwardExterior U i =
      ∑ j, S.mass j *
        (imageTail U L (S.forwardDistance i j) - imageTail U L (S.forwardDistance j i)) := by
    simp only [AnchoredCircleSource.forwardExterior, AnchoredCircleSource.backwardExterior,
      mul_sub, Finset.sum_sub_distrib, L]
  rw [hE, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), sub_self, mul_zero, add_zero]
  have hRow :
      (∑ j ∈ Finset.univ.erase i, S.mass j *
        (imageTail U L (S.forwardDistance i j) - imageTail U L (S.forwardDistance j i))) =
      p * (Real.pi / L) ^ (p + 1) *
        ∑ j ∈ Finset.univ.erase i, S.mass j * circleTorque p L (S.forwardDistance i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hij := (Finset.mem_erase.mp hj).1.symm
    rw [S.forwardDistance_flip hij,
      imageSlope_pair hp S.period_pos (S.forwardDistance_pos i j) (S.forwardDistance_lt_period hij)]
    ring
  rw [hRow, F.chart_forward_torque_eq_zero C i, mul_zero]

end ACS12.Configuration

end GammaEdgeRows

section GammaEdgeBalances

namespace ACS12.GammaMeasure

open CenteredCircle.AllN
open scoped BigOperators

private theorem peanoTail_a {p L h t : ℝ} (hp : 0 < p) (hL : 0 < L) (hh : 0 < h)
    (ht : 0 < t) :
    imageTail (peanoKernel p L h .a) L t = imageTail (imagePotential p L) L t -
      imageTail (fun x => imagePotential p L (x + h)) L t -
      h * imageTail (fun x => imageSlope p L (x + h)) L t := by
  have hk := imagePotential_samples_summable hp hL ht
  have hk' : Summable (fun j : ℕ => imagePotential p L (t + (j : ℝ) * L + h)) := by
    simpa only [add_right_comm] using imagePotential_samples_summable hp hL (add_pos ht hh)
  have hu' : Summable (fun j : ℕ => imageSlope p L (t + (j : ℝ) * L + h)) := by
    simpa only [add_right_comm] using (imageSlope_samples_hasSum hp hL (add_pos ht hh)).summable
  have hEq (j : ℕ) : peanoKernel p L h .a (t + (j : ℝ) * L) =
      imagePotential p L (t + (j : ℝ) * L) - imagePotential p L (t + (j : ℝ) * L + h) -
        h * imageSlope p L (t + (j : ℝ) * L + h) :=
    peanoKernel_a_eq hp hL hh (by positivity)
  unfold imageTail
  simp_rw [hEq]
  exact (((hk.sub hk').tsum_sub (hu'.mul_left h)).trans (by rw [hk.tsum_sub hk', tsum_mul_left]))

private theorem peanoTail_b {p L h t : ℝ} (hp : 0 < p) (hL : 0 < L) (hh : 0 < h)
    (ht : 0 < t) :
    imageTail (peanoKernel p L h .b) L t = h * imageTail (imageSlope p L) L t -
      (imageTail (imagePotential p L) L t - imageTail (fun x => imagePotential p L (x + h)) L t) := by
  have hk := imagePotential_samples_summable hp hL ht
  have hk' : Summable (fun j : ℕ => imagePotential p L (t + (j : ℝ) * L + h)) := by
    simpa only [add_right_comm] using imagePotential_samples_summable hp hL (add_pos ht hh)
  have hu := (imageSlope_samples_hasSum hp hL ht).summable
  have hEq (j : ℕ) : peanoKernel p L h .b (t + (j : ℝ) * L) =
      h * imageSlope p L (t + (j : ℝ) * L) -
        (imagePotential p L (t + (j : ℝ) * L) - imagePotential p L (t + (j : ℝ) * L + h)) :=
    peanoKernel_b_eq hp hL hh (by positivity)
  unfold imageTail
  simp_rw [hEq]
  exact ((hu.mul_left h).tsum_sub (hk.sub hk')).trans (by rw [hk.tsum_sub hk', tsum_mul_left])

private theorem weightedPeanoTail_a {ι : Type*} [Fintype ι] {p L h : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hh : 0 < h) (q d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (∑ i, q i * imageTail (peanoKernel p L h .a) L (d i)) =
      (∑ i, q i * imageTail (imagePotential p L) L (d i)) -
      (∑ i, q i * imageTail (fun x => imagePotential p L (x + h)) L (d i)) -
      h * (∑ i, q i * imageTail (fun x => imageSlope p L (x + h)) L (d i)) := by
  simp_rw [peanoTail_a hp hL hh (hd _), mul_sub, Finset.sum_sub_distrib, mul_left_comm (q _) h,
    Finset.mul_sum]

private theorem weightedPeanoTail_b {ι : Type*} [Fintype ι] {p L h : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hh : 0 < h) (q d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (∑ i, q i * imageTail (peanoKernel p L h .b) L (d i)) =
      h * (∑ i, q i * imageTail (imageSlope p L) L (d i)) -
      ((∑ i, q i * imageTail (imagePotential p L) L (d i)) -
      (∑ i, q i * imageTail (fun x => imagePotential p L (x + h)) L (d i))) := by
  simp_rw [peanoTail_b hp hL hh (hd _), mul_sub, Finset.sum_sub_distrib, mul_left_comm (q _) h,
    Finset.mul_sum]

theorem _root_.ACS12.Configuration.consecutive_image_balances {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hp : 0 < p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    {i j : Fin n} (hij : C.source.coordinate i < C.source.coordinate j)
    (hEmpty : ∀ k, ¬(C.source.coordinate i < C.source.coordinate k ∧
      C.source.coordinate k < C.source.coordinate j)) :
    let S := C.source
    let L := S.period
    let h := S.forwardDistance i j
    let D := imagePotential p L h + imageSelf p L
    (S.backwardExterior (peanoKernel p L h .a) i + S.forwardExterior (peanoKernel p L h .b) j =
      S.mass i * h * imageSlope p L h + (S.mass i - S.mass j) * D) ∧
    (S.backwardExterior (peanoKernel p L h .b) i + S.forwardExterior (peanoKernel p L h .a) j =
      S.mass j * h * imageSlope p L h + (S.mass j - S.mass i) * D) := by
  let S := C.source
  let L := S.period
  let h := S.forwardDistance i j
  let K := imagePotential p L
  let U := imageSlope p L
  have hL : 0 < L := S.period_pos
  have hh : 0 < h := S.forwardDistance_pos i j
  have hK := imagePotential_samples_summable hp hL hh
  have hU := (imageSlope_samples_hasSum hp hL hh).summable
  have hri := F.chart_radial_images C hp i
  have hrj := F.chart_radial_images C hp j
  have hti := F.chart_torque_images C hp i
  have htj := F.chart_torque_images C hp j
  rw [S.forwardExterior_edge K hij hEmpty hK] at hri
  rw [S.backwardExterior_edge K hij hEmpty hK] at hrj
  rw [S.forwardExterior_edge U hij hEmpty hU] at hti
  rw [S.backwardExterior_edge U hij hEmpty hU] at htj
  have hLA := weightedPeanoTail_a hp hL hh S.mass (fun k => S.forwardDistance k i)
    (fun k => S.forwardDistance_pos k i)
  have hLB := weightedPeanoTail_b hp hL hh S.mass (fun k => S.forwardDistance k i)
    (fun k => S.forwardDistance_pos k i)
  have hRA := weightedPeanoTail_a hp hL hh S.mass (S.forwardDistance j)
    (S.forwardDistance_pos j)
  have hRB := weightedPeanoTail_b hp hL hh S.mass (S.forwardDistance j)
    (S.forwardDistance_pos j)
  dsimp only
  unfold AnchoredCircleSource.backwardExterior AnchoredCircleSource.forwardExterior at *
  rw [hLA, hLB, hRA, hRB]
  constructor <;> nlinarith

end ACS12.GammaMeasure

end GammaEdgeBalances

section ChartHeadPacking

namespace CenteredCircle.AllN

open Set Filter
open scoped BigOperators

theorem countable_source_head_bound {ι : Type*} [Countable ι]
    {K : ℝ → ℝ} {d : ℝ} (hK : QuadratureData K d)
    (t q : ι → ℝ) (hdom : ∀ i, d ≤ t i) (hinj : Function.Injective t)
    (hpairs : ∀ i j, t i < t j → q i ≤ t j - t i ∧ q j ≤ t j - t i)
    (hsum : Summable (fun i => q i * K (t i))) (i : ι) {s : ℝ} (hs : 0 < s)
    (hfirst : ∀ j, t i ≤ t j) (hqi : q i ≤ s) :
    (∑' j, q j * K (t j)) ≤ samplingHead K (t i) s := by
  classical
  apply le_of_tendsto hsum.hasSum
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with W hW
  exact finite_source_head_bound hK t q W (fun j _ => hdom j) hinj.injOn
    (fun j _ k _ => hpairs j k) i (hW (Finset.mem_singleton_self _)) s hs
    (fun j _ => hfirst j) hqi

theorem periodic_source_head_bound {ι : Type*} [Fintype ι]
    {K : ℝ → ℝ} {L d : ℝ} (hK : QuadratureData K d) (hd : 0 < d) (hL : 0 < L)
    (a q : ι → ℝ) (haL : ∀ i, a i ≤ L) (hdom : ∀ i, d ≤ a i)
    (hinj : Function.Injective a) (hq : ∀ i, 0 ≤ q i) (hmass : ∀ i, q i ≤ a i)
    (hcaps : ∀ i j, i ≠ j → q i ≤ |a j - a i| ∧ q i ≤ L - |a j - a i|)
    (i : ι) {s : ℝ} (hs : 0 < s) (hfirst : ∀ j, a i ≤ a j) (hqi : q i ≤ s) :
    (∑ j, q j * imageTail K L (a j)) ≤ samplingHead K (a i) s := by
  classical
  let t (p : ι × ℕ) := a p.1 + p.2 * L
  have ha (j : ι) : 0 < a j := hd.trans_le (hdom j)
  have ht (p : ι × ℕ) : d ≤ t p :=
    le_trans (hdom p.1) (le_add_of_nonneg_right (by positivity))
  have hsum : Summable (fun p : ι × ℕ => q p.1 * K (t p)) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hq p.1) (hK.nonneg _ (ht p)))).mpr
    exact ⟨fun j => (hK.summable _ _ (hdom j) hL).mul_left (q j), (hasSum_fintype _).summable⟩
  have hmin (p : ι × ℕ) : t (i, 0) ≤ t p := by
    simp only [t, Nat.cast_zero, zero_mul, add_zero]
    exact (hfirst p.1).trans (le_add_of_nonneg_right (by positivity))
  have hb := countable_source_head_bound hK t (fun p : ι × ℕ => q p.1) ht
    (periodic_lift_injective hL ha haL hinj)
    (periodic_lift_exclusion hL ha haL hmass hcaps) hsum (i, 0) hs hmin hqi
  have he : (∑' p : ι × ℕ, q p.1 * K (t p)) = ∑ j, q j * imageTail K L (a j) := by
    rw [hsum.tsum_prod]
    simp only [t, tsum_fintype, tsum_mul_left, imageTail]
  simpa only [he, t, Nat.cast_zero, zero_mul, add_zero] using hb

end CenteredCircle.AllN

end ChartHeadPacking

section ChartPackedArc

namespace CenteredCircle.AllN.AnchoredCircleSource

variable {ι : Type*} [DecidableEq ι] (S : AnchoredCircleSource ι)

private theorem forwardDistance_circular_caps (hcaps : S.HasCircularMassCaps)
    (i j k : ι) (hjk : j ≠ k) :
    S.mass j ≤ |S.forwardDistance i k - S.forwardDistance i j| ∧
      S.mass j ≤ S.period - |S.forwardDistance i k - S.forwardDistance i j| := by
  by_cases hji : j = i
  · subst j
    rw [S.forwardDistance_self, abs_of_nonpos (sub_nonpos.mpr (S.forwardDistance_le_period i k)),
      neg_sub, ← S.forwardDistance_flip hjk]
    exact ⟨(S.forwardDistance_caps hcaps hjk.symm).2,
      by rw [S.forwardDistance_flip hjk]; simpa using (S.forwardDistance_caps hcaps hjk).1⟩
  by_cases hki : k = i
  · subst k
    rw [S.forwardDistance_self, abs_of_nonneg (sub_nonneg.mpr (S.forwardDistance_le_period i j)),
      ← S.forwardDistance_flip hjk.symm]
    exact ⟨(S.forwardDistance_caps hcaps hjk).1,
      by rw [S.forwardDistance_flip hjk.symm]; simpa using (S.forwardDistance_caps hcaps hjk.symm).2⟩
  simp only [forwardDistance, if_neg (Ne.symm hji), if_neg (Ne.symm hki)]
  rcases clockwiseArc_difference_abs (r := S.coordinate i) (S.coordinate_nonneg j)
      (S.coordinate_lt_period j) (S.coordinate_nonneg k) (S.coordinate_lt_period k) with h | h
  · rw [h]
    exact hcaps j k hjk
  · rw [h]
    obtain ⟨h₁, h₂⟩ := hcaps j k hjk
    exact ⟨h₂, by linarith⟩

private theorem backwardDistance_circular_caps (hcaps : S.HasCircularMassCaps)
    (i j k : ι) (hjk : j ≠ k) :
    S.mass j ≤ |S.forwardDistance k i - S.forwardDistance j i| ∧
      S.mass j ≤ S.period - |S.forwardDistance k i - S.forwardDistance j i| := by
  by_cases hji : j = i
  · subst j
    rw [S.forwardDistance_self, abs_of_nonpos (sub_nonpos.mpr (S.forwardDistance_le_period k i)),
      neg_sub, S.forwardDistance_flip hjk, sub_sub_cancel]
    exact ⟨(S.forwardDistance_caps hcaps hjk).1,
      by rw [← S.forwardDistance_flip hjk]; exact (S.forwardDistance_caps hcaps hjk.symm).2⟩
  by_cases hki : k = i
  · subst k
    rw [S.forwardDistance_self, abs_of_nonneg (sub_nonneg.mpr (S.forwardDistance_le_period j i)),
      S.forwardDistance_flip hjk.symm, sub_sub_cancel]
    exact ⟨(S.forwardDistance_caps hcaps hjk.symm).2,
      by rw [← S.forwardDistance_flip hjk.symm]; exact (S.forwardDistance_caps hcaps hjk).1⟩
  rw [S.forwardDistance_flip (Ne.symm hki), S.forwardDistance_flip (Ne.symm hji),
    show S.period - S.forwardDistance i k - (S.period - S.forwardDistance i j) =
      -(S.forwardDistance i k - S.forwardDistance i j) by ring, abs_neg]
  exact S.forwardDistance_circular_caps hcaps i j k hjk

private theorem mass_le_period [Nontrivial ι] (hcaps : S.HasCircularMassCaps) (j : ι) :
    S.mass j ≤ S.period := by
  obtain ⟨i, hi⟩ := exists_ne j
  exact ((S.forwardDistance_caps hcaps hi.symm).1).trans (S.forwardDistance_le_period j i)

private theorem mass_le_forwardDistance [Nontrivial ι] (hcaps : S.HasCircularMassCaps) (i j : ι) :
    S.mass j ≤ S.forwardDistance i j := by
  by_cases h : i = j
  · rw [h, S.forwardDistance_self]
    exact S.mass_le_period hcaps j
  · exact (S.forwardDistance_caps hcaps h).2

private theorem mass_le_backwardDistance [Nontrivial ι] (hcaps : S.HasCircularMassCaps) (i j : ι) :
    S.mass j ≤ S.forwardDistance j i := by
  by_cases h : j = i
  · rw [h, S.forwardDistance_self]
    exact S.mass_le_period hcaps i
  · exact (S.forwardDistance_caps hcaps h).1

variable [Fintype ι] [Nontrivial ι]

theorem forwardExterior_le_head (hcaps : S.HasCircularMassCaps) {K : ℝ → ℝ}
    {d s : ℝ} (hd : 0 < d) (hK : QuadratureData K d) (i j : ι)
    (hfirst : ∀ k, S.forwardDistance i j ≤ S.forwardDistance i k)
    (hdj : d ≤ S.forwardDistance i j) (hs : 0 < s) (hms : S.mass j ≤ s) :
    S.forwardExterior K i ≤ samplingHead K (S.forwardDistance i j) s := by
  have hcap := S.forwardDistance_circular_caps hcaps i
  have hinj : Function.Injective (S.forwardDistance i) := by
    intro k l he
    by_contra hne
    have h := (hcap k l hne).1
    rw [he, sub_self, abs_zero] at h
    exact (S.mass_pos k).not_ge h
  exact periodic_source_head_bound hK hd S.period_pos (S.forwardDistance i) S.mass
    (S.forwardDistance_le_period i) (fun k => hdj.trans (hfirst k)) hinj
    (fun k => (S.mass_pos k).le) (S.mass_le_forwardDistance hcaps i) hcap j hs hfirst hms

theorem backwardExterior_le_head (hcaps : S.HasCircularMassCaps) {K : ℝ → ℝ}
    {d s : ℝ} (hd : 0 < d) (hK : QuadratureData K d) (i j : ι)
    (hfirst : ∀ k, S.forwardDistance j i ≤ S.forwardDistance k i)
    (hdj : d ≤ S.forwardDistance j i) (hs : 0 < s) (hms : S.mass j ≤ s) :
    S.backwardExterior K i ≤ samplingHead K (S.forwardDistance j i) s := by
  have hcap := S.backwardDistance_circular_caps hcaps i
  have hinj : Function.Injective (fun k => S.forwardDistance k i) := by
    intro k l he
    change S.forwardDistance k i = S.forwardDistance l i at he
    by_contra hne
    have h := (hcap k l hne).1
    rw [he, sub_self, abs_zero] at h
    exact (S.mass_pos k).not_ge h
  exact periodic_source_head_bound hK hd S.period_pos (fun k => S.forwardDistance k i) S.mass
    (fun k => S.forwardDistance_le_period k i) (fun k => hdj.trans (hfirst k)) hinj
    (fun k => (S.mass_pos k).le) (S.mass_le_backwardDistance hcaps i) hcap j hs hfirst hms

theorem backwardExterior_le_tail (hcaps : S.HasCircularMassCaps) {K : ℝ → ℝ}
    (i : ι) (hK : QuadratureData K (S.mass i)) :
    S.backwardExterior K i ≤ samplingTail K 0 (S.mass i) := by
  have hcap := S.backwardDistance_circular_caps hcaps i
  have hinj : Function.Injective (fun k => S.forwardDistance k i) := by
    intro k l he
    change S.forwardDistance k i = S.forwardDistance l i at he
    by_contra hne
    have h := (hcap k l hne).1
    rw [he, sub_self, abs_zero] at h
    exact (S.mass_pos k).not_ge h
  have hdom (k : ι) : S.mass i ≤ S.forwardDistance k i := by
    by_cases h : k = i
    · rw [h, S.forwardDistance_self]
      exact S.mass_le_period hcaps i
    · exact (S.forwardDistance_caps hcaps h).2
  exact periodic_source_quadrature hK (S.mass_pos i) S.period_pos (fun k => S.forwardDistance k i)
    S.mass (fun k => S.forwardDistance_le_period k i) hdom hinj (fun k => (S.mass_pos k).le)
    (S.mass_le_backwardDistance hcaps i) hcap

end CenteredCircle.AllN.AnchoredCircleSource

end ChartPackedArc

section MiddleSource

namespace ACS12

open CenteredCircle.AllN Set
open GammaMeasure
open scoped BigOperators

theorem shift_quadratureData {K : ℝ → ℝ} {u d : ℝ} (hK : QuadratureData K u)
    (hd : 0 < d) : QuadratureData (fun t => K (t + u)) d := by
  have he (t s : ℝ) : samplingHead (fun t => K (t + u)) t s = samplingHead K (t + u) s := by
    unfold samplingHead
    exact congrArg (s * ·) (tsum_congr fun j => congrArg K (by ring))
  have ht (t s : ℝ) : samplingTail (fun t => K (t + u)) t s = samplingTail K (t + u) s := by
    unfold samplingTail
    exact congrArg (s * ·) (tsum_congr fun j => congrArg K (by ring))
  refine ⟨fun x hx => hK.nonneg _ (by linarith), ?_, ?_, ?_, ?_⟩
  · intro x s hx hs
    simpa only [add_right_comm] using hK.summable (x + u) s (by linarith) hs
  · intro x hx v hv w hw hvw
    rw [he, he]
    exact hK.head_mono (x + u) (by linarith) hv hw hvw
  · intro x hx v hv w hw hvw
    rw [ht, ht]
    exact hK.tail_anti (x + u) (by linarith) hv hw hvw
  · intro v hv w hw hvw
    rw [ht, ht, zero_add]
    exact hK.tail_anti u le_rfl (hd.trans_le hv) (hd.trans_le hw) hvw

private theorem backwardNeighbor_le_unit {ι : Type*} [DecidableEq ι] [Fintype ι] [Nontrivial ι]
    (S : AnchoredCircleSource ι) (hcaps : S.HasCircularMassCaps) {K : ℝ → ℝ}
    (hK : QuadratureData K 1) :
    S.backwardExterior K S.neighbor ≤ samplingTail K 0 1 := by
  have hNext := S.root_neighbor_next
  have hOne : S.forwardDistance S.root S.neighbor = 1 := by
    rw [S.forwardDistance_eq_sub hNext.1, S.coordinate_neighbor, S.coordinate_root, sub_zero]
  rw [samplingTail_eq_shift, zero_add]
  have h := S.backwardExterior_le_head hcaps (s := 1) (by norm_num) hK S.neighbor S.root
    (hNext.backward_le S) hOne.ge (by norm_num) (by rw [S.mass_root])
  simpa only [hOne] using h

/-- Necessary inequality for the two gaps following a normalized adjacent pair. -/
theorem Configuration.adjacent_source_necessary {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hn : 2 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) {j k : Fin n}
    (hj : C.source.IsNext C.source.neighbor j) (hk : C.source.IsNext j k) :
    let S := C.source
    let L := S.period
    let u := S.forwardDistance S.neighbor j
    let v := S.forwardDistance j k
    let b := S.mass S.neighbor
    let m := S.mass j
    let r := S.mass k
    let D := imagePotential p L u + imageSelf p L
    0 ≤ samplingTail (peanoKernel p L u .b) 0 1 + b * D -
      m * (u * imageSlope p L u + D) + samplingHead (peanoKernel p L u .a) v r := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let S := C.source
  let L := S.period
  let u := S.forwardDistance S.neighbor j
  let v := S.forwardDistance j k
  have hu : 0 < u := S.forwardDistance_pos _ _
  have hv : 0 < v := S.forwardDistance_pos _ _
  have hL : 0 < L := S.period_pos
  have hLeft := backwardNeighbor_le_unit S C.circular_caps
    (peanoKernel_quadratureData hp hp₂ hL hu (by norm_num : 0 < (1 : ℝ)) .b)
  have hRight := S.forwardExterior_le_head C.circular_caps hv
    (peanoKernel_quadratureData hp hp₂ hL hu hv .a) j k (hk.forward_le S)
    le_rfl (S.mass_pos k) le_rfl
  have hRow := (F.consecutive_image_balances hp C hj.1 hj.2).2
  dsimp only at hRow ⊢
  linarith

end ACS12

end MiddleSource
