import ACS12.Balance
import ACS12.Adjacent
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

/-! A bound for the adjacent mass, shared by the fixed-step and pressure arguments. -/

section OuterGap

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity lineDensity_exp_integral)

theorem scaledExpTail_gap_le {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hu₁ : u ≤ 1) :
    scaledExpTail s u - scaledExpTail s 1 ≤ (1 - u) * BoseShape.C (s * u) := by
  let f (r : ℝ) := scaledExpTail s r + r * BoseShape.C (s * u)
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt f (BoseShape.C (s * u) - BoseShape.C (s * r)) r := by
    refine ((scaledExpTail_derivative hs hr).add ((hasDerivAt_id r).mul_const (BoseShape.C (s * u)))).congr_deriv ?_
    simp only [one_mul]
    ring
  have hm : MonotoneOn f (Icc u 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro r hr
      exact (hd r (hu.trans_le hr.1)).continuousAt.continuousWithinAt
    · intro r hr
      have hr' : r ∈ Icc u 1 := interior_subset hr
      exact (hd r (hu.trans_le hr'.1)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Icc u 1 := interior_subset hr
      have hr₀ := hu.trans_le hr'.1
      rw [(hd r hr₀).deriv]
      exact sub_nonneg.mpr (BoseShape.C_antitone (mul_pos hs hu) (mul_pos hs hr₀)
        (mul_le_mul_of_nonneg_left hr'.1 hs.le))
  have h := hm ⟨le_rfl, hu₁⟩ ⟨hu₁, le_rfl⟩ hu₁
  dsimp only [f] at h
  linarith

@[simp] theorem lawMoment_zero_radial {p L t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    lawMoment p L 0 0 t = t ^ (-p) := by
  simpa only [lawMoment, lawDensity, sub_zero, one_mul, zero_mul, add_zero, pow_zero, mul_one] using
    lineDensity_exp_integral hp ht

@[simp] theorem lawMoment_zero_slope {p L t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    lawMoment p L 0 1 t = p * t ^ (-(p + 1)) := by
  simp only [lawMoment, lawDensity, sub_zero, one_mul, zero_mul, add_zero, pow_one]
  have hP (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      lineDensity p s * s * Real.exp (-s * t) =
        p * (lineDensity (p + 1) s * Real.exp (-s * t)) := by
    have hs₀ : 0 < s := hs
    have hG := (Real.Gamma_pos_of_pos hp).ne'
    have hPow : s ^ (p - 1) * s = s ^ p := by
      rw [Real.rpow_sub_one hs₀.ne', div_mul_cancel₀ _ hs₀.ne']
    have hR : lineDensity p s * s = p * lineDensity (p + 1) s := by
      unfold lineDensity
      rw [show (s ^ (p - 1) / Real.Gamma p) * s = (s ^ (p - 1) * s) / Real.Gamma p by ring,
        hPow, add_sub_cancel_right, Real.Gamma_add_one hp.ne']
      field_simp [hp.ne', hG]
    rw [hR]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hP, integral_const_mul,
    lineDensity_exp_integral (by positivity : 0 < p + 1) ht]

end ACS12.GammaMeasure

end OuterGap

section PurePeano

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set
open GammaDeficit (lineDensity)

noncomputable def purePeanoA (p u x : ℝ) : ℝ :=
  x ^ (-p) - (x + u) ^ (-p) - u * p * (x + u) ^ (-(p + 1))

noncomputable def purePeanoB (p u x : ℝ) : ℝ :=
  u * p * x ^ (-(p + 1)) - x ^ (-p) + (x + u) ^ (-p)

theorem lawPeanoKernel_zero {p L u x : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hu : 0 < u) (hx : 0 < x) :
    lawPeanoKernel p L 0 u .a x = purePeanoA p u x ∧
      lawPeanoKernel p L 0 u .b x = purePeanoB p u x := by
  let w := lineDensity p
  let A (s : ℝ) := w s * Real.exp (-s * x)
  let B (s : ℝ) := w s * s * Real.exp (-s * x)
  let C (s : ℝ) := w s * Real.exp (-s * (x + u))
  let D (s : ℝ) := w s * s * Real.exp (-s * (x + u))
  have hp₀ := zero_lt_one.trans_le hp
  have hθ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hx' := add_pos hx hu
  have hI (t : ℝ) (ht : 0 < t) :
      IntegrableOn (fun s => w s * Real.exp (-s * t)) (Ioi 0) ∧
        IntegrableOn (fun s => w s * s * Real.exp (-s * t)) (Ioi 0) := by
    constructor
    · simpa only [w, lawDensity, sub_zero, one_mul, zero_mul, add_zero, pow_zero, mul_one] using
        lawMoment_integrable hp hp₂ hL hθ ht 0
    · simpa only [w, lawDensity, sub_zero, one_mul, zero_mul, add_zero, pow_one] using
        lawMoment_integrable hp hp₂ hL hθ ht 1
  have hRad (t : ℝ) (ht : 0 < t) : (∫ s : ℝ in Ioi 0, w s * Real.exp (-s * t)) = t ^ (-p) := by
    simpa only [w, lawMoment, lawDensity, sub_zero, one_mul, zero_mul, add_zero, pow_zero, mul_one] using
      lawMoment_zero_radial (L := L) hp₀ ht
  have hSlope (t : ℝ) (ht : 0 < t) :
      (∫ s : ℝ in Ioi 0, w s * s * Real.exp (-s * t)) = p * t ^ (-(p + 1)) := by
    simpa only [w, lawMoment, lawDensity, sub_zero, one_mul, zero_mul, add_zero, pow_one] using
      lawMoment_zero_slope (L := L) hp₀ ht
  have hA : IntegrableOn A (Ioi 0) := (hI x hx).1
  have hB : IntegrableOn B (Ioi 0) := (hI x hx).2
  have hC : IntegrableOn C (Ioi 0) := (hI (x + u) hx').1
  have hD : IntegrableOn D (Ioi 0) := (hI (x + u) hx').2
  have hExp (s : ℝ) : Real.exp (-s * (x + u)) = Real.exp (-(u * s)) * Real.exp (-s * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · have hEq (s : ℝ) : lawPeanoDensity p L 0 u .a s * Real.exp (-s * x) =
        A s - C s - u * D s := by
      simp only [A, C, D, w, lawPeanoDensity, lawDensity, sub_zero, one_mul, zero_mul, add_zero,
        densityPolynomial, polyA, hExp]
      ring
    have hAC : IntegrableOn (fun s => A s - C s) (Ioi 0) := hA.sub hC
    rw [lawPeanoKernel, signedLaplace, setIntegral_congr_fun measurableSet_Ioi (fun s _ => hEq s),
      integral_sub hAC (hD.const_mul u), integral_sub hA hC, integral_const_mul]
    change (∫ s : ℝ in Ioi 0, w s * Real.exp (-s * x)) -
      (∫ s : ℝ in Ioi 0, w s * Real.exp (-s * (x + u))) -
      u * (∫ s : ℝ in Ioi 0, w s * s * Real.exp (-s * (x + u))) = _
    rw [hRad x hx, hRad (x + u) hx', hSlope (x + u) hx', purePeanoA]
    ring
  · have hEq (s : ℝ) : lawPeanoDensity p L 0 u .b s * Real.exp (-s * x) =
        u * B s - A s + C s := by
      simp only [A, B, C, w, lawPeanoDensity, lawDensity, sub_zero, one_mul, zero_mul, add_zero,
        densityPolynomial, polyB, hExp]
      ring
    have hBA : IntegrableOn (fun s => u * B s - A s) (Ioi 0) := (hB.const_mul u).sub hA
    rw [lawPeanoKernel, signedLaplace, setIntegral_congr_fun measurableSet_Ioi (fun s _ => hEq s),
      integral_add hBA hC, integral_sub (hB.const_mul u) hA, integral_const_mul]
    change u * (∫ s : ℝ in Ioi 0, w s * s * Real.exp (-s * x)) -
      (∫ s : ℝ in Ioi 0, w s * Real.exp (-s * x)) +
      (∫ s : ℝ in Ioi 0, w s * Real.exp (-s * (x + u))) = _
    rw [hRad x hx, hRad (x + u) hx', hSlope x hx, purePeanoB]
    ring

end ACS12.GammaMeasure

end PurePeano

section PressureCut

namespace ACS12.Pressure

open CenteredCircle.AllN Set

noncomputable def periodicDen (L s : ℝ) : ℝ := 1 - Real.exp (-s * L)

theorem periodicDen_pos {L s : ℝ} (hL : 0 < L) (hs : 0 < s) : 0 < periodicDen L s :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hL))

noncomputable def rayWeight {n : ℕ} (L : ℝ) (m d : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ j, m j * (Real.exp (-s * d j) / periodicDen L s)

theorem shifted_ray_eq {n : ℕ} (L : ℝ) (m d : Fin n → ℝ) (s : ℝ) :
    Real.exp (-s) * rayWeight L m d s = rayWeight L m (fun i => d i + 1) s := by
  unfold rayWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,Real.exp_add,mul_one]
  ring

noncomputable def leftRay {n : ℕ} (S : AnchoredCircleSource (Fin n)) (i : Fin n) (s : ℝ) : ℝ :=
  rayWeight S.period S.mass (fun j => S.forwardDistance j i) s

noncomputable def rightRay {n : ℕ} (S : AnchoredCircleSource (Fin n)) (i : Fin n) (s : ℝ) : ℝ :=
  rayWeight S.period S.mass (S.forwardDistance i) s

theorem rayWeight_shift {n : ℕ} {L s d : ℝ} (hL : 0 < L) (hs : 0 < s)
    (m a b : Fin n → ℝ) (i : Fin n) (ha : a i = L) (hb : b i = d)
    (h : ∀ j ≠ i, b j = a j + d) :
    rayWeight L m b s = Real.exp (-s * d) * (rayWeight L m a s + m i) := by
  have hDen := (periodicDen_pos hL hs).ne'
  have hEntry (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      m j * (Real.exp (-s * b j) / periodicDen L s) =
        Real.exp (-s * d) * (m j * (Real.exp (-s * a j) / periodicDen L s)) := by
    rw [h j (Finset.mem_erase.mp hj).1, mul_add, Real.exp_add]
    ring
  have hI : m i * (Real.exp (-s * d) / periodicDen L s) =
      Real.exp (-s * d) * (m i * (Real.exp (-s * L) / periodicDen L s) + m i) := by
    field_simp [hDen]
    unfold periodicDen
    ring_nf
  unfold rayWeight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ha,hb,Finset.sum_congr rfl hEntry,← Finset.mul_sum,hI]
  ring

theorem consecutive_ray_transport {n : ℕ} (S : AnchoredCircleSource (Fin n)) {i j : Fin n}
    (hij : S.coordinate i < S.coordinate j)
    (h : ∀ k, ¬(S.coordinate i < S.coordinate k ∧ S.coordinate k < S.coordinate j))
    {s : ℝ} (hs : 0 < s) :
    leftRay S j s = Real.exp (-s * S.forwardDistance i j) * (leftRay S i s + S.mass i) ∧
    rightRay S i s = Real.exp (-s * S.forwardDistance i j) * (rightRay S j s + S.mass j) := by
  have hne : i ≠ j := fun he => hij.ne (congrArg S.coordinate he)
  constructor
  · apply rayWeight_shift S.period_pos hs S.mass (fun k => S.forwardDistance k i)
      (fun k => S.forwardDistance k j) i (S.forwardDistance_self i) rfl
    intro k hk
    by_cases hk' : k = j
    · subst k
      rw [S.forwardDistance_self j, S.forwardDistance_flip hne]
      ring
    · exact (S.consecutive_distance_split hij h hk hk').2
  · apply rayWeight_shift S.period_pos hs S.mass (S.forwardDistance j)
      (S.forwardDistance i) j (S.forwardDistance_self j) rfl
    intro k hk
    by_cases hk' : k = i
    · subst k
      rw [S.forwardDistance_self i, S.forwardDistance_flip hne]
      ring
    · exact (S.consecutive_distance_split hij h hk' hk).1

theorem consecutive_ray_product {n : ℕ} (S : AnchoredCircleSource (Fin n)) {i j : Fin n}
    (hij : S.coordinate i < S.coordinate j)
    (h : ∀ k, ¬(S.coordinate i < S.coordinate k ∧ S.coordinate k < S.coordinate j))
    {s : ℝ} (hs : 0 < s) :
    (leftRay S i s + S.mass i) * rightRay S i s =
      leftRay S j s * (rightRay S j s + S.mass j) := by
  obtain ⟨hL,hR⟩ := consecutive_ray_transport S hij h hs
  rw [hL,hR]
  ring

end ACS12.Pressure

end PressureCut

section PressureGeneralStress

namespace ACS12.Pressure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaMeasure

private theorem sinh_le_linear_exp (x : ℝ) :
    Real.sinh x ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-2 * x)
  have hE : Real.exp (-x) = Real.exp x * Real.exp (-2 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq,hE]
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  linarith only [h']

theorem imageDensity_linear_exp_bound {p L ε : ℝ} (hp : 0 < p) (hL : 0 < L) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s > 0, imageDensity p L s ≤ C * s * Real.exp (ε * s) := by
  let d := min (Real.pi / 2) (ε * (2 * Real.pi) / L)
  let r := Real.pi - d
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hR : r < Real.pi := sub_lt_self _ hd
  have hR₀ : 0 ≤ r := by
    have h := min_le_left (Real.pi / 2) (ε * (2 * Real.pi) / L)
    unfold r d
    linarith only [h,Real.pi_pos]
  obtain ⟨A,hA,hB⟩ := gammaDensity_exp_bound hp hR hR₀
  let a := (Real.pi / L) ^ (p - 1)
  refine ⟨a * A * (L / 2),by unfold a; positivity,?_⟩
  intro s hs
  let t := L * s / (2 * Real.pi)
  have ht : 0 < t := by unfold t; positivity
  have hT : Real.pi * t = L * s / 2 := by unfold t; field_simp [Real.pi_ne_zero]
  have hE : (Real.pi - r) * t ≤ ε * s := by
    have h := min_le_right (Real.pi / 2) (ε * (2 * Real.pi) / L)
    have h₁ : d * L ≤ ε * (2 * Real.pi) := (le_div_iff₀ hL).mp h
    have h₂ : d * L / (2 * Real.pi) ≤ ε := (div_le_iff₀ (by positivity)).mpr h₁
    have h₃ := mul_le_mul_of_nonneg_right h₂ hs.le
    have hEq : (Real.pi - r) * t = (d * L / (2 * Real.pi)) * s := by unfold r t; ring
    rw [hEq]
    exact h₃
  rw [imageDensity_eq_spectral p hL]
  change a * gammaDensity p t * Real.sinh (L * s / 2) ≤ _
  have hW := hB t
  rw [abs_of_pos ht] at hW
  have hS := sinh_le_linear_exp (L * s / 2)
  have ha : 0 ≤ a := by unfold a; positivity
  have h₁ := mul_le_mul hW hS (Real.sinh_nonneg_iff.mpr (by positivity)) (by positivity : 0 ≤ A * Real.exp (-r * t))
  calc
    _ ≤ a * ((A * Real.exp (-r * t)) * ((L * s / 2) * Real.exp (L * s / 2))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ ha
    _ = (a * A * (L / 2)) * s * Real.exp ((Real.pi - r) * t) := by
      rw [show (Real.pi - r) * t = -r * t + L * s / 2 by linarith only [hT],Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)

theorem stressKernel_integrable_all {p L D t : ℝ} (hp : 0 < p) (hL : 0 < L) (hD : 0 < D) (ht : 0 < t) :
    IntegrableOn (fun s => imageDensity p L s * s * Real.exp (-s * t) / (periodicDen D s) ^ 2) (Ioi 0) := by
  obtain ⟨C,hC,hB⟩ := imageDensity_linear_exp_bound hp hL (show 0 < t / 2 by positivity)
  let f (s : ℝ) := imageDensity p L s * s * Real.exp (-s * t) / (periodicDen D s) ^ 2
  let g (s : ℝ) := C * ((s + D⁻¹) ^ 2 * Real.exp (-s * (t / 2)))
  have ht₂ : 0 < t / 2 := by positivity
  have hI : IntegrableOn g (Ioi 0) := by
    have h₀ : IntegrableOn (fun s : ℝ => Real.exp (-s * (t / 2))) (Ioi 0) := by
      simpa only [pow_zero,one_mul] using integrable_power_exponential 0 (t / 2) ht₂
    have h₁ : IntegrableOn (fun s : ℝ => s * Real.exp (-s * (t / 2))) (Ioi 0) := by
      simpa only [pow_one] using integrable_power_exponential 1 (t / 2) ht₂
    have h₂ := integrable_power_exponential 2 (t / 2) ht₂
    apply (((h₂.add (h₁.const_mul (2 * D⁻¹))).add (h₀.const_mul (D⁻¹ ^ 2))).const_mul C).congr
    exact Eventually.of_forall fun s => by dsimp only [g,Pi.add_apply]; ring
  have hf : Measurable f := by
    unfold f
    refine (((continuous_imageDensity hp hL).measurable.mul measurable_id).mul (by fun_prop)).div ?_
    unfold periodicDen
    fun_prop
  apply hI.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  have hDen := periodicDen_pos hD hs₀
  have hHead := (BoseShape.expTail_bounds (mul_pos hs₀ hD)).2
  have hEq : s * D / periodicDen D s = s * D + expTailFactor (s * D) := by
    rw [← GammaMeasure.expHeadFactor_eq_add_expTail (mul_pos hs₀ hD)]
    simp only [expHeadFactor,periodicDen,neg_mul]
  have hSd : s / periodicDen D s ≤ s + D⁻¹ := by
    apply (mul_le_mul_iff_right₀ hD).mp
    rw [← mul_div_assoc,mul_comm D s,hEq,mul_add,mul_inv_cancel₀ hD.ne']
    linarith only [hHead]
  have hSq := pow_le_pow_left₀ (div_nonneg hs₀.le hDen.le) hSd 2
  have hW := imageDensity_pos hp hL hs₀
  change ‖f s‖ ≤ g s
  rw [Real.norm_of_nonneg (show 0 ≤ f s by dsimp only [f]; positivity)]
  calc
    f s ≤ ((C * s * Real.exp (t / 2 * s)) * (s * Real.exp (-s * t))) / periodicDen D s ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      convert mul_le_mul_of_nonneg_right (hB s hs₀) (show 0 ≤ s * Real.exp (-s * t) by positivity) using 1
      ring
    _ = C * ((s / periodicDen D s) ^ 2 * Real.exp (-s * (t / 2))) := by
      rw [← show t / 2 * s + -s * t = -s * (t / 2) by ring,Real.exp_add,div_pow]
      ring
    _ ≤ g s := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq (Real.exp_pos _).le) hC

end ACS12.Pressure

end PressureGeneralStress

section JointGapK

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaDeficit (lineDensity gamma_exp_integral integrable_gamma_exp)

theorem lineDensity_moment {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (k : ℕ) :
    let f (s : ℝ) := lineDensity p s * s ^ k * Real.exp (-s * t)
    IntegrableOn f (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, f s) = (Real.Gamma (p + k) / Real.Gamma p) * t ^ (-(p + k)) := by
  let f (s : ℝ) := lineDensity p s * s ^ k * Real.exp (-s * t)
  have hk : 0 < p + (k : ℝ) := by positivity
  have h (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      f s = (Real.Gamma p)⁻¹ * (s ^ (p + k - 1) * Real.exp (-t * s)) := by
    dsimp only [f,lineDensity]
    have he : s ^ (p - 1) * s ^ k = s ^ (p + k - 1) := by
      rw [← Real.rpow_natCast,← Real.rpow_add (show 0 < s from hs)]
      congr 1
      ring
    rw [show -s * t = -t * s by ring, ← he]
    ring
  constructor
  · apply ((integrable_gamma_exp hk ht).const_mul (Real.Gamma p)⁻¹).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (h s hs).symm
  · change (∫ s : ℝ in Ioi 0, f s) = _
    rw [setIntegral_congr_fun measurableSet_Ioi h,integral_const_mul,gamma_exp_integral hk ht]
    ring

end ACS12.GammaMeasure

end JointGapK

section GammaSourceElasticity

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaDeficit (lineDensity)

private theorem likelihood_firstMoment_gt {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : IntegrableOn f (Ioi 0)) (hFs : IntegrableOn (fun s => s * f s) (Ioi 0))
    (hG : IntegrableOn g (Ioi 0)) (hGs : IntegrableOn (fun s => s * g s) (Ioi 0))
    (hg : ∀ s > 0, 0 < g s) (hOrder : StrictMonoOn (fun s => f s / g s) (Ioi 0))
    (hMean : (∫ s : ℝ in Ioi 0, s * g s) = c * ∫ s : ℝ in Ioi 0, g s) :
    c * (∫ s : ℝ in Ioi 0, f s) < ∫ s : ℝ in Ioi 0, s * f s := by
  let a := f c / g c
  let H (s : ℝ) := (s * f s - c * f s) - a * (s * g s - c * g s)
  have hHI : IntegrableOn H (Ioi 0) := (hFs.sub (hF.const_mul _)).sub ((hGs.sub (hG.const_mul _)).const_mul _)
  have hAe : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ≠ c := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have hPos : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 < H s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hAe] with s hs hsc
    have hS : 0 < s := hs
    have hEq : H s = (s - c) * (f s - a * g s) := by unfold H; ring
    rw [hEq]
    rcases lt_or_gt_of_ne hsc with h | h
    · have hL := hOrder hs hc h
      change f s / g s < a at hL
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr ((div_lt_iff₀ (hg s hS)).mp hL))
    · have hL := hOrder hc hs h
      change a < f s / g s at hL
      exact mul_pos (sub_pos.mpr h) (sub_pos.mpr ((lt_div_iff₀ (hg s hS)).mp hL))
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  have h := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ)))
    (integrable_zero ℝ ℝ _) hHI hPos
  simp only [Pi.zero_apply, integral_zero] at h
  let F₁ (s : ℝ) := s * f s - c * f s
  let G₁ (s : ℝ) := s * g s - c * g s
  have hFI : IntegrableOn F₁ (Ioi 0) := hFs.sub (hF.const_mul c)
  have hGI : IntegrableOn G₁ (Ioi 0) := hGs.sub (hG.const_mul c)
  change 0 < ∫ s : ℝ in Ioi 0, F₁ s - a * G₁ s at h
  rw [integral_sub hFI (hGI.const_mul a),integral_const_mul] at h
  have hF₁ : (∫ s : ℝ in Ioi 0, F₁ s) =
      (∫ s : ℝ in Ioi 0, s * f s) - c * (∫ s : ℝ in Ioi 0, f s) := by
    unfold F₁
    rw [integral_sub hFs (hF.const_mul c),integral_const_mul]
  have hG₁ : (∫ s : ℝ in Ioi 0, G₁ s) = 0 := by
    unfold G₁
    rw [integral_sub hGs (hG.const_mul c),integral_const_mul,hMean,sub_self]
  rw [hF₁,hG₁,mul_zero,sub_zero] at h
  exact sub_pos.mp h

noncomputable def sourceLaplaceMoment (p L : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, imageDensity p L s * s ^ j * Real.exp (-s * t)

theorem sourceLaplaceMoment_integrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) (j : ℕ) :
    IntegrableOn (fun s : ℝ => imageDensity p L s * s ^ j * Real.exp (-s * t)) (Ioi 0) := by
  obtain ⟨C,hC,hB⟩ := Pressure.imageDensity_linear_exp_bound hp hL (show 0 < t / 2 by positivity)
  apply (expMoment_nat_integrable (j + 1) (show 0 < t / 2 by positivity)).const_mul C |>.mono'
  · exact (((continuous_imageDensity hp hL).measurable.mul (measurable_id.pow_const j)).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hW := imageDensity_pos hp hL hs₀
    rw [Real.norm_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_right (hB s hs₀) (show 0 ≤ s ^ j * Real.exp (-s * t) by positivity)
    have hExp : Real.exp (t / 2 * s) * Real.exp (-s * t) = Real.exp (-s * (t / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ (C * s * Real.exp (t / 2 * s)) * (s ^ j * Real.exp (-s * t)) := by
        rw [mul_assoc]
        exact h
      _ = _ := by
        rw [pow_succ,← hExp]
        ring

private theorem pureLaplaceMoment_mean {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (j : ℕ) :
    (∫ s : ℝ in Ioi 0, s * (lineDensity q s * s ^ j * Real.exp (-s * t))) =
      ((q + (j : ℝ)) / t) * ∫ s : ℝ in Ioi 0, lineDensity q s * s ^ j * Real.exp (-s * t) := by
  have hEq (s : ℝ) : s * (lineDensity q s * s ^ j * Real.exp (-s * t)) =
      lineDensity q s * s ^ (j + 1) * Real.exp (-s * t) := by rw [pow_succ]; ring
  simp_rw [hEq]
  rw [(lineDensity_moment hq ht (j + 1)).2,(lineDensity_moment hq ht j).2,Nat.cast_succ,
    ← add_assoc,Real.Gamma_add_one (by positivity : 0 < q + (j : ℝ)).ne',
    show -(q + (j : ℝ) + 1) = -(q + (j : ℝ)) - 1 by ring,Real.rpow_sub_one ht.ne']
  ring

theorem sourceLaplaceMoment_strict_bounds {p L t : ℝ} (hp : 2 < p) (hL : 0 < L) (ht : 0 < t) (j : ℕ) :
    ((j : ℝ) + 2) * sourceLaplaceMoment p L j t < t * sourceLaplaceMoment p L (j + 1) t ∧
      t * sourceLaplaceMoment p L (j + 1) t < ((j : ℝ) + p) * sourceLaplaceMoment p L j t := by
  let f (s : ℝ) := imageDensity p L s * s ^ j * Real.exp (-s * t)
  let g (q s : ℝ) := lineDensity q s * s ^ j * Real.exp (-s * t)
  have hp₀ : 0 < p := by linarith only [hp]
  have hF : IntegrableOn f (Ioi 0) := sourceLaplaceMoment_integrable hp₀ hL ht j
  have hFs : IntegrableOn (fun s => s * f s) (Ioi 0) := by
    apply (sourceLaplaceMoment_integrable hp₀ hL ht (j + 1)).congr
    exact Eventually.of_forall fun s => by dsimp only [f]; rw [pow_succ]; ring
  have hG {q : ℝ} (hq : 0 < q) : IntegrableOn (g q) (Ioi 0) := (lineDensity_moment hq ht j).1
  have hGs {q : ℝ} (hq : 0 < q) : IntegrableOn (fun s => s * g q s) (Ioi 0) := by
    apply (lineDensity_moment hq ht (j + 1)).1.congr
    exact Eventually.of_forall fun s => by dsimp only [g]; rw [pow_succ]; ring
  have hGp {q : ℝ} (hq : 0 < q) (s : ℝ) (hs : 0 < s) : 0 < g q s :=
    mul_pos (mul_pos (lineDensity_pos hq hs) (pow_pos hs _)) (Real.exp_pos _)
  have hGq (q s : ℝ) (hs : 0 < s) : f s / g q s = imageDensity p L s / lineDensity q s := by
    unfold f g
    rw [mul_assoc,mul_assoc,mul_div_mul_right _ _ (mul_pos (pow_pos hs j) (Real.exp_pos _)).ne']
  have hOrder₂ : StrictMonoOn (fun s => f s / g 2 s) (Ioi 0) := by
    intro x hx y hy hxy
    change f x / g 2 x < f y / g 2 y
    rw [hGq 2 x hx,hGq 2 y hy]
    have hEq (s : ℝ) : lineDensity 2 s = s := by norm_num [lineDensity,Real.Gamma_nat_eq_factorial]
    rw [hEq,hEq]
    exact imageDensity_div_strictMono hp hL hx hy hxy
  have hOrderp : StrictMonoOn (fun s => (-f s) / g p s) (Ioi 0) := by
    intro x hx y hy hxy
    change (-f x) / g p x < (-f y) / g p y
    rw [neg_div,neg_div,hGq p x hx,hGq p y hy]
    exact neg_lt_neg (imageDensity_div_lineDensity_strictAnti hp hL hx hy hxy)
  have hLower := likelihood_firstMoment_gt (c := (2 + (j : ℝ)) / t) (by positivity)
    hF hFs (hG (by norm_num)) (hGs (by norm_num)) (hGp (by norm_num)) hOrder₂
    (pureLaplaceMoment_mean (by norm_num) ht j)
  have hNeg : IntegrableOn (fun s => s * (-f s)) (Ioi 0) := by
    apply hFs.neg.congr
    exact Eventually.of_forall fun s => by simp
  have hUpper := likelihood_firstMoment_gt (c := (p + (j : ℝ)) / t) (by positivity)
    hF.neg hNeg (hG hp₀) (hGs hp₀) (hGp hp₀) hOrderp (pureLaplaceMoment_mean hp₀ ht j)
  have hE : (∫ s : ℝ in Ioi 0, s * f s) = sourceLaplaceMoment p L (j + 1) t := by
    unfold sourceLaplaceMoment
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only [f]
    rw [pow_succ]
    ring
  simp only [Pi.neg_apply,mul_neg,integral_neg] at hUpper
  change ((2 + (j : ℝ)) / t) * sourceLaplaceMoment p L j t < _ at hLower
  change -(((p + (j : ℝ)) / t) * sourceLaplaceMoment p L j t) < _ at hUpper
  rw [hE] at hLower hUpper
  have hA := mul_lt_mul_of_pos_right hLower ht
  have hB := mul_lt_mul_of_pos_right (neg_lt_neg_iff.mp hUpper) ht
  rw [mul_comm ((2 + (j : ℝ)) / t),mul_assoc,div_mul_cancel₀ _ ht.ne'] at hA
  rw [mul_comm ((p + (j : ℝ)) / t),mul_assoc,div_mul_cancel₀ _ ht.ne'] at hB
  constructor <;> linarith only [hA,hB]

/-- Closed shape order. At two the image density is literally linear,
so the weak comparison is exact rather than a strict stochastic tilt. -/
theorem imageDensity_div_monotone {p L : ℝ} (hp : 2 ≤ p) (hL : 0 < L) :
    MonotoneOn (fun s => imageDensity p L s / s) (Ioi 0) := by
  rcases lt_or_eq_of_le hp with h | rfl
  · exact (imageDensity_div_strictMono h hL).monotoneOn
  · intro x hx y hy _
    dsimp only
    rw [imageDensity_two hL hx, imageDensity_two hL hy,
      div_self (show x ≠ 0 from hx.ne'), div_self (show y ≠ 0 from hy.ne')]

/-- The line likelihood order becomes equality at the literal endpoint. -/
theorem imageDensity_div_lineDensity_antitone {p L : ℝ} (hp : 2 ≤ p) (hL : 0 < L) :
    AntitoneOn (fun s => imageDensity p L s / lineDensity p s) (Ioi 0) := by
  rcases lt_or_eq_of_le hp with h | rfl
  · exact (imageDensity_div_lineDensity_strictAnti h hL).antitoneOn
  · intro x hx y hy _
    dsimp only
    have hρ (s : ℝ) : lineDensity 2 s = s := by
      norm_num [lineDensity, Real.Gamma_nat_eq_factorial]
    rw [imageDensity_two hL hx, imageDensity_two hL hy, hρ, hρ,
      div_self (show x ≠ 0 from hx.ne'), div_self (show y ≠ 0 from hy.ne')]

/-- Complete source moments on the closed band. The two bounds coincide
at two; physical selected rows, not these weak bounds, supply strictness. -/
theorem sourceLaplaceMoment_bounds {p L t : ℝ} (hp : 2 ≤ p)
    (hL : 0 < L) (ht : 0 < t) (j : ℕ) :
    ((j : ℝ) + 2) * sourceLaplaceMoment p L j t ≤
        t * sourceLaplaceMoment p L (j + 1) t ∧
      t * sourceLaplaceMoment p L (j + 1) t ≤
        ((j : ℝ) + p) * sourceLaplaceMoment p L j t := by
  rcases lt_or_eq_of_le hp with h | rfl
  · exact ⟨(sourceLaplaceMoment_strict_bounds h hL ht j).1.le,
      (sourceLaplaceMoment_strict_bounds h hL ht j).2.le⟩
  · have hρ (s : ℝ) : lineDensity 2 s = s := by
      norm_num [lineDensity, Real.Gamma_nat_eq_factorial]
    have hE (k : ℕ) : sourceLaplaceMoment 2 L k t =
        ∫ s : ℝ in Ioi 0, lineDensity 2 s * s ^ k * Real.exp (-s * t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [imageDensity_two hL hs, hρ]
    have hMean := pureLaplaceMoment_mean (by norm_num : (0 : ℝ) < 2) ht j
    have hNext : (∫ s : ℝ in Ioi 0,
        s * (lineDensity 2 s * s ^ j * Real.exp (-s * t))) =
        sourceLaplaceMoment 2 L (j + 1) t := by
      rw [hE]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp only
      rw [pow_succ]
      ring
    rw [hNext, ← hE j] at hMean
    have h := congrArg (fun x : ℝ => x * t) hMean
    rw [mul_comm ((2 + (j : ℝ)) / t), mul_assoc,
      div_mul_cancel₀ _ ht.ne'] at h
    constructor <;> linarith only [h]

end ACS12.GammaMeasure

end GammaSourceElasticity

section JointFarMotion

namespace ACS12.GammaMeasure

open Set MeasureTheory Filter
open scoped Topology

noncomputable def farPowerJet (k : ℕ) (x p : ℝ) : ℝ := (-Real.log x) ^ k * x ^ (-p)

theorem farPowerJet_deriv {x p : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (farPowerJet k x) (farPowerJet (k + 1) x p) p := by
  have h := (((hasDerivAt_id p).const_mul (-Real.log x)).exp).const_mul ((-Real.log x) ^ k)
  convert h using 1
  · funext q
    unfold farPowerJet
    rw [Real.rpow_def_of_pos hx,show Real.log x * -q = -Real.log x * q by ring]
    rfl
  · unfold farPowerJet
    rw [pow_succ,Real.rpow_def_of_pos hx,show Real.log x * -p = -Real.log x * p by ring]
    simp only [id_eq,mul_one]
    ring

noncomputable def farPolyPower (a b c x p : ℝ) : ℝ :=
  (a * p ^ 2 + b * p + c) * x ^ (-p)

noncomputable def farPolyPowerD (a b c x p : ℝ) : ℝ :=
  (2 * a * p + b - Real.log x * (a * p ^ 2 + b * p + c)) * x ^ (-p)

noncomputable def farPolyPowerDD (a b c x p : ℝ) : ℝ :=
  (2 * a - 2 * Real.log x * (2 * a * p + b) +
    (Real.log x) ^ 2 * (a * p ^ 2 + b * p + c)) * x ^ (-p)

theorem farPolyPower_deriv (a b c : ℝ) {x p : ℝ} (hx : 0 < x) :
    HasDerivAt (farPolyPower a b c x) (farPolyPowerD a b c x p) p := by
  have h := hasDerivAt_id p
  have hP := (((h.pow 2).const_mul a).add (h.const_mul b)).add_const c
  have hF := farPowerJet_deriv (p := p) hx 0
  unfold farPowerJet at hF
  simp only [pow_zero,one_mul,zero_add,pow_one] at hF
  refine (hP.mul hF).congr_deriv ?_
  unfold farPolyPowerD
  simp only [Pi.add_apply,Pi.pow_apply,id_eq,mul_one]
  ring

theorem farPolyPowerD_deriv (a b c : ℝ) {x p : ℝ} (hx : 0 < x) :
    HasDerivAt (farPolyPowerD a b c x) (farPolyPowerDD a b c x p) p := by
  have h := hasDerivAt_id p
  have hP := (((h.pow 2).const_mul a).add (h.const_mul b)).add_const c
  have hD := ((h.const_mul (2 * a)).add_const b).sub (hP.const_mul (Real.log x))
  have hF := farPowerJet_deriv (p := p) hx 0
  unfold farPowerJet at hF
  simp only [pow_zero,one_mul,zero_add,pow_one] at hF
  refine (hD.mul hF).congr_deriv ?_
  unfold farPolyPowerDD
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq,mul_one]
  ring

end ACS12.GammaMeasure

end JointFarMotion

section HighIncidentPure

namespace ACS12.GammaMeasure

open Set

private theorem incident_log_gt {t : ℝ} (ht : 0 < t) :
    2 / (2 * t + 1) < Real.log ((1 + t) / t) := by
  let z := (2 * t + 1)⁻¹
  have hz : 0 < z := inv_pos.mpr (by positivity)
  have hz₁ : z < 1 := (inv_lt_one₀ (by positivity)).mpr (by linarith only [ht])
  have h := (ACS12.log_ratio_bounds hz hz₁).1
  have hE : (1 + z) / (1 - z) = (1 + t) / t := by
    unfold z
    field_simp [ht.ne',show 2 * t + 1 ≠ 0 by positivity]
    ring
  rw [hE] at h
  have hZ := pow_pos hz 3
  change 2 * z < _
  linarith only [h,hZ]

theorem highIncident_purePeano_ratio {p t : ℝ} (hp : 2 ≤ p) (hp₄ : p ≤ 4)
    (ht : 0 < t) (htU : t ≤ 5 / 8) :
    t * purePeanoB p 1 t < ((p + 4) / 2) * purePeanoA p 1 t := by
  let v := 1 + t
  let x := v / t
  let a := 1 / (2 * v)
  let b := 1 / 2 + 2 / v
  let c := 2 + t
  let L := Real.log x
  let P (q : ℝ) := a * q ^ 2 + b * q + c
  let P' (q : ℝ) := 2 * a * q + b
  let F (q : ℝ) := (q + 4) / 2 - q + t - farPolyPower a b c x q
  let D (q : ℝ) := -(1 / 2) - farPolyPowerD a b c x q
  have hv : 0 < v := by unfold v; positivity
  have hx : 0 < x := div_pos hv ht
  have hLt : 2 / (2 * t + 1) < L := incident_log_gt ht
  have hL : 0 < L := (show 0 < 2 / (2 * t + 1) by positivity).trans hLt
  have hD (q : ℝ) : HasDerivAt F (D q) q := by
    have h := (hasDerivAt_id q).const_mul (-(1 / 2))
    convert (h.const_add (2 + t)).sub (farPolyPower_deriv a b c hx) using 1
    · funext y
      unfold F
      simp only [id_eq,Pi.sub_apply]
      ring
    · unfold D
      ring
  have hDD (q : ℝ) : HasDerivAt D (-farPolyPowerDD a b c x q) q :=
    (farPolyPowerD_deriv a b c hx).const_sub (-(1 / 2))
  have hPositive (q : ℝ) (hq : q ∈ Icc (2 : ℝ) 4) : 0 ≤ farPolyPowerDD a b c x q := by
    have hq₀ : 0 < q := by linarith only [hq.1]
    have ha : 0 < a := by unfold a; positivity
    have hb : 0 < b := by unfold b; positivity
    have hc : 0 < c := by unfold c; positivity
    have hP : 0 < P q := by unfold P; positivity
    have hR : 0 < q ^ 2 + 3 * q - 1 - (3 * q + 5) * t := by
      have h₁ := mul_le_mul_of_nonneg_left htU (show 0 ≤ 3 * q + 5 by positivity)
      have h₂ := mul_nonneg (sub_nonneg.mpr hq.1) (show 0 ≤ q + 2 by positivity)
      linarith only [h₁,h₂,hq.1]
    have hEq : 2 * v * (P q - (2 * t + 1) * P' q) = q ^ 2 + 3 * q - 1 - (3 * q + 5) * t := by
      unfold P P' a b c
      field_simp [hv.ne']
      unfold v
      ring
    have hPP : (2 * t + 1) * P' q < P q := by
      have h := pos_of_mul_pos_right (hEq.symm ▸ hR) (mul_pos zero_lt_two hv).le
      linarith only [h]
    have hTP := mul_lt_mul_of_pos_right hLt hP
    have hT : 2 * P' q < (2 / (2 * t + 1)) * P q := by
      have he := mul_lt_mul_of_pos_left hPP (show 0 < 2 / (2 * t + 1) by positivity)
      rw [show (2 / (2 * t + 1)) * ((2 * t + 1) * P' q) = 2 * P' q by field_simp [show 2 * t + 1 ≠ 0 by positivity]] at he
      exact he
    have hB := mul_nonneg hL.le (sub_nonneg.mpr (hT.trans hTP).le)
    unfold farPolyPowerDD
    apply mul_nonneg _ (Real.rpow_nonneg hx.le _)
    change 0 ≤ 2 * a - 2 * L * P' q + L ^ 2 * P q
    nlinarith only [ha,hB]
  have hC : ConcaveOn ℝ (Icc 2 4) F := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun q _ => (hD q).continuousAt.continuousWithinAt)
      (fun q _ => (hD q).hasDerivWithinAt)
      (fun q _ => (hDD q).hasDerivWithinAt)
    exact fun q hq => neg_nonpos.mpr (hPositive q (interior_subset hq))
  have hF₂ : F 2 = (1 + 4 * t - 3 * t ^ 2) / v ^ 3 := by
    unfold F farPolyPower a b c x
    rw [Real.rpow_neg hx.le,Real.rpow_two]
    have hv' : v ≠ 0 := hv.ne'
    unfold x
    field_simp [ht.ne',hv']
    unfold v
    ring
  have hF₄ : F 4 = t * (1 + 5 * t + 10 * t ^ 2 - 10 * t ^ 3) / v ^ 5 := by
    unfold F farPolyPower a b c x
    rw [Real.rpow_neg hx.le,show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    unfold x
    field_simp [ht.ne',hv.ne']
    unfold v
    ring
  have h₀ : 0 < F 2 := by
    rw [hF₂]
    have h := mul_nonneg ht.le (show 0 ≤ 4 - 3 * t by linarith only [htU])
    exact div_pos (by nlinarith only [h]) (pow_pos hv _)
  have h₁ : 0 < F 4 := by
    rw [hF₄]
    have h := mul_nonneg (sq_nonneg t) (show 0 ≤ 10 - 10 * t by linarith only [htU])
    exact div_pos (mul_pos ht (by nlinarith only [h,ht])) (pow_pos hv _)
  let z := (p - 2) / 2
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hp) (by norm_num)
  have hz₁ : 0 ≤ 1 - z := by unfold z; linarith only [hp₄]
  have hJ := hC.2 (show (2 : ℝ) ∈ Icc 2 4 by norm_num)
    (show (4 : ℝ) ∈ Icc 2 4 by norm_num) hz₁ hz (by ring)
  simp only [smul_eq_mul] at hJ
  rw [show (1 - z) * 2 + z * 4 = p by unfold z; ring] at hJ
  have hF : 0 < F p := by
    have hMin : 0 < min (F 2) (F 4) := lt_min h₀ h₁
    have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (F 2) (F 4)) hz₁)
      (mul_le_mul_of_nonneg_left (min_le_right (F 2) (F 4)) hz)
    rw [← add_mul,sub_add_cancel,one_mul] at h
    exact hMin.trans_le (h.trans hJ)
  have hN : t ^ p * (((p + 4) / 2) * purePeanoA p 1 t - t * purePeanoB p 1 t) = F p := by
    have hShift : v ^ (-(p + 1)) = v ^ (-p) / v := by
      rw [show -(p + 1) = -p - 1 by ring,Real.rpow_sub_one hv.ne']
    have hLeft : t ^ (-(p + 1)) = t ^ (-p) / t := by
      rw [show -(p + 1) = -p - 1 by ring,Real.rpow_sub_one ht.ne']
    have hM : t ^ p * t ^ (-p) = 1 := by rw [← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero]
    have hX : t ^ p * v ^ (-p) = x ^ (-p) := by
      unfold x
      rw [Real.div_rpow hv.le ht.le,Real.rpow_neg ht.le,div_inv_eq_mul,mul_comm]
    unfold purePeanoA purePeanoB F farPolyPower
    simp only [one_mul]
    rw [show t + 1 = v by unfold v; ring]
    change t ^ p * (((p + 4) / 2) * (t ^ (-p) - v ^ (-p) - p * v ^ (-(p + 1))) -
      t * (p * t ^ (-(p + 1)) - t ^ (-p) + v ^ (-p))) = _
    rw [hShift,hLeft]
    have h : t ^ p * (((p + 4) / 2) * (t ^ (-p) - v ^ (-p) - p * (v ^ (-p) / v)) -
        t * (p * (t ^ (-p) / t) - t ^ (-p) + v ^ (-p))) =
        (t ^ p * t ^ (-p)) * ((p + 4) / 2 - p + t) -
          (t ^ p * v ^ (-p)) * ((p + 4) / 2 * (1 + p / v) + t) := by field_simp [ht.ne',hv.ne']; ring
    rw [h,hM,hX,one_mul]
    unfold a b c
    ring_nf
  have h := hN.symm ▸ hF
  exact sub_pos.mp (pos_of_mul_pos_right h (Real.rpow_nonneg ht.le _))

end ACS12.GammaMeasure

end HighIncidentPure

section HighIncidentActual

namespace ACS12.GammaMeasure

open Set MeasureTheory Filter CenteredCircle.AllN
open GammaDeficit (lineDensity)

private theorem peano_ratio_antitone : AntitoneOn (fun s => polyA s / polyB s) (Ioi 0) := by
  have hD (s : ℝ) (hs : 0 < s) :=
    (hasDerivAt_polyA s).div (hasDerivAt_polyB s) (polyB_pos hs).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun s hs => (hD s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs₀ : 0 < s := interior_subset hs
    change deriv (polyA / polyB) s ≤ 0
    rw [(hD s hs₀).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    let C (x : ℝ) := Real.exp x + Real.exp (-x) - x ^ 2 - 2
    have hC (x : ℝ) : HasDerivAt C (2 * (Real.sinh x - x)) x := by
      refine ((((Real.hasDerivAt_exp x).add (hasDerivAt_id x).neg.exp).sub
        ((hasDerivAt_id x).pow 2)).sub_const 2).congr_deriv ?_
      rw [Real.sinh_eq]
      simp only [Pi.neg_apply,id_eq,mul_one]
      ring
    have hPos : 0 < C s := BoseShape.positive_of_derivative (by norm_num [C]) hC
      (fun x hx => mul_pos (by norm_num) (sub_pos.mpr (Real.self_lt_sinh_iff.mpr hx))) hs₀
    have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have h := mul_pos (Real.exp_pos (-s)) hPos
    unfold polyA polyB C at *
    nlinarith only [h,he]

private theorem spectralPeano_integrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t)
    (k : CircleKernelKind) :
    IntegrableOn (fun s => imageDensity p L s * densityPolynomial k s * Real.exp (-s * t)) (Ioi 0) := by
  have h := (sourceLaplaceMoment_integrable hp hL ht 2).const_mul (1 / 2 : ℝ)
  apply h.mono'
  · exact (((continuous_imageDensity hp hL).measurable.mul (continuous_densityPolynomial k).measurable).mul
      (by fun_prop : Measurable fun s : ℝ => Real.exp (-s * t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hw := (imageDensity_pos hp hL hs₀).le
    have hd := (densityPolynomial_pos k hs₀).le
    have hQ := (densityPolynomial_lt_quadratic k hs₀).le
    rw [Real.norm_of_nonneg (by positivity)]
    change _ ≤ (1 / 2) * (imageDensity p L s * s ^ (2 : ℕ) * Real.exp (-s * t))
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hw) (Real.exp_pos (-s * t)).le]

private theorem pureSpectralPeano_integrable {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (k : CircleKernelKind) :
    IntegrableOn (fun s => lineDensity p s * densityPolynomial k s * Real.exp (-s * t)) (Ioi 0) := by
  have h := (lineDensity_moment hp ht 2).1.const_mul (1 / 2 : ℝ)
  apply h.mono'
  · exact (((by unfold lineDensity; fun_prop : Measurable (lineDensity p)).mul
      (continuous_densityPolynomial k).measurable).mul
      (by fun_prop : Measurable fun s : ℝ => Real.exp (-s * t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hw := (lineDensity_pos hp hs₀).le
    have hd := (densityPolynomial_pos k hs₀).le
    have hQ := (densityPolynomial_lt_quadratic k hs₀).le
    rw [Real.norm_of_nonneg (by positivity)]
    change _ ≤ (1 / 2) * (lineDensity p s * s ^ (2 : ℕ) * Real.exp (-s * t))
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hw) (Real.exp_pos (-s * t)).le]

private theorem pureSpectralPeano_eq {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (∫ s : ℝ in Ioi 0, lineDensity p s * polyA s * Real.exp (-s * t)) = purePeanoA p 1 t ∧
      (∫ s : ℝ in Ioi 0, lineDensity p s * polyB s * Real.exp (-s * t)) = purePeanoB p 1 t := by
  obtain ⟨hK,hKE⟩ := lineDensity_moment hp ht 0
  obtain ⟨hU,hUE⟩ := lineDensity_moment hp ht 1
  obtain ⟨hJ,hJE⟩ := lineDensity_moment hp (add_pos ht zero_lt_one) 0
  obtain ⟨hV,hVE⟩ := lineDensity_moment hp (add_pos ht zero_lt_one) 1
  simp only [Nat.cast_zero,Nat.cast_one,add_zero,pow_zero,pow_one,mul_one,
    div_self (Real.Gamma_pos_of_pos hp).ne',Real.Gamma_add_one hp.ne',
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hp).ne',one_mul] at hK hU hJ hV hKE hUE hJE hVE
  let K (s : ℝ) := lineDensity p s * Real.exp (-s * t)
  let U (s : ℝ) := lineDensity p s * s * Real.exp (-s * t)
  let J (s : ℝ) := lineDensity p s * Real.exp (-s * (t + 1))
  let V (s : ℝ) := lineDensity p s * s * Real.exp (-s * (t + 1))
  have hA (s : ℝ) (_ : s ∈ Ioi 0) : lineDensity p s * polyA s * Real.exp (-s * t) = (K - J - V) s := by
    simp only [K,J,V,Pi.sub_apply,polyA]
    rw [show -s * (t + 1) = -s * t + -s by ring,Real.exp_add]
    ring
  have hB (s : ℝ) (_ : s ∈ Ioi 0) : lineDensity p s * polyB s * Real.exp (-s * t) = (U - K + J) s := by
    simp only [K,U,J,Pi.sub_apply,Pi.add_apply,polyB]
    rw [show -s * (t + 1) = -s * t + -s by ring,Real.exp_add]
    ring
  have hK' : IntegrableOn K (Ioi 0) := hK
  have hU' : IntegrableOn U (Ioi 0) := hU
  have hJ' : IntegrableOn J (Ioi 0) := hJ
  have hV' : IntegrableOn V (Ioi 0) := hV
  constructor
  · rw [setIntegral_congr_fun measurableSet_Ioi hA]
    simp only [Pi.sub_apply]
    rw [integral_sub (f := fun s => K s - J s) (hK'.sub hJ') hV',integral_sub hK' hJ']
    unfold K J V
    rw [hKE,hJE,hVE]
    simp only [purePeanoA,one_mul]
  · rw [setIntegral_congr_fun measurableSet_Ioi hB]
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [integral_add (f := fun s => U s - K s) (hU'.sub hK') hJ',integral_sub hU' hK']
    unfold K U J
    rw [hUE,hKE,hJE]
    simp only [purePeanoB,one_mul]

private theorem integral_negative_of_antitone_tilt {W Q R : ℝ → ℝ}
    (hW : IntegrableOn W (Ioi 0)) (hQ : IntegrableOn (fun s => W s * Q s) (Ioi 0))
    (hR : IntegrableOn (fun s => W s * R s) (Ioi 0))
    (hP : IntegrableOn (fun s => W s * Q s * R s) (Ioi 0))
    (hW₀ : ∀ s > 0, 0 < W s) (hR₀ : ∀ s > 0, 0 < R s)
    (hQM : MonotoneOn Q (Ioi 0)) (hRM : AntitoneOn R (Ioi 0))
    (hSeed : (∫ s : ℝ in Ioi 0, W s * Q s) < 0) :
    (∫ s : ℝ in Ioi 0, W s * Q s * R s) < 0 := by
  have hC := integral_product_comparison hQ hR hP hW (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hE : W x * Q x * (W y * R y) + W y * Q y * (W x * R x) -
        W x * Q x * R x * W y - W y * Q y * R y * W x =
        (W x * W y) * ((Q y - Q x) * (R x - R y)) := by ring
    rw [hE]
    apply mul_nonneg (mul_nonneg (hW₀ x hx).le (hW₀ y hy).le)
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (hQM hx hy hxy)) (sub_nonneg.mpr (hRM hx hy hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hQM hy hx hyx)) (sub_nonpos.mpr (hRM hy hx hyx)))
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  have hPos := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ))) (integrable_zero ℝ ℝ _) hR (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_pos (hW₀ s hs) (hR₀ s hs))
  simp only [Pi.zero_apply, integral_zero] at hPos
  exact neg_of_mul_neg_left (hC.trans_lt (mul_neg_of_neg_of_pos hSeed hPos))
    (integral_nonneg_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact (hW₀ s hs).le))

theorem highIncident_actualPeano_ratio {p L b t : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4) (hL : 0 < L)
    (hb : 0 < b) (hbU : b ≤ 5 / 8) (ht : b ≤ t) :
    b * imageMoment p L .b 0 t < ((p + 4) / 2) * imageMoment p L .a 0 t := by
  let W (s : ℝ) := lineDensity p s * polyB s * Real.exp (-s * b)
  let σ := (p + 4) / 2
  let Q (s : ℝ) := b - σ * (polyA s / polyB s)
  let R (s : ℝ) := (imageDensity p L s / lineDensity p s) * Real.exp (-s * (t - b))
  have hp₀ : 0 < p := by linarith only [hp]
  have ht₀ := hb.trans_le ht
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hQM : MonotoneOn Q (Ioi 0) := by
    intro x hx y hy hxy
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (peano_ratio_antitone hx hy hxy) hσ) _
  have hRM : AntitoneOn R (Ioi 0) := by
    intro x hx y hy hxy
    apply mul_le_mul (imageDensity_div_lineDensity_antitone hp hL hx hy hxy) _ (Real.exp_pos _).le
      (div_pos (imageDensity_pos hp₀ hL hx) (lineDensity_pos hp₀ hx)).le
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ht)])
  have hW : IntegrableOn W (Ioi 0) := pureSpectralPeano_integrable hp₀ hb .b
  have hW₀ (s : ℝ) (hs : 0 < s) : 0 < W s :=
    mul_pos (mul_pos (lineDensity_pos hp₀ hs) (polyB_pos hs)) (Real.exp_pos _)
  have hR₀ (s : ℝ) (hs : 0 < s) : 0 < R s :=
    mul_pos (div_pos (imageDensity_pos hp₀ hL hs) (lineDensity_pos hp₀ hs)) (Real.exp_pos _)
  have hQeq (s : ℝ) (hs : 0 < s) :
      W s * Q s = b * W s - σ * (lineDensity p s * polyA s * Real.exp (-s * b)) := by
    unfold W Q
    field_simp [(polyB_pos hs).ne']
  have hReq (s : ℝ) (hs : 0 < s) : W s * R s = imageDensity p L s * polyB s * Real.exp (-s * t) := by
    have he : Real.exp (-s * b) * Real.exp (-s * (t - b)) = Real.exp (-s * t) := by rw [← Real.exp_add]; congr 1; ring
    have hρ : lineDensity p s * (imageDensity p L s / lineDensity p s) = imageDensity p L s := by
      field_simp [(lineDensity_pos hp₀ hs).ne']
    calc
      W s * R s = (lineDensity p s * (imageDensity p L s / lineDensity p s)) *
          polyB s * (Real.exp (-s * b) * Real.exp (-s * (t - b))) := by unfold W R; ring
      _ = _ := by rw [hρ,he]
  have hPeq (s : ℝ) (hs : 0 < s) : W s * Q s * R s =
      b * (imageDensity p L s * polyB s * Real.exp (-s * t)) -
        σ * (imageDensity p L s * polyA s * Real.exp (-s * t)) := by
    rw [mul_right_comm,hReq s hs]
    unfold Q
    field_simp [(polyB_pos hs).ne']
  have hQA : IntegrableOn (fun s => lineDensity p s * polyA s * Real.exp (-s * b)) (Ioi 0) :=
    pureSpectralPeano_integrable hp₀ hb .a
  have hIA : IntegrableOn (fun s => imageDensity p L s * polyA s * Real.exp (-s * t)) (Ioi 0) :=
    spectralPeano_integrable hp₀ hL ht₀ .a
  have hIB : IntegrableOn (fun s => imageDensity p L s * polyB s * Real.exp (-s * t)) (Ioi 0) :=
    spectralPeano_integrable hp₀ hL ht₀ .b
  have hQ : IntegrableOn (fun s => W s * Q s) (Ioi 0) := by
    apply ((hW.const_mul b).sub (hQA.const_mul σ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hQeq s hs).symm
  have hR : IntegrableOn (fun s => W s * R s) (Ioi 0) := by
    apply hIB.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hReq s hs).symm
  have hP' : IntegrableOn (fun s => W s * Q s * R s) (Ioi 0) := by
    apply ((hIB.const_mul b).sub (hIA.const_mul σ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hPeq s hs).symm
  have hSeed : (∫ s : ℝ in Ioi 0, W s * Q s) < 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hQeq s (mem_Ioi.mp hs)),
      integral_sub (hW.const_mul b) (hQA.const_mul σ),integral_const_mul,integral_const_mul]
    have ⟨hA,hB⟩ := pureSpectralPeano_eq hp₀ hb
    change b * (∫ s : ℝ in Ioi 0, lineDensity p s * polyB s * Real.exp (-s * b)) - _ < 0
    rw [hA,hB]
    exact sub_neg.mpr (highIncident_purePeano_ratio (by linarith only [hp]) hP hb hbU)
  have h := integral_negative_of_antitone_tilt hW hQ hR hP' hW₀ hR₀ hQM hRM hSeed
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hPeq s (mem_Ioi.mp hs)),
    integral_sub (hIB.const_mul b) (hIA.const_mul σ),integral_const_mul,integral_const_mul] at h
  exact sub_neg.mp (by simpa only [imageMoment,imageMomentWeight,densityPolynomial,pow_zero,one_mul] using h)

end ACS12.GammaMeasure

end HighIncidentActual

section ExponentialBounds

namespace ACS12
open Set CenteredCircle.AllN

private theorem quotient_increases {f q : ℝ → ℝ} {k : ℕ}
    (hq : ∀ x : ℝ, 0 ≤ x → 0 < q x)
    (h : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (Real.exp x * x ^ k / q x ^ 2) x)
    {x : ℝ} (hx : 0 < x) : f 0 < f x := by
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      rw [(h t ht.le).deriv]
      have hqt := hq t ht.le
      positivity
  exact hm self_mem_Ici hx.le hx

private theorem inverse_shift {s : ℝ} (hs : 0 < s) :
    (1 - Real.exp (-s))⁻¹ = 1 + 1 / (Real.exp s - 1) := by
  have h := expTail_den_pos hs
  rw [Real.exp_neg, show 1 - (Real.exp s)⁻¹ = (Real.exp s - 1) / (Real.exp s) by
    rw [sub_div, div_self (Real.exp_ne_zero s), one_div], inv_div]
  field_simp [h.ne']
  ring

namespace Pressure

theorem bose_lower_pade {s : ℝ} (hs : 0 < s) :
    1 / s - 1 / 2 + 5 * s / (60 + s ^ 2) < 1 / (Real.exp s - 1) := by
  let P (x : ℝ) := 120 - 60*x + 12*x^2 - x^3
  let Q (x : ℝ) := 120 + 60*x + 12*x^2 + x^3
  have hQ (x : ℝ) (hx : 0 ≤ x) : 0 < Q x := by dsimp [Q]; positivity
  let f (x : ℝ) := -(Real.exp x * P x / Q x)
  have hD (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (Real.exp x * x ^ 6 / Q x ^ 2) x := by
    have h := hasDerivAt_id x
    have hP' := (((h.const_mul 60).const_sub 120).add ((h.pow 2).const_mul 12)).sub (h.pow 3)
    have hQ' := (((h.const_mul 60).const_add 120).add ((h.pow 2).const_mul 12)).add (h.pow 3)
    refine ((((Real.hasDerivAt_exp x).mul hP').div hQ' (hQ x hx).ne').neg).congr_deriv ?_
    simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Q]
    ring
  have hu := quotient_increases hQ hD hs
  have hb : Real.exp s * P s / Q s < 1 := by
    change -(Real.exp 0 * P 0 / Q 0) < -(Real.exp s * P s / Q s) at hu
    rw [neg_lt_neg_iff] at hu
    simpa only [show Real.exp 0 * P 0 / Q 0 = 1 by norm_num [P,Q]] using hu
  have hG := (div_lt_iff₀ (hQ s hs.le)).mp hb
  dsimp [P,Q] at hG
  apply (lt_div_iff₀ (expTail_den_pos hs)).mpr
  apply (mul_lt_mul_iff_left₀ (show 0 < 2 * s * (60 + s ^ 2) by positivity)).mp
  have hB : 0 < 60 + s ^ 2 := by positivity
  field_simp [hs.ne',hB.ne']
  nlinarith only [hG]

end Pressure
namespace GammaMeasure

theorem bose_inverse_B2 {s : ℝ} (hs : 0 < s) :
    (1 - Real.exp (-s))⁻¹ < s⁻¹ + 1 / 2 + s / 12 := by
  let P (x : ℝ) := 12 - 6*x + x^2
  let Q (x : ℝ) := 12 + 6*x + x^2
  have hQ (x : ℝ) (hx : 0 ≤ x) : 0 < Q x := by dsimp [Q]; positivity
  let f (x : ℝ) := Real.exp x * P x / Q x
  have hD (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (Real.exp x * x ^ 4 / Q x ^ 2) x := by
    have h := hasDerivAt_id x
    have hP' := ((h.const_mul 6).const_sub 12).add (h.pow 2)
    have hQ' := ((h.const_mul 6).const_add 12).add (h.pow 2)
    refine (((Real.hasDerivAt_exp x).mul hP').div hQ' (hQ x hx).ne').congr_deriv ?_
    simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Q]
    ring
  have hu := quotient_increases hQ hD hs
  rw [show f 0 = 1 by norm_num [f,P,Q]] at hu
  have hG := (lt_div_iff₀ (hQ s hs.le)).mp hu
  dsimp [P,Q] at hG
  rw [inverse_shift hs]
  have h := expTail_den_pos hs
  apply (mul_lt_mul_iff_left₀ (show 0 < 12*s*(Real.exp s-1) by positivity)).mp
  field_simp [hs.ne',h.ne']
  nlinarith only [hG]

theorem bose_inverse_B4 {s : ℝ} (hs : 0 < s) :
    s⁻¹ + 1 / 2 + s / 12 - s ^ 3 / 720 < (1 - Real.exp (-s))⁻¹ := by
  have hd : 0 < 60 + s ^ 2 := by positivity
  have ht : s / 12 - s ^ 3 / 720 ≤ 5 * s / (60 + s ^ 2) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [show 0 < s ^ 5 by positivity]
  rw [inverse_shift hs]
  have h := Pressure.bose_lower_pade hs
  rw [one_div s] at h
  linarith only [ht,h]

end GammaMeasure
end ACS12

namespace ACS12.Pressure
open CenteredCircle.AllN

theorem bose_slope_le_inv_sq {s : ℝ} (hs : 0 < s) :
    Real.exp s / (Real.exp s - 1) ^ 2 ≤ 1 / s ^ 2 := by
  have hS := Real.self_lt_sinh_iff.mpr (half_pos hs)
  rw [Real.sinh_eq] at hS
  have hE : Real.exp (s / 2) * (Real.exp (s / 2) - Real.exp (-(s / 2))) = Real.exp s - 1 := by
    rw [mul_sub,← Real.exp_add,← Real.exp_add,show s / 2 + s / 2 = s by ring,add_neg_cancel,Real.exp_zero]
  have hP := mul_lt_mul_of_pos_left (show s < Real.exp (s / 2) - Real.exp (-(s / 2)) by linarith only [hS])
    (Real.exp_pos (s / 2))
  rw [hE] at hP
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp (s / 2) * s) hP.le 2
  rw [mul_pow,← Real.exp_nat_mul] at hSq
  norm_num at hSq
  rw [show (2 : ℝ) * (s / 2) = s by ring] at hSq
  apply (div_le_div_iff₀ (sq_pos_of_pos (expTail_den_pos hs)) (sq_pos_of_pos hs)).mpr
  simpa only [one_mul] using hSq

end ACS12.Pressure

end ExponentialBounds

section IncidentIntegral

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory Polynomial CenteredCircle.AllN
open GammaDeficit (lineDensity)

noncomputable def incidentCorrectionRaw (u c s : ℝ) : ℝ :=
  1 + c - (u + c) * expHeadFactor s + c * s

noncomputable def incidentCorrectionTest (u c s : ℝ) : ℝ := max 0 (incidentCorrectionRaw u c s)

theorem incidentCorrection_measurable (u c : ℝ) : Measurable (incidentCorrectionTest u c) := by
  unfold incidentCorrectionTest incidentCorrectionRaw expHeadFactor
  fun_prop

theorem incidentCorrection_antitone {u c : ℝ} (hc : 0 ≤ c) (hcu : c ≤ u) :
    AntitoneOn (incidentCorrectionTest u c) (Ioi 0) := by
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt (incidentCorrectionRaw u c)
      (-(u + c) * (1 - BoseShape.C s) + c) s := by
    have hE : HasDerivAt expHeadFactor (1 - BoseShape.C s) s := by
      have h := (hasDerivAt_id s).add (BoseShape.expTail_derivative hs)
      apply (show HasDerivAt (fun x => x + expTailFactor x) (1 - BoseShape.C s) s from
        h.congr_deriv (by ring)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact expHeadFactor_eq_add_expTail hx
    exact (((hE.const_mul (u + c)).const_sub (1 + c)).add ((hasDerivAt_id s).const_mul c))
      |>.congr_deriv (by ring)
  have hRaw : AntitoneOn (incidentCorrectionRaw u c) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun s hs => (hD s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs₀ : 0 < s := interior_subset hs
      rw [(hD s hs₀).deriv]
      have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - BoseShape.C s by
        linarith only [boseC_lt_half hs₀]) (show 0 ≤ u + c by linarith only [hc,hcu])
      linarith only [h,hcu]
  exact fun s hs t ht hst => max_le_max le_rfl (hRaw hs ht hst)

theorem incidentCorrection_mono_coeff {u c d s : ℝ} (hs : 0 < s) (hcd : c ≤ d) :
    incidentCorrectionTest u c s ≤ incidentCorrectionTest u d s := by
  have hB : expTailFactor s ≤ 1 := by
    unfold expTailFactor
    exact (div_le_one (expTail_den_pos hs)).mpr (by linarith only [Real.add_one_le_exp s])
  unfold incidentCorrectionTest incidentCorrectionRaw
  rw [expHeadFactor_eq_add_expTail hs]
  exact max_le_max le_rfl (by nlinarith only [mul_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr hB)])

theorem incidentCorrection_le {u c s : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    incidentCorrectionTest u c s ≤ 1 + c := by
  have hE : s ≤ expHeadFactor s := by
    rw [expHeadFactor_eq_add_expTail hs]
    exact le_add_of_nonneg_right (div_nonneg hs.le (expTail_den_pos hs).le)
  have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ u + c by positivity)
  unfold incidentCorrectionTest incidentCorrectionRaw
  exact max_le (by positivity) (by nlinarith only [h,mul_nonneg hu hs.le])

noncomputable def incidentCorrectionWeight (s : ℝ) : ℝ := s * Real.exp (-s)

theorem incidentCorrectionWeight_integrable : IntegrableOn incidentCorrectionWeight (Ioi 0) := by
  unfold incidentCorrectionWeight
  simpa only [pow_one,mul_one] using expMoment_nat_integrable 1 (c := 1) zero_lt_one

theorem incidentCorrection_integrable {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) :
    IntegrableOn (fun s => incidentCorrectionWeight s * incidentCorrectionTest u c s) (Ioi 0) := by
  have hM : Measurable (fun s => incidentCorrectionWeight s * incidentCorrectionTest u c s) :=
    (by unfold incidentCorrectionWeight; fun_prop : Measurable incidentCorrectionWeight).mul (incidentCorrection_measurable u c)
  apply (incidentCorrectionWeight_integrable.const_mul (1 + c)).mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hW : 0 ≤ incidentCorrectionWeight s := mul_nonneg (show 0 < s from hs).le (Real.exp_pos _).le
  have hT : 0 ≤ incidentCorrectionTest u c s := le_max_left _ _
  rw [Real.norm_of_nonneg (mul_nonneg hW hT),mul_comm (1 + c)]
  exact mul_le_mul_of_nonneg_left (incidentCorrection_le hs hu hc) hW

private theorem highIncident_head_lower {s D : ℝ} (hs : 0 < s)
    (h : D * (60 + s ^ 2) ≤ 5) : 1 + s / 2 + D * s ^ 2 ≤ expHeadFactor s := by
  have hB := mul_le_mul_of_nonneg_left (Pressure.bose_lower_pade hs).le hs.le
  have hC : D ≤ 5 / (60 + s ^ 2) := (le_div_iff₀ (by positivity)).mpr h
  have hC' := mul_le_mul_of_nonneg_right hC (sq_nonneg s)
  have hE : s * (1 / s) = 1 := by field_simp [hs.ne']
  rw [expHeadFactor_eq_add_expTail hs]
  unfold expTailFactor
  simp only [mul_add,mul_sub,hE,mul_one_div] at hB
  rw [show s * (5 * s / (60 + s ^ 2)) = 5 / (60 + s ^ 2) * s ^ 2 by ring] at hB
  linarith only [hB,hC']

private theorem exp_poly_correction_integral (A B C T : ℝ) :
    (∫ s in (0 : ℝ)..T, incidentCorrectionWeight s * (A - B * s - C * s ^ 2)) =
      A - 2 * B - 6 * C + Real.exp (-T) *
        (-A * (T + 1) + B * (T ^ 2 + 2 * T + 2) + C * (T ^ 3 + 3 * T ^ 2 + 6 * T + 6)) := by
  let P : ℝ[X] := -Polynomial.C A * (X + 1) + Polynomial.C B * (X ^ 2 + 2 * X + 2) +
    Polynomial.C C * (X ^ 3 + 3 * X ^ 2 + 6 * X + 6)
  let F (s : ℝ) := Real.exp (-s) * P.eval s
  have hD (s : ℝ) : HasDerivAt F (incidentCorrectionWeight s * (A - B * s - C * s ^ 2)) s := by
    refine ((((hasDerivAt_id s).neg.exp).mul (P.hasDerivAt s))).congr_deriv ?_
    simp only [P,incidentCorrectionWeight,derivative_add,derivative_mul,derivative_neg,derivative_pow,
      derivative_C,derivative_X,derivative_ofNat,derivative_one,eval_zero,eval_one,zero_mul,zero_add,add_zero,eval_add,eval_mul,eval_neg,
      eval_pow,eval_C,eval_X,eval_ofNat,Pi.neg_apply,id_eq,Nat.cast_ofNat,mul_one]
    ring
  have hC : Continuous (fun s => incidentCorrectionWeight s * (A - B * s - C * s ^ 2)) := by
    unfold incidentCorrectionWeight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hC.intervalIntegrable _ _)]
  norm_num [F,P]
  ring

theorem incidentCorrection_raw_le_poly {u c C T s : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hCoeff : C * (60 + T ^ 2) ≤ 5 * (u + c)) (hs : 0 < s) (hsT : s ≤ T) :
    incidentCorrectionRaw u c s ≤ 1 - u - (u - c) / 2 * s - C * s ^ 2 := by
  have hU : 0 ≤ u + c := add_nonneg hu hc
  have hD := highIncident_head_lower hs (D := 5 / (60 + T ^ 2)) (by
    have h := pow_le_pow_left₀ hs.le hsT 2
    calc
      _ ≤ (5 / (60 + T ^ 2)) * (60 + T ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
      _ = 5 := div_mul_cancel₀ _ (by positivity))
  have hK := mul_le_mul_of_nonneg_left hD hU
  have hC : C ≤ (u + c) * (5 / (60 + T ^ 2)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr (hCoeff.trans_eq (mul_comm _ _))
  have hW := mul_le_mul_of_nonneg_right hC (sq_nonneg s)
  unfold incidentCorrectionRaw
  nlinarith only [hK,hW]

theorem incidentCorrection_integral_le_poly {u c C T : ℝ} {w : ℝ → ℝ}
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hcu : c ≤ u)
    (hw : IntegrableOn w (Ioi 0)) (hw₀ : ∀ s > 0, 0 ≤ w s)
    (hT : 0 < T) (hCut : incidentCorrectionRaw u c T ≤ 0)
    (hCoeff : C * (60 + T ^ 2) ≤ 5 * (u + c))
    (hPos : ∀ s ∈ Ioc 0 T, 0 ≤ 1 - u - (u - c) / 2 * s - C * s ^ 2) :
    (∫ s : ℝ in Ioi 0, w s * incidentCorrectionTest u c s) ≤
      ∫ s in (0 : ℝ)..T, w s * (1 - u - (u - c) / 2 * s - C * s ^ 2) := by
  let Q (s : ℝ) := 1 - u - (u - c) / 2 * s - C * s ^ 2
  have hRaw (s : ℝ) (hs : 0 < s) (hsT : s ≤ T) : incidentCorrectionRaw u c s ≤ Q s :=
    incidentCorrection_raw_le_poly hu hc hCoeff hs hsT
  have hI : IntegrableOn (fun s => w s * incidentCorrectionTest u c s) (Ioi 0) := by
    apply (hw.const_mul (1 + c)).mono'
      (hw.aestronglyMeasurable.mul (incidentCorrection_measurable u c).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change ‖w s * incidentCorrectionTest u c s‖ ≤ (1 + c) * w s
    have hT₀ : 0 ≤ incidentCorrectionTest u c s := le_max_left _ _
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ s hs) hT₀),mul_comm (1 + c)]
    exact mul_le_mul_of_nonneg_left (incidentCorrection_le hs hu hc) (hw₀ s hs)
  have hSet : Ioc (0 : ℝ) T ⊆ Ioi 0 := fun _ hs => hs.1
  have hJ : IntegrableOn (fun s => w s * Q s) (Ioc 0 T) := by
    have hQ : Continuous Q := by unfold Q; fun_prop
    have hB : 0 ≤ (u - c) / 2 := by linarith only [hcu]
    have hBound : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖Q s‖ ≤ 1 - u + |C| * T ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (hPos s hs)]
      have hSq := pow_le_pow_left₀ hs.1.le hs.2 2
      have hAbs := (mul_le_mul_of_nonneg_right (neg_le_abs C) (sq_nonneg s)).trans
        (mul_le_mul_of_nonneg_left hSq (abs_nonneg C))
      nlinarith only [hAbs,mul_nonneg hB hs.1.le]
    simpa only [IntegrableOn, mul_comm] using (hw.mono_set hSet).bdd_mul hQ.measurable.aestronglyMeasurable hBound
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi hSet ?_,
    intervalIntegral.integral_of_le hT.le]
  · exact setIntegral_mono_on (hI.mono_set hSet) hJ measurableSet_Ioc (fun s hs =>
      mul_le_mul_of_nonneg_left (max_le (hPos s hs) (hRaw s hs.1 hs.2)) (hw₀ s hs.1))
  · intro s hs
    have h := incidentCorrection_antitone hc hcu (mem_Ioi.mpr hT) hs.1 (le_of_not_ge fun hh => hs.2 ⟨hs.1,hh⟩)
    have h0 : incidentCorrectionTest u c T = 0 := max_eq_left hCut
    rw [h0] at h
    rw [le_antisymm h (le_max_left _ _),mul_zero]

theorem incidentCorrection_one_fourth_lt :
    (∫ s : ℝ in Ioi 0, incidentCorrectionWeight s * incidentCorrectionTest (1 / 4) (1 / 8) s) < 9 / 16 := by
  have hCut : incidentCorrectionRaw (1 / 4) (1 / 8) (9 / 2) ≤ 0 := by
    have hH := highIncident_head_lower (s := 9 / 2) (D := 20 / 321) (by norm_num) (by norm_num)
    unfold incidentCorrectionRaw
    linarith only [hH]
  have h := incidentCorrection_integral_le_poly (C := 1 / 48) (T := 9 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num) incidentCorrectionWeight_integrable (fun s hs => mul_nonneg hs.le (Real.exp_pos _).le)
    (by norm_num) hCut (by norm_num) (by
      intro s hs
      have hSq := pow_le_pow_left₀ hs.1.le hs.2 2
      linarith only [hs.2,hSq])
  rw [exp_poly_correction_integral] at h
  have hE : Real.exp (-(9 / 2)) < 8 / 215 := by
    rw [Real.exp_neg, show (8 : ℝ) / 215 = (215 / 8)⁻¹ by norm_num]
    apply inv_strictAnti₀ (by norm_num)
    have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 2 by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h3
    linarith only [h3]
  linarith only [h,hE]

end ACS12.GammaMeasure

end IncidentIntegral

section PressureLikelihood

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN

theorem likelihood_test_mono {d₁ d₂ T : ℝ → ℝ}
    (h₁ : IntegrableOn d₁ (Ioi 0)) (h₂ : IntegrableOn d₂ (Ioi 0))
    (hT₁ : IntegrableOn (fun s => d₁ s * T s) (Ioi 0))
    (hT₂ : IntegrableOn (fun s => d₂ s * T s) (Ioi 0))
    (hP : ∀ s > 0, 0 < d₁ s)
    (hRatio : MonotoneOn (fun s => d₂ s / d₁ s) (Ioi 0)) (hT : MonotoneOn T (Ioi 0)) :
    (∫ s : ℝ in Ioi 0, d₁ s * T s) * (∫ s : ℝ in Ioi 0, d₂ s) ≤
      (∫ s : ℝ in Ioi 0, d₂ s * T s) * (∫ s : ℝ in Ioi 0, d₁ s) := by
  let F (s : ℝ) := d₂ s * T s
  let H (s : ℝ) := d₁ s * T s
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hOrdered (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (h : s ≤ t) :
      0 ≤ F s * d₁ t + F t * d₁ s - H s * d₂ t - H t * d₂ s := by
    have h₀ := hRatio hs ht h
    have h₁ := (div_le_div_iff₀ (hP s hs) (hP t ht)).mp h₀
    have hR : 0 ≤ d₁ s * d₂ t - d₁ t * d₂ s := by linarith only [h₁]
    have hS := sub_nonneg.mpr (hT hs ht h)
    have hE : (T t - T s) * (d₁ s * d₂ t - d₁ t * d₂ s) =
        F s * d₁ t + F t * d₁ s - H s * d₂ t - H t * d₂ s := by
      dsimp only [F,H]
      ring
    exact hE ▸ mul_nonneg hS hR
  have hPair : ∀ᵐ s ∂μ, ∀ᵐ t ∂μ, 0 ≤ F s * d₁ t + F t * d₁ s - H s * d₂ t - H t * d₂ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rcases le_total s t with h | h
    · exact hOrdered s t hs ht h
    · linarith only [hOrdered t s ht hs h]
  exact integral_product_comparison hT₂ h₁ hT₁ h₂ hPair

theorem likelihood_test_anti {d₁ d₂ T : ℝ → ℝ}
    (h₁ : IntegrableOn d₁ (Ioi 0)) (h₂ : IntegrableOn d₂ (Ioi 0))
    (hT₁ : IntegrableOn (fun s => d₁ s * T s) (Ioi 0))
    (hT₂ : IntegrableOn (fun s => d₂ s * T s) (Ioi 0))
    (hP : ∀ s > 0, 0 < d₁ s)
    (hRatio : MonotoneOn (fun s => d₂ s / d₁ s) (Ioi 0)) (hT : AntitoneOn T (Ioi 0)) :
    (∫ s : ℝ in Ioi 0, d₂ s * T s) * (∫ s : ℝ in Ioi 0, d₁ s) ≤
      (∫ s : ℝ in Ioi 0, d₁ s * T s) * (∫ s : ℝ in Ioi 0, d₂ s) := by
  have hT₁' : IntegrableOn (fun s => d₁ s * (-T s)) (Ioi 0) := by simpa only [mul_neg, Pi.neg_def] using hT₁.neg
  have hT₂' : IntegrableOn (fun s => d₂ s * (-T s)) (Ioi 0) := by simpa only [mul_neg, Pi.neg_def] using hT₂.neg
  have h := likelihood_test_mono h₁ h₂ hT₁' hT₂' hP hRatio (fun s hs t ht h => neg_le_neg (hT hs ht h))
  simp only [mul_neg,integral_neg,neg_mul] at h
  exact neg_le_neg_iff.mp h

end ACS12.Pressure

end PressureLikelihood

section IncidentLaw

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaDeficit (lineDensity_exp_integral)

noncomputable def incidentCorrectionIntegral (p L u c : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, imageDensity p L s * Real.exp (-s) * incidentCorrectionTest u c s

theorem incidentCorrectionIntegral_integrable {p L u c : ℝ} (hp : 0 < p) (hL : 0 < L) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    IntegrableOn (fun s => imageDensity p L s * Real.exp (-s) * incidentCorrectionTest u c s) (Ioi 0) := by
  have hM : Measurable (fun s => imageDensity p L s * Real.exp (-s) * incidentCorrectionTest u c s) :=
    (((continuous_imageDensity hp hL).measurable.mul (by fun_prop)).mul (incidentCorrection_measurable u c))
  have hB : IntegrableOn (fun s => imageDensity p L s * Real.exp (-s)) (Ioi 0) := by
    simpa only [mul_one] using imagePotential_integrable hp hL zero_lt_one
  apply (hB.const_mul (1 + c)).mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hW := mul_nonneg (imageDensity_pos hp hL hs).le (Real.exp_pos (-s)).le
  have hT : 0 ≤ incidentCorrectionTest u c s := le_max_left _ _
  rw [Real.norm_of_nonneg (mul_nonneg hW hT)]
  have h := mul_le_mul_of_nonneg_left (incidentCorrection_le hs hu hc) hW
  nlinarith only [h]

theorem incidentCorrectionIntegral_lt {p L c : ℝ} (hp : 2 ≤ p) (hL : 0 < L)
    (hc : 0 ≤ c) (hcU : c ≤ 1 / 8) :
    incidentCorrectionIntegral p L (1 / 4) c < imagePotential p L 1 * (9 / 16) := by
  let W := incidentCorrectionWeight
  let V (s : ℝ) := imageDensity p L s * Real.exp (-s)
  let T := incidentCorrectionTest (1 / 4) c
  have hp₀ : 0 < p := by linarith only [hp]
  have hu₀ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hc' : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have hcu : c ≤ 1 / 4 := hcU.trans (by norm_num)
  have hV : IntegrableOn V (Ioi 0) := by simpa only [V,mul_one] using imagePotential_integrable hp₀ hL zero_lt_one
  have hR : MonotoneOn (fun s => V s / W s) (Ioi 0) := by
    have he (s : ℝ) : V s / W s = imageDensity p L s / s := by
      unfold V W incidentCorrectionWeight
      exact mul_div_mul_right _ _ (Real.exp_ne_zero _)
    intro x hx y hy hxy
    change V x / W x ≤ V y / W y
    rw [he x,he y]
    exact imageDensity_div_monotone hp hL hx hy hxy
  have hW₁ : (∫ s : ℝ in Ioi 0, W s) = 1 := by
    have he (s : ℝ) : W s = GammaDeficit.lineDensity 2 s * Real.exp (-s * 1) := by
      unfold W incidentCorrectionWeight GammaDeficit.lineDensity
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => he s),
      lineDensity_exp_integral (by norm_num : (0 : ℝ) < 2) zero_lt_one,Real.one_rpow]
  have hV₁ : (∫ s : ℝ in Ioi 0, V s) = imagePotential p L 1 := by
    simp only [V,imagePotential,mul_one]
  have h := Pressure.likelihood_test_anti incidentCorrectionWeight_integrable hV
    (incidentCorrection_integrable hu₀ hc) (incidentCorrectionIntegral_integrable hp₀ hL hu₀ hc)
    (fun s hs => mul_pos hs (Real.exp_pos _)) hR (incidentCorrection_antitone hc hcu)
  rw [hW₁,hV₁,mul_one] at h
  have hT : (∫ s : ℝ in Ioi 0, W s * T s) ≤ ∫ s : ℝ in Ioi 0, W s * incidentCorrectionTest (1 / 4) (1 / 8) s := by
    apply integral_mono_ae (incidentCorrection_integrable hu₀ hc) (incidentCorrection_integrable hu₀ hc')
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_le_mul_of_nonneg_left (incidentCorrection_mono_coeff hs hcU)
      (mul_nonneg (show 0 < s from hs).le (Real.exp_pos _).le)
  exact h.trans_lt (mul_lt_mul_of_pos_right (hT.trans_lt incidentCorrection_one_fourth_lt)
    (imagePotential_pos hp₀ hL zero_lt_one)) |>.trans_eq (mul_comm _ _)

end ACS12.GammaMeasure

end IncidentLaw

section PressureMaxPacking

namespace ACS12.Pressure

open Set CenteredCircle.AllN

private theorem periodicDen_mono {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    periodicDen a s ≤ periodicDen b s := by
  unfold periodicDen
  exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hs.le))) _

private theorem packedSample_le {s x y m Q : ℝ} (hs : 0 < s) (hm : 0 < m) (hM : m ≤ Q) (h : m ≤ y - x) :
    m * Real.exp (-s * x) ≤ (Q / periodicDen Q s) * (Real.exp (-s * x) - Real.exp (-s * y)) := by
  have hQ := hm.trans_le hM
  have hDenM := periodicDen_pos hm hs
  have hDenQ := periodicDen_pos hQ hs
  have hF := strictMonoOn_expHeadFactor.monotoneOn (show s * m ∈ Ioi 0 from mul_pos hs hm)
    (show s * Q ∈ Ioi 0 from mul_pos hs hQ) (mul_le_mul_of_nonneg_left hM hs.le)
  have hA : m / periodicDen m s ≤ Q / periodicDen Q s := by
    apply (mul_le_mul_iff_right₀ hs).mp
    simp only [expHeadFactor,periodicDen,← mul_div_assoc,neg_mul] at hF ⊢
    exact hF
  have hB := (div_le_iff₀ hDenM).mp hA
  have hC := mul_le_mul_of_nonneg_left (periodicDen_mono hs h) (div_nonneg hQ.le hDenQ.le)
  have hE : Real.exp (-s * x) - Real.exp (-s * y) = Real.exp (-s * x) * periodicDen (y - x) s := by
    unfold periodicDen
    rw [mul_sub,mul_one,← Real.exp_add]
    congr 2
    ring
  rw [hE]
  have hT := mul_le_mul_of_nonneg_right (hB.trans hC) (Real.exp_pos (-s * x)).le
  nlinarith only [hT]

theorem rayWeight_packed_le {n : ℕ} (hn : 0 < n) {L Q s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (m d : Fin n → ℝ) (hm : ∀ j, 0 < m j) (hM : ∀ j, m j ≤ Q)
    (hd : Function.Injective d) (hd₀ : ∀ j, Q ≤ d j) (hdL : ∀ j, d j ≤ L)
    (hGap : ∀ i j, d i < d j → m i ≤ d j - d i) :
    rayWeight L m d s ≤ Q * (Real.exp (-s * Q) / periodicDen Q s) := by
  let i₀ : Fin n := ⟨0,hn⟩
  let σ := Tuple.sort d
  let t (j : ℕ) := if h : j < n then d (σ ⟨j,h⟩) else d (σ i₀) + L
  have hQ := (hm i₀).trans_le (hM i₀)
  have ht : StrictMono (d ∘ σ) := (Tuple.monotone_sort d).strictMono_of_injective (hd.comp σ.injective)
  have h0 : t 0 = d (σ i₀) := dif_pos hn
  have hN : t n = t 0 + L := by unfold t; rw [dif_neg (lt_irrefl n),dif_pos hn]
  have hStep (j : Fin n) : m (σ j) ≤ t (j.val + 1) - t j.val := by
    unfold t
    rw [dif_pos j.isLt]
    split_ifs with h
    · exact hGap (σ j) (σ ⟨j.val + 1,h⟩) (ht (show j < (⟨j.val + 1,h⟩ : Fin n) from Nat.lt_succ_self _))
    · linarith only [hdL (σ j),hd₀ (σ i₀),hM (σ j)]
  have hBound (j : Fin n) :
      m (σ j) * Real.exp (-s * t j.val) ≤ (Q / periodicDen Q s) *
        (Real.exp (-s * t j.val) - Real.exp (-s * t (j.val + 1))) :=
    packedSample_le hs (hm (σ j)) (hM (σ j)) (hStep j)
  have hS := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hBound j)
  have hLeft : (∑ j : Fin n, m (σ j) * Real.exp (-s * t j.val)) =
      ∑ j : Fin n, m j * Real.exp (-s * d j) := by
    calc
      _ = ∑ j : Fin n, m (σ j) * Real.exp (-s * d (σ j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show t j.val = d (σ j) from dif_pos j.isLt]
      _ = _ := Equiv.sum_comp σ (fun j => m j * Real.exp (-s * d j))
  let f (j : ℕ) := Real.exp (-s * t j)
  have hTel : (∑ j : Fin n, (f j.val - f (j.val + 1))) = f 0 - f n := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j + 1))]
    exact (Finset.sum_range_sub' f n).trans (by simp)
  rw [hLeft,← Finset.mul_sum,hTel] at hS
  have hE : f 0 - f n = Real.exp (-s * t 0) * periodicDen L s := by
    dsimp only [f]
    rw [hN,mul_add,Real.exp_add,periodicDen]
    ring
  rw [hE] at hS
  have hDen := periodicDen_pos hL hs
  unfold rayWeight
  simp only [← mul_div_assoc,← Finset.sum_div]
  apply (div_le_iff₀ hDen).mpr
  have hT : Real.exp (-s * t 0) ≤ Real.exp (-s * Q) := by
    rw [h0]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hd₀ (σ i₀)) (neg_nonpos.mpr hs.le))
  have hComparisonBound := mul_le_mul_of_nonneg_left hT (div_nonneg hQ.le (periodicDen_pos hQ hs).le)
  have hP := mul_le_mul_of_nonneg_right hComparisonBound hDen.le
  calc
    _ ≤ (Q / periodicDen Q s * Real.exp (-s * t 0)) * periodicDen L s := hS.trans_eq (by ring)
    _ ≤ (Q / periodicDen Q s * Real.exp (-s * Q)) * periodicDen L s := hP
    _ = _ := by ring

theorem maximum_rays_le {n : ℕ} (hn : 2 ≤ n) (S : AnchoredCircleSource (Fin n))
    (hc : S.HasCircularMassCaps) (i : Fin n) (hM : ∀ j, S.mass j ≤ S.mass i) {s : ℝ} (hs : 0 < s) :
    let Q := S.mass i
    let B := Q * (Real.exp (-s * Q) / periodicDen Q s)
    leftRay S i s ≤ B ∧ rightRay S i s ≤ B := by
  let Q := S.mass i
  have hOther : ∃ j : Fin n, j ≠ i := by
    by_contra! h
    have hA : (⟨0,by omega⟩ : Fin n) = i := h _
    have hB : (⟨1,by omega⟩ : Fin n) = i := h _
    have hEq := congrArg Fin.val (hA.trans hB.symm)
    exact Nat.zero_ne_one hEq
  obtain ⟨j,hji⟩ := hOther
  have hQL : Q ≤ S.period :=
    (S.forwardDistance_caps hc hji.symm).1.trans (S.forwardDistance_le_period i j)
  have hF (j : Fin n) : Q ≤ S.forwardDistance i j := by
    by_cases h : j = i
    · simpa only [h,S.forwardDistance_self] using hQL
    · exact (S.forwardDistance_caps hc (Ne.symm h)).1
  have hB (j : Fin n) : Q ≤ S.forwardDistance j i := by
    by_cases h : j = i
    · simpa only [h,S.forwardDistance_self] using hQL
    · exact (S.forwardDistance_caps hc h).2
  have hForward (j k : Fin n) (hjk : S.forwardDistance i j < S.forwardDistance i k) :
      S.mass j ≤ S.forwardDistance i k - S.forwardDistance i j := by
    have hj : j ≠ i := by
      intro h
      subst j
      rw [S.forwardDistance_self] at hjk
      exact not_lt_of_ge (S.forwardDistance_le_period i k) hjk
    by_cases hk : k = i
    · subst k
      rw [S.forwardDistance_self,← S.forwardDistance_flip (Ne.symm hj)]
      exact (S.forwardDistance_caps hc hj).1
    · have h := S.forwardDistance_adjacent_split (Ne.symm hj) (Ne.symm hk) hjk
      have hNe : j ≠ k := fun he => hjk.ne (congrArg (S.forwardDistance i) he)
      have hM := (S.forwardDistance_caps hc hNe).1
      linarith only [hM,h]
  have hBackward (j k : Fin n) (hjk : S.forwardDistance j i < S.forwardDistance k i) :
      S.mass j ≤ S.forwardDistance k i - S.forwardDistance j i := by
    have hj : j ≠ i := by
      intro h
      subst j
      rw [S.forwardDistance_self] at hjk
      exact not_lt_of_ge (S.forwardDistance_le_period k i) hjk
    by_cases hk : k = i
    · subst k
      rw [S.forwardDistance_self,← S.forwardDistance_flip hj]
      exact (S.forwardDistance_caps hc (Ne.symm hj)).2
    · have hJ := S.forwardDistance_flip hj
      have hK := S.forwardDistance_flip hk
      have hOrder : S.forwardDistance i k < S.forwardDistance i j := by linarith only [hJ,hK,hjk]
      have h := S.forwardDistance_adjacent_split (Ne.symm hk) (Ne.symm hj) hOrder
      have hNe : k ≠ j := fun he => hOrder.ne (congrArg (S.forwardDistance i) he)
      have hM := (S.forwardDistance_caps hc hNe).2
      linarith only [hM,h,hJ,hK]
  exact ⟨rayWeight_packed_le (by omega) S.period_pos hs S.mass _ S.mass_pos hM
      (S.backwardDistance_injective i) hB (fun j => S.forwardDistance_le_period j i) hBackward,
    rayWeight_packed_le (by omega) S.period_pos hs S.mass _ S.mass_pos hM
      (S.forwardDistance_injective i) hF (S.forwardDistance_le_period i) hForward⟩

end ACS12.Pressure

end PressureMaxPacking

section PressureBose

namespace ACS12.Pressure

open Set CenteredCircle.AllN

noncomputable def pressureBose (Q s : ℝ) : ℝ :=
  Q * (Real.exp (-s * Q) / periodicDen Q s)

theorem pressureBose_pos {Q s : ℝ} (hQ : 0 < Q) (hs : 0 < s) : 0 < pressureBose Q s :=
  mul_pos hQ (div_pos (Real.exp_pos _) (periodicDen_pos hQ hs))

theorem pressureBose_eq {Q s : ℝ} (hQ : 0 < Q) (hs : 0 < s) :
    pressureBose Q s = scaledExpTail s Q := by
  unfold pressureBose periodicDen scaledExpTail
  have hExp := Real.exp_pos (s * Q)
  have hD := (expTail_den_pos (mul_pos hs hQ)).ne'
  rw [neg_mul,Real.exp_neg]
  field_simp [hExp.ne',hD,show 1 - (Real.exp (s * Q))⁻¹ ≠ 0 by
    have h := periodicDen_pos hQ hs
    unfold periodicDen at h
    rw [neg_mul,Real.exp_neg] at h
    exact h.ne']

private theorem bose_affine_bound {x : ℝ} (hx : 0 < x) :
    0 < (x - 2) * Real.exp x + x + 2 := by
  let f (x : ℝ) := (x - 2) * Real.exp x + x + 2
  let g (x : ℝ) := (x - 1) * Real.exp x + 1
  have hG (x : ℝ) : HasDerivAt g (x * Real.exp x) x := by
    refine ((((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1).congr_deriv ?_
    simp only [id_eq,one_mul]
    ring
  have hF (x : ℝ) : HasDerivAt f (g x) x := by
    refine (((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2).congr_deriv ?_
    simp only [g,id_eq,one_mul]
    ring
  have hGS : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (hG x).continuousAt.continuousWithinAt
    · intro x hx
      rw [(hG x).deriv]
      rw [interior_Ici] at hx
      exact mul_pos hx (Real.exp_pos _)
  have hGpos {x : ℝ} (hx : 0 < x) : 0 < g x := by
    have h := hGS (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx.le) hx
    simpa [g] using h
  have hFS : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (hF x).continuousAt.continuousWithinAt
    · intro x hx
      rw [(hF x).deriv]
      rw [interior_Ici] at hx
      exact hGpos hx
  simpa [f] using hFS (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx.le) hx

theorem one_lt_pressureBose_multiplier {Q s : ℝ} (hQ : 0 < Q) (hs : 0 < s) :
    1 < s * (Q / 2 + pressureBose Q s) := by
  let x := s * Q
  have hx := mul_pos hs hQ
  have hD : 0 < Real.exp x - 1 := expTail_den_pos hx
  rw [pressureBose_eq hQ hs,scaledExpTail,mul_add,← mul_div_assoc,← mul_div_assoc]
  change 1 < x / 2 + x / (Real.exp x - 1)
  have hA := bose_affine_bound hx
  have hB : 1 - x / 2 < x / (Real.exp x - 1) := by
    apply (lt_div_iff₀ hD).mpr
    nlinarith only [hA]
  linarith only [hB]

theorem pressureBose_product_gt {Q s A B : ℝ} (hQ : 0 < Q) (hs : 0 < s)
    (hA : 0 < A) (hB : 0 < B) (hAU : A ≤ pressureBose Q s) (hBU : B ≤ pressureBose Q s) :
    A + B - s * pressureBose Q s ^ 2 < s * (A * B + (Q / 2) * (A + B)) := by
  let β := pressureBose Q s
  have hG : 0 ≤ s * ((β - A) * (β - B)) :=
    mul_nonneg hs.le (mul_nonneg (sub_nonneg.mpr hAU) (sub_nonneg.mpr hBU))
  have hP := mul_lt_mul_of_pos_right (one_lt_pressureBose_multiplier hQ hs) (add_pos hA hB)
  change 1 * (A + B) < (s * (Q / 2 + β)) * (A + B) at hP
  change A + B - s * β ^ 2 < s * (A * B + (Q / 2) * (A + B))
  linarith only [hP,hG]

end ACS12.Pressure

end PressureBose

section PressureCutMeasure

namespace ACS12.Pressure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaMeasure (imageDensity imageSlopeIntegrand imageSlopeIntegral imageSlopeTail_integrable)

noncomputable def pressureWeight (p L s : ℝ) : ℝ := imageDensity p L s * s

theorem ray_integrable {n : ℕ} {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (m d : Fin n → ℝ) (hd : ∀ j, 0 < d j) :
    IntegrableOn (fun s => pressureWeight p L s * rayWeight L m d s) (Ioi 0) := by
  have hI (j : Fin n) := (imageSlopeTail_integrable hp hL (hd j)).const_mul (m j)
  refine (integrable_finsetSum Finset.univ (fun j _ => hI j)).congr ?_
  exact Eventually.of_forall fun s => by
    dsimp only [pressureWeight,rayWeight,periodicDen]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem rays_product_integrable_all {n : ℕ} {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (m a b : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    IntegrableOn (fun s => pressureWeight p L s * (rayWeight L m a s * rayWeight L m b s)) (Ioi 0) := by
  have hI (i j : Fin n) := (stressKernel_integrable_all hp hL hL (add_pos (ha i) (hb j))).const_mul (m i * m j)
  refine (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hI i j))).congr ?_
  exact Eventually.of_forall fun s => by
    dsimp only [pressureWeight,rayWeight]
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add,Real.exp_add]
    ring

theorem rays_product_integrable {n : ℕ} {p L : ℝ} (hp : 0 < p) (_hp₂ : p ≤ 2) (hL : 0 < L)
    (m a b : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    IntegrableOn (fun s => pressureWeight p L s * (rayWeight L m a s * rayWeight L m b s)) (Ioi 0) :=
  rays_product_integrable_all hp hL m a b ha hb

noncomputable def pressureAt {n : ℕ} (p : ℝ) (S : AnchoredCircleSource (Fin n)) (i : Fin n) : ℝ :=
  ∫ s : ℝ in Ioi 0, pressureWeight p S.period s * ((leftRay S i s + S.mass i) * rightRay S i s)

noncomputable def pressureBefore {n : ℕ} (p : ℝ) (S : AnchoredCircleSource (Fin n)) (i : Fin n) : ℝ :=
  ∫ s : ℝ in Ioi 0, pressureWeight p S.period s * (leftRay S i s * (rightRay S i s + S.mass i))

theorem pressureAcrossGap {n : ℕ} (p : ℝ) (S : AnchoredCircleSource (Fin n)) {i j : Fin n}
    (hij : S.coordinate i < S.coordinate j)
    (h : ∀ k, ¬(S.coordinate i < S.coordinate k ∧ S.coordinate k < S.coordinate j)) :
    pressureAt p S i = pressureBefore p S j := by
  unfold pressureAt pressureBefore
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs =>
    congrArg (fun x => pressureWeight p S.period s * x) (consecutive_ray_product S hij h hs)

private theorem rayDifference_integral {n : ℕ} {p : ℝ} (hp : 0 < p)
    (S : AnchoredCircleSource (Fin n)) (i : Fin n) :
    (∫ s : ℝ in Ioi 0, pressureWeight p S.period s * (rightRay S i s - leftRay S i s)) =
      p * (Real.pi / S.period) ^ (p + 1) *
        ∑ j ∈ Finset.univ.erase i, S.mass j * circleTorque p S.period (S.forwardDistance i j) := by
  let g (j : Fin n) (s : ℝ) := S.mass j * imageSlopeIntegrand p S.period (S.forwardDistance i j) s
  have hI (j : Fin n) (hj : j ∈ Finset.univ.erase i) : IntegrableOn (g j) (Ioi 0) := by
    have hN : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hA := imageSlopeTail_integrable hp S.period_pos (S.forwardDistance_pos i j)
    have hB := imageSlopeTail_integrable hp S.period_pos (S.forwardDistance_pos j i)
    rw [S.forwardDistance_flip hN] at hB
    apply ((hA.sub hB).const_mul (S.mass j)).congr
    exact Eventually.of_forall fun s => by
      dsimp only [g,imageSlopeIntegrand,Pi.sub_apply]
      ring
  have hE (s : ℝ) : pressureWeight p S.period s * (rightRay S i s - leftRay S i s) =
      ∑ j ∈ Finset.univ.erase i, g j s := by
    dsimp only [leftRay,rightRay,rayWeight]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [S.forwardDistance_flip (Finset.mem_erase.mp hj).1.symm]
    dsimp only [g,imageSlopeIntegrand,periodicDen,pressureWeight]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hE s),integral_finsetSum _ hI,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [g]
  rw [integral_const_mul,imageSlopeIntegral hp S.period_pos (S.forwardDistance_pos i j)
    (S.forwardDistance_lt_period (Finset.mem_erase.mp hj).1.symm)]
  ring

theorem pressureThroughSite_all {n : ℕ} {p : ℝ} (hp : 0 < p)
    (F : ACS12.Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) (i : Fin n) :
    pressureAt p C.source i = pressureBefore p C.source i := by
  let S := C.source
  let W := pressureWeight p S.period
  let A := leftRay S i
  let B := rightRay S i
  have hA : IntegrableOn (fun s => W s * A s) (Ioi 0) :=
    ray_integrable hp S.period_pos S.mass _ (fun j => S.forwardDistance_pos j i)
  have hB : IntegrableOn (fun s => W s * B s) (Ioi 0) :=
    ray_integrable hp S.period_pos S.mass _ (S.forwardDistance_pos i)
  have hAB : IntegrableOn (fun s => W s * (A s * B s)) (Ioi 0) :=
    rays_product_integrable_all hp S.period_pos S.mass _ _ (fun j => S.forwardDistance_pos j i) (S.forwardDistance_pos i)
  have hE₁ : pressureAt p S i = (∫ s : ℝ in Ioi 0, W s * (A s * B s)) +
      S.mass i * (∫ s : ℝ in Ioi 0, W s * B s) := by
    unfold pressureAt
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => W s * (A s * B s) + S.mass i * (W s * B s))
      (fun s _ => by dsimp only [W,A,B]; ring),integral_add hAB (hB.const_mul _),integral_const_mul]
  have hE₂ : pressureBefore p S i = (∫ s : ℝ in Ioi 0, W s * (A s * B s)) +
      S.mass i * (∫ s : ℝ in Ioi 0, W s * A s) := by
    unfold pressureBefore
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => W s * (A s * B s) + S.mass i * (W s * A s))
      (fun s _ => by dsimp only [W,A,B]; ring),integral_add hAB (hA.const_mul _),integral_const_mul]
  have h := rayDifference_integral hp S i
  have hT := F.chart_forward_torque_eq_zero C i
  change (∑ j ∈ Finset.univ.erase i, S.mass j * circleTorque p S.period (S.forwardDistance i j)) = 0 at hT
  rw [hT,mul_zero,setIntegral_congr_fun measurableSet_Ioi (g := fun s => W s * B s - W s * A s)
    (fun s _ => by dsimp only [W,A,B]; ring),integral_sub hB hA] at h
  rw [hE₁,hE₂,sub_eq_zero.mp h]

/-- Every cut of the same physical source has the same full stress. -/
theorem pressure_constant_all {n : ℕ} {p : ℝ} (hp : 0 < p)
    (F : ACS12.Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (i j : Fin n) : pressureAt p C.source i = pressureAt p C.source j := by
  let S := C.source
  let σ := Tuple.sort S.coordinate
  let a := S.coordinate ∘ σ
  have ha : StrictMono a := (Tuple.monotone_sort S.coordinate).strictMono_of_injective
    (S.coordinate_injective.comp σ.injective)
  have hStep (k : ℕ) (hk : k + 1 < n) :
      pressureAt p S (σ ⟨k,hk.trans' (Nat.lt_succ_self k)⟩) =
        pressureAt p S (σ ⟨k + 1,hk⟩) := by
    let l : Fin n := ⟨k,hk.trans' (Nat.lt_succ_self k)⟩
    let r : Fin n := ⟨k + 1,hk⟩
    have hlr : l < r := Nat.lt_succ_self k
    have hBetween (z : Fin n) : ¬(S.coordinate (σ l) < S.coordinate z ∧ S.coordinate z < S.coordinate (σ r)) := by
      rintro ⟨hL,hR⟩
      let t := σ.symm z
      have ht : σ t = z := σ.apply_symm_apply z
      rw [← ht] at hL hR
      have hLt : l < t := ha.lt_iff_lt.mp hL
      have hTr : t < r := ha.lt_iff_lt.mp hR
      change k < t.val at hLt
      change t.val < k + 1 at hTr
      omega
    exact (pressureAcrossGap p S (ha hlr) hBetween).trans (pressureThroughSite_all hp F C (σ r)).symm
  have hn : 0 < n := i.isLt.pos
  have hAll (k : ℕ) (hk : k < n) :
      pressureAt p S (σ ⟨k,hk⟩) = pressureAt p S (σ ⟨0,hn⟩) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (hStep k hk).symm.trans (ih (Nat.lt_of_succ_lt hk))
  have hI := hAll (σ.symm i).val (σ.symm i).isLt
  have hJ := hAll (σ.symm j).val (σ.symm j).isLt
  simpa only [Fin.eta,Equiv.apply_symm_apply] using hI.trans hJ.symm

end ACS12.Pressure

end PressureCutMeasure

section PressureUnit

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageSlope imageSlope_integrable imageSlopeTail_integrable imageSlope_samples_hasSum
  imageDensity_pos imageDensity_div_antitone)

theorem imageSlope_scaled_lower {p L t u : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ht : 0 < t) (htu : t ≤ u) :
    (t / u) ^ 3 * imageSlope p L t ≤ imageSlope p L u := by
  let c := u / t
  have hu := ht.trans_le htu
  have hc : 0 < c := div_pos hu ht
  have hc₁ : 1 ≤ c := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using htu)
  let f (s : ℝ) := GammaMeasure.imageDensity p L s * s * Real.exp (-s * t)
  let g (s : ℝ) := GammaMeasure.imageDensity p L (s / c) * (s / c) * Real.exp (-s * t)
  have hEq (s : ℝ) : g (s * c) = GammaMeasure.imageDensity p L s * s * Real.exp (-s * u) := by
    dsimp only [g]
    rw [mul_div_cancel_right₀ _ hc.ne']
    have h : - (s * c) * t = -s * u := by dsimp only [c]; field_simp [ht.ne']
    rw [h]
  have hf : IntegrableOn f (Ioi 0) := imageSlope_integrable hp hL ht
  have hg : IntegrableOn g (Ioi 0) := by
    have h : IntegrableOn (fun s => g (s * c)) (Ioi 0) :=
      (imageSlope_integrable hp hL hu).congr (Eventually.of_forall fun s => (hEq s).symm)
    simpa only [zero_mul] using (integrableOn_Ioi_comp_mul_right_iff g 0 hc).mp h
  have hPoint (s : ℝ) (hs : 0 < s) : c⁻¹ ^ 2 * f s ≤ g s := by
    have hd := div_pos hs hc
    have hLe := div_le_self hs.le hc₁
    have h := imageDensity_div_antitone hp hp₂ hL hd hs hLe
    have hW : GammaMeasure.imageDensity p L s * c⁻¹ ≤ GammaMeasure.imageDensity p L (s / c) := by
      have h' := (le_div_iff₀ hd).mp h
      have hE : GammaMeasure.imageDensity p L s / s * (s / c) =
          GammaMeasure.imageDensity p L s * c⁻¹ := by field_simp [hs.ne',hc.ne']
      rwa [hE] at h'
    have hS := mul_le_mul_of_nonneg_right hW (show 0 ≤ (s / c) * Real.exp (-s * t) by positivity)
    calc
      _ = GammaMeasure.imageDensity p L s * c⁻¹ * (s / c * Real.exp (-s * t)) := by
        dsimp only [f]
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := hS.trans_eq (by dsimp only [g]; ring)
  have hC := setIntegral_mono_on (hf.const_mul (c⁻¹ ^ 2)) hg measurableSet_Ioi hPoint
  rw [integral_const_mul] at hC
  have hI : imageSlope p L u = c⁻¹ * ∫ s : ℝ in Ioi 0, g s := by
    unfold imageSlope
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => (hEq s).symm),
      integral_comp_mul_right_Ioi g 0 hc,zero_mul,smul_eq_mul]
  rw [hI]
  have hF : (t / u) ^ 3 = c⁻¹ * c⁻¹ ^ 2 := by
    dsimp only [c]
    rw [inv_div]
    ring
  rw [hF,mul_assoc]
  exact mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hc.le)

theorem ray_slope_integral {n : ℕ} {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (m d : Fin n → ℝ) (hd : ∀ j, 0 < d j) :
    (∫ s : ℝ in Ioi 0, pressureWeight p L s * rayWeight L m d s) =
      ∑ j, m j * imageTail (imageSlope p L) L (d j) := by
  let f (i : Fin n) (s : ℝ) := m i * (GammaMeasure.imageDensity p L s * s *
    (Real.exp (-s * d i) / (1 - Real.exp (-s * L))))
  have hI (i : Fin n) : IntegrableOn (f i) (Ioi 0) := (imageSlopeTail_integrable hp hL (hd i)).const_mul (m i)
  have hE (s : ℝ) : pressureWeight p L s * rayWeight L m d s = ∑ i, f i s := by
    dsimp only [pressureWeight,rayWeight,periodicDen,f]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hE s),integral_finsetSum _ (fun i _ => hI i)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [integral_const_mul]
  exact congrArg (m i * ·) (imageSlope_samples_hasSum hp hL (hd i)).tsum_eq.symm

theorem root_rightRay_neighbor_lt {n : ℕ} (S : AnchoredCircleSource (Fin n)) {s : ℝ} (hs : 0 < s) :
    S.mass S.neighbor * Real.exp (-s) < rightRay S S.root s := by
  let L := S.period
  let e := S.forwardDistance S.root
  let j := S.neighbor
  have hOne : e j = 1 := by
    dsimp only [e,j]
    rw [S.forwardDistance_eq_sub S.root_neighbor_next.1,S.coordinate_root,S.coordinate_neighbor,sub_zero]
  have hDen := periodicDen_pos S.period_pos hs
  have hDenU : periodicDen L s < 1 := by unfold periodicDen; linarith only [Real.exp_pos (-s * L)]
  let v (k : Fin n) := S.mass k * (Real.exp (-s * e k) / periodicDen L s)
  have hTerm : S.mass j * Real.exp (-s) < v j := by
    dsimp only [v]
    rw [hOne,mul_one]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ hDen).mpr
      (mul_lt_of_lt_one_right (Real.exp_pos (-s)) hDenU)) (S.mass_pos j)
  have hLe : v j ≤ ∑ k, v k := by
    refine Finset.single_le_sum ?_ (Finset.mem_univ j)
    intro k _
    dsimp only [v]
    exact mul_nonneg (S.mass_pos k).le (div_nonneg (Real.exp_pos _).le hDen.le)
  exact hTerm.trans_le hLe

theorem ray_slope_torque_eq {n : ℕ} {p : ℝ} (hp : 0 < p) (F : Configuration n p)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) (i : Fin n) :
    let S := C.source
    (∫ s : ℝ in Ioi 0, pressureWeight p S.period s * leftRay S i s) =
      ∫ s : ℝ in Ioi 0, pressureWeight p S.period s * rightRay S i s := by
  let S := C.source
  change (∫ s : ℝ in Ioi 0, pressureWeight p S.period s * rayWeight S.period S.mass (fun k => S.forwardDistance k i) s) =
    ∫ s : ℝ in Ioi 0, pressureWeight p S.period s * rayWeight S.period S.mass (S.forwardDistance i) s
  rw [ray_slope_integral hp S.period_pos S.mass _ (fun k => S.forwardDistance_pos k i),
    ray_slope_integral hp S.period_pos S.mass _ (S.forwardDistance_pos i)]
  exact (sub_eq_zero.mp (F.chart_torque_images C hp i)).symm

theorem root_right_slope_gt {n : ℕ} {p : ℝ} (hp : 0 < p) (S : AnchoredCircleSource (Fin n)) :
    S.mass S.neighbor * imageSlope p S.period 1 <
      ∫ s : ℝ in Ioi 0, pressureWeight p S.period s * rightRay S S.root s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  letI : NeZero μ := ⟨positiveHalfLine_ne_zero⟩
  have h := integral_strict_of_ae_lt μ ((imageSlope_integrable hp S.period_pos zero_lt_one).const_mul
    (S.mass S.neighbor)) (ray_integrable hp S.period_pos S.mass _ (S.forwardDistance_pos S.root)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hW : 0 < pressureWeight p S.period s := mul_pos (imageDensity_pos hp S.period_pos hs) hs
      have h := mul_lt_mul_of_pos_left (root_rightRay_neighbor_lt S hs) hW
      change S.mass S.neighbor * (pressureWeight p S.period s * Real.exp (-s * 1)) <
        pressureWeight p S.period s * rightRay S S.root s
      rw [mul_one]
      simpa only [mul_left_comm] using h)
  rwa [integral_const_mul] at h

theorem pressure_unit_gt {n : ℕ} {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    let S := C.source
    let b := S.mass S.neighbor
    b * imageSlope p S.period 1 * (1 + b / 8) < pressureAt p S S.root := by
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
  have hAi : IntegrableOn (fun s => W s * A s) (Ioi 0) := ray_integrable hp hL S.mass d (fun k => S.forwardDistance_pos k i)
  have hBi : IntegrableOn (fun s => W s * B s) (Ioi 0) := ray_integrable hp hL S.mass e (S.forwardDistance_pos i)
  have hAB : IntegrableOn (fun s => W s * (A s * B s)) (Ioi 0) :=
    rays_product_integrable hp hp₂ hL S.mass d e (fun k => S.forwardDistance_pos k i) (S.forwardDistance_pos i)
  have hShift : IntegrableOn (fun s => W s * (Real.exp (-s) * A s)) (Ioi 0) := by
    apply (ray_integrable hp hL S.mass (fun k => d k + 1) (fun k => by have := hD k; positivity)).congr
    exact Eventually.of_forall fun s => by dsimp only [W,A,leftRay]; rw [shifted_ray_eq]
  have hAeq := ray_slope_integral hp hL S.mass d (fun k => S.forwardDistance_pos k i)
  have hTor := ray_slope_torque_eq hp F C i
  change (∫ s : ℝ in Ioi 0, W s * A s) = ∫ s : ℝ in Ioi 0, W s * B s at hTor
  let U := imageSlope p L
  have hShiftBound : (1 / 8) * (∫ s : ℝ in Ioi 0, W s * A s) ≤
      ∫ s : ℝ in Ioi 0, W s * (Real.exp (-s) * A s) := by
    change (1 / 8) * (∫ s : ℝ in Ioi 0, pressureWeight p L s * rayWeight L S.mass d s) ≤ _
    rw [hAeq, setIntegral_congr_fun measurableSet_Ioi (g := fun s =>
      pressureWeight p L s * rayWeight L S.mass (fun k => d k + 1) s)
      (fun s _ => by dsimp only [W,A,leftRay]; rw [shifted_ray_eq]),
      ray_slope_integral hp hL S.mass _ (fun k => by have := hD k; positivity),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [show (1 / 8) * (S.mass k * imageTail U L (d k)) = S.mass k * ((1 / 8) * imageTail U L (d k)) by ring]
    apply mul_le_mul_of_nonneg_left _ (S.mass_pos k).le
    have hI := (imageSlope_samples_hasSum hp hL (S.forwardDistance_pos k i)).summable
    have hI' := (imageSlope_samples_hasSum hp hL (show 0 < d k + 1 by have := hD k; positivity)).summable
    unfold imageTail
    rw [← tsum_mul_left]
    apply (hI.mul_left (1 / 8)).tsum_le_tsum _ hI'
    intro n
    let t := d k + (n : ℝ) * L
    have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity) |>.trans' (hD k)
    have ht₀ := zero_lt_one.trans_le ht
    have hU₀ : 0 ≤ U t := by
      unfold U imageSlope
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (mul_nonneg (imageDensity_pos hp hL hs).le (show 0 < s from hs).le) (Real.exp_pos _).le
    have hFrac : (1 / 2 : ℝ) ≤ t / (t + 1) := (le_div_iff₀ (by positivity)).mpr (by linarith only [ht])
    have hPow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hFrac 3
    have h := (mul_le_mul_of_nonneg_right hPow hU₀).trans
      (imageSlope_scaled_lower hp hp₂ hL ht₀ (by linarith : t ≤ t + 1))
    change (1 / 8) * U t ≤ U (d k + 1 + (n : ℝ) * L)
    rw [show d k + 1 + (n : ℝ) * L = t + 1 by dsimp only [t]; ring]
    exact (by norm_num : (1 / 8 : ℝ) = (1 / 2) ^ 3) ▸ h
  have hTB : b * U 1 < ∫ s : ℝ in Ioi 0, W s * B s := root_right_slope_gt hp S
  have hProd := setIntegral_mono_on (hShift.const_mul b) hAB measurableSet_Ioi (fun s hs => by
    have h := mul_le_mul_of_nonneg_left (root_rightRay_neighbor_lt S hs).le (hA_nonneg s hs)
    have hW : 0 ≤ W s := mul_nonneg (imageDensity_pos hp hL hs).le (show 0 < s from hs).le
    linarith only [mul_le_mul_of_nonneg_left h hW])
  rw [integral_const_mul] at hProd
  have hPi : pressureAt p S i = (∫ s : ℝ in Ioi 0, W s * (A s * B s)) + ∫ s : ℝ in Ioi 0, W s * B s := by
    unfold pressureAt
    rw [show S.mass i = 1 from S.mass_root]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => W s * (A s * B s) + W s * B s)
      (fun s _ => by dsimp only [W,A,B]; ring),integral_add hAB hBi]
  have hS := mul_le_mul_of_nonneg_left hShiftBound hb.le
  rw [hTor] at hS
  have hT := mul_lt_mul_of_pos_left hTB (show 0 < 1 + b / 8 by positivity)
  change _ < pressureAt p S i
  rw [hPi]
  nlinarith only [hProd,hS,hT]

end ACS12.Pressure

end PressureUnit

section PressureIncidentRay

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity imageDensity_pos continuous_imageDensity imageMoment
  imageMomentWeight imageSlopeTail_integrable hasSum_laplace_samples imageA imageB
  imageTail_moment_zero_a imageTail_moment_zero_b)

theorem leftDistance_eq_forward {n : ℕ} (S : AnchoredCircleSource (Fin n)) (i : Fin n) :
    S.leftDistance i = S.forwardDistance i S.root := by
  by_cases hi : i = S.root
  · simp [hi,AnchoredCircleSource.leftDistance,S.coordinate_root]
  · have h : S.coordinate S.root < S.coordinate i := by
      rw [S.coordinate_root]
      exact S.coordinate_pos_of_ne_root hi
    rw [S.forwardDistance_eq_wrap h,S.coordinate_root,AnchoredCircleSource.leftDistance]
    ring

theorem rayWeight_nonneg {n : ℕ} {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) (d : Fin n → ℝ) :
    0 ≤ rayWeight L m d s := by
  unfold rayWeight
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hm i) (div_nonneg (Real.exp_pos _).le (periodicDen_pos hL hs).le)

theorem leftRay_root_le_bose {n : ℕ} (S : AnchoredCircleSource (Fin n)) (hcap : S.HasCircularMassCaps)
    {s : ℝ} (hs : 0 < s) : leftRay S S.root s ≤ pressureBose 1 s := by
  let K (t : ℝ) := Real.exp (-s * t)
  have hK : QuadratureData K 1 := ⟨fun _ _ => (Real.exp_pos _).le,
    fun t u _ hu => (exponential_samples_hasSum s t u hs hu).summable,
    fun t _ => (strictMonoOn_samplingHead_exponential s t hs).monotoneOn,
    fun t _ => (strictAntiOn_samplingTail_exponential s t hs).antitoneOn,
    by
      intro t ht u hu h
      exact (strictAntiOn_samplingTail_exponential s 0 hs).antitoneOn
        (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp ht)))
        (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp hu))) h⟩
  have h := S.leftExterior_quadrature hK hcap
  have hE : S.leftExterior K = leftRay S S.root s := by
    unfold AnchoredCircleSource.leftExterior leftRay rayWeight
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [← leftDistance_eq_forward]
    exact congrArg (S.mass i * ·) (exponential_samples_hasSum s (S.leftDistance i) S.period hs S.period_pos).tsum_eq
  rw [hE,samplingTail_exponential_zero hs zero_lt_one,← pressureBose_eq zero_lt_one hs] at h
  exact h

private theorem densityPolynomial_le_s {s : ℝ} (hs : 0 < s) (kind : CircleKernelKind) :
    densityPolynomial kind s ≤ s := by
  have hb : polyB s < s := by
    unfold polyB
    linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)]
  cases kind
  · exact ((polyA_lt_polyB hs).trans hb).le
  · exact hb.le

theorem ray_moment_integral {n : ℕ} {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (kind : CircleKernelKind) (m d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    IntegrableOn (fun s => imageDensity p L s * densityPolynomial kind s * rayWeight L m d s) (Ioi 0) ∧
    (∫ s : ℝ in Ioi 0, imageDensity p L s * densityPolynomial kind s * rayWeight L m d s) =
      ∑ i, m i * imageTail (imageMoment p L kind 0) L (d i) := by
  let g (s : ℝ) := imageDensity p L s * densityPolynomial kind s
  let v (i : Fin n) (s : ℝ) := g s * (Real.exp (-s * d i) / periodicDen L s)
  have hg : Measurable g := ((continuous_imageDensity hp hL).mul (continuous_densityPolynomial kind)).measurable
  have hG (s : ℝ) (hs : 0 < s) : 0 ≤ g s :=
    mul_nonneg (imageDensity_pos hp hL hs).le (densityPolynomial_pos kind hs).le
  have hV (i : Fin n) : IntegrableOn (v i) (Ioi 0) := by
    have hm : Measurable (v i) := by
      unfold v
      refine hg.mul ?_
      unfold periodicDen
      fun_prop
    apply (imageSlopeTail_integrable hp hL (hd i)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hExp := div_pos (Real.exp_pos (-s * d i)) (periodicDen_pos hL hs₀)
    have hV₀ : 0 ≤ v i s := mul_nonneg (hG s hs₀) hExp.le
    rw [Real.norm_of_nonneg hV₀]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (densityPolynomial_le_s hs₀ kind) (imageDensity_pos hp hL hs₀).le) hExp.le
  have hE (s : ℝ) : g s * rayWeight L m d s = ∑ i, m i * v i s := by
    rw [rayWeight,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold v
    ring
  constructor
  · exact (integrable_finsetSum Finset.univ (fun i _ => (hV i).const_mul (m i))).congr
      (Eventually.of_forall fun s => (hE s).symm)
  · change (∫ s : ℝ in Ioi 0, g s * rayWeight L m d s) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hE s),
      integral_finsetSum _ (fun i _ => (hV i).const_mul (m i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have h := (hasSum_laplace_samples g hg hG hL (hV i)).tsum_eq
    apply congrArg (m i * ·)
    simpa only [v,periodicDen,imageTail,imageMoment,imageMomentWeight,pow_zero,one_mul,g] using h.symm

theorem leftRay_root_moment_integral {n : ℕ} {p : ℝ} (hp : 0 < p)
    (S : AnchoredCircleSource (Fin n)) (kind : CircleKernelKind) :
    let K := match kind with
      | .a => imageA p S.period
      | .b => imageB p S.period
    IntegrableOn (fun s => imageDensity p S.period s * densityPolynomial kind s * leftRay S S.root s) (Ioi 0) ∧
    (∫ s : ℝ in Ioi 0, imageDensity p S.period s * densityPolynomial kind s * leftRay S S.root s) =
      S.leftExterior K := by
  have h := ray_moment_integral hp S.period_pos kind S.mass S.leftDistance S.leftDistance_pos
  have hD : S.leftDistance = fun i => S.forwardDistance i S.root := funext (leftDistance_eq_forward S)
  rw [← show rayWeight S.period S.mass S.leftDistance = leftRay S S.root by unfold leftRay; rw [hD]]
  refine ⟨h.1,h.2.trans ?_⟩
  cases kind
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (S.mass i * ·) (imageTail_moment_zero_a hp S.period_pos (S.leftDistance_pos i))
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (S.mass i * ·) (imageTail_moment_zero_b hp S.period_pos (S.leftDistance_pos i))

end ACS12.Pressure

end PressureIncidentRay

section HighIncidentEstimate

namespace ACS12.GammaMeasure

open Set Filter MeasureTheory CenteredCircle.AllN Pressure

private theorem highIncident_samples_summable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t)
    (kind : CircleKernelKind) :
    Summable (fun j : ℕ => imageMoment p L kind 0 (t + (j : ℝ) * L)) := by
  let g (s : ℝ) := imageDensity p L s * densityPolynomial kind s
  let H (s : ℝ) := g s * (Real.exp (-s * t) / periodicDen L s)
  have hg : Measurable g := ((continuous_imageDensity hp hL).mul (continuous_densityPolynomial kind)).measurable
  have hG (s : ℝ) (hs : 0 < s) : 0 ≤ g s :=
    mul_nonneg (imageDensity_pos hp hL hs).le (densityPolynomial_pos kind hs).le
  have hI : IntegrableOn H (Ioi 0) := by
    apply (imageSlopeTail_integrable hp hL ht).mono'
    · have hm : Measurable H := by
        unfold H periodicDen
        exact hg.mul (by fun_prop)
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs₀ : 0 < s := hs
      have hE := div_pos (Real.exp_pos (-s * t)) (periodicDen_pos hL hs₀)
      have hb : polyB s ≤ s := by unfold polyB; linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs₀.le)]
      have hk : densityPolynomial kind s ≤ s := by
        cases kind with
        | a => exact (polyA_lt_polyB hs₀).le.trans hb
        | b => exact hb
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (imageDensity_pos hp hL hs₀).le) hE.le
      rw [Real.norm_of_nonneg (show 0 ≤ H s from mul_nonneg (hG s hs₀) hE.le)]
      exact h
  simpa only [H,g,imageMoment,imageMomentWeight,pow_zero,one_mul,periodicDen] using
    (hasSum_laplace_samples g hg hG hL hI).summable

private theorem highIncident_rightExterior_ratio {n : ℕ} {p : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4)
    (S : AnchoredCircleSource (Fin n)) (hCap : S.HasCircularMassCaps) (hb : S.mass S.neighbor ≤ 1 / 2) :
    (1 / 4 * S.mass S.neighbor) * S.rightExterior (imageB p S.period) ≤
      S.rightExterior (imageA p S.period) := by
  let b := S.mass S.neighbor
  let L := S.period
  have hb₀ : 0 < b := S.mass_pos _
  have hp₀ : 0 < p := by linarith only [hp]
  have hσ : 0 < (p + 4) / 2 := by positivity
  have hL : 0 < L := S.period_pos
  unfold AnchoredCircleSource.rightExterior
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (S.mass_pos i).le
  let t := S.rightDistance i
  have ht := S.rightDistance_pos i
  change (1 / 4 * b) * imageTail (imageB p L) L t ≤ imageTail (imageA p L) L t
  rw [← imageTail_moment_zero_a hp₀ hL ht,← imageTail_moment_zero_b hp₀ hL ht]
  unfold imageTail
  rw [← tsum_mul_left]
  apply ((highIncident_samples_summable hp₀ hL ht .b).mul_left _).tsum_le_tsum _
    (highIncident_samples_summable hp₀ hL ht .a)
  intro j
  let x := t + (j : ℝ) * L
  have hx : b ≤ x := (S.rightDistance_ge_neighbor hCap i).trans (le_add_of_nonneg_right (by positivity))
  have h := highIncident_actualPeano_ratio hp hP hL hb₀ (hb.trans (by norm_num)) hx
  have hCoef : 1 / 4 * b ≤ b / ((p + 4) / 2) := by
    apply (le_div_iff₀ hσ).mpr
    nlinarith only [mul_nonneg hb₀.le (sub_nonneg.mpr hP)]
  have hB : 0 ≤ imageMoment p L .b 0 x := by
    unfold imageMoment imageMomentWeight
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [Pi.zero_apply, pow_zero, one_mul] using
      mul_nonneg (mul_nonneg (imageDensity_pos hp₀ hL hs).le
        (densityPolynomial_pos .b hs).le) (Real.exp_pos (-s * x)).le
  refine (mul_le_mul_of_nonneg_right hCoef hB).trans ?_
  rw [div_mul_eq_mul_div]
  exact ((div_lt_iff₀ hσ).mpr (h.trans_eq (mul_comm _ _))).le

private theorem highIncident_correction_identity {u c s : ℝ} (hs : 0 < s) :
    pressureBose 1 s * ((1 - u) * s - (polyB s - c * polyA s)) =
      Real.exp (-s) * incidentCorrectionRaw u c s := by
  unfold pressureBose periodicDen polyA polyB incidentCorrectionRaw expHeadFactor
  simp only [mul_one,one_mul]
  field_simp [(expHead_den_pos hs).ne']
  ring

private theorem highIncident_correction_point {n : ℕ} {p u c : ℝ} (hp : 0 < p)
    (S : AnchoredCircleSource (Fin n)) (hCap : S.HasCircularMassCaps) {s : ℝ} (hs : 0 < s) :
    (1 - u) * (pressureWeight p S.period s * leftRay S S.root s) ≤
      imageDensity p S.period s * polyB s * leftRay S S.root s -
        c * (imageDensity p S.period s * polyA s * leftRay S S.root s) +
        imageDensity p S.period s * Real.exp (-s) * incidentCorrectionTest u c s := by
  let X := leftRay S S.root s
  let A := (1 - u) * s - (polyB s - c * polyA s)
  have hX : 0 ≤ X := rayWeight_nonneg S.period_pos hs (fun i => (S.mass_pos i).le) _
  have hF : pressureBose 1 s * A = Real.exp (-s) * incidentCorrectionRaw u c s := highIncident_correction_identity hs
  have hCorrectionIntegral : A * X ≤ Real.exp (-s) * incidentCorrectionTest u c s := by
    rcases le_total 0 A with h | h
    · calc
        _ ≤ A * pressureBose 1 s := mul_le_mul_of_nonneg_left (leftRay_root_le_bose S hCap hs) h
        _ = Real.exp (-s) * incidentCorrectionRaw u c s := by rw [mul_comm A,hF]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
    · exact (mul_nonpos_of_nonpos_of_nonneg h hX).trans (mul_nonneg (Real.exp_pos _).le (le_max_left _ _))
  have h := mul_le_mul_of_nonneg_left hCorrectionIntegral (imageDensity_pos hp S.period_pos hs).le
  dsimp only [A,X,pressureWeight] at h ⊢
  nlinarith only [h]

theorem _root_.ACS12.Configuration.selectedEdge_correction_required {n : ℕ} {p u : ℝ}
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (hp : 0 < p) (hu : 0 ≤ u) (hu₁ : u < 1)
    (hR : u * C.source.mass C.source.neighbor * C.source.rightExterior (imageB p C.source.period) ≤
      C.source.rightExterior (imageA p C.source.period)) :
    let S := C.source
    let b := S.mass S.neighbor
    (1 - b) * (1 + u * b) * (imagePotential p S.period 1 + imageSelf p S.period) <
      incidentCorrectionIntegral p S.period u (u * b) := by
  dsimp only
  let S := C.source
  let L := S.period
  let b := S.mass S.neighbor
  let c := u * b
  let K := imagePotential p L 1
  let U := imageSlope p L 1
  let D := K + imageSelf p L
  let X := leftRay S S.root
  let T := ∫ s : ℝ in Ioi 0, pressureWeight p L s * X s
  have hp₀ := hp
  have hL : 0 < L := S.period_pos
  have hb : 0 < b := S.mass_pos _
  have hc : 0 ≤ c := mul_nonneg hu hb.le
  have hθ : 0 < 1 - u := sub_pos.mpr hu₁
  have hT : b * U < T := by
    unfold T X
    rw [ray_slope_torque_eq hp₀ F C S.root]
    exact root_right_slope_gt hp₀ S
  have hCorrectionIntegralI := incidentCorrectionIntegral_integrable hp₀ hL hu hc
  obtain ⟨hIA,hA⟩ := leftRay_root_moment_integral hp₀ S .a
  obtain ⟨hIB,hB'⟩ := leftRay_root_moment_integral hp₀ S .b
  have hTI : IntegrableOn (fun s => pressureWeight p L s * X s) (Ioi 0) :=
    ray_integrable hp₀ hL S.mass _ (S.forwardDistance_pos · S.root)
  let A (s : ℝ) := imageDensity p L s * polyA s * X s
  let B (s : ℝ) := imageDensity p L s * polyB s * X s
  let f (s : ℝ) := imageDensity p L s * Real.exp (-s) * incidentCorrectionTest u c s
  have hIA' : IntegrableOn A (Ioi 0) := hIA
  have hIB' : IntegrableOn B (Ioi 0) := hIB
  have hf : IntegrableOn f (Ioi 0) := hCorrectionIntegralI
  have h : (∫ s : ℝ in Ioi 0, (1 - u) * (pressureWeight p L s * X s)) ≤
      ∫ s : ℝ in Ioi 0, B s - c * A s + f s := by
    exact setIntegral_mono_on (hTI.const_mul _) ((hIB'.sub (hIA'.const_mul c)).add hf)
      measurableSet_Ioi (fun s hs => highIncident_correction_point hp₀ S C.circular_caps hs)
  rw [integral_const_mul,integral_add (f := fun s => B s - c * A s) (hIB'.sub (hIA'.const_mul c)) hf,
    integral_sub hIB' (hIA'.const_mul c),integral_const_mul] at h
  change (1 - u) * T ≤ _ at h
  change (∫ s : ℝ in Ioi 0, A s) = S.leftExterior (imageA p L) at hA
  change (∫ s : ℝ in Ioi 0, B s) = S.leftExterior (imageB p L) at hB'
  rw [hA,hB'] at h
  change _ ≤ _ - _ + incidentCorrectionIntegral p L u c at h
  change c * S.rightExterior (imageB p L) ≤ S.rightExterior (imageA p L) at hR
  obtain ⟨h₁,h₂⟩ := F.anchored_image_balances hp₀ C
  change S.leftExterior (imageA p L) + S.rightExterior (imageB p L) = U + (1 - b) * D at h₁
  change S.leftExterior (imageB p L) + S.rightExterior (imageA p L) = b * U - (1 - b) * D at h₂
  have hTU := mul_lt_mul_of_pos_left hT hθ
  have hCancel : (1 - u) * (b * U) = (b - c) * U := by unfold c; ring
  rw [hCancel] at hTU
  change (1 - b) * (1 + c) * D < incidentCorrectionIntegral p L u c
  nlinarith only [h,hR,hTU,h₂,congrArg (c * ·) h₁]

theorem _root_.ACS12.Configuration.highIncident_neighbor_mass_gt {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hp : 2 ≤ p) (hP : p ≤ 4) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) :
    1 / 2 < C.source.mass C.source.neighbor := by
  let S := C.source
  let L := S.period
  let b := S.mass S.neighbor
  let c : ℝ := 1 / 4 * b
  let K := imagePotential p L 1
  let D := K + imageSelf p L
  have hp₀ : 0 < p := by linarith only [hp]
  have hL : 0 < L := S.period_pos
  have hb : 0 < b := S.mass_pos _
  change 1 / 2 < b
  by_contra! hB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcU : c ≤ 1 / 8 := by dsimp [c]; linarith only [hB]
  have hCorrectionIntegral := incidentCorrectionIntegral_lt hp hL hc hcU
  have hR := highIncident_rightExterior_ratio hp hP S C.circular_caps hB
  have hNeeded : (1 - b) * (1 + c) * D < incidentCorrectionIntegral p L (1 / 4) c :=
    F.selectedEdge_correction_required C hp₀ (by norm_num) (by norm_num) hR
  have hComparisonBound : 9 / 16 ≤ (1 - b) * (1 + c) := by
    dsimp [c]
    have h := mul_nonneg (show 0 ≤ 1 / 2 - b by linarith only [hB])
      (show 0 ≤ 7 / 8 + b / 4 by linarith only [hb])
    nlinarith only [h]
  have hK := imagePotential_pos hp₀ hL zero_lt_one
  have hD : K ≤ D := le_add_of_nonneg_right (imageSelf_pos hp₀ hL).le
  have hTermBound : K * (9 / 16) ≤ (1 - b) * (1 + c) * D := by
    calc
      _ = (9 / 16) * K := by ring
      _ ≤ ((1 - b) * (1 + c)) * K := mul_le_mul_of_nonneg_right hComparisonBound hK.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hD ((by norm_num : (0 : ℝ) ≤ 9 / 16).trans hComparisonBound)
  exact hNeeded.not_ge (hCorrectionIntegral.le.trans hTermBound)

end ACS12.GammaMeasure

end HighIncidentEstimate
