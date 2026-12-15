import ACS12.FixedStep
import ACS12.LineBounds

/-! Integral remainders at the endpoints. -/

section FourthBound

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter

theorem integrable_cubic_exp_envelope {c : ℝ} (hc : 0 < c) (D : ℝ) :
    IntegrableOn (fun s : ℝ => D * (1 + s) * (1 + s + s ^ 2) * Real.exp (-s * c)) (Ioi 0) := by
  have h0 := expMoment_nat_integrable 0 hc
  have h1 := (expMoment_nat_integrable 1 hc).const_mul 2
  have h2 := (expMoment_nat_integrable 2 hc).const_mul 2
  have h3 := expMoment_nat_integrable 3 hc
  refine ((((h0.add h1).add h2).add h3).const_mul D).congr (Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, pow_zero, pow_one, one_mul]
  ring

end ACS12.GammaMeasure

end FourthBound

section PureBose

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity gamma_exp_integral integrable_gamma_exp)
open scoped Topology

private theorem rpowBand_upper {p s : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hs : 0 < s) :
    s ^ (p - 1) ≤ 1 + s := by
  rcases le_total s 1 with h | h
  · exact (show s ^ (p - 1) ≤ 1 by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hs.le h (sub_nonneg.mpr hp)).trans
        (le_add_of_nonneg_right hs.le)
  · exact (show s ^ (p - 1) ≤ s by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h (by linarith : p - 1 ≤ 1)).trans
        (le_add_of_nonneg_left zero_le_one)

private theorem rpow_mul_self {s : ℝ} (hs : 0 < s) (a : ℝ) :
    s ^ a * s = s ^ (a + 1) := by
  calc
    s ^ a * s = s ^ a * s ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_add hs a 1).symm

private theorem polyB_le_self {s : ℝ} (hs : 0 < s) : polyB s ≤ s := by
  unfold polyB
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)]

/-- Multiplying the reference B moment by e^(-k s) gives a shifted complete tail. -/
theorem pureBoseB_moment {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (k : ℕ) :
    (∫ s : ℝ in Ioi 0, lineDensity p s * polyB s * Real.exp (-s * k) * BoseShape.C s) =
      ((k : ℝ) + 1) ^ (-p) + p * (p - 1) * powerTail (p + 1) (k + 1) -
        (k : ℝ) * p * (p + 1) * powerTail (p + 2) (k + 1) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hG : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp₀
  let m : ℕ := k + 1
  let d : ℝ := (m : ℝ)
  have hd : 0 < d := by dsimp only [d, m]; positivity
  have hm : 0 < m := by dsimp only [m]; omega
  let f (s : ℝ) := s ^ (p - 1) * polyB s * Real.exp (-s * k)
  let f' (s : ℝ) := ((p - 1) * s ^ (p - 2) * polyB s +
    s ^ (p - 1) * (1 - Real.exp (-s) - k * polyB s)) * Real.exp (-s * k)
  let β := expTailFactor
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt f (f' s) s := by
    have hP := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hs.ne')
    have hX := ((hasDerivAt_id s).const_mul (-(k : ℝ))).exp
    convert (hP.mul (hasDerivAt_polyB s)).mul hX using 1
    · funext x
      dsimp only [f, Pi.mul_apply, id_eq]
      rw [mul_comm (-(k : ℝ)) x, show x * -(k : ℝ) = -x * k by ring]
    · simp only [f', Pi.mul_apply, id_eq, mul_one, show p - 1 - 1 = p - 2 by ring,
        show -(k : ℝ) * s = -s * k by ring]
      ring
  have hExp (s : ℝ) (hs : 0 < s) : Real.exp (-s * k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (Nat.cast_nonneg _))
  have hFP (s : ℝ) (hs : 0 < s) : 0 ≤ f s :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (polyB_pos hs).le) (Real.exp_pos _).le
  have hZero : Tendsto (f * β) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hC : Continuous (fun s : ℝ => s ^ 2) := by fun_prop
    have ht : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds zero_lt_one)] with s hs hs₁
    have hs₀ : 0 < s := hs
    obtain ⟨hb₀, hb₁⟩ := BoseShape.expTail_bounds hs₀
    have hP : s ^ (p - 1) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hs₀.le (mem_Iio.mp hs₁).le (sub_nonneg.mpr hp)
    have hB : polyB s ≤ s ^ 2 := by
      have h := densityPolynomial_lt_quadratic .b hs₀
      change polyB s < s ^ 2 / 2 at h
      linarith [sq_nonneg s]
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hFP s hs₀) hb₀)]
    calc
      _ ≤ f s := mul_le_of_le_one_right (hFP s hs₀) hb₁
      _ ≤ s ^ (p - 1) * polyB s := mul_le_of_le_one_right
        (mul_nonneg (Real.rpow_nonneg hs₀.le _) (polyB_pos hs₀).le) (hExp s hs₀)
      _ ≤ polyB s := mul_le_of_le_one_left (polyB_pos hs₀).le hP
      _ ≤ _ := hB
  have hInf : Tendsto (f * β) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let D := 1 - Real.exp (-1)
    have hD : 0 < D := expHead_den_pos zero_lt_one
    have hLim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul D⁻¹
    simp only [mul_zero] at hLim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs₀ := zero_lt_one.trans_le hs
    have hP : s ^ (p - 1) ≤ s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs (by linarith : p - 1 ≤ 1)
    have hβ : β s ≤ s * Real.exp (-s) / D := by
      change expTailFactor s ≤ _
      rw [BoseShape.expTail_eq_decay hs₀]
      exact div_le_div_of_nonneg_left (by positivity) hD
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hs)) _)
    have hF : f s ≤ s ^ 2 := by
      calc
        _ ≤ s ^ (p - 1) * polyB s := mul_le_of_le_one_right
          (mul_nonneg (Real.rpow_nonneg hs₀.le _) (polyB_pos hs₀).le) (hExp s hs₀)
        _ ≤ s * s := mul_le_mul hP (polyB_le_self hs₀) (polyB_pos hs₀).le hs₀.le
        _ = _ := (sq s).symm
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hFP s hs₀) (BoseShape.expTail_bounds hs₀).1)]
    refine (mul_le_mul hF hβ (BoseShape.expTail_bounds hs₀).1 (sq_nonneg _)).trans_eq ?_
    ring
  have hCInt : IntegrableOn (f * fun s => -BoseShape.C s) (Ioi 0) := by
    have hM : Measurable (f * fun s => -BoseShape.C s) := by
      unfold f polyB BoseShape.C
      fun_prop
    have hI := integrable_cubic_exp_envelope zero_lt_one BoseShape.decayConstant
    refine hI.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hF : f s ≤ (1 + s) * s := by
      calc
        _ ≤ s ^ (p - 1) * polyB s := mul_le_of_le_one_right
          (mul_nonneg (Real.rpow_nonneg hs₀.le _) (polyB_pos hs₀).le) (hExp s hs₀)
        _ ≤ _ := mul_le_mul (rpowBand_upper hp hp₂ hs₀) (polyB_le_self hs₀) (polyB_pos hs₀).le (by positivity)
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hFP s hs₀), norm_neg,
      Real.norm_of_nonneg (BoseShape.C_pos hs₀).le, mul_one]
    refine (mul_le_mul hF (BoseShape.C_le_decay hs₀) (BoseShape.C_pos hs₀).le (by positivity)).trans ?_
    have hP : s * (s + 1) ≤ 1 + s + s ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP
      (mul_nonneg BoseShape.decayConstant_pos.le (by positivity : 0 ≤ 1 + s))) (Real.exp_pos (-s)).le
    nlinarith only [h]
  let A (s : ℝ) := s ^ p * (Real.exp (-s * m) / (1 - Real.exp (-s)))
  let B (s : ℝ) := s ^ p * Real.exp (-s * d)
  let C (s : ℝ) := s ^ (p - 1) * Real.exp (-s * d)
  let J (s : ℝ) := s ^ (p + 1) * (Real.exp (-s * m) / (1 - Real.exp (-s)))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hA : Integrable A μ := boseMoment_integrable hp₀ hm
  have hB : Integrable B μ := by
    simpa only [B, μ, add_sub_cancel_right, neg_mul, mul_comm d, IntegrableOn] using
      integrable_gamma_exp (show 0 < p + 1 by positivity) hd
  have hC : Integrable C μ := by
    simpa only [C, μ, neg_mul, mul_comm d, IntegrableOn] using integrable_gamma_exp hp₀ hd
  have hJ : Integrable J μ := boseMoment_integrable (show 0 < p + 1 by positivity) hm
  have hPoint (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      (f' * β) s = (p - 1) * A s + (1 + k) * B s - (p - 1) * C s - k * J s := by
    have hs₀ : 0 < s := hs
    have hd0 := (expHead_den_pos hs₀).ne'
    have hpA : s ^ (p - 2) * s = s ^ (p - 1) := by
      rw [rpow_mul_self hs₀, show p - 2 + 1 = p - 1 by ring]
    have hpB : s ^ (p - 1) * s = s ^ p := by rw [rpow_mul_self hs₀, sub_add_cancel]
    have hpC : s ^ p * s = s ^ (p + 1) := rpow_mul_self hs₀ p
    have he : Real.exp (-s * d) = Real.exp (-s * k) * Real.exp (-s) := by
      rw [← Real.exp_add]
      congr 1
      simp only [d, m, Nat.cast_add, Nat.cast_one]
      ring
    have hb1 : s ^ (p - 1) * polyB s = s ^ p - s ^ (p - 1) * (1 - Real.exp (-s)) := by
      unfold polyB
      linear_combination hpB
    have hb2 : s ^ p * (1 - Real.exp (-s) - k * polyB s) =
        (1 + k) * s ^ p * (1 - Real.exp (-s)) - k * s ^ (p + 1) := by
      unfold polyB
      linear_combination -(k : ℝ) * hpC
    have h' : (f' * β) s =
        ((p - 1) * (s ^ (p - 2) * s) * polyB s +
          (s ^ (p - 1) * s) * (1 - Real.exp (-s) - k * polyB s)) *
            (Real.exp (-s * d) / (1 - Real.exp (-s))) := by
      simp only [Pi.mul_apply, f', β, BoseShape.expTail_eq_decay hs₀, he]
      field_simp [hd0]
    rw [h', hpA, hpB, mul_assoc (p - 1), hb1, hb2]
    dsimp only [A, B, C, J, d]
    field_simp [hd0]
    ring
  have hDerivInt : IntegrableOn (f' * β) (Ioi 0) := by
    apply ((((hA.const_mul (p - 1)).add (hB.const_mul (1 + (k : ℝ)))).sub
      (hC.const_mul (p - 1))).sub (hJ.const_mul k)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hPoint s hs).symm
  have hParts := integral_Ioi_mul_deriv_eq_deriv_mul (u := f) (u' := f') (v := β)
    (v' := fun s => -BoseShape.C s) (fun s hs => hD s (mem_Ioi.mp hs)) (fun s hs => BoseShape.expTail_derivative (mem_Ioi.mp hs))
    hCInt hDerivInt hZero hInf
  have hEq : (∫ s : ℝ in Ioi 0, f s * BoseShape.C s) = ∫ s : ℝ in Ioi 0, (f' * β) s := by
    simpa only [mul_neg, integral_neg, sub_zero, zero_sub, neg_inj, Pi.mul_apply] using hParts
  have hP (s : ℝ) :
      lineDensity p s * polyB s * Real.exp (-s * k) * BoseShape.C s =
        (Real.Gamma p)⁻¹ * (f s * BoseShape.C s) := by
    unfold lineDensity f
    ring
  simp_rw [hP]
  rw [integral_const_mul, hEq, setIntegral_congr_fun measurableSet_Ioi hPoint,
    integral_four_terms hA hB hC hJ]
  have hB' : (∫ s : ℝ in Ioi 0, B s) = Real.Gamma (p + 1) * d ^ (-(p + 1)) := by
    simpa only [B, add_sub_cancel_right, neg_mul, mul_comm d] using
      gamma_exp_integral (show 0 < p + 1 by positivity) hd
  have hC' : (∫ s : ℝ in Ioi 0, C s) = Real.Gamma p * d ^ (-p) := by
    simpa only [C, neg_mul, mul_comm d] using gamma_exp_integral hp₀ hd
  have hA' : (∫ s : ℝ in Ioi 0, A s) = Real.Gamma (p + 1) * powerTail (p + 1) m :=
    boseMoment_integral hp₀ hm
  have hJ' : (∫ s : ℝ in Ioi 0, J s) = Real.Gamma (p + 2) * powerTail (p + 2) m := by
    simpa only [show p + 1 + 1 = p + 2 by ring] using
      boseMoment_integral (show 0 < p + 1 by positivity) hm
  have hGam1 := Real.Gamma_add_one hp₀.ne'
  have hGam2 : Real.Gamma (p + 2) = (p + 1) * Real.Gamma (p + 1) := by
    simpa only [show p + 1 + 1 = p + 2 by ring] using Real.Gamma_add_one (show p + 1 ≠ 0 by positivity)
  have hRate : (1 + (k : ℝ)) * d ^ (-(p + 1)) = d ^ (-p) := by
    rw [show 1 + (k : ℝ) = d by simp [d, m, add_comm],
      show -(p + 1) = -p - 1 by ring, Real.rpow_sub_one hd.ne']
    field_simp [hd.ne']
  have hProd : (1 + (k : ℝ)) * (Real.Gamma (p + 1) * d ^ (-(p + 1))) =
      (p * Real.Gamma p) * d ^ (-p) := by
    rw [hGam1, ← hRate]
    ring
  rw [hA', hB', hC', hJ', hProd, hGam2, hGam1]
  have hdK : d = (k : ℝ) + 1 := by simp [d, m]
  rw [← hdK]
  change _ = d ^ (-p) + p * (p - 1) * powerTail (p + 1) m -
    (k : ℝ) * p * (p + 1) * powerTail (p + 2) m
  field_simp [hG.ne']
  ring

end ACS12.GammaMeasure

end PureBose

section TrapezoidPositive

namespace ACS12

open MeasureTheory Set intervalIntegral

theorem trapezoidalError_unit_eq {f d e : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc a (a + 1), HasDerivAt d (e x) x)
    (he : ContinuousOn e (Icc a (a + 1))) :
    trapezoidal_error f 1 a (a + 1) =
      ∫ x in a..a + 1, ((x - a) * (a + 1 - x) / 2) * e x := by
  let b := a + 1
  let K (x : ℝ) := (x - a) * (b - x) / 2
  let D (x : ℝ) := (a + b) / 2 - x
  have hab : a ≤ b := by dsimp only [b]; linarith
  have hK (x : ℝ) : HasDerivAt K (D x) x := by
    have h := hasDerivAt_id x
    refine (((h.sub_const a).mul (h.const_sub b)).div_const 2).congr_deriv ?_
    dsimp only [D, id_eq]
    ring
  have hD (x : ℝ) : HasDerivAt D (-1) x := by
    exact (hasDerivAt_id x).const_sub ((a + b) / 2)
  have hKc : Continuous K := by dsimp only [K]; fun_prop
  have hDc : Continuous D := by dsimp only [D]; fun_prop
  have hF : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hCd : ContinuousOn d (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hId := hDc.intervalIntegrable (μ := volume) a b
  have hI₁ := hCd.intervalIntegrable_of_Icc (μ := volume) hab
  have hI₂ := he.intervalIntegrable_of_Icc (μ := volume) hab
  have hI₃ : IntervalIntegrable (fun x : ℝ => (-1 : ℝ)) volume a b := intervalIntegrable_const
  have hSub : Ioo (min a b) (max a b) ⊆ Icc a b := by
    rw [min_eq_left hab, max_eq_right hab]
    exact Ioo_subset_Icc_self
  have hParts₁ := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hKc.continuousOn (by rwa [uIcc_of_le hab]) (fun x _ => hK x) (fun x hx => hd x (hSub hx)) hId hI₂
  have hParts₂ := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hDc.continuousOn (by rwa [uIcc_of_le hab]) (fun x _ => hD x) (fun x hx => hf x (hSub hx)) hI₃ hI₁
  symm
  change (∫ x in a..b, K x * e x) = _
  rw [hParts₁, hParts₂]
  simp only [K, sub_self, zero_mul, mul_zero, zero_div, zero_sub]
  have hFa : D a = 1 / 2 := by dsimp only [D, b]; ring
  have hFb : D b = -(1 / 2) := by dsimp only [D, b]; ring
  have hNeg : (∫ x in a..b, (-1 : ℝ) * f x) = -(∫ x in a..b, f x) := by simp
  rw [hFa, hFb, hNeg, trapezoidal_error, trapezoidal_integral_one]
  dsimp only [b]
  ring

end ACS12

end TrapezoidPositive

section JointMomentBounds

namespace ACS12.GammaMeasure

open scoped BigOperators

noncomputable def pureP (p : ℝ) : ℝ := p * (p - 1) * powerTail (p + 1) 1

theorem pureP_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ pureP p := by
  unfold pureP
  have hp₀ := zero_lt_one.trans_le hp
  exact mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.mpr hp))
    (powerTail_pos (by linarith only [hp]) (by decide : 0 < (1 : ℕ))).le

end ACS12.GammaMeasure

end JointMomentBounds

section JointPureBoseMoments

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity lineDensity_exp_integral)

theorem pureBoseA_moment {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    IntegrableOn (fun s => lineDensity p s * polyA s * BoseShape.C s) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, lineDensity p s * polyA s * BoseShape.C s) = pureQ p - pureP p - p - 1 := by
  let I (s : ℝ) := lineDensity p s * polyA s * BoseShape.C s
  let J (s : ℝ) := lineDensity p s * polyB s * BoseShape.C s
  let F (s : ℝ) := lineDensity p s * s ^ 2 * (Real.exp (-s) / (1 - Real.exp (-s)))
  let G (s : ℝ) := lineDensity p s * s * Real.exp (-s)
  have hp₀ := zero_lt_one.trans_le hp
  have hΓ := (Real.Gamma_pos_of_pos hp₀).ne'
  have hΓ₂ : Real.Gamma (p + 2) = p * (p + 1) * Real.Gamma p := by
    rw [show p + 2 = (p + 1) + 1 by ring, Real.Gamma_add_one (by positivity : 0 < p + 1).ne',
      Real.Gamma_add_one hp₀.ne']
    ring
  have hF (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      F s = (Real.Gamma p)⁻¹ * (s ^ (p + 1) * (Real.exp (-s * (1 : ℕ)) / (1 - Real.exp (-s)))) := by
    have hs₀ : 0 < s := hs
    dsimp only [F, lineDensity]
    rw [Nat.cast_one, mul_one, ← Real.rpow_two,
      div_mul_eq_mul_div, ← Real.rpow_add hs₀, show p - 1 + 2 = p + 1 by ring]
    ring
  have hFI : IntegrableOn F (Ioi 0) := by
    have hB := (boseMoment_integrable (r := p + 1) (by positivity) (show (0 : ℕ) < 1 by decide)).const_mul
      (Real.Gamma p)⁻¹
    apply hB.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hF s hs).symm
  have hFE : (∫ s : ℝ in Ioi 0, F s) = pureQ p := by
    rw [setIntegral_congr_fun measurableSet_Ioi hF, integral_const_mul,
      boseMoment_integral (by positivity : 0 < p + 1) (show (0 : ℕ) < 1 by decide),
      show p + 1 + 1 = p + 2 by ring, hΓ₂, pureQ]
    field_simp [hΓ]
  have hG (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : G s = p * (lineDensity (p + 1) s * Real.exp (-s)) := by
    have hs₀ : 0 < s := hs
    dsimp only [G, lineDensity]
    rw [Real.Gamma_add_one hp₀.ne', add_sub_cancel_right,
      Real.rpow_sub_one hs₀.ne']
    field_simp [hs₀.ne', hΓ, hp₀.ne']
  have hGI : IntegrableOn G (Ioi 0) := by
    have h := (GammaDeficit.lineDensity_exp_integrable (by positivity : 0 < p + 1) zero_lt_one).const_mul p
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [mul_one] using (hG s hs).symm
  have hGE : (∫ s : ℝ in Ioi 0, G s) = p := by
    rw [setIntegral_congr_fun measurableSet_Ioi hG, integral_const_mul]
    simpa only [mul_one, Real.one_rpow] using congrArg (p * ·)
      (lineDensity_exp_integral (by positivity : 0 < p + 1) zero_lt_one)
  have hJE : (∫ s : ℝ in Ioi 0, J s) = 1 + pureP p := by
    simpa only [J, pureP, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_add,
      Nat.zero_add, Real.one_rpow, zero_mul, sub_zero] using pureBoseB_moment hp hp₂ 0
  have hJI : IntegrableOn J (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hJE]
    have hP := pureP_nonneg hp
    linarith only [hP]
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : I s = F s - G s - J s := by
    have hs₀ : 0 < s := hs
    have hP : polyA s + polyB s = s * (1 - Real.exp (-s)) := by unfold polyA polyB; ring
    unfold I F G J
    linear_combination lineDensity p s * BoseShape.C s * hP +
      lineDensity p s * s * boseC_paired_eq hs₀
  constructor
  · apply ((hFI.sub hGI).sub hJI).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hEq s hs).symm
  · change (∫ s : ℝ in Ioi 0, I s) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hEq]
    change (∫ s : ℝ in Ioi 0, (F - G) s - J s) = _
    rw [integral_sub (hFI.sub hGI) hJI]
    change ((∫ s : ℝ in Ioi 0, F s - G s) - ∫ s : ℝ in Ioi 0, J s) = _
    rw [integral_sub hFI hGI, hFE, hGE, hJE]
    ring

theorem pureBoseBX_moment {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    (∫ s : ℝ in Ioi 0, lineDensity p s * polyB s * Real.exp (-s) * BoseShape.C s) =
      2 * p + pureP p - pureQ p + (2 : ℝ) ^ (-p) := by
  have h := pureBoseB_moment hp hp₂ 1
  norm_num at h
  rw [powerTail_shift (by linarith only [hp]) 1, powerTail_shift (by linarith only [hp]) 1] at h
  norm_num [Real.one_rpow] at h
  simpa only [pureP, pureQ, mul_one] using h.trans (by ring)

end ACS12.GammaMeasure

end JointPureBoseMoments

section LineTailBase

namespace ACS12.Line

open Set MeasureTheory Filter
open scoped Interval BigOperators Topology

noncomputable section

theorem slope_nonneg {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) : 0 ≤ slope p t := by
  unfold slope; positivity

theorem curvature_antitone {p : ℝ} (hp : 0 ≤ p) : AntitoneOn (curvature p) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun t ht => (curvature_deriv ht).continuousAt.continuousWithinAt
  · exact fun t ht => (curvature_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h0 : 0 < t := interior_subset ht
    rw [(curvature_deriv h0).deriv]
    apply neg_nonpos.mpr
    unfold third
    positivity

theorem diff_radial_integral {p t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q) :
    diff (radial p) q t = ∫ x in t..t+q, slope p x := by
  have hle : t ≤ t+q := by linarith
  have hc : ContinuousOn (slope p) (Icc t (t+q)) := fun x hx =>
    (slope_deriv (ht.trans_le hx.1)).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ uIcc t (t+q)) : HasDerivAt (fun y => -radial p y) (slope p x) x := by
    rw [uIcc_of_le hle] at hx
    simpa only [neg_neg, Pi.neg_def] using (radial_deriv (ht.trans_le hx.1)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hle)]
  unfold diff
  ring

theorem diff_slope_integral {p t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q) :
    diff (slope p) q t = ∫ x in t..t+q, curvature p x := by
  have hle : t ≤ t+q := by linarith
  have hc : ContinuousOn (curvature p) (Icc t (t+q)) := fun x hx =>
    (curvature_deriv (ht.trans_le hx.1)).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ uIcc t (t+q)) : HasDerivAt (fun y => -slope p y) (curvature p x) x := by
    rw [uIcc_of_le hle] at hx
    simpa only [neg_neg, Pi.neg_def] using (slope_deriv (ht.trans_le hx.1)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hle)]
  unfold diff
  ring

theorem radial_trapezoid {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) :
    diff (radial p) 1 t ≤ (slope p t+slope p (t+1))/2 := by
  have he : 0 ≤ trapezoidal_error (slope p) 1 t (t+1) := by
    rw [ACS12.trapezoidalError_unit_eq
      (fun x hx => slope_deriv (ht.trans_le hx.1))
      (fun x hx => by simpa only [neg_neg, Pi.neg_def] using (curvature_deriv (ht.trans_le hx.1)).neg)
      (fun x hx => (third_deriv (ht.trans_le hx.1)).continuousAt.continuousWithinAt)]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    have hx₀ : 0 < x := ht.trans_le hx.1
    have h₁ := sub_nonneg.mpr hx.1
    have h₂ := sub_nonneg.mpr hx.2
    unfold third
    positivity
  rw [trapezoidal_error,trapezoidal_integral_one, ← diff_radial_integral ht zero_le_one] at he
  linarith only [he]

theorem curvature_le_diff {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) :
    curvature p (t+1) ≤ diff (slope p) 1 t := by
  rw [diff_slope_integral ht zero_le_one, show curvature p (t+1) =
      ∫ _ in t..t+1, curvature p (t+1) by
      simp [intervalIntegral.integral_const] ]
  have hl : t ≤ t+1 := by linarith
  have hC : ContinuousOn (curvature p) (Icc t (t+1)) := fun x hx =>
    (curvature_deriv (ht.trans_le hx.1)).continuousAt.continuousWithinAt
  apply intervalIntegral.integral_mono_on hl intervalIntegrable_const (hC.intervalIntegrable_of_Icc hl)
  intro x hx
  exact curvature_antitone hp (ht.trans_le hx.1) (by linarith : 0 < t+1) hx.2

theorem radial_diff_step {p t q : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (hq : 0 < q) (hQ : q ≤ 1) :
    diff (radial p) 1 t ≤ diff (radial p) q t/q := by
  have hc (x : ℝ) (hx : 0 < x) : ContinuousAt (slope p) x :=
    (slope_deriv hx).continuousAt
  have q₁ : t ≤ t+q := by linarith
  have q₂ : t+q ≤ t+1 := by linarith
  have hI : IntervalIntegrable (slope p) volume t (t+q) :=
    (show ContinuousOn (slope p) (Icc t (t+q)) from
      fun x hx => (hc x (ht.trans_le hx.1)).continuousWithinAt).intervalIntegrable_of_Icc q₁
  have hJ : IntervalIntegrable (slope p) volume (t+q) (t+1) :=
    (show ContinuousOn (slope p) (Icc (t+q) (t+1)) from
      fun x hx => (hc x (ht.trans_le (q₁.trans hx.1))).continuousWithinAt).intervalIntegrable_of_Icc q₂
  have hA : q*slope p (t+q) ≤ ∫ x in t..t+q, slope p x := by
    rw [show q*slope p (t+q) = ∫ _ in t..t+q, slope p (t+q) by simp [intervalIntegral.integral_const] ]
    apply intervalIntegral.integral_mono_on q₁ intervalIntegrable_const hI
    intro x hx
    exact slope_antitone hp (ht.trans_le hx.1) (ht.trans_le q₁) hx.2
  have hB : (∫ x in t+q..t+1, slope p x) ≤ (1-q)*slope p (t+q) := by
    rw [show (1-q)*slope p (t+q) = ∫ _ in t+q..t+1, slope p (t+q) by
      simp [intervalIntegral.integral_const] ]
    apply intervalIntegral.integral_mono_on q₂ hJ intervalIntegrable_const
    intro x hx
    exact slope_antitone hp (ht.trans_le q₁) (ht.trans_le (q₁.trans hx.1)) hx.1
  rw [diff_radial_integral ht zero_le_one, diff_radial_integral ht hq.le,
    ← intervalIntegral.integral_add_adjacent_intervals hI hJ]
  apply (le_div_iff₀ hq).mpr
  have hm := mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hQ)
  have hn := mul_le_mul_of_nonneg_right hB hq.le
  linarith only [hm,hn]

def Btail (d : ℝ) : ℝ := 1/2-a-b*d

theorem discard_point {p t q d : ℝ} (hp : 1 ≤ p) (ht : 0 < t)
    (hq : 0 < q) (hQ : q ≤ 1) (hd : 0 ≤ d) (hD : d ≤ 1/3) :
    d*J p t-kernel p 0 t ≤ d*diff (radial p) q t/q - Btail d*diff (slope p) q t := by
  have hp₀ : 0 ≤ p := by linarith
  have hK := radial_trapezoid hp₀ ht
  have hV := curvature_le_diff hp₀ ht
  have hdU : diff (slope p) q t ≤ diff (slope p) 1 t := by
    unfold diff
    have ht' : 0 < t+q := by linarith
    have h1 : 0 < t+1 := by linarith
    have hh := slope_antitone hp₀ (mem_Ioi.mpr ht') (mem_Ioi.mpr h1) (by linarith : t + q ≤ t + 1)
    linarith only [hh]
  have hB : 0 ≤ Btail d := by unfold Btail a b; linarith
  have hS₁ := mul_le_mul_of_nonneg_left hV (show 0 ≤ a*d by unfold a; positivity)
  have hS₂ := mul_le_mul_of_nonneg_left hK (show 0 ≤ 1-d by linarith)
  have hS₃ := mul_le_mul_of_nonneg_left (radial_diff_step hp₀ ht hq hQ) hd
  have hS₄ := mul_le_mul_of_nonneg_left hdU hB
  have hgap := mul_nonneg (show 0 ≤ d/50 by positivity)
    (sub_nonneg.mpr (slope_antitone hp₀ (mem_Ioi.mpr ht) (mem_Ioi.mpr (by linarith : 0 < t+1)) (by linarith : t ≤ t + 1)))
  unfold kernel J diff Btail A at *
  simp only [mul_zero,add_zero] at *
  norm_num [a,b] at *
  linear_combination hS₁ + hS₂ + hS₃ + hS₄ + hgap

def primitive (p d c t : ℝ) : ℝ := d*radial p t-c*slope p t

private theorem primitive_derivative {p d c t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive p d c) (slope p t/t*(c*(p+1)-d*t)) t := by
  refine (((radial_deriv (p := p) ht).const_mul d).sub
    ((slope_deriv (p := p) ht).const_mul c)).congr_deriv ?_
  rw [curvature_ratio ht]
  field_simp [ht.ne']
  ring

theorem primitive_peak {p d c : ℝ} (hp : 0 ≤ p) (hd : 0 < d) (hc : 0 < c) :
    let v := c*(p+1)/d
    MonotoneOn (primitive p d c) (Ioc 0 v) ∧ AntitoneOn (primitive p d c) (Ici v) := by
  let v := c*(p+1)/d
  have hv : 0 < v := by unfold v; positivity
  change MonotoneOn (primitive p d c) (Ioc 0 v) ∧ AntitoneOn (primitive p d c) (Ici v)
  have he : d*v=c*(p+1) := by unfold v; field_simp [hd.ne']
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun x hx => (primitive_derivative hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (primitive_derivative (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(primitive_derivative hx.1).deriv]
      have hb : 0 ≤ c*(p+1)-d*x := by
        have hh := mul_le_mul_of_nonneg_left hx.2 hd.le
        linarith only [hh,he]
      exact mul_nonneg (div_nonneg (slope_nonneg hp hx.1) hx.1.le) hb
  · apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (primitive_derivative (hv.trans_le hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (primitive_derivative (hv.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx : v ≤ x := interior_subset hx
      have hx₀ := hv.trans_le hx
      rw [(primitive_derivative hx₀).deriv]
      have hb : c*(p+1)-d*x ≤ 0 := by
        have hh := mul_le_mul_of_nonneg_left hx hd.le
        linarith only [hh,he]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (slope_nonneg hp hx₀) hx₀.le) hb

theorem primitive_max {p d c t : ℝ} (hp : 0 ≤ p) (hd : 0 < d) (hc : 0 < c) (ht : 0 < t) :
    primitive p d c t ≤ d/(p+1)*(d/(c*(p+1)))^p := by
  let v := c*(p+1)/d
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨hL,hR⟩ := primitive_peak hp hd hc
  have hmax : primitive p d c t ≤ primitive p d c v := by
    rcases le_total t v with ht' | ht'
    · exact hL ⟨ht,ht'⟩ ⟨hv,le_rfl⟩ ht'
    · exact hR (show v ≤ v from le_rfl) (show v ≤ t from ht') ht'
  apply hmax.trans_eq
  unfold primitive slope radial
  rw [show -(p+1)=-p-1 by ring, Real.rpow_sub_one hv.ne', Real.rpow_neg hv.le]
  rw [show (v^p)⁻¹ = (v⁻¹)^p by rw [Real.inv_rpow hv.le] ]
  have he : v⁻¹=d/(c*(p+1)) := by unfold v; field_simp
  rw [he]
  unfold v
  field_simp [hd.ne',hc.ne',show p+1 ≠ 0 by positivity]
  ring

end

end ACS12.Line

end LineTailBase

section LineTail

namespace ACS12.Line

open Set Finset
open scoped BigOperators

noncomputable section

private theorem positive_decreases_summable {f : ℝ → ℝ} {T q v M : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hM : 0 ≤ M)
    (hUp : MonotoneOn f (Ioc 0 v)) (hDown : AntitoneOn f (Ici v))
    (hPos : ∀ x ≥ v, 0 ≤ f x) (hMax : ∀ x > 0, f x ≤ M) :
    let t := fun n : ℕ => T+(n:ℝ)*q
    Summable (fun n : ℕ => max 0 (f (t n)-f (t (n+1)))) ∧
    ∑' n : ℕ, max 0 (f (t n)-f (t (n+1))) ≤ M := by
  let t := fun n : ℕ => T+(n:ℝ)*q
  let g := fun n : ℕ => max 0 (f (t n)-f (t (n+1)))
  change Summable g ∧ ∑' n, g n ≤ M
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hm : Monotone t := by intro n m hnm; unfold t; gcongr
  have hlo (n : ℕ) : 0 ≤ g n := le_max_left _ _
  have hs : ∀ N : ℕ, ∑ j ∈ range N, g j ≤ M := by
    intro N
    by_cases he : ∃ n < N, 0 < g n
    · let n := Nat.find he
      have hspec := Nat.find_spec he
      change n < N ∧ 0 < g n at hspec
      have h0 : ∀ i < n, g i = 0 := by
        intro i hi
        have hh := Nat.find_min he hi
        exact le_antisymm (le_of_not_gt (fun hgi => hh ⟨hi.trans hspec.1,hgi⟩)) (hlo i)
      have h1 : f (t (n+1)) < f (t n) := by
        have hg : 0 < max 0 (f (t n)-f (t (n+1))) := hspec.2
        rw [lt_max_iff] at hg
        exact sub_pos.mp (hg.resolve_left (lt_irrefl _))
      have h2 : v < t (n+1) := by
        by_contra! h
        exact h1.not_ge (hUp ⟨ht n,(hm (Nat.le_succ n)).trans h⟩ ⟨ht (n+1),h⟩ (hm (Nat.le_succ n)))
      have h3 (i : ℕ) (hi : n ≤ i) : g i = f (t i)-f (t (i+1)) := by
        apply max_eq_right
        apply sub_nonneg.mpr
        rcases hi.eq_or_lt with rfl | hn
        · exact h1.le
        · exact hDown (h2.le.trans (hm (by omega))) (h2.le.trans (hm (by omega))) (hm (Nat.le_succ i))
      have hsum (k : ℕ) : ∑ j ∈ range (n+k), g j = f (t n)-f (t (n+k)) := by
        induction k with
        | zero =>
          simp only [add_zero,sub_self]
          exact sum_eq_zero (fun j hj => h0 j (mem_range.mp hj))
        | succ k ih =>
          rw [Nat.add_succ,sum_range_succ,ih,h3 _ (by omega)]
          ring
      rw [show N = n+(N-n) by omega,hsum]
      have hlast : 0 ≤ f (t (n+(N-n))) := hPos _ (h2.le.trans (hm (by omega)))
      linarith only [hlast, hMax _ (ht n)]
    · have hh : ∑ j ∈ range N, g j = 0 := by
        apply sum_eq_zero
        intro j hj
        exact le_antisymm (le_of_not_gt (fun hj' => he ⟨j,mem_range.mp hj,hj'⟩)) (hlo j)
      rw [hh]
      exact hM
  exact ⟨summable_of_sum_range_le hlo hs, Real.tsum_le_of_sum_range_le hlo hs⟩

theorem discard_sum {p d q : ℝ} (hp : 1 ≤ p) (hd : 0 < d) (hD : d ≤ 1/3)
    (hq : 0 < q) (hQ : q ≤ 1) (hc : 1/5 < Btail d*q) :
    let t := fun j : ℕ => 1+((j:ℝ)+1)*q
    Summable (fun j : ℕ => max 0 (d*J p (t j)-kernel p 0 (t j))) ∧
    q * (∑' j : ℕ, max 0 (d*J p (t j)-kernel p 0 (t j))) ≤
      d/(p+1)*(5*d/(p+1))^p := by
  let c := Btail d*q
  let f := primitive p d c
  let v := c*(p+1)/d
  let T := 1+q
  let M := d/(p+1)*(d/(c*(p+1)))^p
  let t := fun j : ℕ => T+(j:ℝ)*q
  let g := fun j : ℕ => max 0 (f (t j)-f (t (j+1)))
  let g' := fun j : ℕ => max 0 (d*J p (t j)-kernel p 0 (t j))
  have hp₀ : 0 ≤ p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hc₀ : 0 < c := by unfold c; linarith
  have hv : 0 < v := by unfold v; positivity
  have hT : 0 < T := by unfold T; linarith
  have hM : 0 ≤ M := by unfold M; positivity
  have hPos (x : ℝ) (hx : v ≤ x) : 0 ≤ f x := by
    have hx₀ := hv.trans_le hx
    have he : d*v = c*(p+1) := by unfold v; field_simp [hd.ne']
    have hX := mul_le_mul_of_nonneg_left hx hd.le
    have hp' : c*p ≤ d*x := by linarith only [he,hX,hc₀]
    have hs : 0 ≤ d-c*p/x := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ hx₀).mpr hp'
    unfold f primitive radial slope
    rw [show -(p+1) = -p-1 by ring, Real.rpow_sub_one hx₀.ne']
    calc _ = (d-c*p/x)*x^(-p) := by ring
      _ ≥ _ := mul_nonneg hs (Real.rpow_nonneg hx₀.le _)
  obtain ⟨hF₁,hF₂⟩ := primitive_peak hp₀ hd hc₀
  have hMax : ∀ x > 0, f x ≤ M := fun _ hx => primitive_max hp₀ hd hc₀ hx
  obtain ⟨hg,hg'⟩ := positive_decreases_summable hT hq hM hF₁ hF₂ hPos hMax
  change Summable g at hg
  change ∑' j, g j ≤ M at hg'
  have hge (j : ℕ) : q*g' j ≤ g j := by
    have ht : 0 < t j := by unfold t; positivity
    have hh := discard_point hp ht hq hQ hd.le hD
    have he : q*(d*diff (radial p) q (t j)/q-Btail d*diff (slope p) q (t j)) =
        f (t j)-f (t (j+1)) := by
      have hc : t j+q=t (j+1) := by unfold t; push_cast; ring
      unfold f primitive diff
      rw [hc]
      field_simp [hq.ne']
      unfold c
      ring
    unfold g' g
    rw [mul_max_of_nonneg _ _ hq.le, mul_zero]
    apply max_le_max le_rfl
    rw [← he]
    exact mul_le_mul_of_nonneg_left hh hq.le
  have hs : Summable g' := by
    apply (hg.mul_left q⁻¹).of_nonneg_of_le (fun j => le_max_left _ _)
    intro j
    have hh := mul_le_mul_of_nonneg_left (hge j) (inv_nonneg.mpr hq.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] using hh
  have hsum := (hs.mul_left q).tsum_le_tsum hge hg
  rw [tsum_mul_left] at hsum
  have hc' : d/(c*(p+1)) ≤ 5*d/(p+1) := by
    apply (div_le_div_iff₀ (by positivity) hpp).mpr
    have hh := mul_le_mul_of_nonneg_left hc.le (show 0 ≤ 5*d*(p+1) by positivity)
    unfold c at *
    nlinarith only [hh]
  have hM' : M ≤ d/(p+1)*(5*d/(p+1))^p := by
    unfold M
    gcongr
  have he (j : ℕ) : t j=1+((j:ℝ)+1)*q := by unfold t T; ring
  simpa only [g',he] using And.intro hs (hsum.trans (hg'.trans hM'))

end

end ACS12.Line

end LineTail

section LineHeadBase

namespace ACS12.Line

open CenteredCircle.AllN GammaMeasure MeasureTheory Set Filter
open GammaDeficit (lineDensity)
open scoped Topology

noncomputable def headDensity (p s : ℝ) : ℝ :=
  (1 - a) * lawPeanoDensity p 1 0 1 .b s - a * lawPeanoDensity p 1 0 1 .a s

theorem headDensity_eq (p s : ℝ) :
    headDensity p s = lineDensity p s * ((1 - a) * polyB s - a * polyA s) := by
  simp only [headDensity, lawPeanoDensity, densityPolynomial, lawDensity,
    sub_zero, one_mul, zero_mul, add_zero]
  ring

theorem headDensity_measurable {p : ℝ} (hp : 0 < p) : Measurable (headDensity p) := by
  unfold headDensity
  exact ((lawPeanoDensity_measurable hp zero_lt_one .b).const_mul _).sub
    ((lawPeanoDensity_measurable hp zero_lt_one .a).const_mul _)

theorem headDensity_bound {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C ≥ 0, ∀ s > 0, |headDensity p s| ≤ C * s ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨CB, hCB, hb⟩ := lawPeanoDensity_quadratic_bound hp hp₂ zero_lt_one h0 zero_lt_one .b
  obtain ⟨CA, hCA, ha⟩ := lawPeanoDensity_quadratic_bound hp hp₂ zero_lt_one h0 zero_lt_one .a
  refine ⟨(1 - a) * CB + a * CA, by unfold a; positivity, ?_⟩
  intro s hs
  unfold headDensity
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num [a] : 0 ≤ 1 - a),
    abs_of_nonneg (by norm_num [a] : 0 ≤ a)]
  have hB := mul_le_mul_of_nonneg_left (hb s hs) (by norm_num [a] : 0 ≤ 1 - a)
  have hA := mul_le_mul_of_nonneg_left (ha s hs) (by norm_num [a] : 0 ≤ a)
  linarith only [hB, hA]

theorem headDensity_pos {p s : ℝ} (hp : 0 < p) (hs : 0 < s) : 0 < headDensity p s := by
  rw [headDensity_eq]
  apply mul_pos (div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos hp))
  have h := mul_lt_mul_of_pos_left (polyA_lt_polyB hs) (by norm_num [a] : 0 < a)
  have h' := mul_pos (by norm_num [a] : 0 < 1 - 2 * a) (polyB_pos hs)
  linarith only [h, h']

theorem headDensity_integrable {p t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (ht : 0 < t) :
    IntegrableOn (fun s => headDensity p s * Real.exp (-s * t)) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := headDensity_bound hp hp₂
  apply ((expMoment_nat_integrable 2 ht).const_mul C).mono'
    ((headDensity_measurable (zero_lt_one.trans_le hp)).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (hC s hs) (Real.exp_pos _).le).trans_eq (by ring)

theorem kernel_zero_laplace {p t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (ht : 0 < t) :
    kernel p 0 t = signedLaplace (headDensity p) t := by
  let K (kind : CircleKernelKind) := lawPeanoKernel p 1 0 1 kind t
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hA, hB⟩ := lawPeanoKernel_zero hp hp₂ zero_lt_one zero_lt_one ht (L := 1) (u := 1)
  have hI (kind : CircleKernelKind) := lawPeanoKernel_integrable hp hp₂
    (L := 1) zero_lt_one h0 zero_lt_one ht kind
  have hEq : signedLaplace (headDensity p) t = (1 - a) * K .b - a * K .a := by
    unfold signedLaplace headDensity
    have h (s : ℝ) :
        ((1 - a) * lawPeanoDensity p 1 0 1 .b s - a * lawPeanoDensity p 1 0 1 .a s) * Real.exp (-s * t) =
          (1 - a) * (lawPeanoDensity p 1 0 1 .b s * Real.exp (-s * t)) -
            a * (lawPeanoDensity p 1 0 1 .a s * Real.exp (-s * t)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => h s),
      integral_sub ((hI .b).const_mul (1 - a)) ((hI .a).const_mul a), integral_const_mul, integral_const_mul]
    rfl
  rw [hEq]
  dsimp only [K]
  rw [hA, hB]
  simp only [kernel, mul_zero, add_zero, diff, radial, slope, purePeanoA, purePeanoB, one_mul]
  ring

theorem head_kernel_summable {p t q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (ht : 0 < t) (hq : 0 < q) : Summable (fun j : ℕ => kernel p 0 (t + (j : ℝ) * q)) := by
  obtain ⟨C, _, hC⟩ := headDensity_bound hp hp₂
  have h := (hasSum_signedTail (t := t) (q := q)
    (headDensity_measurable (zero_lt_one.trans_le hp)) hC ht.le hq).summable
  apply (summable_nat_add_iff 1).mp
  refine h.congr fun j => ?_
  have ht' : 0 < t + q + (j : ℝ) * q := by positivity
  rw [← kernel_zero_laplace hp hp₂ ht']
  push_cast
  congr 1
  ring

theorem head_integrable_test {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ s > 0, |f s| ≤ 1) :
    IntegrableOn (fun s => headDensity p s * Real.exp (-s) * f s) (Ioi 0) := by
  have h := headDensity_integrable hp hp₂ (show (0 : ℝ) < 1 by norm_num)
  simp only [mul_one] at h
  refine h.norm.mono' (h.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, Real.norm_eq_abs (f s)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hB s hs)

noncomputable def headDerivative (p r : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, headDensity p s * Real.exp (-s) * BoseShape.E (s * r)

theorem head_hasDerivAt {p r : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hr : 0 < r) :
    HasDerivAt (samplingHead (kernel p 0) 1) (headDerivative p r) r := by
  obtain ⟨C, _, hC⟩ := headDensity_bound hp hp₂
  have hK := headDensity_integrable hp hp₂ (show (0 : ℝ) < 1 by norm_num)
  simp only [mul_one] at hK
  have hInt := head_integrable_test hp hp₂ (f := fun s : ℝ => BoseShape.C (s * r))
    (by unfold BoseShape.C; fun_prop)
    (fun s hs => by
      rw [abs_of_pos (BoseShape.C_pos (mul_pos hs hr))]
      exact (BoseShape.C_lt_one (mul_pos hs hr)).le)
  have hD := (((hasDerivAt_id r).mul_const (kernel p 0 1)).add
    (signedTail_derivative (t := 1) (headDensity_measurable (zero_lt_one.trans_le hp))
      hC zero_le_one hr))
  have hEq : kernel p 0 1 + -(∫ s : ℝ in Ioi 0,
      headDensity p s * Real.exp (-s * 1) * BoseShape.C (s * r)) = headDerivative p r := by
    rw [kernel_zero_laplace hp hp₂ zero_lt_one, signedLaplace, ← sub_eq_add_neg]
    simp only [mul_one]
    rw [← integral_sub hK hInt, headDerivative]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    unfold BoseShape.E
    ring
  have hD' : HasDerivAt ((fun q => q * kernel p 0 1) + samplingTail (signedLaplace (headDensity p)) 1)
      (headDerivative p r) r := by
    simpa only [id_eq, Pi.add_apply, one_mul, hEq] using hD
  apply hD'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with q hq
  have hq₀ : 0 < q := hq
  rw [samplingHead_split _ _ _ (head_kernel_summable hp hp₂ zero_lt_one hq)]
  simp only [Pi.add_apply]
  congr 1
  unfold samplingTail
  apply congrArg (q * ·)
  apply tsum_congr
  intro j
  exact kernel_zero_laplace hp hp₂
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) hq₀.le))

end ACS12.Line

end LineHeadBase

section LineHeadMoment

namespace ACS12.Line

open CenteredCircle.AllN GammaMeasure MeasureTheory Set Filter
open GammaDeficit (lineDensity)

private theorem headSlopeMoment {p t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (ht : 0 < t) :
    IntegrableOn (fun s => lineDensity p s * s * Real.exp (-s * t)) (Ioi 0) ∧
    (∫ s : ℝ in Ioi 0, lineDensity p s * s * Real.exp (-s * t)) = p * t ^ (-(p + 1)) := by
  have hθ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · simpa only [lawDensity, sub_zero, zero_mul, one_mul, add_zero, pow_one] using
      lawMoment_integrable hp hp₂ zero_lt_one hθ ht 1 (L := 1)
  · simpa only [lawMoment, lawDensity, sub_zero, zero_mul, one_mul, add_zero, pow_one] using
      lawMoment_zero_slope (zero_lt_one.trans_le hp) ht (L := 1)

private theorem lineQuadraticExp {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    IntegrableOn (fun s => lineDensity p s * s ^ 2 * Real.exp (-s)) (Ioi 0) ∧
    (∫ s : ℝ in Ioi 0, lineDensity p s * s ^ 2 * Real.exp (-s)) = p * (p + 1) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hθ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · simpa only [lawDensity, sub_zero, zero_mul, one_mul, add_zero, mul_one] using
      lawMoment_integrable hp hp₂ zero_lt_one hθ zero_lt_one 2 (L := 1)
  let J (s : ℝ) := lineDensity (p + 2) s * Real.exp (-s * 1)
  have hΓ := (Real.Gamma_pos_of_pos hp₀).ne'
  have hΓ₂ : Real.Gamma (p + 2) = p * (p + 1) * Real.Gamma p := by
    rw [show p + 2 = p + 1 + 1 by ring, Real.Gamma_add_one (by positivity : 0 < p + 1).ne',
      Real.Gamma_add_one hp₀.ne']
    ring
  have hE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      lineDensity p s * s ^ 2 * Real.exp (-s) = (p * (p + 1)) * J s := by
    dsimp only [J, lineDensity]
    rw [mul_one, hΓ₂, ← Real.rpow_two, div_mul_eq_mul_div, ← Real.rpow_add (mem_Ioi.mp hs),
      show p - 1 + 2 = p + 2 - 1 by ring]
    field_simp [hΓ, hp₀.ne', (by positivity : 0 < p + 1).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hE, integral_const_mul]
  have h := GammaDeficit.lineDensity_exp_integral (by positivity : 0 < p + 2) zero_lt_one
  simp only [mul_one, Real.one_rpow] at h
  simp only [J, mul_one, h]

private theorem lineQuadraticBose {p : ℝ} (hp : 1 ≤ p) :
    let f (s : ℝ) := lineDensity p s * s ^ 2 * scaledExpTail s 1
    IntegrableOn f (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, f s) = pureQ p := by
  have hp₀ := zero_lt_one.trans_le hp
  have hΓ := (Real.Gamma_pos_of_pos hp₀).ne'
  have hΓ₂ : Real.Gamma (p + 2) = p * (p + 1) * Real.Gamma p := by
    rw [show p + 2 = p + 1 + 1 by ring, Real.Gamma_add_one (by positivity : 0 < p + 1).ne',
      Real.Gamma_add_one hp₀.ne']
    ring
  let B (s : ℝ) := s ^ (p + 1) * (Real.exp (-s * (1 : ℕ)) / (1 - Real.exp (-s)))
  have hE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      lineDensity p s * s ^ 2 * scaledExpTail s 1 = (Real.Gamma p)⁻¹ * B s := by
    have hβ := scaledExpTail_bridge hs zero_lt_one
    have he : scaledExpTail s 1 = Real.exp (-s) / (1 - Real.exp (-s)) := by
      apply (eq_div_iff (expHead_den_pos hs).ne').mpr
      simp only [mul_one] at hβ
      linear_combination -hβ
    dsimp only [B, lineDensity]
    rw [Nat.cast_one, mul_one, he, ← Real.rpow_two, div_mul_eq_mul_div,
      ← Real.rpow_add (mem_Ioi.mp hs), show p - 1 + 2 = p + 1 by ring]
    ring
  have hB : IntegrableOn B (Ioi 0) := boseMoment_integrable (by positivity) (by decide : (0 : ℕ) < 1)
  refine ⟨(hB.const_mul (Real.Gamma p)⁻¹).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hE s hs).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi hE, integral_const_mul]
    have h := boseMoment_integral (by positivity : 0 < p + 1) (by decide : (0 : ℕ) < 1)
    change (Real.Gamma p)⁻¹ * (∫ s : ℝ in Ioi 0, B s) = _
    rw [show (∫ s : ℝ in Ioi 0, B s) = _ from h, show p + 1 + 1 = p + 2 by ring, hΓ₂, pureQ]
    field_simp [hΓ]

private theorem linePairedShift {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    let J (s : ℝ) := lineDensity p s * (polyA s + polyB s) * Real.exp (-s) * BoseShape.C s
    IntegrableOn J (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, J s) = pureQ p - p * (p + 1) - p * (2 : ℝ) ^ (-(p + 1)) := by
  let Q (s : ℝ) := lineDensity p s * s ^ 2 * scaledExpTail s 1
  let F (s : ℝ) := lineDensity p s * s ^ 2 * Real.exp (-s)
  let G (s : ℝ) := lineDensity p s * s * Real.exp (-s * 2)
  let J (s : ℝ) := lineDensity p s * (polyA s + polyB s) * Real.exp (-s) * BoseShape.C s
  obtain ⟨hQ, hQE⟩ := lineQuadraticBose hp
  obtain ⟨hF, hFE⟩ := lineQuadraticExp hp hp₂
  obtain ⟨hG, hGE⟩ := headSlopeMoment hp hp₂ (show (0 : ℝ) < 2 by norm_num)
  have hP (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : J s = Q s - F s - G s := by
    have hs' : 0 < s := hs
    have hβ := scaledExpTail_bridge hs' zero_lt_one
    simp only [mul_one] at hβ
    have hβE : Real.exp (-s) / (1 - Real.exp (-s)) = scaledExpTail s 1 := by
      apply (div_eq_iff (expHead_den_pos hs').ne').mpr
      linear_combination hβ
    have hPair := boseC_paired_eq hs'
    rw [hβE] at hPair
    dsimp only [J, Q, F, G, polyA, polyB]
    rw [show -s * (2 : ℝ) = -s + -s by ring, Real.exp_add]
    linear_combination lineDensity p s * s * Real.exp (-s) * hPair +
      lineDensity p s * s ^ 2 * hβ
  have hQa : IntegrableOn Q (Ioi 0) := hQ
  have hFa : IntegrableOn F (Ioi 0) := hF
  have hGa : IntegrableOn G (Ioi 0) := hG
  have hSplit : (∫ s : ℝ in Ioi 0, Q s - F s - G s) =
      (∫ s : ℝ in Ioi 0, Q s) - (∫ s : ℝ in Ioi 0, F s) - (∫ s : ℝ in Ioi 0, G s) :=
    (integral_sub (hQa.sub hFa) hGa).trans
      (congrArg (· - ∫ s : ℝ in Ioi 0, G s) (integral_sub hQa hFa))
  exact ⟨((hQ.sub hF).sub hG).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hP s hs).symm), by
    change (∫ s : ℝ in Ioi 0, J s) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hP, hSplit]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) hQE hFE) hGE⟩

theorem headDerivative_one {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    headDerivative p 1 = M p (pureZ p) (pureQ p) := by
  let R (s : ℝ) := headDensity p s * Real.exp (-s)
  let B (s : ℝ) := lineDensity p s * polyB s * Real.exp (-s) * BoseShape.C s
  let J (s : ℝ) := lineDensity p s * (polyA s + polyB s) * Real.exp (-s) * BoseShape.C s
  have hRI : IntegrableOn R (Ioi 0) := by
    simpa only [R, mul_one] using headDensity_integrable hp hp₂ zero_lt_one
  obtain ⟨hJI, hJE⟩ := linePairedShift hp hp₂
  have hB₀ : IntegrableOn (fun s => lineDensity p s * polyB s * Real.exp (-s)) (Ioi 0) := by
    simpa only [lawPeanoDensity, densityPolynomial, lawDensity, sub_zero, one_mul,
      zero_mul, add_zero, mul_one] using lawPeanoKernel_integrable hp hp₂
      (L := 1) (θ := 0) zero_lt_one ⟨le_rfl, zero_le_one⟩ zero_lt_one zero_lt_one .b
  have hBI : IntegrableOn B (Ioi 0) := by
    have hc : Measurable BoseShape.C := by unfold BoseShape.C; fun_prop
    refine hB₀.norm.mono' (hB₀.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change ‖(lineDensity p s * polyB s * Real.exp (-s)) * BoseShape.C s‖ ≤
      ‖lineDensity p s * polyB s * Real.exp (-s)‖
    rw [norm_mul, Real.norm_of_nonneg (BoseShape.C_pos hs).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (BoseShape.C_lt_one hs).le
  have hBE := pureBoseBX_moment hp hp₂
  have hSplit (s : ℝ) : R s * BoseShape.E (s * 1) = R s - B s + a * J s := by
    simp only [R, B, J, headDensity_eq, BoseShape.E, mul_one]
    ring
  have hRE : (∫ s : ℝ in Ioi 0, R s) = kernel p 0 1 := by
    rw [kernel_zero_laplace hp hp₂ zero_lt_one, signedLaplace]
    simp only [R, mul_one]
  unfold headDerivative
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hSplit s)]
  have hJ : IntegrableOn J (Ioi 0) := hJI
  have hLin : (∫ s : ℝ in Ioi 0, R s - B s + a * J s) =
      (∫ s : ℝ in Ioi 0, R s - B s) + ∫ s : ℝ in Ioi 0, a * J s :=
    integral_add (hRI.sub hBI) (hJ.const_mul a)
  rw [hLin]
  change ((∫ s : ℝ in Ioi 0, R s - B s) + ∫ s : ℝ in Ioi 0, a * J s) = _
  rw [integral_sub hRI hBI, integral_const_mul, hRE]
  change kernel p 0 1 - (∫ s : ℝ in Ioi 0, B s) + a * (∫ s : ℝ in Ioi 0, J s) = _
  rw [show (∫ s : ℝ in Ioi 0, B s) = _ from hBE, hJE]
  simp only [kernel, diff, radial, slope, mul_zero, add_zero, Real.one_rpow, mul_one,
    show (1 : ℝ) + 1 = 2 by norm_num, pureP, pureZ, M]
  ring

theorem head_unit_value {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    samplingHead (kernel p 0) 1 1 = W p (pureZ p) := by
  obtain ⟨C, _, hC⟩ := headDensity_bound hp hp₂
  have hK : samplingTail (kernel p 0) 0 1 = samplingTail (signedLaplace (headDensity p)) 0 1 := by
    unfold samplingTail
    apply congrArg (1 * ·)
    apply tsum_congr
    intro j
    exact kernel_zero_laplace hp hp₂ (by positivity)
  have h := (signedTail_sampling (t := 0) (headDensity_measurable (zero_lt_one.trans_le hp))
    hC le_rfl zero_lt_one).2
  have hShift : samplingTail (kernel p 0) 0 1 = samplingHead (kernel p 0) 1 1 := by
    rw [samplingTail_eq_shift, zero_add]
  rw [← hShift, hK, h]
  simp only [mul_zero, Real.exp_zero, mul_one]
  obtain ⟨hZI, hZE⟩ := lawUnitSlope_integral hp hp₂ zero_lt_one (L := 1)
    (θ := 0) ⟨le_rfl, zero_le_one⟩
  rw [lawUnitSlope_zero hp hp₂ zero_lt_one, ← pureZ] at hZE
  simp only [lawDensity, sub_zero, zero_mul, one_mul, add_zero] at hZI hZE
  have hRI := GammaDeficit.lineDensity_exp_integrable (zero_lt_one.trans_le hp) zero_lt_one
  have hRE := GammaDeficit.lineDensity_exp_integral (zero_lt_one.trans_le hp) zero_lt_one
  obtain ⟨hSI, hSE⟩ := headSlopeMoment hp hp₂ zero_lt_one
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      headDensity p s * scaledExpTail s 1 =
        lineDensity p s * s * scaledExpTail s 1 - lineDensity p s * Real.exp (-s * 1) -
          a * (lineDensity p s * s * Real.exp (-s * 1)) := by
    have he := scaledExpTail_bridge hs zero_lt_one
    simp only [mul_one] at he ⊢
    rw [headDensity_eq]
    unfold polyA polyB
    linear_combination lineDensity p s * (1 + a * s) * he
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  have hLin : (∫ s : ℝ in Ioi 0, lineDensity p s * s * scaledExpTail s 1 -
      lineDensity p s * Real.exp (-s * 1) - a * (lineDensity p s * s * Real.exp (-s * 1))) =
      ((∫ s : ℝ in Ioi 0, lineDensity p s * s * scaledExpTail s 1 -
        lineDensity p s * Real.exp (-s * 1)) - ∫ s : ℝ in Ioi 0,
        a * (lineDensity p s * s * Real.exp (-s * 1))) :=
    integral_sub (hZI.sub hRI) (hSI.const_mul a)
  rw [hLin]
  change ((∫ s : ℝ in Ioi 0, lineDensity p s * s * scaledExpTail s 1 -
    lineDensity p s * Real.exp (-s * 1)) - ∫ s : ℝ in Ioi 0,
    a * (lineDensity p s * s * Real.exp (-s * 1))) = _
  rw [integral_sub hZI hRI, integral_const_mul, ← hZE, hRE, hSE]
  simp only [Real.one_rpow, mul_one, W]

end ACS12.Line

end LineHeadMoment
