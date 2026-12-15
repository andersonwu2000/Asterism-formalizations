import ACS12.LineIntegrals

/-! The trial parameter and the two ends of the line integral. -/

section OuterDeficitMoments

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity)

theorem polyB_elasticity {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - Real.exp (-x)) ≤ 2 * polyB x := by
  let f (t : ℝ) := t - 2 + (t + 2) * Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt f (1 - (t + 1) * Real.exp (-t)) t := by
    have h := ((hasDerivAt_id t).sub_const 2).add
      (((hasDerivAt_id t).add_const 2).mul (hasDerivAt_neg t).exp)
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      apply sub_nonneg.mpr
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h := hm (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [f, zero_sub, zero_add, neg_zero, Real.exp_zero, mul_one] at h
  unfold polyB
  linarith only [h]

theorem polyB_scale_lower {u s : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hs : 0 < s) :
    u ^ 2 * polyB s ≤ polyB (u * s) := by
  let f (x : ℝ) := polyB x / x ^ 2
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((x * (1 - Real.exp (-x)) - 2 * polyB x) / x ^ 3) x := by
    refine ((hasDerivAt_polyB x).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx.ne')).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, mul_one, Pi.pow_apply]
    norm_num
    field_simp [hx.ne']
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx₀ : 0 < x := interior_subset hx
      rw [(hd x hx₀).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (polyB_elasticity hx₀.le)) (by positivity)
  have h := hm (mul_pos hu hs) hs (mul_le_of_le_one_left hs.le hu₁)
  change polyB s / s ^ 2 ≤ polyB (u * s) / (u * s) ^ 2 at h
  rw [mul_pow] at h
  have h' := (div_le_div_iff₀ (by positivity : 0 < s ^ 2)
    (by positivity : 0 < u ^ 2 * s ^ 2)).mp h
  exact le_of_mul_le_mul_right (by nlinarith only [h'] : (u ^ 2 * polyB s) * s ^ 2 ≤
    polyB (u * s) * s ^ 2) (by positivity : 0 < s ^ 2)

end ACS12.GammaMeasure

end OuterDeficitMoments

section JointBoseBounds

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity)

theorem polyA_scale_upper {k x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) :
    polyA (k * x) ≤ k ^ 2 * polyA x := by
  let f (t : ℝ) := k ^ 2 * polyA t - polyA (k * t)
  have hD (t : ℝ) : HasDerivAt f (k ^ 2 * t * (Real.exp (-t) - Real.exp (-(k * t)))) t := by
    refine (((hasDerivAt_polyA t).const_mul (k ^ 2)).sub
      ((hasDerivAt_polyA (k * t)).comp t ((hasDerivAt_id t).const_mul k))).congr_deriv ?_
    simp only [mul_one]
    ring
  have hM : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hD t).continuousAt.continuousWithinAt
    · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := (show t ∈ Ici 0 from interior_subset ht)
      rw [(hD t).deriv]
      have h := Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left ht' hk))
      exact mul_nonneg (mul_nonneg (sq_nonneg k) ht') (sub_nonneg.mpr h)
  have h := hM (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx) hx
  have h0 : f 0 = 0 := by simp [f, polyA]
  rw [h0] at h
  exact sub_nonneg.mp h

end ACS12.GammaMeasure

end JointBoseBounds

section JointConeBose

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity)

theorem polyB_monotone : MonotoneOn polyB (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x _ => (hasDerivAt_polyB x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_polyB x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hasDerivAt_polyB x).deriv]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx'))

end ACS12.GammaMeasure

end JointConeBose

section LineHead

namespace ACS12.Line

open CenteredCircle.AllN GammaMeasure MeasureTheory Set Filter
open scoped Topology

private theorem boseC_chord {r s : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hs : 0 < s) :
    BoseShape.C (r * s) ≤ r * BoseShape.C s + (1 - r) / 2 := by
  have hf : ContinuousAt (fun e : ℝ => r * s + (1 - r) * e) 0 := by fun_prop
  have hLim : Tendsto (fun e : ℝ => r * s + (1 - r) * e) (𝓝[>] 0) (𝓝 (r * s)) := by
    simpa only [mul_zero, add_zero] using hf.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hLim' := (BoseShape.C_deriv (mul_pos hr hs)).continuousAt.tendsto.comp hLim
  apply le_of_tendsto hLim'
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  have h := BoseShape.C_convex.2 (mem_Ioi.mpr hs) he hr.le (sub_nonneg.mpr hr₁)
    (show r + (1 - r) = 1 by ring)
  have hBound := mul_le_mul_of_nonneg_left (boseC_lt_half he').le (sub_nonneg.mpr hr₁)
  simp only [smul_eq_mul] at h
  change BoseShape.C (r * s + (1 - r) * e) ≤ _
  linarith only [h, hBound]

private theorem boseE_chord {r s : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hs : 0 < s) :
    ((1 + r) / 2) * BoseShape.E s ≤ BoseShape.E (s * r) := by
  have h := boseC_chord hr hr₁ hs
  have hl := mul_nonneg (sub_nonneg.mpr hr₁) (BoseShape.C_pos hs).le
  unfold BoseShape.E
  rw [mul_comm s r]
  linarith only [h, hl]

private theorem headDerivative_bound {p r : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    ((1 + r) / 2) * headDerivative p 1 ≤ headDerivative p r := by
  have hW (t : ℝ) (ht : 0 < t) := head_integrable_test hp hp₂ (f := fun s : ℝ => BoseShape.E (s * t))
    (by unfold BoseShape.E BoseShape.C; fun_prop)
    (fun s hs => by
      rw [abs_of_pos (BoseShape.E_pos (mul_pos hs ht))]
      exact sub_le_self _ (BoseShape.C_pos (mul_pos hs ht)).le)
  unfold headDerivative
  rw [← integral_const_mul]
  apply integral_mono_ae ((hW 1 zero_lt_one).const_mul _) (hW r hr)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := mul_le_mul_of_nonneg_left (boseE_chord hr hr₁ hs)
    (mul_nonneg (headDensity_pos (zero_lt_one.trans_le hp) hs).le (Real.exp_pos (-s)).le)
  simp only [mul_one]
  nlinarith only [h]

theorem line_head_M_bounds {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7 / 4) :
    0 < M p (pureZ p) (pureQ p) ∧ M p (pureZ p) (pureQ p) ≤ kernel p 0 1 := by
  have hp₂ : p ≤ 2 := hP.trans (by norm_num)
  rw [← headDerivative_one hp hp₂]
  have hW := head_integrable_test hp hp₂ (f := fun s => BoseShape.E (s * 1))
    (by unfold BoseShape.E BoseShape.C; fun_prop)
    (fun s hs => by
      simp only [mul_one]
      rw [abs_of_pos (BoseShape.E_pos hs)]
      exact sub_le_self _ (BoseShape.C_pos hs).le)
  let μ := volume.restrict (Ioi (0 : ℝ))
  letI : NeZero μ := ⟨positiveHalfLine_ne_zero⟩
  constructor
  · have h := integral_strict_of_ae_lt μ (integrable_zero ℝ ℝ _) hW (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_pos (mul_pos (headDensity_pos (zero_lt_one.trans_le hp) hs) (Real.exp_pos _))
        (BoseShape.E_pos (mul_pos hs zero_lt_one)))
    simpa only [Pi.zero_apply, integral_zero, headDerivative, μ] using h
  · have hR := headDensity_integrable hp hp₂ (show (0 : ℝ) < 1 by norm_num)
    simp only [mul_one] at hR
    rw [kernel_zero_laplace hp hp₂ zero_lt_one, signedLaplace, headDerivative]
    simp only [mul_one] at hW ⊢
    apply integral_mono_ae hW hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_le_of_le_one_right
      (mul_nonneg (headDensity_pos (zero_lt_one.trans_le hp) hs).le (Real.exp_pos _).le)
      (sub_le_self _ (BoseShape.C_pos hs).le)

theorem line_head_bound {p h : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7 / 4) (hh : 0 ≤ h) (hH : h < 1) :
    samplingHead (kernel p 0) 1 (1 - h) ≤ W p (pureZ p) -
      (h - h ^ 2 / 4) * M p (pureZ p) (pureQ p) := by
  have hp₂ : p ≤ 2 := hP.trans (by norm_num)
  let M₀ := M p (pureZ p) (pureQ p)
  let P (r : ℝ) := (r / 2 + r ^ 2 / 4) * M₀
  let D (r : ℝ) := samplingHead (kernel p 0) 1 r - P r
  have hD (r : ℝ) (hr : 0 < r) :
      HasDerivAt D (headDerivative p r - ((1 + r) / 2) * M₀) r := by
    have hP' : HasDerivAt P (((1 + r) / 2) * M₀) r := by
      unfold P
      refine (((((hasDerivAt_id r).div_const 2).add ((hasDerivAt_pow 2 r).div_const 4)).mul_const M₀)).congr_deriv ?_
      norm_num [id_eq]; ring_nf; simp
    exact (head_hasDerivAt hp hp₂ hr).sub hP'
  have hM : MonotoneOn D (Icc (1 - h) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun r hr => (hD r ((sub_pos.mpr hH).trans_le hr.1)).continuousAt.continuousWithinAt
    · intro r hr
      have hr' := interior_subset hr
      exact (hD r ((sub_pos.mpr hH).trans_le hr'.1)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      have hr₀ := (sub_pos.mpr hH).trans_le hr'.1
      rw [(hD r hr₀).deriv]
      apply sub_nonneg.mpr
      have h := headDerivative_bound hp hp₂ hr₀ hr'.2
      rwa [headDerivative_one hp hp₂] at h
  have he : 1 - h ≤ 1 := by linarith
  have h' := hM ⟨le_rfl, he⟩ ⟨he, le_rfl⟩ he
  dsimp only [D, P] at h'
  rw [head_unit_value hp hp₂] at h'
  dsimp only [M₀] at h'
  nlinarith only [h']

end ACS12.Line

end LineHead

section LineTrialIntegral

namespace ACS12.Line

open GammaMeasure MeasureTheory Set Filter
open GammaDeficit (lineDensity)
open CenteredCircle.AllN
open scoped Interval

noncomputable section

def shape (isA : Bool) : ℝ → ℝ := if isA then polyA else polyB
def momentIntegrand (p : ℝ) (isA : Bool) (t x : ℝ) : ℝ :=
  lineDensity p x * shape isA x * BoseShape.C (t*x)
def moment (p : ℝ) (isA : Bool) (t : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, momentIntegrand p isA t x

private theorem shape_nonneg (isA : Bool) {x : ℝ} (hx : 0 < x) : 0 ≤ shape isA x := by
  cases isA
  · exact (polyB_pos hx).le
  · exact (polyA_pos hx).le

theorem moment_one (p : ℝ) (isA : Bool) (hp : 1 ≤ p) (hP : p ≤ 2) :
    IntegrableOn (momentIntegrand p isA 1) (Ioi 0) ∧
      moment p isA 1 = if isA then D p-(p+1) else I p := by
  cases isA
  · have hE : moment p false 1 = I p := by
      have h := pureBoseB_moment hp hP 0
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, zero_add,
        Real.one_rpow, zero_mul, sub_zero] at h
      unfold moment momentIntegrand I pureZ
      simp only [shape, Bool.false_eq_true, if_false, one_mul]
      linarith only [h]
    refine ⟨Integrable.of_integral_ne_zero ?_, hE⟩
    change moment p false 1 ≠ 0
    rw [hE]
    have hZ : 0 < pureZ p := mul_pos (by linarith) (powerTail_pos (by linarith) (by decide))
    unfold I
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hp) hZ.le)).ne'
  · obtain ⟨hI,hE⟩ := pureBoseA_moment hp hP
    have he : pureP p = (p-1)*pureZ p := by unfold pureP pureZ; ring
    refine ⟨?_, ?_⟩
    · unfold momentIntegrand
      simpa only [shape, if_true, one_mul] using hI
    · unfold moment momentIntegrand D
      simp only [shape, if_true, one_mul]
      linarith only [hE,he]

private theorem shape_scaling (isA : Bool) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    shape isA (k*x) ≤ max 1 (k^2) * shape isA x := by
  by_cases hh : 1 ≤ k
  · have hk₂ : 1 ≤ k^2 := by nlinarith only [hh,sq_nonneg (k-1)]
    rw [max_eq_right hk₂]
    cases isA
    · have ha := polyB_scale_lower (inv_pos.mpr hk) (inv_le_one_of_one_le₀ hh) (mul_pos hk hx)
      rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] at ha
      have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg k)
      simp only [shape, Bool.false_eq_true, if_false]
      calc polyB (k*x) = k^2*(k⁻¹^2*polyB (k*x)) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk.ne', one_pow, one_mul]
           _ ≤ _ := hb
    · exact polyA_scale_upper hh hx.le
  · have hh := le_of_not_ge hh
    have hk₂ : k^2 ≤ 1 := by nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hh) hk.le]
    rw [max_eq_left hk₂, one_mul]
    cases isA
    · exact polyB_monotone (mul_nonneg hk.le hx.le) hx.le (mul_le_of_le_one_left hx.le hh)
    · have hd : MonotoneOn polyA (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        · exact fun t _ => (hasDerivAt_polyA t).continuousAt.continuousWithinAt
        · exact fun t _ => (hasDerivAt_polyA t).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : 0 ≤ t := interior_subset ht
          rw [(hasDerivAt_polyA t).deriv]
          positivity
      exact hd (mul_nonneg hk.le hx.le) hx.le (mul_le_of_le_one_left hx.le hh)

private theorem moment_scaled {p t : ℝ} {isA : Bool} (ht : 0 < t) :
    moment p isA t = t ^ (-p) *
      ∫ x : ℝ in Ioi 0, lineDensity p x * shape isA (x/t) * BoseShape.C x := by
  unfold moment
  simp_rw [mul_assoc]
  rw [← pureIntegral_scale (p := p) ht (fun x => shape isA (x/t)*BoseShape.C x)]
  congr 1
  funext x
  unfold momentIntegrand
  rw [show t*x/t=x by field_simp [ht.ne'] ]
  ring

private theorem integrable_scaled {p t : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) (ht : 0 < t) (isA : Bool) :
    IntegrableOn (fun x => lineDensity p x * shape isA (x/t) * BoseShape.C x) (Ioi 0) := by
  have h := (moment_one p isA hp hP).1.const_mul (max 1 ((1/t)^2))
  apply h.mono'
  · cases isA <;> simp only [shape, if_true, Bool.false_eq_true, if_false] <;>
      simp only [lineDensity, BoseShape.C, polyA, polyB] <;> exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx₀ : 0 < x := hx
  have hp₀ : 0 < p := by linarith
  have hA := shape_scaling isA (one_div_pos.mpr ht) hx₀
  rw [one_div, mul_comm t⁻¹ x, ← div_eq_mul_inv] at hA
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (lineDensity_pos hp₀ hx₀).le
    (shape_nonneg isA (div_pos hx₀ ht))) (BoseShape.C_pos hx₀).le), momentIntegrand, one_mul]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (lineDensity_pos hp₀ hx₀).le) (BoseShape.C_pos hx₀).le
  rw [one_div]
  linear_combination hh

theorem moment_A_upper {p t : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) (ht : 0 < t) (hT : t ≤ 1) :
    moment p true t ≤ (D p-(p+1))*t ^ (-p-2) := by
  obtain ⟨hI,hE⟩ := moment_one p true hp hP
  have hp₀ : 0 < p := by linarith
  have hl : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa using hT)
  have h := integral_mono_ae (integrable_scaled hp hP ht true) (hI.const_mul ((1/t)^2)) ?_
  · rw [integral_const_mul, show (∫ x in Ioi (0:ℝ), momentIntegrand p true 1 x) =
      D p-(p+1) from hE] at h
    rw [moment_scaled ht]
    have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le (-p))
    have he : t ^ (-p)*((1/t)^2) = t ^ (-p-2) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_sub ht]
    calc _ ≤ t ^ (-p)*((1/t)^2*(D p-(p+1))) := hh
      _ = _ := by rw [← mul_assoc, he, mul_comm]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hA := polyA_scale_upper hl (show 0 ≤ x from hx.le)
    rw [one_div, mul_comm t⁻¹ x, ← div_eq_mul_inv] at hA
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (lineDensity_pos hp₀ hx).le) (BoseShape.C_pos hx).le
    simp only [shape, if_true, momentIntegrand, one_mul]
    rw [one_div]
    linear_combination hh

theorem moment_B_lower {p t : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) (hT : 1 ≤ t) :
    I p*t ^ (-p-2) ≤ moment p false t := by
  obtain ⟨hI,hE⟩ := moment_one p false hp hP
  have ht : 0 < t := by linarith
  have hp₀ : 0 < p := by linarith
  have hl : 1/t ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hT)
  have h := integral_mono_ae (hI.const_mul ((1/t)^2)) (integrable_scaled hp hP ht false) ?_
  · rw [integral_const_mul, show (∫ x in Ioi (0:ℝ), momentIntegrand p false 1 x) = I p from hE] at h
    rw [moment_scaled ht]
    have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le (-p))
    have he : t ^ (-p)*((1/t)^2) = t ^ (-p-2) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_sub ht]
    calc _ = t ^ (-p)*((1/t)^2*I p) := by rw [← mul_assoc, he, mul_comm]
      _ ≤ _ := hh
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hB := polyB_scale_lower (one_div_pos.mpr ht) hl hx
    rw [one_div, mul_comm t⁻¹ x, ← div_eq_mul_inv] at hB
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (lineDensity_pos hp₀ hx).le) (BoseShape.C_pos hx).le
    simp only [shape, Bool.false_eq_true, if_false, momentIntegrand, one_mul]
    rw [one_div]
    linear_combination hh

end

end ACS12.Line

end LineTrialIntegral

section LineTrial

namespace ACS12.Line

open Set MeasureTheory
open GammaMeasure
open CenteredCircle.AllN
open GammaDeficit (lineDensity)

noncomputable section

private def kind (isA : Bool) : CircleKernelKind := if isA then .a else .b
def tail (p : ℝ) (isA : Bool) (t : ℝ) : ℝ :=
  samplingTail (lawPeanoKernel p 1 0 1 (kind isA)) 0 t

private theorem tail_deriv {p t : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) (ht : 0 < t) (isA : Bool) :
    HasDerivAt (tail p isA) (-moment p isA t) t := by
  have h := lawPeanoTail_derivative hp hP (L := 1) (θ := 0) (h := 1) (t := 0) (q := t)
    zero_lt_one ⟨le_rfl, zero_le_one⟩ zero_lt_one le_rfl ht (kind isA)
  refine h.congr_deriv ?_
  unfold moment momentIntegrand
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  cases isA <;>
    simp [shape, kind, lawPeanoDensity, lawDensity, densityPolynomial, mul_comm t x]

private theorem tail_scale {p u q : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2)
    (hu : 0 < u) (hq : 0 < q) (isA : Bool) :
    samplingTail (lawPeanoKernel p 1 0 u (kind isA)) 0 q =
      u ^ (1-p) * tail p isA (q/u) := by
  have h := (lawPeanoTail_sampling hp hP (L := 1) (θ := 0)
    zero_lt_one ⟨le_rfl, zero_le_one⟩ hu le_rfl hq (kind isA)).2
  have H := (lawPeanoTail_sampling hp hP (L := 1) (θ := 0)
    zero_lt_one ⟨le_rfl, zero_le_one⟩ zero_lt_one le_rfl (div_pos hq hu) (kind isA)).2
  have he (x : ℝ) : scaledExpTail x q = u * scaledExpTail (u*x) (q/u) := by
    unfold scaledExpTail
    rw [show u*x*(q/u)=x*q by field_simp [hu.ne'] ]
    simp only [div_eq_mul_inv]
    have h := mul_inv_cancel₀ hu.ne'
    linear_combination -(q*(Real.exp (x*q)-1)⁻¹)*h
  have hB (x : ℝ) : densityPolynomial (kind isA) (u*x) = shape isA (u*x) := by cases isA <;> rfl
  have hOne (x : ℝ) : densityPolynomial (kind isA) x = shape isA x := by cases isA <;> rfl
  rw [h]
  unfold tail
  rw [H]
  simp only [lawPeanoDensity, lawDensity, sub_zero, one_mul, zero_mul, add_zero,
    mul_zero, Real.exp_zero, mul_one, hB, hOne]
  have hsub : (∫ x : ℝ in Ioi 0, lineDensity p x*shape isA (u*x)*scaledExpTail x q) =
        ∫ x : ℝ in Ioi 0, lineDensity p x*shape isA (u*x)*(u*scaledExpTail (u*x) (q/u)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    exact congrArg (fun y => lineDensity p x*shape isA (u*x)*y) (he x)
  rw [hsub]
  have hh (x : ℝ) : lineDensity p x*shape isA (u*x)*(u*scaledExpTail (u*x) (q/u)) =
      u*(lineDensity p x*(fun y => shape isA y*scaledExpTail y (q/u)) (u*x)) := by ring
  simp_rw [hh]
  rw [integral_const_mul, pureIntegral_scale (p := p) hu (fun x => shape isA x*scaledExpTail x (q/u))]
  simp_rw [mul_assoc]
  have hpow : u*u^(-p)=u^(1-p) := by
    calc u*u^(-p) = u^(1:ℝ)*u^(-p) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu]; congr 1
  rw [← mul_assoc, hpow]

theorem tail_sum_one {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) :
    tail p false 1 + tail p true 1 = p := by
  let f := lawPeanoDensity p 1 0 1 .b
  let g := lawPeanoDensity p 1 0 1 .a
  have hF := lawPeanoTail_sampling hp hP (L := 1) (θ := 0) (h := 1) (t := 0) (q := 1)
    zero_lt_one ⟨le_rfl, zero_le_one⟩ zero_lt_one le_rfl zero_lt_one .b
  have hG := lawPeanoTail_sampling hp hP (L := 1) (θ := 0) (h := 1) (t := 0) (q := 1)
    zero_lt_one ⟨le_rfl, zero_le_one⟩ zero_lt_one le_rfl zero_lt_one .a
  simp only [mul_zero,Real.exp_zero,mul_one] at hF hG
  change tail p false 1 + tail p true 1 = _
  rw [show tail p false 1 = ∫ x : ℝ in Ioi 0, f x * scaledExpTail x 1 from hF.2,
    show tail p true 1 = ∫ x : ℝ in Ioi 0, g x * scaledExpTail x 1 from hG.2,
    ← integral_add hF.1 hG.1]
  have hp₀ : 0 < p := by linarith
  calc
    _ = lawMoment p 1 0 1 1 := by
      unfold lawMoment
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have h := peanoBose_total zero_lt_one hx
      simp only [lawPeanoDensity,densityPolynomial,one_mul,pow_one] at *
      linear_combination lawDensity p 1 0 x * h
    _ = p := by rw [lawMoment_zero_slope hp₀ zero_lt_one,Real.one_rpow,mul_one]

theorem lineQ_scaled {p u τ : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2)
    (hu : 0 < u) (hτ : 0 < τ) :
    lineQ p u (u*τ) =
      u ^ (1-p) * (tail p false (1/u)+tail p true τ-p+(p+1)*(1-τ)) := by
  have hp₀ : 0 < p := by linarith
  have hr : 0 < u*τ := mul_pos hu hτ
  unfold lineQ adjacentDiagonal adjacentSourceLaw
  dsimp only
  have heA : samplingHead (lawPeanoKernel p 1 0 u .a) (u*τ) (u*τ) =
      samplingTail (lawPeanoKernel p 1 0 u (kind true)) 0 (u*τ) := by rw [samplingTail_eq_shift,zero_add]; rfl
  change samplingTail (lawPeanoKernel p 1 0 u (kind false)) 0 1 + _ - _ + _ = _
  rw [heA,tail_scale hp hP hu zero_lt_one false, tail_scale hp hP hu hr true,
    lawMoment_zero_radial hp₀ hu, lawMoment_zero_slope hp₀ hu]
  simp only [lawSelf, zero_mul, add_zero]
  rw [show u*τ/u=τ by field_simp [hu.ne']]
  have he : u ^ (1-p) = u*u ^ (-p) := by
    calc _ = u^(1:ℝ)*u^(-p) := by rw [← Real.rpow_add hu]; congr 1
      _ = _ := by rw [Real.rpow_one]
  rw [he, show -(p+1)= -p-1 by ring, Real.rpow_sub_one hu.ne']
  field_simp [hu.ne']
  ring

theorem primitive_deriv {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -t ^ (-p-1)/(p+1)) (t ^ (-p-2)) t := by
  have hp₁ : p+1 ≠ 0 := by linarith
  refine ((Real.hasDerivAt_rpow_const (p := -p-1) (Or.inl ht.ne')).neg.div_const (p+1)).congr_deriv ?_
  rw [show -p-1-1= -p-2 by ring]
  field_simp
  ring

theorem tail_A_bound {p τ : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2)
    (ht : 0 < τ) (hT : τ ≤ 1) :
    tail p true τ-tail p true 1 ≤ (D p-(p+1))*((τ ^ (-p-1)-1)/(p+1)) := by
  let f (x : ℝ) := tail p true x +(D p-(p+1))*(-x ^ (-p-1)/(p+1))
  have hD (x : ℝ) (hx : x ∈ Icc τ 1) :
      HasDerivAt f (-moment p true x+(D p-(p+1))*x ^ (-p-2)) x :=
    (tail_deriv hp hP (ht.trans_le hx.1) true).add
      ((primitive_deriv hp (ht.trans_le hx.1)).const_mul _)
  have hh : MonotoneOn f (Icc τ 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hD x hx).deriv]
      linarith only [moment_A_upper hp hP (ht.trans_le hx.1) hx.2]
  have h := hh ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT
  unfold f at h
  rw [Real.one_rpow] at h
  linear_combination h

theorem tail_B_bound {p ℓ : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) (hℓ : 1 ≤ ℓ) :
    I p*((1-ℓ ^ (-p-1))/(p+1)) ≤ tail p false 1-tail p false ℓ := by
  let f (x : ℝ) := tail p false x + I p*(-x ^ (-p-1)/(p+1))
  have hD (x : ℝ) (hx : x ∈ Icc 1 ℓ) :
      HasDerivAt f (-moment p false x+I p*x ^ (-p-2)) x :=
    (tail_deriv hp hP (zero_lt_one.trans_le hx.1) false).add
      ((primitive_deriv hp (zero_lt_one.trans_le hx.1)).const_mul _)
  have hh : AntitoneOn f (Icc 1 ℓ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hD x hx).deriv]
      linarith only [moment_B_lower hp hP hx.1]
  have h := hh ⟨le_rfl,hℓ⟩ ⟨hℓ,le_rfl⟩ hℓ
  unfold f at h
  rw [Real.one_rpow] at h
  linear_combination h

end

end ACS12.Line

end LineTrial

section LineTrialEnd

namespace ACS12.Line

open Set MeasureTheory GammaMeasure GammaDeficit CenteredCircle.AllN

noncomputable section

private theorem primitive_upper {p h : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) (hh : 0 ≤ h) (hH : h < 1/2) :
    ((1-h) ^ (-p-1)-1)/(p+1) ≤ h/(1-2*h) := by
  let τ : ℝ := 1-h
  have ht : 0 < τ := by unfold τ; linarith
  have hT : τ ≤ 1 := by unfold τ; linarith
  let f (x : ℝ) := -x ^ (-p-1)/(p+1) - (-x ^ (-(2:ℝ)-1)/(2+1))
  have hd (x : ℝ) (hx : x ∈ Icc τ 1) :
      HasDerivAt f (x ^ (-p-2)-x ^ (-(2:ℝ)-2)) x :=
    (primitive_deriv hp (ht.trans_le hx.1)).sub (primitive_deriv (by norm_num) (ht.trans_le hx.1))
  have hm : AntitoneOn f (Icc τ 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hd x hx).deriv]
      exact sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge (ht.trans_le hx.1) hx.2 (by linarith))
  have he := hm ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT
  unfold f at he
  rw [Real.one_rpow,Real.one_rpow] at he
  have hf : (τ ^ (-p-1)-1)/(p+1) ≤ (τ ^ (-(3:ℝ))-1)/3 := by
    norm_num only [show -(2:ℝ)-1= -3 by norm_num,show (2:ℝ)+1=3 by norm_num] at he
    linear_combination he
  apply hf.trans
  rw [Real.rpow_neg ht.le, show (3:ℝ)=(3:ℕ) by norm_num, Real.rpow_natCast]
  have hT' : 0 < τ ^ 3 := by positivity
  apply (div_le_div_iff₀ (by norm_num) (show 0 < 1-2*h by linarith)).mpr
  apply le_of_sub_nonneg
  have hg : h*3-((τ^3)⁻¹-1)*(1-2*h) = h^3*(2-h)/τ^3 := by
    unfold τ at *
    field_simp [hT'.ne', ht.ne']
    ring
  change 0 ≤ h*(3:ℝ)-((τ^3)⁻¹-1)*(1-2*h)
  rw [hg]
  have h2 : 0 ≤ 2-h := by linarith
  positivity

theorem rpow_tangent {p v : ℝ} (hp : 1 ≤ p) (hv : 0 < v) (hV : v ≤ 1) :
    1-p*(1-v) ≤ v^p := by
  let f (x : ℝ) := x^p-(1-p*(1-x))
  have hD (x : ℝ) (hx : x ∈ Icc v 1) : HasDerivAt f (p*x^(p-1)-p) x := by
    have hx₀ := hv.trans_le hx.1
    have hh : HasDerivAt (fun t : ℝ => 1-p*(1-t)) p x := by
      refine ((hasDerivAt_const x (1:ℝ)).sub
        (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul p)).congr_deriv ?_
      ring
    exact (Real.hasDerivAt_rpow_const (Or.inl hx₀.ne')).sub hh
  have hm : AntitoneOn f (Icc v 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hD x hx).deriv]
      have he : x^(p-1) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (hv.trans_le hx.1).le hx.2 (sub_nonneg.mpr hp)
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ p by linarith)
      linarith only [hh]
  have hh := hm ⟨le_rfl,hV⟩ ⟨hV,le_rfl⟩ hV
  unfold f at hh
  rw [Real.one_rpow] at hh
  linarith only [hh]

private theorem primitive_lower {p u : ℝ} (hp : 1 ≤ p) (hu : 0 < u) (hU : u ≤ 1) :
    (1-u)*(1-p*(1-u)/2) ≤ (1-(1/u)^(-p-1))/(p+1) := by
  have hp₁ : p+1 ≠ 0 := by linarith
  let f (x : ℝ) := x^(p+1)/(p+1)-(x+p*(x-1)^2/2)
  have hD (x : ℝ) (hx : x ∈ Icc u 1) : HasDerivAt f (x^p-(1+p*(x-1))) x := by
    have hx₀ := hu.trans_le hx.1
    have h₁ : HasDerivAt (fun t : ℝ => t^(p+1)/(p+1)) (x^p) x := by
      refine ((Real.hasDerivAt_rpow_const (p := p+1) (Or.inl hx₀.ne')).div_const (p+1)).congr_deriv ?_
      rw [show p+1-1=p by ring]
      field_simp [hp₁]
    have h₂ : HasDerivAt (fun t : ℝ => t+p*(t-1)^2/2) (1+p*(x-1)) x := by
      refine ((hasDerivAt_id x).add
        (((((hasDerivAt_id x).sub_const 1).pow 2).const_mul p).div_const 2)).congr_deriv ?_
      simp only [id_eq]
      ring
    exact h₁.sub h₂
  have hm : MonotoneOn f (Icc u 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hD x hx).deriv]
      linarith only [rpow_tangent hp (hu.trans_le hx.1) hx.2]
  have hh := hm ⟨le_rfl,hU⟩ ⟨hU,le_rfl⟩ hU
  unfold f at hh
  rw [Real.one_rpow] at hh
  rw [one_div,Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, show -(-p-1)=p+1 by ring]
  linear_combination hh

theorem lineQ_trial_nonpos {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 < u) (hU : u < 1) : lineQ p u (trial p u) ≤ 0 := by
  let d := 1-u
  let T := 1-h p d
  have hd : 0 < d := by unfold d; linarith
  have hD₁ : d < 1/3 := by unfold d; linarith
  have ht := h_pos hp hd hD₁
  have hH : h p d < 1/2 := (h_le hP hd.le hD₁.le).trans_lt (by norm_num)
  have hT : 0 < T := by unfold T; linarith
  have hTU : T ≤ 1 := by unfold T; linarith
  have hu₀ : 0 < u := by linarith
  have hP' : p ≤ 2 := by linarith
  have hL : 1 ≤ 1/u := (le_div_iff₀ hu₀).mpr (by simpa using hU.le)
  have hZ := (momentZ hp hP).1
  have hQ := (momentQ hp hP).2
  have hi := I_gt_kD hp hP hZ hQ
  have hbd := D_sub_lt hp hP hZ hQ
  have hν : 0 ≤ D p-(p+1) := by
    have h := (moment_one p true hp hP').2
    change moment p true 1 = D p-(p+1) at h
    rw [← h]
    unfold moment
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := hx
    unfold momentIntegrand shape
    simp only [if_true,one_mul]
    exact mul_nonneg (mul_nonneg (lineDensity_pos (by linarith) hx₀).le (polyA_pos hx₀).le)
      (BoseShape.C_pos hx₀).le
  have hI : 0 ≤ I p := by
    have hk : 0 ≤ k p := by unfold k; positivity
    have hD : 0 ≤ D p := by linarith
    exact (mul_nonneg hk hD).trans hi.le
  have hA := (tail_A_bound hp hP' hT hTU).trans
    (mul_le_mul_of_nonneg_left (primitive_upper hp hP' ht.le hH) hν)
  have hB := (mul_le_mul_of_nonneg_left (primitive_lower hp hu₀ hU.le) hI).trans
    (tail_B_bound hp hP' hL)
  have hTermEstimate := trial_step_bound hp hP hd hD₁ hν hi hbd
  have hs := tail_sum_one hp hP'
  change lineQ p u (u*T) ≤ 0
  rw [lineQ_scaled hp hP' hu₀ hT]
  apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu₀.le _)
  have hh : (p+1)*(1-T)=(p+1)*h p d := by unfold T; ring
  rw [hh]
  rw [← mul_assoc] at hB
  change I p*d*(1-p*d/2) ≤ tail p false 1-tail p false (1/u) at hB
  linear_combination hA + hB + hTermEstimate + hs

end

end ACS12.Line

end LineTrialEnd

section LineRemainder

namespace ACS12.Line

open Set

noncomputable section

def tailCost (p d : ℝ) : ℝ := 5/(p+1)^2 * (5*d/(p+1))^(p-1)

private theorem expCost_eq {p d : ℝ} (hp : 0 < p+1) (hd : 0 < d) :
    Real.exp (Real.log 5 + (p-1)*Real.log (5*d) - (p+1)*Real.log (p+1)) =
      tailCost p d := by
  unfold tailCost
  rw [Real.exp_sub,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<5),
    mul_comm (p-1) (Real.log (5*d)), mul_comm (p+1) (Real.log (p+1)),
    ← Real.rpow_def_of_pos (by positivity : 0 < 5*d), ← Real.rpow_def_of_pos hp,
    Real.div_rpow (by positivity : 0 ≤ 5*d) hp.le]
  have he : (p+1)^(p+1)=(p+1)^(p-1)*(p+1)^2 := by
    rw [← Real.rpow_two (p+1), ← Real.rpow_add hp]
    congr 1
    ring
  rw [he]
  field_simp

private theorem tailCost_convex {d : ℝ} (hd : 0 < d) (hD : d ≤ 1/3) :
    ConvexOn ℝ (Icc 1 (7/4)) (fun p => tailCost p d) := by
  let f (p : ℝ) := Real.log 5 + (p-1)*Real.log (5*d) - (p+1)*Real.log (p+1)
  let F (p : ℝ) := Real.exp (f p)
  let g (p : ℝ) := Real.log (5*d)-Real.log (p+1)-1
  have hD₁ (p : ℝ) (hp : 0 < p+1) : HasDerivAt f (g p) p := by
    have hh := (hasDerivAt_id p).add_const 1
    have hi := ((hasDerivAt_id p).sub_const 1).mul_const (Real.log (5*d))
    refine ((((hasDerivAt_const p (Real.log 5)).add hi).sub (hh.mul (hh.log hp.ne')))).congr_deriv ?_
    unfold g
    simp only [id_eq]
    field_simp [hp.ne']
    ring
  have hG (p : ℝ) (hp : 0 < p+1) : HasDerivAt g (-(p+1)⁻¹) p := by
    refine ((((hasDerivAt_const p (Real.log (5*d))).sub
      (((hasDerivAt_id p).add_const 1).log hp.ne')).sub_const 1)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hFirst (p : ℝ) (hp : 0 < p+1) : HasDerivAt F (F p*g p) p := (hD₁ p hp).exp
  have hSecond (p : ℝ) (hp : 0 < p+1) : HasDerivAt (fun t => F t*g t)
      (F p*(g p^2-(p+1)⁻¹)) p := by
    refine ((hFirst p hp).mul (hG p hp)).congr_deriv ?_
    ring
  have hSd (p : ℝ) (hp : 0 < p+1) :
      HasDerivAt (deriv F) (F p*(g p^2-(p+1)⁻¹)) p := by
    have he : deriv F =ᶠ[nhds p] (fun t => F t*g t) := by
      filter_upwards [Ioi_mem_nhds (show -1 < p by linarith)] with t ht
      have ht' : -1 < t := ht
      exact (hFirst t (by linarith : 0 < t+1)).deriv
    exact (hSecond p hp).congr_of_eventuallyEq he
  have hF : ConvexOn ℝ (Icc 1 (7/4)) F := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · intro p hp
      have h0 : 0 < p+1 := by have := hp.1; linarith
      exact (hFirst p h0).continuousAt.continuousWithinAt
    · intro p hp
      have hI : p ∈ Icc (1:ℝ) (7/4) := interior_subset hp
      have h0 : 0 < p+1 := by have := hI.1; linarith
      exact (hFirst p h0).differentiableAt.differentiableWithinAt
    · intro p hp
      have hI : p ∈ Icc (1:ℝ) (7/4) := interior_subset hp
      have h0 : 0 < p+1 := by have := hI.1; linarith
      exact (hSd p h0).differentiableAt.differentiableWithinAt
    · intro p hp
      have hI : p ∈ Icc (1:ℝ) (7/4) := interior_subset hp
      have h0 : 0 < p+1 := by have := hI.1; linarith
      change 0 ≤ deriv (deriv F) p
      rw [(hSd p h0).deriv]
      have hL : Real.log (5*d) ≤ Real.log (p+1) :=
        Real.log_le_log (by positivity) (by have := hI.1; linarith)
      have hN : g p ≤ -1 := by unfold g; linarith
      have hsq : 1 ≤ g p^2 := by nlinarith only [hN,sq_nonneg (g p+1)]
      have hi : (p+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have := hI.1; linarith)
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hi.trans hsq))
  apply hF.congr
  intro p hp
  change Real.exp (f p)=tailCost p d
  exact expCost_eq (by have := hp.1; linarith) hd

private theorem rpow_three_fourths_tangent {x : ℝ} (hx : 0 ≤ x) :
    x^(3/4:ℝ) ≤ 16/125+15*x/16 := by
  let y := x^(1/4:ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have h₃ : y^3=x^(3/4:ℝ) := by
    unfold y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have h₄ : y^4=x := by
    unfold y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hf : 16/125+15*y^4/16-y^3=(y-4/5)^2*(15*y^2/16+y/2+1/5) := by ring
  have hp : 0 ≤ (y-4/5)^2*(15*y^2/16+y/2+1/5) := by positivity
  rw [← hf,h₃,h₄] at hp
  linarith only [hp]

theorem tailCost_le {p d : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) (hd : 0 < d) (hD : d ≤ 1/3) :
    tailCost p d ≤ C p d := by
  let θ : ℝ := 4*(p-1)/3
  have hθ : 0 ≤ θ := by unfold θ; linarith
  have hθ₁ : 0 ≤ 1-θ := by unfold θ; linarith
  have hcv := (tailCost_convex hd hD).2
    (show (1:ℝ)∈Icc 1 (7/4) by norm_num)
    (show (7/4:ℝ)∈Icc 1 (7/4) by norm_num)
    hθ₁ hθ (show 1-θ+θ=1 by ring)
  simp only [smul_eq_mul] at hcv
  have he : (1-θ)*(1:ℝ)+θ*(7/4)=p := by unfold θ; ring
  rw [he] at hcv
  have h1 : tailCost 1 d = 5/4 := by norm_num [tailCost,Real.rpow_zero]
  have h2 : tailCost (7/4) d ≤ 85/1000+113/100*d := by
    unfold tailCost
    norm_num only [show (7/4:ℝ)+1=11/4 by norm_num, show (7/4:ℝ)-1=3/4 by norm_num]
    have hh := mul_le_mul_of_nonneg_left (rpow_three_fourths_tangent
      (show 0 ≤ 5*d/(11/4) by positivity)) (show (0:ℝ)≤5/(11/4)^2 by norm_num)
    linarith only [hh,hd]
  rw [h1] at hcv
  apply hcv.trans
  unfold C
  exact add_le_add_right (mul_le_mul_of_nonneg_left h2 hθ) ((1-θ)*(5/4))

theorem step_decrease_lower {p d : ℝ} (hp : 1 ≤ p) (hd : 0 < d) (hD : d < 1/3) :
    k p*d-K p d*d^2 ≤ h p d-(h p d)^2/4 := by
  have hA : 0 < 1+d/4 := by positivity
  have hu : 0 < 1-d := by linarith
  have hp₀ : 0 < p := by linarith
  have hk : 0 < k p := by unfold k; positivity
  have hh := h_pos hp hd hD
  have hFrac : 1/(1+d/4) ≤ 1-d/5 := by
    apply (div_le_iff₀ hA).mpr
    have h := mul_nonneg hd.le hu.le
    nlinarith only [h]
  have he : k p*d-h p d = (p/2)*d^2/(1+d/4) := by
    unfold h k
    field_simp [hA.ne']
    ring
  have h₁ := mul_le_mul_of_nonneg_left hFrac (show 0 ≤ (p/2)*d^2 by positivity)
  have h₂ : h p d ≤ k p*d*(1-d) := by
    unfold h
    apply (div_le_iff₀ hA).mpr
    have h := mul_nonneg (show 0 ≤ k p*d*(1-d) by positivity) (show 0 ≤ d/4 by positivity)
    nlinarith only [h]
  have h₃ : (h p d)^2 ≤ k p^2*d^2*(1-d) := by
    have h := mul_le_mul h₂ h₂ hh.le (show 0 ≤ k p*d*(1-d) by positivity)
    have ha : (1-d)^2 ≤ 1-d := by
      have hb := mul_nonneg hd.le hu.le
      nlinarith only [hb]
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ k p^2*d^2 by positivity)
    nlinarith only [h,hb]
  unfold K
  unfold k at h₃
  linear_combination he + h₁ + h₃/4

end

end ACS12.Line

end LineRemainder
