import ACS12.MassCap
import ACS12.Sine
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Concavity of the quartic comparison and the last exponent range. -/

section QuarticRegularMoments

namespace ACS12.NativeCells
open Set

private theorem sine_minus_tangent_nonneg {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    0 ≤ Real.sin x - x * Real.cos x := by
  have hd (y : ℝ) : HasDerivAt (fun t => Real.sin t - t * Real.cos t)
      (y * Real.sin y) y := by
    refine ((Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y))).congr_deriv ?_; dsimp; ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) Real.pi)
    (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => mul_nonneg (interior_subset hy).1
      (Real.sin_nonneg_of_nonneg_of_le_pi (interior_subset hy).1 (interior_subset hy).2))
  simpa using hm ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1

private theorem sine_cotangent_gap {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    0 ≤ (1-x^2/3)*Real.sin x-x*Real.cos x := by
  have hd (y : ℝ) : HasDerivAt (fun t => (1-t^2/3)*Real.sin t-t*Real.cos t)
      (y/3*(Real.sin y-y*Real.cos y)) y := by
    refine ((((hasDerivAt_const y (1:ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 3)).mul
      (Real.hasDerivAt_sin y)).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y))).congr_deriv ?_; dsimp; ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) Real.pi)
    (by fun_prop)
    (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => mul_nonneg (by have := (interior_subset hy).1; positivity)
      (sine_minus_tangent_nonneg (interior_subset hy)))
  simpa using hm ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1

/-- Gaussian upper envelope for sinc, obtained from the cotangent tangent. -/
theorem quartic_sinc_gaussian {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    Real.sinc x ≤ Real.exp (-x^2/6) := by
  let f : ℝ → ℝ := fun t => Real.exp (t^2/6)*Real.sinc t
  have hd (y : ℝ) (hy : y ∈ interior (Icc (0:ℝ) Real.pi)) :
      HasDerivAt f (Real.exp (y^2/6) *
        ((y^2/3-1)*Real.sin y+y*Real.cos y)/y^2) y := by
    rw [interior_Icc] at hy
    have heq : f =ᶠ[nhds y] fun t => Real.exp (t^2/6)*(Real.sin t/t) := by
      filter_upwards [eventually_ne_nhds hy.1.ne'] with t ht
      simp [f, Real.sinc, ht]
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    refine (((((hasDerivAt_id y).pow 2).div_const 6).exp).mul
      ((Real.hasDerivAt_sin y).div (hasDerivAt_id y) hy.1.ne')).congr_deriv ?_;
      dsimp; field_simp; ring
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) Real.pi)
    (show ContinuousOn f (Icc 0 Real.pi) from (by dsimp [f]; fun_prop))
    (fun y hy => (hd y hy).hasDerivWithinAt)
    (fun y hy => div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by nlinarith [sine_cotangent_gap (interior_subset hy)])) (sq_nonneg y))
  have hb : Real.exp (x^2/6)*Real.sinc x ≤ 1 := by
    simpa [f] using hm ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  have hi : Real.sinc x ≤ 1 / Real.exp (x^2/6) := (le_div_iff₀ (Real.exp_pos (x^2/6))).mpr (by simpa [mul_comm] using hb)
  simpa [Real.exp_neg, div_eq_mul_inv] using hi

theorem quartic_regular_second_bound {N : ℝ} (hN : 5 ≤ N) :
    Real.sin (Real.pi/N)^2*(N^2-1)/3 ≤ 33/10 := by
  have hN0 : 0 < N := by linarith
  have hN2 : 0 ≤ N^2-1 := by nlinarith
  have hs := mul_le_mul_of_nonneg_right
    (Real.sin_sq_le_sq (x:=Real.pi/N)) (show 0 ≤ (N^2-1)/3 by positivity)
  have hp : Real.pi^2 < 99/10 := by nlinarith [pow_le_pow_left₀ Real.pi_pos.le ACS12.pi_upper.le 2]
  have he : (Real.pi/N)^2*((N^2-1)/3) ≤ Real.pi^2/3 := by
    field_simp
    nlinarith [sq_nonneg Real.pi]
  nlinarith [hs.trans he]

end ACS12.NativeCells

end QuarticRegularMoments

section QuarticEndRay

namespace ACS12.NativeCells

open Finset Set

private noncomputable def rankErrorIntegral (A B g t : ℝ) : ℝ :=
  A * (1 - Real.exp (-g * t)) +
    B * ((1 - Real.exp (-g * t)) / g - t * Real.exp (-g * t))

private noncomputable def rankErrorRate (A B g t : ℝ) : ℝ :=
  g * Real.exp (-g * t) * (A + B * t)

private theorem rankErrorIntegral_deriv {A B g : ℝ} (hg : 0 < g) (t : ℝ) :
    HasDerivAt (rankErrorIntegral A B g) (rankErrorRate A B g t) t := by
  have hE := ((hasDerivAt_id t).const_mul (-g)).exp
  have hC := hE.const_sub 1
  refine ((hC.const_mul A).add (((hC.div_const g).sub ((hasDerivAt_id t).mul hE)).const_mul B)).congr_deriv ?_
  simp only [rankErrorRate, id_eq, mul_one, one_mul]
  field_simp [hg.ne']
  ring

private theorem rankErrorRate_deriv (A B g t : ℝ) :
    HasDerivAt (rankErrorRate A B g) (-g * Real.exp (-g * t) * (g * (A + B * t) - B)) t := by
  have hE := ((hasDerivAt_id t).const_mul (-g)).exp.const_mul g
  have hB := ((hasDerivAt_id t).const_mul B).const_add A
  refine (hE.mul hB).congr_deriv ?_
  simp only [id_eq, mul_one]
  ring

private theorem log_rank_ratio_lower {g : ℝ} (hg : 0 ≤ g) :
    2 * (1 - Real.exp (-g)) / (1 + Real.exp (-g)) ≤ g := by
  let a := Real.exp g - 1
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hg)
  have h := (Real.hasSum_log_one_add ha).summable.sum_le_tsum (range 1) (fun j _ => by positivity)
  rw [(Real.hasSum_log_one_add ha).tsum_eq, sum_range_one] at h
  norm_num at h
  have hLog : Real.log (1 + a) = g := by
    rw [show 1 + a = Real.exp g by dsimp [a]; ring, Real.log_exp]
  rw [hLog] at h
  convert h using 1
  dsimp only [a]
  rw [Real.exp_neg]
  have hE : 0 < Real.exp g := Real.exp_pos _
  field_simp [hE.ne', show Real.exp g + 1 ≠ 0 by positivity,
    show Real.exp g - 1 + 2 ≠ 0 by linarith]
  ring

private theorem quarticEnd_intercept_scale {g T : ℝ} (hg : 0 < g) (hT : 1 ≤ T) :
    1 - (1 + g*T)*Real.exp (-(g*T)) ≤ T^2*(1 - (1+g)*Real.exp (-g)) := by
  let H (x : ℝ) := 1-(1+x)*Real.exp (-x)
  let V (x : ℝ) := H x/x^2
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt V
      ((Real.exp (-x)*(x^2+2*x+2)-2)/x^3) x := by
    have hI := hasDerivAt_id x
    have hExp := hI.neg.exp
    have hH := ((hI.const_add 1).mul hExp).const_sub 1
    refine (hH.div (hI.pow 2) (pow_ne_zero _ hx.ne')).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, one_mul, mul_one]
    field_simp [hx.ne']
    ring
  have hM : AntitoneOn V (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · intro x hx
      exact (hD x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      rw [(hD x hx').deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg hx'.le _)
      have hE := Real.sum_le_exp_of_nonneg hx'.le 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hE
      have hP := mul_le_mul_of_nonneg_left hE (Real.exp_pos (-x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hP
      linarith only [hP]
  have hgt : 0 < g*T := mul_pos hg (zero_lt_one.trans_le hT)
  have h := hM (show g ∈ Set.Ioi 0 from hg) (show g*T ∈ Set.Ioi 0 from hgt)
    (le_mul_of_one_le_right hg.le hT)
  change H (g*T)/(g*T)^2 ≤ H g/g^2 at h
  apply (div_le_div_iff₀ (pow_pos hgt 2) (pow_pos hg 2)).mp at h
  apply (mul_le_mul_iff_right₀ (pow_pos hg 2)).mp
  unfold H at h
  nlinarith only [h]
private theorem quarticEnd_primitive_affine {A B g t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ 4 * A / 23)
    (hg : 1 / 4 ≤ g) (ht : 0 ≤ t) :
    rankErrorIntegral A B g t ≤
      (A + B * (21/20) / 2) * (21/20)^2 * (1 - Real.exp (-g)) ^ 2 / (1 + Real.exp (-g)) +
        t * (A + B * (21/20)) * (Real.exp (-1)/(21/20)) := by
  have hg₀ : 0 < g := by linarith only [hg]
  have hD (x : ℝ) := rankErrorIntegral_deriv (A := A) (B := B) hg₀ x
  have hK : ConcaveOn ℝ (Ici (0 : ℝ)) (rankErrorIntegral A B g) := by
    have hRate : AntitoneOn (rankErrorRate A B g) (Ici (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun x _ => (rankErrorRate_deriv A B g x).continuousAt.continuousWithinAt
      · exact fun x _ => (rankErrorRate_deriv A B g x).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx₀ : 0 ≤ x := interior_subset hx
        have hGA : A / 4 ≤ g * A := by nlinarith only [mul_nonneg (sub_nonneg.mpr hg) hA]
        have hAB : 0 ≤ g * (A + B * x) - B := by
          nlinarith only [hGA, hBA, hA, mul_nonneg hg₀.le (mul_nonneg hB hx₀)]
        rw [(rankErrorRate_deriv A B g x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg₀.le)
          (Real.exp_pos _).le) hAB
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      rw [(hD x).deriv, (hD y).deriv]
      exact hRate (interior_subset hx) (interior_subset hy) hxy
  let T : ℝ := 21/20
  have hT₀ : 0 < T := by norm_num [T]
  have hT₁ : 1 ≤ T := by norm_num [T]
  have hGT : 0 < g*T := mul_pos hg₀ hT₀
  have hTan := ACS12.concave_tangent_upper hK (show t ∈ Set.Ici (0 : ℝ) from ht)
    (show T ∈ Set.Ici (0 : ℝ) from hT₀.le) (hD T)
  let q := Real.exp (-g)
  let Q := Real.exp (-g*T)
  have hq : 0 < q := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  have hLog : 2 * (1 - q) ≤ g * (1 + q) :=
    (div_le_iff₀ (by positivity : 0 < 1 + q)).mp (log_rank_ratio_lower hg₀.le)
  have hLogT : 2 * (1 - Q) ≤ (g*T) * (1 + Q) := by
    simpa only [Q,neg_mul] using
      (div_le_iff₀ (by positivity : 0 < 1 + Real.exp (-(g*T)))).mp (log_rank_ratio_lower hGT.le)
  have hMoment : (1 - Q) / g - T*Q ≤ T*(1 - Q) / 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hg₀]
    linear_combination hLogT / 2
  have hR : 1 - q - g * q ≤ (1 - q) ^ 2 / (1 + q) := by
    apply (le_div_iff₀ (by positivity : 0 < 1 + q)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hLog hq.le]
  have hIntercept : rankErrorIntegral A B g T - T * rankErrorRate A B g T ≤
      (A + B*T/2)*T^2*(1 - q)^2/(1 + q) := by
    have h₁ := mul_le_mul_of_nonneg_left hMoment hB
    have hScale := quarticEnd_intercept_scale hg₀ hT₁
    rw [← neg_mul] at hScale
    change 1-(1+g*T)*Q ≤ T^2*(1-(1+g)*q) at hScale
    have hTop : 1-(1+g*T)*Q ≤ T^2*((1-q)^2/(1+q)) := by
      apply hScale.trans
      exact mul_le_mul_of_nonneg_left (by linarith only [hR]) (sq_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left hTop (show 0 ≤ A + B*T/2 by positivity)
    have h₃ : 0 ≤ B*g*T^2*Q/2 := by positivity
    unfold rankErrorIntegral rankErrorRate
    change A * (1-Q) + B*((1-Q)/g-T*Q) - T*(g*Q*(A+B*T)) ≤ _
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃]
  have hSlope : rankErrorRate A B g T ≤ (A + B*T)*(Real.exp (-1)/T) := by
    unfold rankErrorRate
    have h : g*Real.exp (-g*T) ≤ Real.exp (-1)/T := by
      apply (le_div_iff₀ hT₀).2
      calc
        _ = (g*T)*Real.exp (-g*T) := by ring
        _ ≤ _ := by simpa only [neg_mul] using Real.mul_exp_neg_le_exp_neg_one (g*T)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ A + B*T by positivity)
    simpa only [mul_comm (A+B*T)] using h'
  have hBound := mul_le_mul_of_nonneg_left hSlope ht
  change _ ≤ (A+B*T/2)*T^2*(1-q)^2/(1+q) + t*(A+B*T)*(Real.exp (-1)/T)
  calc
    _ ≤ _ := hTan
    _ = (rankErrorIntegral A B g T - T*rankErrorRate A B g T) + t*rankErrorRate A B g T := by ring
    _ ≤ _ := add_le_add hIntercept hBound
    _ = _ := by ring

private theorem quarticEnd_rank_bound {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    q ^ 2 * (1-q)^2 / (1+q) ≤ 1/22 := by
  have hg {x : ℝ} (hx : 3/8 ≤ x) (hx₁ : x ≤ 1) :
      x^2*(1-x)^2/(1+x) ≤ 1/22 := by
    apply (div_le_iff₀ (show 0 < 1+x by linarith only [hx])).mpr
    have h := pow_le_pow_left₀ (mul_nonneg (by linarith only [hx] : 0 ≤ x) (sub_nonneg.mpr hx₁))
      (show x*(1-x) ≤ 1/4 by nlinarith only [sq_nonneg (x-1/2)]) 2
    rw [mul_pow] at h
    linarith only [h,hx]
  by_cases h : 3/8 ≤ q
  · exact hg h hq₁
  · let f (x : ℝ) := x^2*(1-x)^2/(1+x)
    let d (x : ℝ) := x*(1-x)*(2-3*x-3*x^2)/(1+x)^2
    have hD (x : ℝ) (hx : x ∈ Icc (0:ℝ) (3/8)) : HasDerivAt f (d x) x := by
      have hx' : 0 < 1+x := by linarith only [hx.1]
      have hI := hasDerivAt_id x
      refine (((hI.pow 2).mul ((hI.const_sub 1).pow 2)).div (hI.const_add 1) hx'.ne').congr_deriv ?_
      simp only [d,id_eq,Pi.mul_apply,Pi.pow_apply,mul_one]
      field_simp [hx'.ne']
      ring
    have hM : MonotoneOn f (Icc (0:ℝ) (3/8)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Icc (0:ℝ) (3/8) := interior_subset hx
        have hx₂ := pow_le_pow_left₀ hx'.1 hx'.2 2
        have hF : 0 ≤ 2-3*x-3*x^2 := by linarith only [hx'.2,hx₂]
        unfold d
        exact div_nonneg (mul_nonneg (mul_nonneg hx'.1 (by linarith only [hx'.2])) hF) (sq_nonneg _)
    exact (hM ⟨hq,(le_of_not_ge h)⟩ (by constructor <;> norm_num) (le_of_not_ge h)).trans
      (hg le_rfl (by norm_num))
private theorem quarticEnd_ray_affine {ι : Type*} (s : Finset ι) (μ g : ι → ℝ) {A B t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ 4 * A / 23) (ht : 0 ≤ t)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hg : ∀ i ∈ s, 1 / 4 ≤ g i)
    (h₂ : (∑ i ∈ s, μ i * Real.exp (-g i) ^ 2) ≤ 13 / 20)
    (h₄ : (∑ i ∈ s, μ i * Real.exp (-g i) ^ 4) ≤ 31 / 200) :
    (∑ i ∈ s, μ i * Real.exp (-g i) ^ 4 * rankErrorIntegral A B (g i) t) ≤
      (33 / 1000) * (A + B * (21/20) / 2) + t * (109 / 2000) * (A + B * (21/20)) := by
  let q (i : ι) := Real.exp (-g i)
  have hq (i : ι) : 0 < q i := Real.exp_pos _
  have hSlope : (31 / 200 : ℝ) * (Real.exp (-1)/(21/20)) ≤ 109 / 2000 := by
    rw [Real.exp_neg]
    rw [show (31 / 200 : ℝ) * ((Real.exp 1)⁻¹ / (21/20)) = (31/210) / Real.exp 1 by ring]
    have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [he])
  have hpoint (i : ι) (hi : i ∈ s) :
      μ i * q i ^ 4 * rankErrorIntegral A B (g i) t ≤
        (A + B * (21/20) / 2) * (21/20)^2 / 22 * (μ i * q i ^ 2) +
          t * (A + B * (21/20)) * (Real.exp (-1)/(21/20)) * (μ i * q i ^ 4) := by
    have hμi := hμ i hi
    have h₁ := mul_le_mul_of_nonneg_left (quarticEnd_primitive_affine hA hB hBA (hg i hi) ht)
      (show 0 ≤ μ i * q i ^ 4 by positivity)
    have hq₁ : q i ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hg i hi])
    have h₂ := mul_le_mul_of_nonneg_left (quarticEnd_rank_bound (hq i).le hq₁)
      (show 0 ≤ (A + B * (21/20) / 2) * (21/20)^2 * (μ i * q i ^ 2) by positivity)
    change _ ≤ μ i * q i ^ 4 * ((A + B * (21/20) / 2) * (21/20)^2 * (1 - q i) ^ 2 / (1 + q i) +
      t * (A + B * (21/20)) * (Real.exp (-1)/(21/20))) at h₁
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    nlinarith only [h₁,h₂]
  have h := sum_le_sum hpoint
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (A + B * (21/20) / 2) * (21/20)^2 / 22 by positivity)
  have h₄' := mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ t * (A + B * (21/20)) * (Real.exp (-1)/(21/20)) by positivity)
  have hS := mul_le_mul_of_nonneg_left hSlope (show 0 ≤ t * (A + B * (21/20)) by positivity)
  dsimp only [q] at h
  have hI := mul_le_mul_of_nonneg_right (by norm_num : (13/20:ℝ)*(21/20)^2/22 ≤ 33/1000) (show 0≤A+B*(21/20)/2 by positivity)
  nlinarith only [h,h₂',h₄',hS,hI]

/-- Integrate the pointwise rank derivative comparison using the one whole-ray supporting line. -/
theorem quarticEnd_integrated_defect_le {ι : Type*} (s : Finset ι) (μ g : ι → ℝ)
    (F F' : ℝ → ℝ) {A B t pInf : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ 4 * A / 23)
    (ht : 0 ≤ t) (hpInf : 0 ≤ pInf)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hg : ∀ i ∈ s, 1 / 4 ≤ g i)
    (h₂ : (∑ i ∈ s, μ i * Real.exp (-g i) ^ 2) ≤ 13 / 20)
    (h₄ : (∑ i ∈ s, μ i * Real.exp (-g i) ^ 4) ≤ 31 / 200)
    (hF : ∀ v : ℝ, 0 ≤ v → HasDerivAt F (F' v) v)
    (hComparisonBound : ∀ v : ℝ, 0 ≤ v → F' v ≤ pInf *
      ∑ i ∈ s, μ i * Real.exp (-g i) ^ 4 * (g i * Real.exp (-g i * v) * (A + B * v))) :
    F t ≤ F 0 + pInf * ((33 / 1000) * (A + B * (21/20) / 2) + t * (109 / 2000) * (A + B * (21/20))) := by
  let G (t : ℝ) := pInf * ∑ i ∈ s, μ i * Real.exp (-g i) ^ 4 * rankErrorIntegral A B (g i) t
  let G' (t : ℝ) := pInf * ∑ i ∈ s, μ i * Real.exp (-g i) ^ 4 * rankErrorRate A B (g i) t
  have hG (v : ℝ) : HasDerivAt G (G' v) v := by
    exact (HasDerivAt.fun_sum (u := s) (fun i hi =>
      (rankErrorIntegral_deriv (A := A) (B := B) (g := g i) (by linarith only [hg i hi]) v).const_mul
        (μ i * Real.exp (-g i) ^ 4))).const_mul pInf
  have hMono : AntitoneOn (fun v => F v - G v) (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun v hv => ((hF v hv).sub (hG v)).continuousAt.continuousWithinAt
    · exact fun v hv => ((hF v (interior_subset hv)).sub (hG v)).differentiableAt.differentiableWithinAt
    · intro v hv
      change deriv (F - G) v ≤ 0
      rw [((hF v (interior_subset hv)).sub (hG v)).deriv]
      exact sub_nonpos.mpr (hComparisonBound v (interior_subset hv))
  have hDiff := hMono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show t ∈ Set.Ici (0 : ℝ) from ht) ht
  have hZero : G 0 = 0 := by simp [G, rankErrorIntegral]
  have hBound : G t ≤ pInf * ((33 / 1000) * (A + B * (21/20) / 2) + t * (109 / 2000) * (A + B * (21/20))) :=
    mul_le_mul_of_nonneg_left (quarticEnd_ray_affine s μ g hA hB hBA ht hμ hg h₂ h₄) hpInf
  linarith only [hDiff, hZero, hBound]

end ACS12.NativeCells

end QuarticEndRay

section QuarticEndMoments

namespace ACS12.NativeCells

open Finset Set

private theorem quarticEnd_fourth_bound {N : ℝ} (hN : 5 ≤ N) :
    Real.sin (Real.pi/N)^4*(N^4+10*N^2-11)/45 ≤ 231/100 := by
  let b := Real.pi/N
  let z := b^2
  let c := Real.pi^2
  let P := c^2+10*c*z-11*z^2
  have hN₀ : 0 < N := by linarith only [hN]
  have hb : 0 < b := div_pos Real.pi_pos hN₀
  have hb' : b ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith only [hN])
  have hz : 0 ≤ z := sq_nonneg b
  have hc : 0 ≤ c := sq_nonneg Real.pi
  have hc' : c ≤ 247/25 := by
    dsimp [c]
    have hpi := pow_le_pow_left₀ Real.pi_pos.le ACS12.pi_upper.le 2
    norm_num at hpi ⊢
    linarith only [hpi]
  have hcs : c^2 ≤ (247/25:ℝ)^2 := pow_le_pow_left₀ hc hc' 2
  have hcz := mul_le_mul_of_nonneg_right hc' hz
  have hExpr : P = b^4 * (N^4+10*N^2-11) := by
    dsimp [P,c,z,b]
    field_simp [hN₀.ne']
  have hP : 0 ≤ P := by
    rw [hExpr]
    apply mul_nonneg (by positivity)
    have hN2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) hN 2
    have hN4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) hN 4
    linarith only [hN2,hN4]
  have hCube : 3*z/16-1/32 ≤ z^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (z-1/4)) (show 0 ≤ z+1/2 by positivity)]
  have hPoly : P ≤ (45*(231/100:ℝ))*(1+2*z/3+2*z^2/9+4*z^3/81) := by
    dsimp only [P]
    nlinarith only [hcs,hcz,hCube,sq_nonneg (z-(5:ℝ)/12)]
  have hExp := Real.sum_le_exp_of_nonneg (show 0≤2*z/3 by positivity) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hExp
  have hPoly' : P ≤ (45*(231/100:ℝ))*Real.exp (2*z/3) := by
    exact hPoly.trans (mul_le_mul_of_nonneg_left (by linarith only [hExp]) (by norm_num))
  have hsp : 0 ≤ Real.sinc b := by
    rw [Real.sinc_of_ne_zero hb.ne']
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hb.le hb') hb.le
  have h4 := pow_le_pow_left₀ hsp (quartic_sinc_gaussian ⟨hb.le,hb'⟩) 4
  rw [← Real.exp_nat_mul] at h4
  have h4' : Real.sinc b ^ 4 ≤ Real.exp (-2*z/3) := by
    convert h4 using 2
    dsimp [z]
    norm_num
    ring
  have hProd := mul_le_mul_of_nonneg_left h4' hP
  have hPExp := mul_le_mul_of_nonneg_right hPoly' (Real.exp_pos (-2*z/3)).le
  have hex : Real.exp (2*z/3)*Real.exp (-2*z/3)=1 := by rw [← Real.exp_add, show 2*z/3+ -2*z/3=0 by ring,Real.exp_zero]
  have hSin : Real.sin b ^ 4*(N^4+10*N^2-11) = P*Real.sinc b^4 := by
    rw [hExpr, Real.sinc_of_ne_zero hb.ne']
    field_simp [hb.ne']
  change Real.sin b ^ 4 * (N ^ 4 + 10 * N ^ 2 - 11) / 45 ≤ _
  rw [hSin]
  nlinarith only [hProd,hPExp,congrArg (fun x : ℝ => (45*(231/100:ℝ))*x) hex]

private theorem end_first_rank_nat {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((1 : Fin n) : ℕ) = 1 :=
  (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))

private theorem end_last_rank_nat {n : ℕ} [NeZero n] :
    ((-1 : Fin n) : ℕ) = n - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  simp

private theorem regular_rank_full_sum {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 0 < k) :
    ∑ i ∈ (univ : Finset (Fin n)).erase 0, (Real.exp (-quarticRegularGap i)) ^ k =
      Real.sin (Real.pi / (n : ℝ)) ^ k * analyticRow (k : ℝ) (n : ℝ) := by
  rw [analyticRow_integer hn (Nat.cast_pos.mpr hk), mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [exp_neg_regular_gap hn (mem_erase.mp hi).1, ACS12.angularCost,
    Real.rpow_natCast, div_pow, mul_one_div]

private theorem regular_rank_far_sum {n k : ℕ} [NeZero n] (hn : 5 ≤ n) (hk : 0 < k) :
    (∑ i ∈ quarticFarRanks n, (Real.exp (-quarticRegularGap i)) ^ k) + 2 =
      Real.sin (Real.pi / (n : ℝ)) ^ k * analyticRow (k : ℝ) (n : ℝ) := by
  have hN : 2 ≤ n := by omega
  have h1 := end_first_rank_nat hN
  have hM := end_last_rank_nat (n := n)
  have h10 : (1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  have hM0 : (-1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  have hM1 : (-1 : Fin n) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    omega
  let w (i : Fin n) := (Real.exp (-quarticRegularGap i)) ^ k
  let T : Finset (Fin n) := univ.erase 0
  have hmem1 : (1 : Fin n) ∈ T := mem_erase.mpr ⟨h10, mem_univ _⟩
  have hmemM : (-1 : Fin n) ∈ T.erase 1 :=
    mem_erase.mpr ⟨hM1, mem_erase.mpr ⟨hM0, mem_univ _⟩⟩
  obtain ⟨hs1, hsM⟩ := nearest_sines hN
  have hW1 : w 1 = 1 := by
    unfold w
    rw [exp_neg_regular_gap hN h10, hs1, div_self (nearest_sine_pos hN).ne', one_pow]
  have hWM : w (-1) = 1 := by
    unfold w
    rw [exp_neg_regular_gap hN hM0, hsM, div_self (nearest_sine_pos hN).ne', one_pow]
  change (∑ i ∈ (T.erase 1).erase (-1), w i) + 2 = _
  rw [← regular_rank_full_sum hN hk]
  change (∑ i ∈ (T.erase 1).erase (-1), w i) + 2 = ∑ i ∈ T, w i
  calc
    _ = ((∑ i ∈ (T.erase 1).erase (-1), w i) + w (-1)) + w 1 := by rw [hWM, hW1]; ring
    _ = _ := by rw [sum_erase_add _ _ hmemM, sum_erase_add _ _ hmem1]

/-- The second and fourth moments of the far ranks, with the same half weights
as the full regular row. -/
theorem quarticEnd_regular_moments {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (∑ i ∈ quarticFarRanks n, (Real.exp (-quarticRegularGap i)) ^ 2) / 2 ≤ 13 / 20 ∧
    (∑ i ∈ quarticFarRanks n, (Real.exp (-quarticRegularGap i)) ^ 4) / 2 ≤ 31 / 200 := by
  have hN : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hN5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ := regular_rank_far_sum hn (by decide : 0 < (2 : ℕ))
  have h₄ := regular_rank_far_sum hn (by decide : 0 < (4 : ℕ))
  simp only [Nat.cast_ofNat, analyticRow_two_eq hN] at h₂
  simp only [Nat.cast_ofNat, analyticRow_four_eq hN] at h₄
  exact ⟨by linarith only [h₂, quartic_regular_second_bound hN5],
    by linarith only [h₄, quarticEnd_fourth_bound hN5]⟩

end ACS12.NativeCells

end QuarticEndMoments

section QuarticEndRank

namespace ACS12.NativeCells

open Finset
set_option backward.isDefEq.respectTransparency false

noncomputable def quarticEndRankFloor (n : ℕ) : ℝ := 2 * ((n : ℝ) * quarticRankScale n)

private theorem regularGap_eq_zero_nearest {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {r : Fin n} (hr : r = 1 ∨ r = -1) : quarticRegularGap r = 0 := by
  obtain ⟨h₁, h₂⟩ := nearest_sines hn
  rcases hr with rfl | rfl
  · rw [quarticRegularGap, h₁, div_self (nearest_sine_pos hn).ne', Real.log_one]
  · rw [quarticRegularGap, h₂, div_self (nearest_sine_pos hn).ne', Real.log_one]

theorem quarticEnd_rank_defect_le {n : ℕ} [NeZero n] (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ 1 / 4) (hW : ∑ i, w i = 1)
    {p : ℝ} (hp : 4 ≤ p) :
    quarticZ p w - quarticRegularRatio p n ≤ quarticZ 4 w - 1 +
      quarticEndRankFloor n * ((33 / 1000) * (quarticErrorA w + quarticErrorB w * (21/20) / 2) +
        (p - 4) * (109 / 2000) * (quarticErrorA w + quarticErrorB w * (21/20))) := by
  let E := (univ : Finset (Fin n)).erase 0
  let C := quarticRankScale n
  let A := quarticErrorA w
  let B := quarticErrorB w
  let I := quarticEndRankFloor n
  let G (r i : Fin n) := quarticActualGap w i (i + r)
  let c (r i : Fin n) := quarticRankPrefactor w i (i + r)
  let g := @quarticRegularGap n
  let Q (r : Fin n) := Real.exp (-g r)
  let F (t : ℝ) := C * ∑ r ∈ E,
    ((∑ i, c r i * Real.exp (-(4 + t) * G r i)) - (n : ℝ) * Real.exp (-(4 + t) * g r))
  let F' (t : ℝ) := C * ∑ r ∈ E, ((n : ℝ) * (g r * Real.exp (-(4 + t) * g r)) -
    ∑ i, c r i * G r i * Real.exp (-(4 + t) * G r i))
  have hn₂ : 2 ≤ n := by omega
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁ : 1 < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hC : 0 < C := quarticRankScale_pos hn₂
  have hI : 0 ≤ I := by dsimp only [I, quarticEndRankFloor]; positivity
  have hw₁ (i : Fin n) : w i < 1 := by linarith only [hcap i]
  have hFit (t : ℝ) (ht : 0 ≤ t) : F t = quarticZ (4 + t) w - quarticRegularRatio (4 + t) n := by
    have hp : 0 < 4 + t := by positivity
    rw [quarticZ_rank_sum hn₂ hp hw hw₁ hW, quarticRegular_rank_sum hn₂ hp]
    unfold F G c g
    rw [sum_sub_distrib, ← mul_sum]
    ring
  have hDerivative (t : ℝ) (_ : 0 ≤ t) : HasDerivAt F (F' t) t := by
    have hE (x : ℝ) : HasDerivAt (fun v => Real.exp (-(4 + v) * x))
        (-x * Real.exp (-(4 + t) * x)) t := by
      simpa only [Pi.neg_apply, id_eq, neg_one_mul, mul_comm (Real.exp (-(4 + t) * x)) (-x)] using
        (((hasDerivAt_id t).const_add 4).neg.mul_const x).exp
    have hThis (r : Fin n) :
        HasDerivAt (fun v => (∑ i, c r i * Real.exp (-(4 + v) * G r i)) -
          (n : ℝ) * Real.exp (-(4 + v) * g r))
          ((n : ℝ) * (g r * Real.exp (-(4 + t) * g r)) -
            ∑ i, c r i * G r i * Real.exp (-(4 + t) * G r i)) t := by
      convert (HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) (fun i _ =>
        (hE (G r i)).const_mul (c r i))).sub ((hE (g r)).const_mul (n : ℝ)) using 1
      have hTerm (i : Fin n) : -(c r i * G r i * Real.exp (-(4 + t) * G r i)) =
          c r i * (-G r i * Real.exp (-(4 + t) * G r i)) := by ring
      simp only [← hTerm, sum_neg_distrib]
      ring
    exact (HasDerivAt.fun_sum (u := E) (fun r _ => hThis r)).const_mul C
  have hComparisonBound (v : ℝ) (hv : 0 ≤ v) : F' v ≤ I * ∑ r ∈ quarticFarRanks n,
      (1 / 2 : ℝ) * Q r ^ 4 * (g r * Real.exp (-g r * v) * (A + B * v)) := by
    let f (r : Fin n) := (n : ℝ) * (g r * Real.exp (-(4 + v) * g r)) -
      ∑ i, c r i * G r i * Real.exp (-(4 + v) * G r i)
    let k (r : Fin n) := Q r ^ 4 * (g r * Real.exp (-g r * v) * (A + B * v))
    have hPoint (r : Fin n) (hr : r ∈ E) : f r ≤ if r ∈ quarticFarRanks n then (n : ℝ) * k r else 0 := by
      by_cases hFar : r ∈ quarticFarRanks n
      · rw [if_pos hFar]
        have h := quarticRank_rate_lower hn hw hcap hW hFar hv
        have hK := Real.add_one_le_exp (-(A + B * v))
        have hG : 0 ≤ g r := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (quarticRegularGap_lower hn hFar)
        have hK' := mul_le_mul_of_nonneg_left hK
          (mul_nonneg hG (Real.exp_pos (-(4 + v) * g r)).le)
        have hE : Q r ^ 4 * Real.exp (-g r * v) = Real.exp (-(4 + v) * g r) := by
          dsimp only [Q]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
        have hk : k r = g r * Real.exp (-(4 + v) * g r) * (A + B * v) := by
          dsimp only [k]
          rw [show Q r ^ 4 * (g r * Real.exp (-g r * v) * (A + B * v)) =
            g r * (Q r ^ 4 * Real.exp (-g r * v)) * (A + B * v) by ring, hE]
        change g r * Real.exp (-(4 + v) * g r) * Real.exp (-(A + B * v)) ≤
          (∑ i, c r i * G r i * Real.exp (-(4 + v) * G r i)) / n at h
        have hL := (le_div_iff₀ hN).mp (hK'.trans h)
        unfold f
        rw [hk]
        linarith only [hL]
      · rw [if_neg hFar]
        have hNear : r = 1 ∨ r = -1 := by
          unfold quarticFarRanks at hFar
          simp only [mem_erase] at hFar
          by_contra! he
          exact hFar ⟨he.2, he.1, mem_erase.mp hr⟩
        have hNon : 0 ≤ ∑ i, c r i * G r i * Real.exp (-(4 + v) * G r i) := by
          apply sum_nonneg
          intro i _
          have hDiff : i + r ≠ i := fun h => (mem_erase.mp hr).1 (add_left_cancel (h.trans (add_zero i).symm))
          exact mul_nonneg (mul_nonneg (quarticRankPrefactor_pos hn₂ hw hw₁ i _).le
            (quarticActualGap_nonneg hw hcap hW hDiff)) (Real.exp_pos _).le
        unfold f
        rw [show g r = 0 from regularGap_eq_zero_nearest hn₂ hNear, zero_mul, mul_zero]
        exact sub_nonpos.mpr hNon
    have h := sum_le_sum hPoint
    rw [← sum_filter] at h
    have hFilter : E.filter (· ∈ quarticFarRanks n) = quarticFarRanks n := by
      ext r
      simp only [mem_filter]
      constructor
      · exact And.right
      · intro hr
        exact ⟨(mem_erase.mp (mem_erase.mp hr).2).2, hr⟩
    rw [hFilter, ← mul_sum] at h
    have hB := mul_le_mul_of_nonneg_left h hC.le
    change F' v ≤ _ at hB
    unfold I quarticEndRankFloor
    have hEq : ∑ r ∈ quarticFarRanks n, (1/2:ℝ) * Q r ^ 4 *
        (g r * Real.exp (-g r * v) * (A + B * v)) = (1/2:ℝ) * ∑ r ∈ quarticFarRanks n, k r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      unfold k
      ring
    rw [hEq]
    linarith only [hB]
  have hMoment := quarticEnd_regular_moments hn
  have hm₂ : (∑ r ∈ quarticFarRanks n, (1/2:ℝ) * Real.exp (-g r) ^ 2) ≤ 13/20 := by
    rw [← mul_sum]
    linarith only [hMoment.1]
  have hm₄ : (∑ r ∈ quarticFarRanks n, (1/2:ℝ) * Real.exp (-g r) ^ 4) ≤ 31/200 := by
    rw [← mul_sum]
    linarith only [hMoment.2]
  obtain ⟨hA, hB, hBA⟩ := quarticError_nonneg (by omega : 1 ≤ n) hw hW
  have h := quarticEnd_integrated_defect_le (quarticFarRanks n) (fun _ => 1/2) g F F' hA hB hBA
    (sub_nonneg.mpr hp) hI (fun _ _ => by norm_num) (fun _ hr => quarticRegularGap_lower hn hr)
    hm₂ hm₄ hDerivative hComparisonBound
  rw [hFit _ (sub_nonneg.mpr hp), hFit 0 (by norm_num), show 4 + (p - 4) = p by ring, add_zero,
    quarticRegularRatio_four hN₁] at h
  exact h

end ACS12.NativeCells

end QuarticEndRank

section QuarticEndW

namespace ACS12.NativeCells

open Set

noncomputable section

/-- The intercept in the quartic comparison. -/
def quarticEndW0 (x u : ℝ) : ℝ :=
  3 * (u * Real.log u - u + 1) -
    (5 / 4) * (u - 1 - Real.log u) -
    ((63 / 20) * x + (21 / 50) * x ^ 2) * (u - 1) ^ 2

/-- The slope in the quartic comparison. -/
def quarticEndW1 (x u : ℝ) : ℝ :=
  u * Real.log u - u + 1 - 11 / 25 * (u - 1 - Real.log u) -
    (3 / 4 + (9 / 5) * (u + 2)) * x ^ 2 * (u - 1) ^ 2

private theorem between_derivative {f d : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ z > 0, HasDerivAt f (d z) z) (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Ioo a b, d c = (f b - f a) / (b - a) := by
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope f hab
    (fun z hz => (hf z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => (hf z (ha.trans hz.1)).differentiableAt.differentiableWithinAt)
  exact ⟨c, hc, (hf c (ha.trans hc.1)).deriv.symm.trans h⟩

/-- Positive endpoint values and positive scaled curvature at a double contact
suffice when the scaled curvature is concave. An interior nonpositive value
would force nonpositive curvature between two positive curvature values. -/
private theorem support_pos {f d dd K : ℝ → ℝ} {a b u : ℝ}
    (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b)
    (hf : ∀ z > 0, HasDerivAt f (d z) z)
    (hd : ∀ z > 0, HasDerivAt d (dd z) z)
    (hK : ∀ z > 0, K z = z ^ 2 * dd z) (hconc : ConcaveOn ℝ (Ioi 0) K)
    (hk : 0 < K 1) (hf₁ : f 1 = 0) (hd₁ : d 1 = 0)
    (hfa : 0 < f a) (hfb : 0 < f b) (hne : u ≠ 1) : 0 < f u := by
  by_contra! hbad
  have hau' : a < u := lt_of_le_of_ne hau (by intro h; rw [h] at hfa; linarith)
  have hub' : u < b := lt_of_le_of_ne hub (by intro h; rw [← h] at hfb; linarith)
  have hu : 0 < u := ha.trans hau'
  rcases lt_or_gt_of_ne hne with hLeft | hRight
  · obtain ⟨c, hc, hdc⟩ := between_derivative hf ha hau'
    obtain ⟨e, he, hde⟩ := between_derivative hf hu hLeft
    have hc' : 0 < c := ha.trans hc.1
    have he' : 0 < e := hu.trans he.1
    have hdc' : d c < 0 := by
      rw [hdc]
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hau')
    have hde' : 0 ≤ d e := by
      rw [hde, hf₁]
      exact div_nonneg (by linarith) (sub_nonneg.mpr hLeft.le)
    have hce : c < e := hc.2.trans he.1
    obtain ⟨v, hv, hddv⟩ := between_derivative hd hc' hce
    obtain ⟨w, hw, hddw⟩ := between_derivative hd he' he.2
    have hv' : 0 < v := hc'.trans hv.1
    have hw' : 0 < w := he'.trans hw.1
    have hKv : 0 < K v := by
      rw [hK v hv', hddv]
      exact mul_pos (sq_pos_of_pos hv') (div_pos (by linarith) (sub_pos.mpr hce))
    have hKw : K w ≤ 0 := by
      rw [hK w hw', hddw, hd₁]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) <|
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr he.2.le)
    have hmin := hconc.min_le_of_mem_Icc (mem_Ioi.mpr hv') (mem_Ioi.mpr zero_lt_one)
      (show w ∈ Icc v 1 from ⟨(hv.2.trans hw.1).le, hw.2.le⟩)
    exact (not_lt_of_ge hKw) ((lt_min hKv hk).trans_le hmin)
  · obtain ⟨c, hc, hdc⟩ := between_derivative hf zero_lt_one hRight
    obtain ⟨e, he, hde⟩ := between_derivative hf hu hub'
    have hc' : 0 < c := zero_lt_one.trans hc.1
    have hdc' : d c ≤ 0 := by
      rw [hdc, hf₁]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hRight.le)
    have hde' : 0 < d e := by
      rw [hde]
      exact div_pos (by linarith) (sub_pos.mpr hub')
    have hce : c < e := hc.2.trans he.1
    obtain ⟨w, hw, hddw⟩ := between_derivative hd zero_lt_one hc.1
    obtain ⟨v, hv, hddv⟩ := between_derivative hd hc' hce
    have hw' : 0 < w := zero_lt_one.trans hw.1
    have hv' : 0 < v := hc'.trans hv.1
    have hKw : K w ≤ 0 := by
      rw [hK w hw', hddw, hd₁]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) <|
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hc.1.le)
    have hKv : 0 < K v := by
      rw [hK v hv', hddv]
      exact mul_pos (sq_pos_of_pos hv') (div_pos (by linarith) (sub_pos.mpr hce))
    have hmin := hconc.min_le_of_mem_Icc (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr hv')
      (show w ∈ Icc 1 v from ⟨hw.1.le, (hw.2.trans hv.1).le⟩)
    exact (not_lt_of_ge hKw) ((lt_min hk hKv).trans_le hmin)

private def massEntropy (u : ℝ) : ℝ := u * Real.log u - u + 1
private def logDeficit (u : ℝ) : ℝ := u - 1 - Real.log u

private theorem massEntropy_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt massEntropy (Real.log u) u := by
  unfold massEntropy
  refine ((((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).sub
    (hasDerivAt_id u)).add_const 1).congr_deriv ?_
  simp [hu.ne']

private theorem logDeficit_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt logDeficit (1 - u⁻¹) u := by
  exact (((hasDerivAt_id u).sub_const 1).sub (Real.hasDerivAt_log hu.ne'))

private def scalarRemainder (P Q A B u : ℝ) : ℝ :=
  P * massEntropy u - Q * logDeficit u - (A + B * (u + 2)) * (u - 1) ^ 2

private def remainderSlope (P Q A B u : ℝ) : ℝ :=
  P * Real.log u - Q * (1 - u⁻¹) - 2 * A * (u - 1) - 3 * B * (u ^ 2 - 1)

private def remainderSecond (P Q A B u : ℝ) : ℝ :=
  P / u - Q / u ^ 2 - 2 * A - 6 * B * u

private def remainderCurvature (P Q A B u : ℝ) : ℝ :=
  P * u - Q - 2 * A * u ^ 2 - 6 * B * u ^ 3

private theorem scalarRemainder_deriv (P Q A B : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (scalarRemainder P Q A B) (remainderSlope P Q A B u) u := by
  have hcost := (((hasDerivAt_id u).add_const 2).const_mul B |>.const_add A).mul
    (((hasDerivAt_id u).sub_const 1).pow 2)
  unfold scalarRemainder remainderSlope
  refine ((((massEntropy_deriv hu).const_mul P).sub
    ((logDeficit_deriv hu).const_mul Q)).sub hcost).congr_deriv ?_
  simp only [id_eq, Pi.pow_apply]
  ring

private theorem remainderSlope_deriv (P Q A B : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (remainderSlope P Q A B) (remainderSecond P Q A B u) u := by
  have hd := (hasDerivAt_inv hu.ne').const_sub 1
  have hA := ((hasDerivAt_id u).sub_const 1).const_mul (2 * A)
  have hB := (((hasDerivAt_id u).pow 2).sub_const 1).const_mul (3 * B)
  unfold remainderSlope remainderSecond
  refine (((((Real.hasDerivAt_log hu.ne').const_mul P).sub
    (hd.const_mul Q)).sub hA).sub hB).congr_deriv ?_
  simp only [id_eq, div_eq_mul_inv]
  ring

private theorem remainderCurvature_concave (P Q A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ConcaveOn ℝ (Ioi 0) (remainderCurvature P Q A B) := by
  let F (u : ℝ) := P - 4 * A * u - 18 * B * u ^ 2
  let G (u : ℝ) := -(4 * A + 36 * B * u)
  have hF (u : ℝ) : HasDerivAt (remainderCurvature P Q A B) (F u) u := by
    unfold remainderCurvature F
    refine (((((hasDerivAt_id u).const_mul P).sub_const Q).sub
      ((hasDerivAt_pow 2 u).const_mul (2 * A))).sub
      ((hasDerivAt_pow 3 u).const_mul (6 * B))).congr_deriv ?_
    norm_num
    ring
  have hG (u : ℝ) : HasDerivAt F (G u) u := by
    unfold F G
    refine ((((hasDerivAt_id u).const_mul (4 * A)).const_sub P).sub
      ((hasDerivAt_pow 2 u).const_mul (18 * B))).congr_deriv ?_
    norm_num
    ring
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0) (f' := F) (f'' := G)
  · exact fun u _ => (hF u).continuousAt.continuousWithinAt
  · exact fun u _ => (hF u).hasDerivWithinAt
  · exact fun u _ => (hG u).hasDerivWithinAt
  · intro u hu
    have hu' : 0 ≤ u := (mem_Ioi.mp (interior_subset hu)).le
    exact neg_nonpos.mpr (by positivity)

private theorem scalarRemainder_pos {P Q A B a b u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b)
    (hunit : 0 < P - Q - 2 * A - 6 * B) (haRow : 0 < scalarRemainder P Q A B a)
    (hbRow : 0 < scalarRemainder P Q A B b) (hne : u ≠ 1) :
    0 < scalarRemainder P Q A B u := by
  apply support_pos ha hau hub (fun z => scalarRemainder_deriv P Q A B)
    (fun z => remainderSlope_deriv P Q A B) _
    (remainderCurvature_concave P Q A B hA hB) _ _ _ haRow hbRow hne
  · intro z hz
    unfold remainderCurvature remainderSecond
    field_simp [hz.ne']
  · simpa [remainderCurvature] using hunit
  · simp [scalarRemainder, massEntropy, logDeficit]
  · simp [remainderSlope]

private theorem log_five_upper : Real.log 5 < 161 / 100 := ACS12.log_five_upper

private theorem log_five_fourths_lower : (223 / 1000 : ℝ) < Real.log (5 / 4) :=
  ACS12.log_quarter_bounds.1

private def capRow (P Q l m s : ℝ) : ℝ :=
  P * massEntropy s - Q * logDeficit s - (l * s + m) * (1 - 1 / s) ^ 2

private def capFirst (P Q l m s : ℝ) : ℝ :=
  P * Real.log s - Q * (1 - s⁻¹) - l + (l - 2 * m) / s ^ 2 + 2 * m / s ^ 3

private def capCurvature (P Q l m s : ℝ) : ℝ :=
  P * s ^ 3 - Q * s ^ 2 - 2 * (l - 2 * m) * s - 6 * m

private theorem capRow_deriv (P Q l m : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (capRow P Q l m) (capFirst P Q l m s) s := by
  have hcost := (((hasDerivAt_id s).const_mul l).add_const m).mul
    (((hasDerivAt_inv hs.ne').const_sub 1).pow 2)
  unfold capRow capFirst
  simp only [one_div]
  refine ((((massEntropy_deriv hs).const_mul P).sub
    ((logDeficit_deriv hs).const_mul Q)).sub hcost).congr_deriv ?_
  simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one]
  ring_nf
  field_simp [hs.ne']
  ring

private theorem capFirst_deriv (P Q l m : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (capFirst P Q l m) (capCurvature P Q l m s / s ^ 4) s := by
  have h₂ := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')).const_mul (l - 2 * m)
  have h₃ := ((hasDerivAt_pow 3 s).inv (pow_ne_zero 3 hs.ne')).const_mul (2 * m)
  unfold capFirst capCurvature
  simp only [div_eq_mul_inv]
  convert (((((Real.hasDerivAt_log hs.ne').const_mul P).sub
    (((hasDerivAt_inv hs.ne').const_sub 1).const_mul Q)).sub_const l).add h₂).add h₃ using 1
  norm_num
  field_simp [hs.ne']
  ring

/-- The cubic scaled curvature has a positive constant term and nonnegative
remaining Taylor coefficients at the base of the cap ray. -/
private theorem capRow_pos {P Q l m s : ℝ} (hP : 0 ≤ P) (hs : 5 / 4 ≤ s)
    (hJ₀ : 0 < capCurvature P Q l m (5 / 4))
    (hJ₁ : 0 ≤ 3 * P * (5 / 4) ^ 2 - 2 * Q * (5 / 4) - 2 * (l - 2 * m))
    (hJ₂ : 0 ≤ 3 * P * (5 / 4) - Q)
    (hE : 0 < capRow P Q l m (5 / 4)) (hD : 0 < capFirst P Q l m (5 / 4)) :
    0 < capRow P Q l m s := by
  have hbase : (0 : ℝ) < 5 / 4 := by norm_num
  have hJ (z : ℝ) (hz : 5 / 4 ≤ z) : 0 < capCurvature P Q l m z := by
    have hδ : 0 ≤ z - 5 / 4 := sub_nonneg.mpr hz
    have hEq : capCurvature P Q l m z =
        capCurvature P Q l m (5 / 4) +
        (3 * P * (5 / 4) ^ 2 - 2 * Q * (5 / 4) - 2 * (l - 2 * m)) * (z - 5 / 4) +
        (3 * P * (5 / 4) - Q) * (z - 5 / 4) ^ 2 + P * (z - 5 / 4) ^ 3 := by
      unfold capCurvature
      ring
    rw [hEq]
    positivity
  have hmonoD : StrictMonoOn (capFirst P Q l m) (Ici (5 / 4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun z hz =>
        (capFirst_deriv P Q l m (hbase.trans_le hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      have hz' := hbase.trans hz
      rw [(capFirst_deriv P Q l m hz').deriv]
      exact div_pos (hJ z hz.le) (by positivity)
  have hmono : StrictMonoOn (capRow P Q l m) (Ici (5 / 4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun z hz =>
        (capRow_deriv P Q l m (hbase.trans_le hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      rw [(capRow_deriv P Q l m (hbase.trans hz)).deriv]
      exact hD.trans (hmonoD (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz)
  exact hE.trans_le (hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs)

private theorem intercept_cap_pos {s : ℝ} (hs : 5 / 4 ≤ s) :
    0 < capRow 3 (5 / 4)
      ((63 / 20) / 4) ((21 / 50) / 16) s := by
  apply capRow_pos (by norm_num) hs
  · norm_num [capCurvature]
  · norm_num
  · norm_num
  · norm_num [capRow, massEntropy, logDeficit]
    linarith only [log_five_fourths_lower]
  · norm_num [capFirst]
    linarith only [log_five_fourths_lower]

private theorem slope_cap_pos {s : ℝ} (hs : 5 / 4 ≤ s) :
    0 < capRow 1 (11 / 25) ((9 / 5) / 16)
      ((2 * (9 / 5) + 3 / 4) / 16) s := by
  apply capRow_pos (by norm_num) hs
  · norm_num [capCurvature]
  · norm_num
  · norm_num
  · norm_num [capRow, massEntropy, logDeficit]
    linarith only [log_five_fourths_lower]
  · norm_num [capFirst]
    linarith only [log_five_fourths_lower]

private theorem intercept_eq_row (x u : ℝ) :
    quarticEndW0 x u =
      scalarRemainder 3 (5 / 4)
        ((63 / 20) * x + (21 / 50) * x ^ 2) 0 u := by
  simp [quarticEndW0, scalarRemainder, massEntropy, logDeficit]

private theorem slope_eq_row (x u : ℝ) :
    quarticEndW1 x u =
      scalarRemainder 1 (11 / 25) (3 / 4 * x ^ 2)
        ((9 / 5) * x ^ 2) u := by
  unfold quarticEndW1 scalarRemainder massEntropy logDeficit
  ring

/-- Both remainders in the quartic comparison are positive on the allowed support
except at relative mass one. -/
theorem quarticEndW_pos {x u : ℝ} (hx : 0 < x) (hx5 : x ≤ 1 / 5) (hu : 1 / 5 ≤ u)
    (hcap : x * u ≤ 1 / 4) (hne : u ≠ 1) :
    0 < quarticEndW0 x u ∧ 0 < quarticEndW1 x u := by
  let s : ℝ := 1 / (4 * x)
  have h4x : 0 < 4 * x := by positivity
  have hs : (5 / 4 : ℝ) ≤ s := by
    dsimp only [s]
    apply (le_div_iff₀ h4x).mpr
    linarith
  have hus : u ≤ s := by
    dsimp only [s]
    apply (le_div_iff₀ h4x).mpr
    linarith only [hcap]
  have hsPos : 0 < s := (by norm_num : (0 : ℝ) < 5 / 4).trans_le hs
  have hxS : x = 1 / (4 * s) := by
    dsimp only [s]
    field_simp [hx.ne']
  have hxsq : x ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hx.le hx5 2
  have hlog : Real.log (1 / 5 : ℝ) = -Real.log 5 := by rw [one_div, Real.log_inv]
  constructor
  · rw [intercept_eq_row]
    refine scalarRemainder_pos (by positivity) le_rfl (by norm_num) hu hus ?_ ?_ ?_ hne
    · linarith only [hx5, hxsq]
    · norm_num [scalarRemainder, massEntropy, logDeficit, hlog]
      linarith only [log_five_upper, hx5, hxsq]
    · have hEq : quarticEndW0 x s =
          capRow 3 (5 / 4)
            ((63 / 20) / 4) ((21 / 50) / 16) s := by
        rw [hxS]
        unfold quarticEndW0 capRow massEntropy logDeficit
        field_simp [hsPos.ne']
        ring
      rw [← intercept_eq_row, hEq]
      exact intercept_cap_pos hs
  · rw [slope_eq_row]
    refine scalarRemainder_pos (by positivity) (by positivity) (by norm_num) hu hus ?_ ?_ ?_ hne
    · linarith only [hxsq]
    · norm_num [scalarRemainder, massEntropy, logDeficit, hlog]
      linarith only [log_five_upper, hxsq]
    · have hEq : quarticEndW1 x s =
          capRow 1 (11 / 25) ((9 / 5) / 16)
            ((2 * (9 / 5) + 3 / 4) / 16) s := by
        rw [hxS]
        unfold quarticEndW1 capRow massEntropy logDeficit
        field_simp [hsPos.ne']
        ring
      rw [← slope_eq_row, hEq]
      exact slope_cap_pos hs

end

end ACS12.NativeCells

end QuarticEndW

section QuarticEndScalar

namespace ACS12.NativeCells
open Set
open Pressure (massWeight massTotal massTotal_pos massWeight_sum_one)
private theorem quarticEnd_remainder_averages {n : ℕ} (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hfloor : ∀ i,1/5 ≤ (n:ℝ)*w i) (hcap : ∀ i,w i≤1/4)
    (hne : ¬ ∀ i,w i=1/(n:ℝ)) :
    0 < (∑ i,quarticEndW0 (1/(n:ℝ)) ((n:ℝ)*w i))/(n:ℝ) ∧
    0 ≤ (∑ i,quarticEndW1 (1/(n:ℝ)) ((n:ℝ)*w i))/(n:ℝ) := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < 1/(n:ℝ) := by positivity
  have hx5 : 1/(n:ℝ) ≤ 1/5 := (div_le_iff₀ hN).mpr (by linarith)
  have hc (i : Fin n) : (1/(n:ℝ))*((n:ℝ)*w i) ≤ 1/4 := by
    simpa [hN.ne'] using hcap i
  have hnon (i : Fin n) : 0 ≤ quarticEndW0 (1/(n:ℝ)) ((n:ℝ)*w i) ∧
      0 ≤ quarticEndW1 (1/(n:ℝ)) ((n:ℝ)*w i) := by
    by_cases h : (n:ℝ)*w i=1
    · simp [h,quarticEndW0,quarticEndW1]
    · exact ⟨(quarticEndW_pos hx hx5 (hfloor i) (hc i) h).1.le,
        (quarticEndW_pos hx hx5 (hfloor i) (hc i) h).2.le⟩
  obtain ⟨i,hi⟩ := not_forall.mp hne
  have hui : (n:ℝ)*w i ≠ 1 := by
    intro h
    exact hi ((eq_div_iff hN.ne').mpr (by simpa [mul_comm] using h))
  constructor
  · apply div_pos _ hN
    exact Finset.sum_pos' (fun j _ => (hnon j).1)
      ⟨i,Finset.mem_univ _,(quarticEndW_pos hx hx5 (hfloor i) (hc i) hui).1⟩
  · exact div_nonneg (Finset.sum_nonneg (fun j _ => (hnon j).2)) hN.le

noncomputable def quarticEndCharge {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  (33/1000)*(quarticErrorA w+quarticErrorB w*(21/20)/2)
  +t*(109/2000)*(quarticErrorA w+quarticErrorB w*(21/20))

private theorem quarticEnd_scalar_return {n : ℕ} (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i,0<w i) (hW : ∑ i,w i=1)
    (hfloor : ∀ i,1/5 ≤ (n:ℝ)*w i) (hcap : ∀ i,w i≤1/4)
    (hne : ¬ ∀ i,w i=1/(n:ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    quarticEndCharge w t < quarticBase w+t*quarticSineDeficit w := by
  let u (i : Fin n) := (n:ℝ)*w i
  let h (i : Fin n) := u i*Real.log (u i)-u i+1
  let b (i : Fin n) := u i-1-Real.log (u i)
  let v (i : Fin n) := (u i-1)^2/(n:ℝ)^2
  let avg (f : Fin n → ℝ) := (∑ i,f i)/(n:ℝ)
  let L (i : Fin n) := 3*h i-b i-(63/20)*(u i-1)^2/(n:ℝ)
  let D (i : Fin n) := h i-(9/5)*(u i-1)^2*(u i+2)/(n:ℝ)^2
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have avga (f g : Fin n → ℝ) : avg (fun i=>f i+g i)=avg f+avg g := by
    simp [avg,Finset.sum_add_distrib,add_div]
  have avgs (f g : Fin n → ℝ) : avg (fun i=>f i-g i)=avg f-avg g := by
    simp [avg,Finset.sum_sub_distrib,sub_div]
  have avgm (c : ℝ) (f : Fin n → ℝ) : avg (fun i=>c*f i)=c*avg f := by
    simp only [avg,← Finset.mul_sum]; ring
  have avgb : avg b=quarticReverseEntropy w := (quarticReverseEntropy_eq hW).symm
  have avgv : avg v=quarticWidthVariance w := by
    unfold avg quarticWidthVariance
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [v,u]
    field_simp
  have hL : avg L ≤ quarticBase w := quarticBase_lower hn hw hcap hW
  have hD : avg D ≤ quarticSineDeficit w := quarticSineDeficit_lower hn hw hcap hW
  have hpoint (i : Fin n) : quarticEndW0 (1/(n:ℝ)) (u i)+
      t*quarticEndW1 (1/(n:ℝ)) (u i) =
      L i+t*D i-((1/4)*b i+(21/50)*v i)-t*((11/25)*b i+(3/4)*v i) := by
    dsimp [quarticEndW0,quarticEndW1,L,D,h,b,v]
    field_simp [hN.ne']
    ring
  have hid := congrArg avg (funext hpoint)
  simp only [avga,avgs,avgm,avgb,avgv] at hid
  change avg (fun i=>quarticEndW0 (1/(n:ℝ)) (u i))+
    t*avg (fun i=>quarticEndW1 (1/(n:ℝ)) (u i)) =
    avg L+t*avg D-((1/4)*quarticReverseEntropy w+(21/50)*quarticWidthVariance w)-
      t*((11/25)*quarticReverseEntropy w+(3/4)*quarticWidthVariance w) at hid
  have hpos := quarticEnd_remainder_averages hn hfloor hcap hne
  have htD := mul_le_mul_of_nonneg_left hD ht
  have hpos' : 0 < avg (fun i=>quarticEndW0 (1/(n:ℝ)) (u i))+
      t*avg (fun i=>quarticEndW1 (1/(n:ℝ)) (u i)) :=
    add_pos_of_pos_of_nonneg hpos.1 (mul_nonneg ht hpos.2)
  have hR : 0 ≤ quarticReverseEntropy w := by
    rw [quarticReverseEntropy_eq hW]
    apply div_nonneg (Finset.sum_nonneg _) hN.le
    intro i _
    linarith only [Real.log_le_sub_one_of_pos (mul_pos hN (hw i))]
  have hv : 0 ≤ quarticWidthVariance w := by unfold quarticWidthVariance; positivity
  have hCharge0 : (33/1000)*(quarticErrorA w+quarticErrorB w*(21/20)/2) ≤
      (1/4)*quarticReverseEntropy w+(21/50)*quarticWidthVariance w := by
    unfold quarticErrorA quarticErrorB
    linarith only [hR,hv]
  have hCharge1 : (109/2000)*(quarticErrorA w+quarticErrorB w*(21/20)) ≤
      (11/25)*quarticReverseEntropy w+(3/4)*quarticWidthVariance w := by
    unfold quarticErrorA quarticErrorB
    linarith only [hR,hv]
  unfold quarticEndCharge
  linarith only [hid,hpos',hL,htD,hCharge0,mul_le_mul_of_nonneg_left hCharge1 ht]

theorem quarticEnd_separation_of_defect {n : ℕ} (hn : 5 ≤ n) {p : ℝ} (hp : 4 ≤ p)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hfloor : ∀ i, 1/5 ≤ (n:ℝ)*massWeight m i)
    (hcap : ∀ i, massWeight m i ≤ 1/4)
    (hne : ¬ ∀ i, massWeight m i=1/(n:ℝ))
    (hZ : 0 < quarticZ p (massWeight m)) {I : ℝ}
    (hIp : I ≤ quarticRegularRatio p n)
    (hdef : quarticZ p (massWeight m)-quarticRegularRatio p n ≤
      quarticZ 4 (massWeight m)-1+I*quarticEndCharge (massWeight m) (p-4)) :
    0 < Real.log (rootRow p m/quarticUpper p m) := by
  let w := massWeight m
  have hM := massTotal_pos (by omega : 1 ≤ n) hm
  have hw (i) : 0 < w i := div_pos (hm i) hM
  have hw₁ (i) : w i < 1 := lt_of_le_of_lt (hcap i) (by norm_num)
  have hW := massWeight_sum_one (by omega : 1 ≤ n) hm
  have hP : 0 < quarticRegularRatio p (n:ℝ) := quarticRegularRatio_pos (by linarith : 0 < p)
    (by exact_mod_cast (show 1 < n by omega))
  have hAB := quarticError_nonneg (by omega : 1 ≤ n) hw hW
  have hA := hAB.1
  have hB := hAB.2.1
  have ht : 0 ≤ p-4 := sub_nonneg.mpr hp
  let C : ℝ := quarticEndCharge w (p-4)
  have hC : 0 ≤ C := by unfold C quarticEndCharge; positivity
  have hd : quarticZ p w-quarticRegularRatio p n ≤
      quarticZ 4 w-1+quarticRegularRatio p n*C :=
    hdef.trans (add_le_add_right (mul_le_mul_of_nonneg_right hIp hC) _)
  have hAnchor := quartic_anchor hw hw₁ hW
  have hdef' : quarticZ p w-quarticRegularRatio p n ≤ quarticRegularRatio p n*C := by linarith only [hd,hAnchor]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hZ hP)
  have hdiv := (div_le_div_iff_of_pos_right hP).mpr hdef'
  rw [sub_div,div_self hP.ne',mul_comm, mul_div_cancel_right₀ _ hP.ne'] at hdiv
  have hscalar := quarticEnd_scalar_return hn hw hW hfloor hcap hne ht
  have hroot := quartic_log_rootComparison (by omega : 2 ≤ n) (by linarith : 0 < p) hm hw₁ hZ
  have hZ' : 0 < quarticZ p w := hZ
  rw [Real.log_div hZ'.ne' hP.ne'] at hlog hroot
  have hStrict : C < quarticBase w + (p-4)*quarticSineDeficit w := hscalar
  linarith only [hlog,hdiv,hStrict,hroot]

end ACS12.NativeCells

end QuarticEndScalar

section QuarticEnd

namespace ACS12.NativeCells

open Pressure (massTotal massTotal_pos massWeight massWeight_sum_one)

theorem quartic_end_separation {n : ℕ} (hn : 5 ≤ n) {p : ℝ} (hp : 4 ≤ p)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hfloor : ∀ i, 1 / 5 ≤ (n : ℝ) * massWeight m i)
    (hcap : ∀ i, massWeight m i ≤ 1 / 4)
    (hne : ¬ ∀ i, massWeight m i = 1 / (n : ℝ))
    (hZ : 0 < quarticZ p (massWeight m)) :
    0 < Real.log (rootRow p m / quarticUpper p m) := by
  letI : NeZero n := ⟨by omega⟩
  have hM := massTotal_pos (by omega) hm
  have hw (i : Fin n) : 0 < massWeight m i := div_pos (hm i) hM
  have hW := massWeight_sum_one (by omega) hm
  have hInf : quarticEndRankFloor n ≤ quarticRegularRatio p n :=
    quarticNearest_lower_regular hn (by linarith only [hp])
  exact quarticEnd_separation_of_defect hn hp hm hfloor hcap hne hZ hInf
    (quarticEnd_rank_defect_le hn hw hcap hW hp)

end ACS12.NativeCells
namespace ACS12.Configuration

open Finset NativeCells Pressure
set_option backward.isDefEq.respectTransparency false

theorem quarticEnd_rigidity_of_support {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 4 ≤ p)
    (hFloorMass : ∀ i, 1/5 ≤ (n:ℝ)*massWeight F.mass i)
    (hCapMass : ∀ i, massWeight F.mass i ≤ 1/4) : IsEqualMassRegular F := by
  have hn₂ : 2 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  have hP : 0 < p := by linarith only [hp]
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  let σ := Tuple.sort F.phase
  let m := F.mass ∘ σ
  let w := massWeight m
  let M := massTotal m
  have hm (i : Fin n) : 0 < m i := F.mass_pos (σ i)
  have hM : 0 < M := massTotal_pos hn₀ hm
  have hTotal : M = massTotal F.mass := Equiv.sum_comp σ F.mass
  have hw (i : Fin n) : 0 < w i := div_pos (hm i) hM
  by_cases hUniform : ∀ i, w i = 1 / (n : ℝ)
  · refine F.equal_mass_regular hn₂ hP.le (div_pos hM hN) ?_
    intro i
    have hi := hUniform (σ.symm i)
    change F.mass (σ (σ.symm i)) / M = 1 / (n : ℝ) at hi
    rw [Equiv.apply_symm_apply] at hi
    have hh := (div_eq_iff hM.ne').mp hi
    simpa only [one_div, div_eq_mul_inv, mul_one, one_mul, mul_comm] using hh
  · have hWeight (i : Fin n) : w i = massWeight F.mass (σ i) := by
      change F.mass (σ i) / M = F.mass (σ i) / massTotal F.mass
      rw [hTotal]
    have hFloor (i : Fin n) : 1/5 ≤ (n:ℝ)*w i := by
      rw [hWeight]; exact hFloorMass _
    have hCap (i : Fin n) : w i ≤ 1/4 := by rw [hWeight]; exact hCapMass _
    have hw₁ (i : Fin n) : w i < 1 := lt_of_le_of_lt (hCap i) (by norm_num)
    have hUpper := commonRow_le_quarticUpper F hn₂ hP hw₁
    have hC : 0 < (2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2) :=
      mul_pos (Real.rpow_pos_of_pos (mul_pos zero_lt_two F.radius_pos) _)
        (mul_pos (mul_pos zero_lt_two (F.coefficient_pos hn₂)) (sq_pos_of_pos F.radius_pos))
    have hU : 0 < quarticUpper p m := hC.trans_le hUpper
    have hZ : 0 < quarticZ p w := by
      have hDiv : 0 < quarticZ p w / M :=
        pos_of_mul_pos_left hU (Real.exp_pos _).le
      exact (div_pos_iff_of_pos_right hM).mp hDiv
    have hLog := quartic_end_separation hn hp hm hFloor hCap hUniform hZ
    have hMean : Rank.meanRoot p m = Rank.meanRoot p F.mass := by
      unfold Rank.meanRoot
      rw [show (∑ i, m i ^ (1 / (p + 1))) = ∑ i, F.mass i ^ (1 / (p + 1)) from
        Equiv.sum_comp σ (fun i => F.mass i ^ (1 / (p + 1)))]
    have hRootEq : rootRow p m = rootRow p F.mass := by unfold rootRow; rw [hMean]
    have hRoot : rootRow p m ≤ quarticUpper p m := by
      rw [hRootEq]
      exact (rootRow_le_commonRow hn₂ hP F).trans hUpper
    have hRoot₀ : 0 ≤ rootRow p m := by
      unfold rootRow
      exact mul_nonneg (analyticRow_pos hP (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))).le
        (Real.rpow_nonneg (div_nonneg (sum_nonneg (fun i _ => Real.rpow_nonneg (hm i).le _)) hN.le) _)
    exact False.elim ((not_lt_of_ge (Real.log_nonpos (div_nonneg hRoot₀ hU.le) ((div_le_one hU).mpr hRoot))) hLog)

end ACS12.Configuration

end QuarticEnd

section QuarticEndPhysical

namespace ACS12.Configuration

theorem analytic_rigidity_atLeastFour_of_five {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hn : 5 ≤ n) (hp : 4 ≤ p) : IsEqualMassRegular F := by
  obtain ⟨hFloor,hCap⟩ := F.quarticStart_massWeight_bounds hn hp
  exact F.quarticEnd_rigidity_of_support hn hp hFloor hCap

end ACS12.Configuration

end QuarticEndPhysical
