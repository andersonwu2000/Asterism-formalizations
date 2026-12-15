import ACS12.Frequency
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Order.IntermediateValue

/-! A one-sided comparison for the return from the adjacent body. -/

section BoseShape

namespace ACS12.BoseShape

open CenteredCircle.AllN Set Filter
open scoped Topology

noncomputable def C (x : ℝ) : ℝ := ((x - 1) * Real.exp x + 1) / (Real.exp x - 1) ^ 2

noncomputable def E (x : ℝ) : ℝ := 1 - C x

theorem expTail_derivative {x : ℝ} (hx : 0 < x) : HasDerivAt expTailFactor (-C x) x := by
  convert hasDerivAt_expTailFactor hx using 1
  unfold C
  rw [← neg_div]
  congr 1
  ring

theorem C_pos {x : ℝ} (hx : 0 < x) : 0 < C x := by
  have h := expTail_numerator_neg hx
  exact div_pos (by linarith only [h]) (sq_pos_of_pos (expTail_den_pos hx))

theorem C_lt_one {x : ℝ} (hx : 0 < x) : C x < 1 := by
  unfold C
  apply (div_lt_one (sq_pos_of_pos (expTail_den_pos hx))).mpr
  have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hx.ne') (Real.exp_pos x)
  nlinarith only [h]

theorem expTail_eq_decay {x : ℝ} (hx : 0 < x) :
    expTailFactor x = x * Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hd := (expTail_den_pos hx).ne'
  have he := (expHead_den_pos hx).ne'
  have h : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold expTailFactor
  apply (div_eq_div_iff hd he).mpr
  calc
    x * (1 - Real.exp (-x)) = x * (Real.exp x * Real.exp (-x) - Real.exp (-x)) := by rw [h]
    _ = _ := by ring

theorem expTail_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ expTailFactor x ∧ expTailFactor x ≤ 1 := by
  refine ⟨(div_pos hx (expTail_den_pos hx)).le, ?_⟩
  exact (div_le_one (expTail_den_pos hx)).mpr (by linarith [Real.add_one_le_exp x])

noncomputable def decayConstant : ℝ := Real.exp 1 + (1 - Real.exp (-1))⁻¹ ^ 2

theorem decayConstant_pos : 0 < decayConstant := by
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (sq_nonneg _)

theorem C_le_decay {x : ℝ} (hx : 0 < x) : C x ≤ decayConstant * (x + 1) * Real.exp (-x) := by
  have h1 : 0 < 1 - Real.exp (-1) := expHead_den_pos zero_lt_one
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  by_cases hx₁ : x ≤ 1
  · have hc : 1 ≤ Real.exp 1 * Real.exp (-x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    have hd : Real.exp 1 ≤ decayConstant := le_add_of_nonneg_right (sq_nonneg _)
    have hb : 1 ≤ x + 1 := by linarith
    calc
      C x ≤ 1 := (C_lt_one hx).le
      _ ≤ Real.exp 1 * Real.exp (-x) := hc
      _ ≤ decayConstant * (x + 1) * Real.exp (-x) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact hd.trans (le_mul_of_one_le_right decayConstant_pos.le hb)
  · have hx₁' : 1 ≤ x := le_of_not_ge hx₁
    have hb : 1 - Real.exp (-1) ≤ 1 - Real.exp (-x) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hx₁')) _
    have hEq : C x = ((x - 1) * Real.exp (-x) + Real.exp (-x) ^ 2) /
        (1 - Real.exp (-x)) ^ 2 := by
      unfold C
      apply (div_eq_div_iff (pow_ne_zero _ (expTail_den_pos hx).ne')
        (pow_ne_zero _ (expHead_den_pos hx).ne')).mpr
      have hA : (x - 1) * Real.exp (-x) + Real.exp (-x) ^ 2 =
          ((x - 1) * Real.exp x + 1) * Real.exp (-x) ^ 2 := by
        linear_combination -(x - 1) * Real.exp (-x) * he
      rw [hA, mul_assoc, ← mul_pow, mul_sub, mul_comm (Real.exp (-x)) (Real.exp x), he, mul_one]
    rw [hEq]
    have h₀ := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))
    have hN : (x - 1) * Real.exp (-x) + Real.exp (-x) ^ 2 ≤ (x + 1) * Real.exp (-x) := by
      have h := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (-x)).le
      nlinarith only [h, Real.exp_pos (-x)]
    have hP : 0 ≤ (x + 1) * Real.exp (-x) := by positivity
    have hD : (1 - Real.exp (-1)) ^ 2 ≤ (1 - Real.exp (-x)) ^ 2 := by gcongr
    calc
      _ ≤ (x + 1) * Real.exp (-x) / (1 - Real.exp (-1)) ^ 2 :=
        div_le_div_of_nonneg_right hN (sq_nonneg _) |>.trans (div_le_div_of_nonneg_left hP
          (sq_pos_of_pos h1) hD)
      _ = (1 - Real.exp (-1))⁻¹ ^ 2 * (x + 1) * Real.exp (-x) := by
        rw [div_eq_mul_inv, inv_pow]
        ring
      _ ≤ decayConstant * (x + 1) * Real.exp (-x) := by
        unfold decayConstant
        gcongr
        linarith [Real.exp_pos (1 : ℝ)]

theorem positive_of_derivative {f d : ℝ → ℝ} (h0 : f 0 = 0)
    (hD : ∀ x, HasDerivAt f (d x) x) (hP : ∀ x > 0, 0 < d x) {x : ℝ} (hx : 0 < x) :
    0 < f x := by
  have h : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hD t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hD t).deriv]
      exact hP t (by simpa only [interior_Ici, mem_Ioi] using ht)
  rw [← h0]
  exact h (by simp) hx.le hx

noncomputable def expQuad (k a b c x : ℝ) : ℝ :=
  (a * x ^ 2 + b * x + c) * Real.exp (k * x)

theorem expQuad_deriv (k a b c x : ℝ) :
    HasDerivAt (expQuad k a b c) (expQuad k (k * a) (k * b + 2 * a) (k * c + b) x) x := by
  have hP := ((((hasDerivAt_id x).pow 2).const_mul a).add
    ((hasDerivAt_id x).const_mul b)).add_const c
  have hE := ((hasDerivAt_id x).const_mul k).exp
  refine (hP.mul hE).congr_deriv ?_
  simp only [expQuad, Pi.add_apply, Pi.pow_apply, id_eq, show (2 - 1 : ℕ) = 1 by decide, pow_one]
  ring

private noncomputable def curvature (x : ℝ) : ℝ := (x - 2) * Real.exp x + x + 2

private theorem curvature_pos {x : ℝ} (hx : 0 < x) : 0 < curvature x := by
  apply positive_of_derivative (d := fun t => (t - 1) * Real.exp t + 1) (by norm_num [curvature]) _ _ hx
  · intro t
    refine (((((hasDerivAt_id t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id t)).add_const 2).congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  · intro t ht
    apply positive_of_derivative (d := fun u => u * Real.exp u) (by norm_num) _ (fun u hu =>
      mul_pos hu (Real.exp_pos _)) ht
    intro u
    refine ((((hasDerivAt_id u).sub_const 1).mul (Real.hasDerivAt_exp u)).add_const 1).congr_deriv ?_
    simp only [id_eq, one_mul]
    ring

theorem expHeadFactor_gt_one_add_half {x : ℝ} (hx : 0 < x) :
    1 + x / 2 < expHeadFactor x := by
  unfold expHeadFactor
  apply (lt_div_iff₀ (expHead_den_pos hx)).mpr
  have hE : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h := mul_pos (curvature_pos hx) (Real.exp_pos (-x))
  unfold curvature at h
  rw [add_mul, add_mul, mul_assoc, hE, mul_one] at h
  nlinarith only [h]

noncomputable def C₁ (x : ℝ) : ℝ :=
  -Real.exp x * curvature x / (Real.exp x - 1) ^ 3

theorem C_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt C (C₁ x) x := by
  have he := Real.hasDerivAt_exp x
  have h := ((((hasDerivAt_id x).sub_const 1).mul he).add_const 1).div
    ((he.sub_const 1).pow 2) (pow_ne_zero _ (expTail_den_pos hx).ne')
  refine h.congr_deriv ?_
  simp only [C₁, curvature, Pi.mul_apply, Pi.pow_apply, id_eq, one_mul,
    show (2 - 1 : ℕ) = 1 by decide, pow_one]
  field_simp [(expTail_den_pos hx).ne']
  ring

theorem C₁_neg {x : ℝ} (hx : 0 < x) : C₁ x < 0 := by
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
    (curvature_pos hx)) (pow_pos (expTail_den_pos hx) _)

theorem C_antitone : AntitoneOn C (Ioi 0) := by
  apply StrictAntiOn.antitoneOn
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun x hx => (C_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx₀ : 0 < x := by simpa only [interior_Ioi, mem_Ioi] using hx
    rw [(C_deriv hx₀).deriv]
    exact C₁_neg hx₀

private noncomputable def convexNumerator (x : ℝ) : ℝ :=
  expQuad 2 0 1 (-3) x + expQuad 1 0 4 0 x + x + 3

private theorem convexNumerator_pos {x : ℝ} (hx : 0 < x) : 0 < convexNumerator x := by
  let f₁ (t : ℝ) := expQuad 2 0 2 (-5) t + expQuad 1 0 4 4 t + 1
  let f₂ (t : ℝ) := expQuad 2 0 4 (-8) t + expQuad 1 0 4 8 t
  let f₃ (t : ℝ) := expQuad 2 0 8 (-12) t + expQuad 1 0 4 12 t
  let f₄ (t : ℝ) := expQuad 2 0 16 (-16) t + expQuad 1 0 4 16 t
  apply positive_of_derivative (d := f₁) (by norm_num [convexNumerator, expQuad]) _ _ hx
  · intro t
    refine (((((expQuad_deriv 2 0 1 (-3) t).add (expQuad_deriv 1 0 4 0 t)).add
      (hasDerivAt_id t)).add_const 3)).congr_deriv ?_
    norm_num [f₁]
  intro t ht
  apply positive_of_derivative (d := f₂) (by norm_num [f₁, expQuad]) _ _ ht
  · intro u
    refine ((((expQuad_deriv 2 0 2 (-5) u).add (expQuad_deriv 1 0 4 4 u)).add_const 1)).congr_deriv ?_
    norm_num [f₂]
  intro u hu
  apply positive_of_derivative (d := f₃) (by norm_num [f₂, expQuad]) _ _ hu
  · intro v
    refine (((expQuad_deriv 2 0 4 (-8) v).add (expQuad_deriv 1 0 4 8 v))).congr_deriv ?_
    norm_num [f₃]
  intro v hv
  apply positive_of_derivative (d := f₄) (by norm_num [f₃, expQuad]) _ _ hv
  · intro t
    refine (((expQuad_deriv 2 0 8 (-12) t).add (expQuad_deriv 1 0 4 12 t))).congr_deriv ?_
    norm_num [f₄]
  intro t ht
  have h0 : (1 - t) * Real.exp t < 1 := by
    have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne'))
      (Real.exp_pos t)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    simpa only [sub_eq_add_neg, add_comm] using h
  have hE : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  dsimp only [f₄, expQuad]
  rw [hE, one_mul]
  have h1 : 0 < t + 4 - 4 * ((1 - t) * Real.exp t) := by linarith
  have h2 := mul_pos (Real.exp_pos t) h1
  nlinarith only [h2]

noncomputable def C₂ (x : ℝ) : ℝ :=
  Real.exp x * convexNumerator x / (Real.exp x - 1) ^ 4

theorem C₁_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt C₁ (C₂ x) x := by
  have he := Real.hasDerivAt_exp x
  have hc := ((((hasDerivAt_id x).sub_const 2).mul he).add (hasDerivAt_id x)).add_const 2
  have h := (he.neg.mul hc).div ((he.sub_const 1).pow 3) (pow_ne_zero _ (expTail_den_pos hx).ne')
  refine h.congr_deriv ?_
  simp only [C₂, convexNumerator, expQuad, Pi.mul_apply, Pi.add_apply, Pi.neg_apply,
    Pi.pow_apply, one_mul, id_eq, two_mul, Real.exp_add,
    show (3 - 1 : ℕ) = 2 by decide]
  field_simp [(expTail_den_pos hx).ne']
  ring

theorem C_convex : ConvexOn ℝ (Ioi 0) C := by
  apply StrictConvexOn.convexOn
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
  · exact fun x hx => (C_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    have he : deriv C =ᶠ[𝓝 x] C₁ := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hx)] with t ht
      exact (C_deriv ht).deriv
    change 0 < deriv (deriv C) x
    rw [((C₁_deriv hx).congr_of_eventuallyEq he).deriv]
    exact div_pos (mul_pos (Real.exp_pos _) (convexNumerator_pos hx)) (pow_pos (expTail_den_pos hx) _)

private noncomputable def logNumerator (x : ℝ) : ℝ :=
  expQuad 3 0 0 1 x + expQuad 2 (-2) 3 (-5) x + expQuad 1 0 (-2) 7 x - x - 3

private theorem logNumerator_pos {x : ℝ} (hx : 0 < x) : 0 < logNumerator x := by
  let f₁ (t : ℝ) := expQuad 3 0 0 3 t + expQuad 2 (-4) 2 (-7) t + expQuad 1 0 (-2) 5 t - 1
  let f₂ (t : ℝ) := expQuad 3 0 0 9 t + expQuad 2 (-8) (-4) (-12) t + expQuad 1 0 (-2) 3 t
  let f₃ (t : ℝ) := expQuad 3 0 0 27 t + expQuad 2 (-16) (-24) (-28) t + expQuad 1 0 (-2) 1 t
  let f₄ (t : ℝ) := expQuad 3 0 0 81 t + expQuad 2 (-32) (-80) (-80) t + expQuad 1 0 (-2) (-1) t
  let f₅ (t : ℝ) := expQuad 3 0 0 243 t + expQuad 2 (-64) (-224) (-240) t + expQuad 1 0 (-2) (-3) t
  apply positive_of_derivative (d := f₁) (by norm_num [logNumerator, expQuad]) _ _ hx
  · intro t
    refine ((((((expQuad_deriv 3 0 0 1 t).add (expQuad_deriv 2 (-2) 3 (-5) t)).add
      (expQuad_deriv 1 0 (-2) 7 t)).sub (hasDerivAt_id t)).sub_const 3)).congr_deriv ?_
    norm_num [f₁]
  intro t ht
  apply positive_of_derivative (d := f₂) (by norm_num [f₁, expQuad]) _ _ ht
  · intro u
    refine (((((expQuad_deriv 3 0 0 3 u).add (expQuad_deriv 2 (-4) 2 (-7) u)).add
      (expQuad_deriv 1 0 (-2) 5 u)).sub_const 1)).congr_deriv ?_
    norm_num [f₂]
  intro u hu
  apply positive_of_derivative (d := f₃) (by norm_num [f₂, expQuad]) _ _ hu
  · intro v
    refine ((((expQuad_deriv 3 0 0 9 v).add (expQuad_deriv 2 (-8) (-4) (-12) v)).add
      (expQuad_deriv 1 0 (-2) 3 v))).congr_deriv ?_
    norm_num [f₃]
  intro v hv
  apply positive_of_derivative (d := f₄) (by norm_num [f₃, expQuad]) _ _ hv
  · intro t
    refine ((((expQuad_deriv 3 0 0 27 t).add (expQuad_deriv 2 (-16) (-24) (-28) t)).add
      (expQuad_deriv 1 0 (-2) 1 t))).congr_deriv ?_
    norm_num [f₄]
  intro t ht
  apply positive_of_derivative (d := f₅) (by norm_num [f₄, expQuad]) _ _ ht
  · intro u
    refine ((((expQuad_deriv 3 0 0 81 u).add (expQuad_deriv 2 (-32) (-80) (-80) u)).add
      (expQuad_deriv 1 0 (-2) (-1) u))).congr_deriv ?_
    norm_num [f₅]
  intro u hu
  have he := Real.quadratic_le_exp_of_nonneg hu.le
  have he₂ : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have he₃ : Real.exp (3 * u) = Real.exp u ^ 3 := by
    rw [show 3 * u = 2 * u + u by ring, Real.exp_add, he₂]
    ring
  have hq : 0 < 243 * Real.exp u - (64 * u ^ 2 + 224 * u + 240) - (2 * u + 3) := by
    nlinarith only [he, hu, sq_nonneg u]
  have hy := Real.exp_pos u
  have hY : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu.le
  have h := mul_pos hq (sq_pos_of_pos hy)
  have h' := mul_nonneg (show 0 ≤ (2 * u + 3) * Real.exp u by positivity) (sub_nonneg.mpr hY)
  dsimp only [f₅, expQuad]
  rw [he₃, he₂, one_mul]
  nlinarith only [h, h']

theorem E_pos {x : ℝ} (hx : 0 < x) : 0 < E x := sub_pos.mpr (C_lt_one hx)

private theorem E_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt E (-C₁ x) x :=
  (C_deriv hx).const_sub 1

theorem E_div_antitone : AntitoneOn (fun x => E x / x) (Ioi 0) := by
  have hD (x : ℝ) (hx : 0 < x) := (E_deriv hx).div (hasDerivAt_id x) hx.ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hD x (by simpa only [interior_Ioi, mem_Ioi] using hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx₀ : 0 < x := by simpa only [interior_Ioi, mem_Ioi] using hx
    change deriv (E / id) x ≤ 0
    rw [(hD x hx₀).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    simp only [id_eq, mul_one]
    have hEc : ConcaveOn ℝ (Ioi 0) E := by
      have h := C_convex.neg.add_const 1
      have hE : E = -C + (fun _ => (1 : ℝ)) := by
        funext x
        simp only [E, Pi.add_apply, Pi.neg_apply]
        ring
      rw [hE]
      exact h
    have hsec (y : ℝ) (hy : y ∈ Ioo 0 x) : (x - y) * -C₁ x ≤ E x := by
      have h := hEc.deriv_le_slope hy.1 hx₀ hy.2 (E_deriv hx₀).differentiableAt
      rw [(E_deriv hx₀).deriv, slope_def_field] at h
      rw [mul_comm]
      exact ((le_div_iff₀ (sub_pos.mpr hy.2)).mp h).trans (sub_le_self _ (E_pos hy.1).le)
    have ht : Tendsto (fun y : ℝ => (x - y) * -C₁ x) (𝓝[>] 0) (𝓝 (-C₁ x * x)) := by
      have hc : Continuous (fun y : ℝ => (x - y) * -C₁ x) := by fun_prop
      have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [sub_zero, mul_comm x] using h
    have hI : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioo 0 x :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx₀))
    exact sub_nonpos.mpr (le_of_tendsto ht (hI.mono hsec))

private noncomputable def logSlope (x : ℝ) : ℝ := C₁ x / C x

private theorem logSlope_neg {x : ℝ} (hx : 0 < x) : logSlope x < 0 :=
  div_neg_of_neg_of_pos (C₁_neg hx) (C_pos hx)

private theorem logSlope_antitone : AntitoneOn logSlope (Ioi 0) := by
  have hD (x : ℝ) (hx : 0 < x) := (C₁_deriv hx).div (C_deriv hx) (C_pos hx).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hD x (by simpa only [interior_Ioi, mem_Ioi] using hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx₀ : 0 < x := by simpa only [interior_Ioi, mem_Ioi] using hx
    change deriv (C₁ / C) x ≤ 0
    rw [(hD x hx₀).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have he : C₂ x * C x - C₁ x * C₁ x =
        -Real.exp x * logNumerator x / (Real.exp x - 1) ^ 6 := by
      simp only [C₂, C₁, C, curvature, convexNumerator, logNumerator, expQuad, one_mul,
        two_mul, show (3 : ℝ) * x = x + x + x by ring, Real.exp_add]
      field_simp [(expTail_den_pos hx₀).ne']
      ring
    rw [he]
    exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
      (logNumerator_pos hx₀)) (pow_pos (expTail_den_pos hx₀) _)).le

theorem C_ratio_antitone {q : ℝ} (hq : 1 ≤ q) :
    AntitoneOn (fun x => C (q * x) / C x) (Ioi 0) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hD (x : ℝ) (hx : 0 < x) :=
    (((C_deriv (mul_pos hq₀ hx)).comp x ((hasDerivAt_id x).const_mul q)).div
      (C_deriv hx) (C_pos hx).ne')
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hD x (by simpa only [interior_Ioi, mem_Ioi] using hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx₀ : 0 < x := by simpa only [interior_Ioi, mem_Ioi] using hx
    have hqx := mul_pos hq₀ hx₀
    change deriv (C ∘ (fun x => q * x) / C) x ≤ 0
    rw [(hD x hx₀).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp only [Function.comp_apply]
    have hOrder := logSlope_antitone hx₀ hqx (le_mul_of_one_le_left hx₀.le hq)
    have hScale : q * logSlope (q * x) ≤ logSlope (q * x) :=
      mul_le_of_one_le_left (logSlope_neg hqx).le hq
    have hProd := mul_le_mul_of_nonneg_right (hScale.trans hOrder) (mul_pos (C_pos hqx) (C_pos hx₀)).le
    unfold logSlope at hProd
    have hL : q * (C₁ (q * x) / C (q * x)) * (C (q * x) * C x) =
        q * C₁ (q * x) * C x := by
      field_simp [(C_pos hqx).ne']
    have hR : C₁ x / C x * (C (q * x) * C x) = C (q * x) * C₁ x := by
      field_simp [(C_pos hx₀).ne']
    rw [hL, hR] at hProd
    nlinarith only [hProd]

end ACS12.BoseShape

end BoseShape

section MiddleCovector

namespace ACS12.GammaMeasure

open CenteredCircle.AllN
open scoped BigOperators

noncomputable def leftTest (p L a z t : ℝ) : ℝ :=
  imagePotential p L t - imagePotential p L (t + 1) -
    a * imageSlope p L t - z * imageSlope p L (t + 1)

noncomputable def rightTest (p L a z t : ℝ) : ℝ :=
  z * imageSlope p L t + a * imageSlope p L (t + 1) -
    imagePotential p L t + imagePotential p L (t + 1)

private theorem leftTest_tail_eq {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t)
    (a z : ℝ) :
    imageTail (leftTest p L a z) L t = imageTail (imagePotential p L) L t -
      imageTail (fun x => imagePotential p L (x + 1)) L t - a * imageTail (imageSlope p L) L t -
      z * imageTail (fun x => imageSlope p L (x + 1)) L t := by
  have hk := imagePotential_samples_summable hp hL ht
  have hk' : Summable (fun j : ℕ => imagePotential p L (t + j * L + 1)) := by
    simpa only [add_right_comm] using imagePotential_samples_summable hp hL (show 0 < t + 1 by positivity)
  have hu := (imageSlope_samples_hasSum hp hL ht).summable
  have hu' : Summable (fun j : ℕ => imageSlope p L (t + j * L + 1)) := by
    simpa only [add_right_comm] using (imageSlope_samples_hasSum hp hL (show 0 < t + 1 by positivity)).summable
  simp only [imageTail, leftTest, (((hk.sub hk').sub (hu.mul_left a)).tsum_sub (hu'.mul_left z)),
    ((hk.sub hk').tsum_sub (hu.mul_left a)), hk.tsum_sub hk', tsum_mul_left]

private theorem rightTest_tail_eq {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t)
    (a z : ℝ) :
    imageTail (rightTest p L a z) L t = z * imageTail (imageSlope p L) L t +
      a * imageTail (fun x => imageSlope p L (x + 1)) L t -
      imageTail (imagePotential p L) L t + imageTail (fun x => imagePotential p L (x + 1)) L t := by
  have hk := imagePotential_samples_summable hp hL ht
  have hk' : Summable (fun j : ℕ => imagePotential p L (t + j * L + 1)) := by
    simpa only [add_right_comm] using imagePotential_samples_summable hp hL (show 0 < t + 1 by positivity)
  have hu := (imageSlope_samples_hasSum hp hL ht).summable
  have hu' : Summable (fun j : ℕ => imageSlope p L (t + j * L + 1)) := by
    simpa only [add_right_comm] using (imageSlope_samples_hasSum hp hL (show 0 < t + 1 by positivity)).summable
  simp only [imageTail, rightTest, (((hu.mul_left z).add (hu'.mul_left a)).sub hk).tsum_add hk',
    ((hu.mul_left z).add (hu'.mul_left a)).tsum_sub hk, (hu.mul_left z).tsum_add (hu'.mul_left a),
    tsum_mul_left]

theorem _root_.ACS12.Configuration.exact_middle_covector {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hp : 0 < p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (a z : ℝ) :
    let S := C.source
    let L := S.period
    let b := S.mass S.neighbor
    S.backwardExterior (leftTest p L a z) S.root + S.forwardExterior (rightTest p L a z) S.neighbor =
      (1 - b) * (imagePotential p L 1 + imageSelf p L) - a * b * imageSlope p L 1 + z * imageSlope p L 1 := by
  let S := C.source
  let L := S.period
  let K := imagePotential p L
  let U := imageSlope p L
  have hL : 0 < L := S.period_pos
  have hNext := S.root_neighbor_next
  have hOne : S.forwardDistance S.root S.neighbor = 1 := by
    rw [S.forwardDistance_eq_sub hNext.1, S.coordinate_root, S.coordinate_neighbor, sub_zero]
  have hk := imagePotential_samples_summable hp hL (S.forwardDistance_pos S.root S.neighbor)
  have hu := (imageSlope_samples_hasSum hp hL (S.forwardDistance_pos S.root S.neighbor)).summable
  have hr₀ := F.chart_radial_images C hp S.root
  have hr₁ := F.chart_radial_images C hp S.neighbor
  have ht₀ := F.chart_torque_images C hp S.root
  have ht₁ := F.chart_torque_images C hp S.neighbor
  rw [S.forwardExterior_edge K hNext.1 hNext.2 hk, hOne] at hr₀
  rw [S.backwardExterior_edge K hNext.1 hNext.2 hk, hOne] at hr₁
  rw [S.forwardExterior_edge U hNext.1 hNext.2 hu, hOne] at ht₀
  rw [S.backwardExterior_edge U hNext.1 hNext.2 hu, hOne] at ht₁
  rw [S.mass_root, one_mul] at hr₀ hr₁ ht₁
  have hLP :
      S.backwardExterior (leftTest p L a z) S.root =
        S.backwardExterior K S.root - S.backwardExterior (fun t => K (t + 1)) S.root -
          a * S.backwardExterior U S.root - z * S.backwardExterior (fun t => U (t + 1)) S.root := by
    unfold AnchoredCircleSource.backwardExterior
    have hpt (k : Fin n) :
        imageTail (leftTest p L a z) S.period (S.forwardDistance k S.root) =
        imageTail K S.period (S.forwardDistance k S.root) -
          imageTail (fun t => K (t + 1)) S.period (S.forwardDistance k S.root) -
          a * imageTail U S.period (S.forwardDistance k S.root) -
          z * imageTail (fun t => U (t + 1)) S.period (S.forwardDistance k S.root) :=
      leftTest_tail_eq hp hL (S.forwardDistance_pos k S.root) a z
    simp only [hpt, mul_sub,
      Finset.sum_sub_distrib, mul_left_comm (S.mass _) a, mul_left_comm (S.mass _) z, Finset.mul_sum]
  have hRG :
      S.forwardExterior (rightTest p L a z) S.neighbor =
        z * S.forwardExterior U S.neighbor + a * S.forwardExterior (fun t => U (t + 1)) S.neighbor -
          S.forwardExterior K S.neighbor + S.forwardExterior (fun t => K (t + 1)) S.neighbor := by
    unfold AnchoredCircleSource.forwardExterior
    have hpt (k : Fin n) :
        imageTail (rightTest p L a z) S.period (S.forwardDistance S.neighbor k) =
        z * imageTail U S.period (S.forwardDistance S.neighbor k) +
          a * imageTail (fun t => U (t + 1)) S.period (S.forwardDistance S.neighbor k) -
          imageTail K S.period (S.forwardDistance S.neighbor k) +
          imageTail (fun t => K (t + 1)) S.period (S.forwardDistance S.neighbor k) :=
      rightTest_tail_eq hp hL (S.forwardDistance_pos S.neighbor k) a z
    simp only [hpt, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_left_comm (S.mass _) a,
      mul_left_comm (S.mass _) z, Finset.mul_sum]
  dsimp only
  rw [hLP, hRG]
  linear_combination hr₀ - hr₁ + a * ht₀ + z * ht₁

end ACS12.GammaMeasure

end MiddleCovector

section BoseMoments

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped BigOperators

noncomputable def powerTail (q : ℝ) (m : ℕ) : ℝ :=
  ∑' j : ℕ, ((m : ℝ) + (j : ℝ)) ^ (-q)

theorem powerTail_summable {q : ℝ} (hq : 1 < q) (m : ℕ) :
    Summable (fun j : ℕ => ((m : ℝ) + (j : ℝ)) ^ (-q)) := by
  have h := (Real.summable_nat_rpow (p := -q)).mpr (by linarith)
  simpa only [Nat.cast_add, add_comm] using (summable_nat_add_iff m).mpr h

theorem powerTail_pos {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) :
    0 < powerTail q m := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  exact (powerTail_summable hq m).tsum_pos
    (fun j => Real.rpow_nonneg (by positivity) _) 0 (Real.rpow_pos_of_pos (by positivity) _)

theorem powerTail_shift {q : ℝ} (hq : 1 < q) (m : ℕ) :
    powerTail q (m + 1) = powerTail q m - (m : ℝ) ^ (-q) := by
  have h := (powerTail_summable hq m).tsum_eq_zero_add
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at h
  have hE : (∑' j : ℕ, ((m : ℝ) + (j + (1 : ℝ))) ^ (-q)) = powerTail q (m + 1) := by
    unfold powerTail
    apply tsum_congr
    intro j
    rw [Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [hE] at h
  change powerTail q m = _ at h
  linarith

/-- The complete Bose moment, including its positive infinite tail. -/
theorem boseMoment_integral {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    (∫ s : ℝ in Ioi 0, s ^ r * (Real.exp (-s * m) / (1 - Real.exp (-s)))) =
      Real.Gamma (r + 1) * powerTail (r + 1) m := by
  let f (j : ℕ) (s : ℝ) := s ^ r * Real.exp (-s * ((m : ℝ) + (j : ℝ)))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < r + 1 := by positivity
  have hj (j : ℕ) : 0 < (m : ℝ) + (j : ℝ) := add_pos_of_pos_of_nonneg hm₀ (Nat.cast_nonneg _)
  have hEq (j : ℕ) :
      (∫ s : ℝ, f j s ∂μ) = Real.Gamma (r + 1) * ((m : ℝ) + (j : ℝ)) ^ (-(r + 1)) := by
    have h := GammaDeficit.gamma_exp_integral ha (hj j)
    rw [show r + 1 - 1 = r by ring] at h
    refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans h
    intro s _
    dsimp [f]
    rw [neg_mul, neg_mul, mul_comm s]
  have hI (j : ℕ) : Integrable (f j) μ :=
    Integrable.of_integral_ne_zero (by rw [hEq]; positivity)
  have hNorm (j : ℕ) : (∫ s : ℝ, ‖f j s‖ ∂μ) = ∫ s : ℝ, f j s ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _) (Real.exp_pos _).le)
  have hSum : Summable (fun j => ∫ s : ℝ, ‖f j s‖ ∂μ) := by
    simp_rw [hNorm, hEq]
    exact (powerTail_summable (by linarith : 1 < r + 1) m).mul_left _
  have h := integral_tsum_of_summable_integral_norm hI hSum
  simp_rw [hEq] at h
  rw [tsum_mul_left] at h
  refine (integral_congr_ae ?_).trans h.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  have hPoint := (exponential_samples_hasSum s (m : ℝ) 1 hs₀ zero_lt_one).mul_left (s ^ r)
  simpa only [f, mul_one, div_eq_mul_inv] using hPoint.tsum_eq.symm

theorem boseMoment_integrable {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    IntegrableOn (fun s : ℝ => s ^ r * (Real.exp (-s * m) / (1 - Real.exp (-s)))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [boseMoment_integral hr hm]
  exact (mul_pos (Real.Gamma_pos_of_pos (by positivity))
    (powerTail_pos (by linarith : 1 < r + 1) hm)).ne'

theorem expMoment_nat_integral (r : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ s : ℝ in Ioi 0, s ^ r * Real.exp (-s * c)) = (r.factorial : ℝ) / c ^ (r + 1) := by
  have h := GammaDeficit.gamma_exp_integral (a := (r : ℝ) + 1) (by positivity) hc
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_neg hc.le,
    ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast, ← div_eq_mul_inv] at h
  simpa only [Real.rpow_natCast, neg_mul, mul_comm c] using h

theorem expMoment_nat_integrable (r : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ r * Real.exp (-s * c)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [expMoment_nat_integral r hc]
  positivity

theorem boseMoment_nat_integral {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    (∫ s : ℝ in Ioi 0, s ^ r * (Real.exp (-s * m) / (1 - Real.exp (-s)))) =
      (r.factorial : ℝ) * powerTail ((r : ℝ) + 1) m := by
  simpa only [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using
    boseMoment_integral (Nat.cast_pos.mpr hr) hm

theorem boseMoment_nat_integrable {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    IntegrableOn (fun s : ℝ => s ^ r * (Real.exp (-s * m) / (1 - Real.exp (-s)))) (Ioi 0) := by
  simpa only [Real.rpow_natCast] using boseMoment_integrable (Nat.cast_pos.mpr hr) hm

end ACS12.GammaMeasure

end BoseMoments

section SpeedMoments

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set

theorem expHeadFactor_eq_add_expTail {x : ℝ} (hx : 0 < x) :
    expHeadFactor x = x + expTailFactor x := by
  rw [BoseShape.expTail_eq_decay hx, expHeadFactor]
  field_simp [(expHead_den_pos hx).ne']
  ring

end ACS12.GammaMeasure

end SpeedMoments

section GammaDeficitMass

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology
open GammaDeficit (lineDensity signedDensity signedDensity_exp_integrable signedDensity_exp_integral)

theorem signedDensity_pos {p L s : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2) (hL : 0 < L) (hs : 0 < s) :
    0 < signedDensity p L s := sub_pos.mpr (imageDensity_lt_lineDensity hp hp₂ hL hs)

theorem signedDensity_total {p L : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2) (hL : 0 < L) :
    IntegrableOn (signedDensity p L) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, signedDensity p L s) = imageSelf p L := by
  let e := signedDensity p L
  let μ := volume.restrict (Ioi (0 : ℝ))
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  let f (n : ℕ) (s : ℝ) := e s * Real.exp (-s * t n)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htPos : Tendsto t atTop (𝓝[>] 0) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨htlim, tendsto_principal.mpr (Eventually.of_forall ht)⟩
  have heM : Measurable e := by
    unfold e signedDensity lineDensity
    exact (by fun_prop : Measurable (fun s : ℝ => s ^ (p - 1) / Real.Gamma p)).sub
      (continuous_imageDensity hp₀ hL).measurable
  have he₀ : ∀ᵐ s ∂μ, 0 ≤ e s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (signedDensity_pos hp hp₂ hL hs).le
  have hfI (n : ℕ) : Integrable (f n) μ := signedDensity_exp_integrable hp₀ hL (ht n)
  have hf₀ (n : ℕ) : ∀ᵐ s ∂μ, 0 ≤ f n s := by
    filter_upwards [he₀] with s hs
    exact mul_nonneg hs (Real.exp_pos _).le
  have hfLim : Tendsto (fun n => ∫ s : ℝ, f n s ∂μ) atTop (𝓝 (imageSelf p L)) := by
    simp only [f, e, μ, signedDensity_exp_integral hp₀ hL (ht _)]
    exact (tendsto_line_sub_imagePotential_of_lt_two hp₀ hp₂ hL).comp htPos
  let F (n : ℕ) (s : ℝ) := ENNReal.ofReal (f n s)
  have hEq (n : ℕ) : (∫⁻ s : ℝ, F n s ∂μ) = ENNReal.ofReal (∫ s : ℝ, f n s ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hfI n) (hf₀ n)).symm
  have hM : ∀ᵐ s ∂μ, Monotone (fun n => F n s) := by
    filter_upwards [he₀, ae_restrict_mem measurableSet_Ioi] with s he hs
    have hs₀ : 0 < s := hs
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ he
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs₀.le)
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add (Nat.cast_le.mpr hnm) le_rfl
  have hPoint : ∀ᵐ s ∂μ, Tendsto (fun n => F n s) atTop (𝓝 (ENNReal.ofReal (e s))) := by
    apply Eventually.of_forall
    intro s
    have hc : Continuous (fun x : ℝ => ENNReal.ofReal (e s * Real.exp (-s * x))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa only [F, f, mul_zero, Real.exp_zero, mul_one, Function.comp_def] using hc.continuousAt.tendsto.comp htlim
  have hLim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hfI n).aemeasurable.ennreal_ofReal) hM hPoint
  have hL' : Tendsto (fun n => ∫⁻ s : ℝ, F n s ∂μ) atTop (𝓝 (ENNReal.ofReal (imageSelf p L))) := by
    simp_rw [hEq]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hfLim
  have hE := tendsto_nhds_unique hLim hL'
  have heI : Integrable e μ := by
    refine ⟨heM.aestronglyMeasurable, (hasFiniteIntegral_iff_norm e).mpr ?_⟩
    have hN : (∫⁻ s : ℝ, ENNReal.ofReal ‖e s‖ ∂μ) =
        ∫⁻ s : ℝ, ENNReal.ofReal (e s) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [he₀] with s hs
      rw [Real.norm_of_nonneg hs]
    rw [hN, hE]
    exact ENNReal.ofReal_lt_top
  refine ⟨heI, ?_⟩
  change (∫ s : ℝ, e s ∂μ) = imageSelf p L
  rw [integral_eq_lintegral_of_nonneg_ae he₀ heI.aestronglyMeasurable, hE,
    ENNReal.toReal_ofReal (imageSelf_pos hp₀ hL).le]

end ACS12.GammaMeasure

end GammaDeficitMass

section SpeedComparison

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity)

theorem lawDensity_linear_envelope {p L θ : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ B ≥ 0, ∀ s > 0, |lawDensity p L θ s| ≤ B * (1 + s) := by
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨D, hD, hBound⟩ := imageDensity_linear_bound hp₀ hp₂ hL
  let A := (Real.Gamma p)⁻¹
  have hA : 0 < A := inv_pos.mpr (Real.Gamma_pos_of_pos hp₀)
  refine ⟨A + D, by positivity, ?_⟩
  intro s hs
  have hPow : s ^ (p - 1) ≤ 1 + s := by
    rcases le_total s 1 with h | h
    · exact (show s ^ (p - 1) ≤ 1 by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hs.le h (sub_nonneg.mpr hp)).trans
          (le_add_of_nonneg_right hs.le)
    · exact (show s ^ (p - 1) ≤ s by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h (by linarith : p - 1 ≤ 1)).trans
          (le_add_of_nonneg_left zero_le_one)
  have hRef : lineDensity p s ≤ A * (1 + s) := by
    unfold lineDensity
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left hPow hA.le
  have hw : imageDensity p L s ≤ D * (1 + s) := (hBound s hs).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD)
  rw [abs_of_pos (lawDensity_pos hp₀ hL hθ hs), lawDensity]
  calc
    _ ≤ (1 - θ) * (A * (1 + s)) + θ * (D * (1 + s)) :=
      add_le_add (mul_le_mul_of_nonneg_left hRef (sub_nonneg.mpr hθ.2))
        (mul_le_mul_of_nonneg_left hw hθ.1)
    _ ≤ A * (1 + s) + D * (1 + s) :=
      add_le_add (mul_le_of_le_one_left (by positivity) (by linarith [hθ.1]))
        (mul_le_of_le_one_left (by positivity) hθ.2)
    _ = _ := by ring

theorem lawDensity_measurable {p L θ : ℝ} (hp : 0 < p) (hL : 0 < L) :
    Measurable (lawDensity p L θ) := by
  unfold lawDensity
  have hρ : Measurable (lineDensity p) := by unfold lineDensity; fun_prop
  exact (hρ.const_mul _).add ((continuous_imageDensity hp hL).measurable.const_mul _)

end ACS12.GammaMeasure

end SpeedComparison

section SignedSampling

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

noncomputable def signedLaplace (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t)

private theorem inverse_expHead_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have hd := expHead_den_pos hx
  have hd' := expTail_den_pos hx
  have h := Real.add_one_le_exp x
  have hEq : (1 - Real.exp (-x))⁻¹ = 1 + (Real.exp x - 1)⁻¹ := by
    have he : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hd.ne', hd'.ne']
    linear_combination he
  rw [hEq]
  exact add_le_add le_rfl (inv_anti₀ hx (by linarith))

private theorem signedTail_majorant {g : ℝ → ℝ} {B t q : ℝ} (hg : Measurable g)
    (hB : ∀ s > 0, |g s| ≤ B * s ^ 2) (ht : 0 ≤ t) (hq : 0 < q) :
    IntegrableOn (fun s : ℝ => |g s| *
      (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) (Ioi 0) := by
  have htq := add_pos_of_nonneg_of_pos ht hq
  have hI := ((expMoment_nat_integrable 2 htq).add
    ((expMoment_nat_integrable 1 htq).const_mul q⁻¹)).const_mul B
  have hM : Measurable (fun s : ℝ => Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q))) := by fun_prop
  have hG : Measurable (fun s => |g s|) := by simpa only [Real.norm_eq_abs] using hg.norm
  apply hI.mono' (hG.mul hM).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  have hP : 0 ≤ Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)) :=
    (div_pos (Real.exp_pos _) (by simpa only [neg_mul] using expHead_den_pos (mul_pos hs hq))).le
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hP)]
  calc
    _ ≤ (B * s ^ 2) * (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q))) :=
      mul_le_mul_of_nonneg_right (hB s hs) hP
    _ ≤ (B * s ^ 2) * (Real.exp (-s * (t + q)) * (1 + (s * q)⁻¹)) := by
      rw [div_eq_mul_inv]
      have hInv : (1 - Real.exp (-s * q))⁻¹ ≤ 1 + (s * q)⁻¹ := by
        simpa only [neg_mul] using inverse_expHead_le (mul_pos hs hq)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv
        (Real.exp_pos _).le) ((abs_nonneg _).trans (hB s hs))
    _ = _ := by
      dsimp only [Pi.add_apply, pow_one]
      field_simp [hs.ne', hq.ne']

theorem signedTail_majorant_linearQuadratic {g : ℝ → ℝ} {B t q : ℝ} (hg : Measurable g)
    (hB : ∀ s > 0, |g s| ≤ B * (s + s ^ 2)) (ht : 0 ≤ t) (hq : 0 < q) :
    IntegrableOn (fun s : ℝ => |g s| *
      (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) (Ioi 0) := by
  have htq := add_pos_of_nonneg_of_pos ht hq
  have hI := (((expMoment_nat_integrable 2 htq).add
    ((expMoment_nat_integrable 1 htq).const_mul (1 + q⁻¹))).add
    ((expMoment_nat_integrable 0 htq).const_mul q⁻¹)).const_mul B
  have hM : Measurable (fun s : ℝ => Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q))) := by fun_prop
  have hG : Measurable (fun s => |g s|) := by simpa only [Real.norm_eq_abs] using hg.norm
  apply hI.mono' (hG.mul hM).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  have hP : 0 ≤ Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)) :=
    (div_pos (Real.exp_pos _) (by simpa only [neg_mul] using expHead_den_pos (mul_pos hs hq))).le
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hP)]
  calc
    _ ≤ (B * (s + s ^ 2)) * (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q))) :=
      mul_le_mul_of_nonneg_right (hB s hs) hP
    _ ≤ (B * (s + s ^ 2)) * (Real.exp (-s * (t + q)) * (1 + (s * q)⁻¹)) := by
      rw [div_eq_mul_inv]
      have hInv : (1 - Real.exp (-s * q))⁻¹ ≤ 1 + (s * q)⁻¹ := by
        simpa only [neg_mul] using inverse_expHead_le (mul_pos hs hq)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (Real.exp_pos _).le)
        ((abs_nonneg _).trans (hB s hs))
    _ = _ := by
      dsimp only [Pi.add_apply, pow_zero, pow_one, one_mul]
      field_simp [hs.ne', hq.ne']; ring

theorem hasSum_signedTail_of_majorant {g : ℝ → ℝ} {t q : ℝ} (hg : Measurable g)
    (hq : 0 < q) (hMajorant : IntegrableOn (fun s : ℝ => |g s| *
      (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) (Ioi 0)) :
    HasSum (fun j : ℕ => signedLaplace g (t + q + (j : ℝ) * q))
      (∫ s : ℝ in Ioi 0, g s *
        (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) := by
  let f (j : ℕ) (s : ℝ) := g s * Real.exp (-s * (t + q + (j : ℝ) * q))
  let G (s : ℝ) := g s * (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))
  let M (s : ℝ) := |g s| * (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))
  have hpoint : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), HasSum (fun j => f j s) (G s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [f, G, div_eq_mul_inv] using (exponential_samples_hasSum s (t + q) q hs hq).mul_left (g s)
  have hnorm : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), HasSum (fun j => ‖f j s‖) (M s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h (j : ℕ) : ‖f j s‖ = |g s| * Real.exp (-s * (t + q + (j : ℝ) * q)) := by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp only [h, M, div_eq_mul_inv]
    exact (exponential_samples_hasSum s (t + q) q hs hq).mul_left |g s|
  change HasSum (fun j => ∫ s : ℝ in Ioi 0, f j s) (∫ s : ℝ in Ioi 0, G s)
  refine hasSum_integral_of_dominated_convergence (fun j s => ‖f j s‖) (fun j => ?_)
    (fun _ => Eventually.of_forall fun _ => le_rfl) (hnorm.mono fun _ hs => hs.summable) ?_ hpoint
  · exact (hg.mul (by fun_prop)).aestronglyMeasurable
  · exact hMajorant.congr (hnorm.mono fun _ hs => hs.tsum_eq.symm)

theorem hasSum_signedTail {g : ℝ → ℝ} {B t q : ℝ} (hg : Measurable g)
    (hB : ∀ s > 0, |g s| ≤ B * s ^ 2) (ht : 0 ≤ t) (hq : 0 < q) :
    HasSum (fun j : ℕ => signedLaplace g (t + q + (j : ℝ) * q))
      (∫ s : ℝ in Ioi 0, g s *
        (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) :=
  hasSum_signedTail_of_majorant hg hq (signedTail_majorant hg hB ht hq)

theorem signedTail_sampling_of_majorant {g : ℝ → ℝ} {t q : ℝ} (hg : Measurable g)
    (hq : 0 < q) (hMajorant : IntegrableOn (fun s : ℝ => |g s| *
      (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) (Ioi 0)) :
    IntegrableOn (fun s => g s * Real.exp (-s * t) * scaledExpTail s q) (Ioi 0) ∧
      samplingTail (signedLaplace g) t q =
        ∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * scaledExpTail s q := by
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      q * (g s * (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) =
        g s * Real.exp (-s * t) * scaledExpTail s q := by
    have hs₀ : 0 < s := hs
    have he : Real.exp (s * q) * Real.exp (-s * q) = 1 := by
      rw [← Real.exp_add, show s * q + -s * q = 0 by ring, Real.exp_zero]
    have hD : 0 < 1 - Real.exp (-s * q) := by
      simpa only [neg_mul] using expHead_den_pos (mul_pos hs₀ hq)
    have hEqβ : scaledExpTail s q = q * Real.exp (-s * q) / (1 - Real.exp (-s * q)) := by
      unfold scaledExpTail
      apply (div_eq_div_iff (expTail_den_pos (mul_pos hs₀ hq)).ne' hD.ne').mpr
      calc
        q * (1 - Real.exp (-s * q)) = q * (Real.exp (s * q) * Real.exp (-s * q) -
            Real.exp (-s * q)) := by rw [he]
        _ = _ := by ring
    rw [hEqβ, show -s * (t + q) = -s * t + -s * q by ring, Real.exp_add]
    ring
  refine ⟨?_, ?_⟩
  · have hM : Measurable (fun s : ℝ => g s *
        (Real.exp (-s * (t + q)) / (1 - Real.exp (-s * q)))) :=
      hg.mul (by fun_prop)
    have hI := hMajorant.mono' hM.aestronglyMeasurable ?_
    · apply (hI.const_mul q).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hEq s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hDen : 0 < 1 - Real.exp (-s * q) := by
        simpa only [neg_mul] using expHead_den_pos (mul_pos (mem_Ioi.mp hs) hq)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (div_pos (Real.exp_pos _) hDen).le]
  · rw [samplingTail_eq_shift, samplingHead, (hasSum_signedTail_of_majorant hg hq hMajorant).tsum_eq,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hEq

theorem signedTail_sampling {g : ℝ → ℝ} {B t q : ℝ} (hg : Measurable g)
    (hB : ∀ s > 0, |g s| ≤ B * s ^ 2) (ht : 0 ≤ t) (hq : 0 < q) :
    IntegrableOn (fun s => g s * Real.exp (-s * t) * scaledExpTail s q) (Ioi 0) ∧
      samplingTail (signedLaplace g) t q =
        ∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * scaledExpTail s q :=
  signedTail_sampling_of_majorant hg hq (signedTail_majorant hg hB ht hq)

theorem scaledExpTail_derivative {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    HasDerivAt (scaledExpTail s) (-BoseShape.C (s * q)) q := by
  have h := (((BoseShape.expTail_derivative (mul_pos hs hq)).comp q
    ((hasDerivAt_id q).const_mul s)).div_const s)
  convert h using 1
  · funext x
    rw [scaledExpTail_eq_factor hs]
    rfl
  · field_simp [hs.ne']

theorem signedTail_derivative {g : ℝ → ℝ} {B t q : ℝ} (hg : Measurable g)
    (hB : ∀ s > 0, |g s| ≤ B * s ^ 2) (ht : 0 ≤ t) (hq : 0 < q) :
    HasDerivAt (samplingTail (signedLaplace g) t)
      (-(∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * BoseShape.C (s * q))) q := by
  let c := q / 2
  let d := 2 * q
  have hc : 0 < c := by dsimp [c]; positivity
  have hcq : c < q := by dsimp [c]; linarith
  have hqd : q < d := by dsimp [d]; linarith
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f (r s : ℝ) := g s * Real.exp (-s * t) * scaledExpTail s r
  let f' (r s : ℝ) := -(g s * Real.exp (-s * t) * BoseShape.C (s * r))
  let K := B * BoseShape.decayConstant * (d + 1)
  let F (s : ℝ) := K * (s ^ 3 * Real.exp (-s * c) + s ^ 2 * Real.exp (-s * c))
  have hfm : ∀ᶠ r in 𝓝 q, AEStronglyMeasurable (f r) μ := by
    exact Eventually.of_forall fun r => ((hg.mul (by fun_prop)).mul
      (show Measurable (fun s => scaledExpTail s r) by unfold scaledExpTail; fun_prop)).aestronglyMeasurable
  have hf'm : AEStronglyMeasurable (f' q) μ := by
    apply Measurable.aestronglyMeasurable
    exact ((hg.mul (by fun_prop)).mul (by unfold BoseShape.C; fun_prop)).neg
  have hF : Integrable F μ := ((expMoment_nat_integrable 3 hc).add
    (expMoment_nat_integrable 2 hc)).const_mul K
  have hDom : ∀ᵐ s : ℝ ∂μ, ∀ r ∈ Ioo c d, ‖f' r s‖ ≤ F s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro r hr
    have hs₀ : 0 < s := hs
    have hr₀ := hc.trans hr.1
    have hE : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hD : 0 ≤ BoseShape.decayConstant := BoseShape.decayConstant_pos.le
    have hW : 0 ≤ B * s ^ 2 := (abs_nonneg _).trans (hB s hs₀)
    have hExp : Real.exp (-(s * r)) ≤ Real.exp (-s * c) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hr.1.le hs₀.le)
    have hArg : s * r + 1 ≤ (d + 1) * (s + 1) := by
      have h := mul_le_mul_of_nonneg_left hr.2.le hs₀.le
      nlinarith only [h, hd, hs₀]
    have hC := BoseShape.C_le_decay (mul_pos hs₀ hr₀)
    simp only [f', Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos (-s * t)),
      abs_of_pos (BoseShape.C_pos (mul_pos hs₀ hr₀))]
    calc
      _ ≤ B * s ^ 2 * BoseShape.C (s * r) :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hE).trans (hB s hs₀))
          (BoseShape.C_pos (mul_pos hs₀ hr₀)).le
      _ ≤ B * s ^ 2 * (BoseShape.decayConstant * (s * r + 1) * Real.exp (-(s * r))) :=
        mul_le_mul_of_nonneg_left hC hW
      _ ≤ B * s ^ 2 * (BoseShape.decayConstant * ((d + 1) * (s + 1)) * Real.exp (-s * c)) := by
        apply mul_le_mul_of_nonneg_left _ hW
        exact mul_le_mul (mul_le_mul_of_nonneg_left hArg hD) hExp (Real.exp_pos _).le (by positivity)
      _ = _ := by dsimp only [F, K]; ring
  have hDeriv : ∀ᵐ s : ℝ ∂μ, ∀ r ∈ Ioo c d, HasDerivAt (fun r => f r s) (f' r s) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro r hr
    convert (scaledExpTail_derivative (mem_Ioi.mp hs) (hc.trans hr.1)).const_mul
      (g s * Real.exp (-s * t)) using 1
    dsimp only [f']
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (Ioo_mem_nhds hcq hqd) hfm (signedTail_sampling hg hB ht hq).1 hf'm hDom hF hDeriv
  have hEq : (fun r => ∫ s : ℝ, f r s ∂μ) =ᶠ[𝓝 q] samplingTail (signedLaplace g) t := by
    filter_upwards [Ioi_mem_nhds hq] with r hr
    exact (signedTail_sampling hg hB ht hr).2.symm
  simpa only [f', integral_neg, μ] using h.2.congr_of_eventuallyEq hEq.symm

end ACS12.GammaMeasure

end SignedSampling

section LawPeano

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter

noncomputable def lawMoment (p L θ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, lawDensity p L θ s * s ^ j * Real.exp (-s * t)

theorem lawMoment_integrable {p L θ t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (j : ℕ) :
    IntegrableOn (fun s => lawDensity p L θ s * s ^ j * Real.exp (-s * t)) (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := lawDensity_linear_envelope hp hp₂ hL hθ
  have hI := ((expMoment_nat_integrable j ht).add (expMoment_nat_integrable (j + 1) ht)).const_mul B
  have hM := lawDensity_measurable (zero_lt_one.trans_le hp) hL (θ := θ)
  refine hI.mono' ((hM.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs₀.le _),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ B * (1 + s) * s ^ j * Real.exp (-s * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB s hs₀)
        (pow_nonneg hs₀.le _)) (Real.exp_pos _).le
    _ = _ := by simp only [Pi.add_apply, pow_succ]; ring

theorem lawMoment_pos {p L θ t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (j : ℕ) :
    0 < lawMoment p L θ j t := by
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  have h := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ))) (integrable_zero ℝ ℝ _)
    (lawMoment_integrable hp hp₂ hL hθ ht j) ?_
  · simpa only [lawMoment, Pi.zero_apply, integral_zero] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    exact mul_pos (mul_pos (lawDensity_pos (zero_lt_one.trans_le hp) hL hθ hs) (pow_pos hs _))
      (Real.exp_pos _)

@[simp] theorem lawMoment_one_radial (p L t : ℝ) :
    lawMoment p L 1 0 t = imagePotential p L t := by
  simp only [lawMoment, lawDensity, sub_self, zero_mul, one_mul, zero_add, pow_zero,
    mul_one, imagePotential]

@[simp] theorem lawMoment_one_slope (p L t : ℝ) :
    lawMoment p L 1 1 t = imageSlope p L t := by
  simp only [lawMoment, lawDensity, sub_self, zero_mul, one_mul, zero_add, pow_one, imageSlope]

noncomputable def lawPeanoDensity (p L θ h : ℝ) (kind : CircleKernelKind) (s : ℝ) : ℝ :=
  lawDensity p L θ s * densityPolynomial kind (h * s)

noncomputable def lawPeanoKernel (p L θ h : ℝ) (kind : CircleKernelKind) : ℝ → ℝ :=
  signedLaplace (lawPeanoDensity p L θ h kind)

@[simp] theorem lawPeanoKernel_one (p L h : ℝ) (kind : CircleKernelKind) :
    lawPeanoKernel p L 1 h kind = peanoKernel p L h kind := by
  funext t
  simp only [lawPeanoKernel, signedLaplace, lawPeanoDensity, lawDensity, sub_self,
    zero_mul, one_mul, zero_add, peanoKernel, peanoDensity]

theorem lawPeanoDensity_pos {p L θ h s : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hs : 0 < s) (kind : CircleKernelKind) :
    0 < lawPeanoDensity p L θ h kind s := mul_pos (lawDensity_pos hp hL hθ hs)
      (densityPolynomial_pos kind (mul_pos hh hs))

theorem lawPeanoDensity_measurable {p L θ h : ℝ} (hp : 0 < p) (hL : 0 < L) (kind : CircleKernelKind) :
    Measurable (lawPeanoDensity p L θ h kind) :=
  (lawDensity_measurable hp hL).mul ((continuous_densityPolynomial kind).measurable.comp
    (measurable_id.const_mul h))

private theorem densityPolynomial_le_linear {x : ℝ} (hx : 0 < x) (kind : CircleKernelKind) :
    densityPolynomial kind x ≤ x := by
  have h : polyB x ≤ x := by
    unfold polyB
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)]
  cases kind
  · exact (polyA_lt_polyB hx).le.trans h
  · exact h

theorem lawPeanoDensity_quadratic_bound {p L θ h : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (kind : CircleKernelKind) :
    ∃ B ≥ 0, ∀ s > 0, |lawPeanoDensity p L θ h kind s| ≤ B * s ^ 2 := by
  obtain ⟨B, hB, hBound⟩ := lawDensity_linear_envelope hp hp₂ hL hθ
  refine ⟨B * (h ^ 2 + 2 * h), by positivity, ?_⟩
  intro s hs
  have hhs := mul_pos hh hs
  have hp₀ := zero_lt_one.trans_le hp
  have hW : lawDensity p L θ s ≤ B * (1 + s) := by
    simpa only [abs_of_pos (lawDensity_pos hp₀ hL hθ hs)] using hBound s hs
  have hD := (densityPolynomial_pos kind hhs).le
  rw [abs_of_pos (lawPeanoDensity_pos hp₀ hL hθ hh hs kind), lawPeanoDensity]
  rcases le_total s 1 with hs₁ | hs₁
  · have hWB : lawDensity p L θ s ≤ B * 2 :=
      hW.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
    calc
      _ ≤ B * 2 * ((h * s) ^ 2 / 2) :=
        mul_le_mul hWB (densityPolynomial_lt_quadratic kind hhs).le hD (by positivity)
      _ = B * h ^ 2 * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg zero_le_two hh.le)) hB) (sq_nonneg s)
  · have hWB : lawDensity p L θ s ≤ B * (2 * s) :=
      hW.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
    calc
      _ ≤ B * (2 * s) * (h * s) :=
        mul_le_mul hWB (densityPolynomial_le_linear hhs kind) hD (by positivity)
      _ = B * (2 * h) * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg h)) hB) (sq_nonneg s)

theorem lawPeanoKernel_integrable {p L θ h t : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (ht : 0 < t)
    (kind : CircleKernelKind) :
    IntegrableOn (fun s => lawPeanoDensity p L θ h kind s * Real.exp (-s * t)) (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := lawPeanoDensity_quadratic_bound hp hp₂ hL hθ hh kind
  exact integrable_weighted_exponential_of_abs_bound _ B t 2
    (lawPeanoDensity_measurable (zero_lt_one.trans_le hp) hL kind) hB ht

theorem lawPeanoTail_sampling {p L θ h t q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (ht : 0 ≤ t) (hq : 0 < q)
    (kind : CircleKernelKind) :
    IntegrableOn (fun s => lawPeanoDensity p L θ h kind s * Real.exp (-s * t) * scaledExpTail s q) (Ioi 0) ∧
      samplingTail (lawPeanoKernel p L θ h kind) t q =
        ∫ s : ℝ in Ioi 0, lawPeanoDensity p L θ h kind s * Real.exp (-s * t) * scaledExpTail s q := by
  obtain ⟨B, _, hB⟩ := lawPeanoDensity_quadratic_bound hp hp₂ hL hθ hh kind
  exact signedTail_sampling (lawPeanoDensity_measurable (zero_lt_one.trans_le hp) hL kind) hB ht hq

theorem lawPeanoTail_derivative {p L θ h t q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (ht : 0 ≤ t) (hq : 0 < q)
    (kind : CircleKernelKind) :
    HasDerivAt (samplingTail (lawPeanoKernel p L θ h kind) t)
      (-(∫ s : ℝ in Ioi 0, lawPeanoDensity p L θ h kind s *
        Real.exp (-s * t) * BoseShape.C (s * q))) q := by
  obtain ⟨B, _, hB⟩ := lawPeanoDensity_quadratic_bound hp hp₂ hL hθ hh kind
  exact signedTail_derivative (lawPeanoDensity_measurable (zero_lt_one.trans_le hp) hL kind) hB ht hq

end ACS12.GammaMeasure

end LawPeano

section FourthRoot

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter

theorem lawSelf_nonneg {p L θ : ℝ} (hp : 0 < p) (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    0 ≤ lawSelf p L θ := mul_nonneg hθ.1 (imageSelf_pos hp hL).le

theorem scaledExpTail_strictAnti {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (scaledExpTail s) (Ioi 0) := by
  intro r hr q hq hrq
  rw [scaledExpTail_eq_factor hs, scaledExpTail_eq_factor hs]
  exact div_lt_div_of_pos_right (strictAntiOn_expTailFactor
    (mul_pos hs hr) (mul_pos hs hq) (mul_lt_mul_of_pos_left hrq hs)) hs

theorem scaledExpTail_bridge {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Real.exp (-s * q) * (q + scaledExpTail s q) = scaledExpTail s q := by
  have hE : Real.exp (s * q) * Real.exp (-s * q) = 1 := by
    rw [← Real.exp_add, show s * q + -s * q = 0 by ring, Real.exp_zero]
  unfold scaledExpTail
  let D := Real.exp (s * q) - 1
  have hD : D ≠ 0 := (expTail_den_pos (mul_pos hs hq)).ne'
  have hQ : q + q / D = q * Real.exp (s * q) / D := by
    calc
      q + q / D = (q * D + q) / D := by rw [add_div, mul_div_cancel_right₀ _ hD]
      _ = q * Real.exp (s * q) / D := by congr 1; dsimp [D]; ring
  change Real.exp (-s * q) * (q + q / D) = q / D
  rw [hQ, ← mul_div_assoc]
  have h : Real.exp (-s * q) * (q * Real.exp (s * q)) = q := by
    calc
      _ = q * (Real.exp (s * q) * Real.exp (-s * q)) := by ring
      _ = _ := by rw [hE, mul_one]
  rw [h]

end ACS12.GammaMeasure

end FourthRoot

section FourthDensity

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter

theorem expHeadFactor_eq_scaledExpTail {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    expHeadFactor (r * s) = s * (r + scaledExpTail s r) := by
  rw [expHeadFactor_eq_add_expTail (mul_pos hr hs), scaledExpTail_eq_factor hs, mul_comm r s]
  field_simp [hs.ne']

end ACS12.GammaMeasure

end FourthDensity

section LawPeanoHead

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

theorem lawPeanoHead_sampling {p L θ h t q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (ht : 0 < t) (hq : 0 < q)
    (kind : CircleKernelKind) :
    let g := lawPeanoDensity p L θ h kind
    IntegrableOn (fun s => g s * Real.exp (-s * t) * (q + scaledExpTail s q)) (Ioi 0) ∧
      samplingHead (lawPeanoKernel p L θ h kind) t q =
        ∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * (q + scaledExpTail s q) := by
  let g := lawPeanoDensity p L θ h kind
  let K := lawPeanoKernel p L θ h kind
  obtain ⟨B, _, hB⟩ := lawPeanoDensity_quadratic_bound hp hp₂ hL hθ hh kind
  obtain ⟨hTail, hTE⟩ := lawPeanoTail_sampling hp hp₂ hL hθ hh ht.le hq kind
  have hH := lawPeanoKernel_integrable hp hp₂ hL hθ hh ht kind
  have hSum : Summable (fun j : ℕ => K (t + j * q)) := by
    have hs := (hasSum_signedTail (t := t) (q := q)
      (lawPeanoDensity_measurable (θ := θ) (h := h) (zero_lt_one.trans_le hp) hL kind)
      hB ht.le hq).summable
    apply (summable_nat_add_iff 1).mp
    refine hs.congr fun j => ?_
    push_cast
    exact congrArg K (by ring)
  have hEq (s : ℝ) : q * (g s * Real.exp (-s * t)) +
      g s * Real.exp (-s * t) * scaledExpTail s q =
        g s * Real.exp (-s * t) * (q + scaledExpTail s q) := by ring
  constructor
  · exact ((hH.const_mul q).add hTail).congr (Eventually.of_forall hEq)
  · change samplingHead K t q = _
    rw [samplingHead_split K t q hSum, show samplingTail K t q = _ from hTE]
    change q * (∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t)) +
      (∫ s : ℝ in Ioi 0, g s * Real.exp (-s * t) * scaledExpTail s q) = _
    rw [← integral_const_mul, ← integral_add (hH.const_mul q) hTail]
    exact integral_congr_ae (Eventually.of_forall hEq)

theorem lawPeanoHead_mono_step {p L θ h t q₁ q₂ : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (ht : 0 < t)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hqq : q₁ ≤ q₂) (kind : CircleKernelKind) :
    samplingHead (lawPeanoKernel p L θ h kind) t q₁ ≤
      samplingHead (lawPeanoKernel p L θ h kind) t q₂ := by
  obtain ⟨h1, h1E⟩ := lawPeanoHead_sampling hp hp₂ hL hθ hh ht hq₁ kind
  obtain ⟨h2, h2E⟩ := lawPeanoHead_sampling hp hp₂ hL hθ hh ht hq₂ kind
  rw [h1E, h2E]
  apply integral_mono_ae h1 h2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  apply mul_le_mul_of_nonneg_left _ (mul_pos (lawPeanoDensity_pos (zero_lt_one.trans_le hp)
    hL hθ hh hs₀ kind) (Real.exp_pos _)).le
  apply le_of_mul_le_mul_left ?_ hs₀
  rw [← expHeadFactor_eq_scaledExpTail hs₀ hq₁, ← expHeadFactor_eq_scaledExpTail hs₀ hq₂]
  exact strictMonoOn_expHeadFactor.monotoneOn (mul_pos hq₁ hs₀) (mul_pos hq₂ hs₀)
    (mul_le_mul_of_nonneg_right hqq hs₀.le)

private theorem expHead_gt_two_E {x : ℝ} (hx : 0 < x) : 2 * BoseShape.E x < expHeadFactor x := by
  have hD : HasDerivAt expHeadFactor (BoseShape.E x) x := by
    apply ((hasDerivAt_id x).add (BoseShape.expTail_derivative hx)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact expHeadFactor_eq_add_expTail ht
  have he : BoseShape.E x = (1 - Real.exp (-x) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 :=
    hD.deriv.symm.trans (hasDerivAt_expHeadFactor hx).deriv
  have hE : expHeadFactor x - 2 * BoseShape.E x =
      (x - 2 + (x + 2) * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 := by
    rw [he, expHeadFactor]
    field_simp [(expHead_den_pos hx).ne']
    ring
  apply sub_pos.mp
  rw [hE]
  have h := (lt_div_iff₀ (expHead_den_pos hx)).mp (BoseShape.expHeadFactor_gt_one_add_half hx)
  exact div_pos (by linarith only [h]) (sq_pos_of_pos (expHead_den_pos hx))

private theorem completeHeadExp_strictAnti {s v q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    StrictAntiOn (fun t => Real.exp (-s * (v + t)) * (q + 2 * t + scaledExpTail s (q + 2 * t)))
      (Ici 0) := by
  let f (t : ℝ) := Real.exp (-s * (v + t)) * (q + 2 * t + scaledExpTail s (q + 2 * t))
  have hD (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f
        (Real.exp (-s * (v + t)) *
          (2 * BoseShape.E (s * (q + 2 * t)) - expHeadFactor ((q + 2 * t) * s))) t := by
    have hQ : HasDerivAt (fun x : ℝ => q + 2 * x) 2 t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add q
    have hQ₀ : 0 < q + 2 * t := add_pos_of_pos_of_nonneg hq (mul_nonneg zero_le_two ht)
    have hR := (scaledExpTail_derivative hs hQ₀).comp t hQ
    have hV : HasDerivAt (fun x : ℝ => v + x) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).const_add v
    have hE := (hV.const_mul (-s)).exp
    refine (hE.mul (hQ.add hR)).congr_deriv ?_
    simp only [expHeadFactor_eq_scaledExpTail hs hQ₀, BoseShape.E, Pi.add_apply, Function.comp_apply, mul_one]
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht₀ : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    rw [(hD t ht₀.le).deriv]
    have h := expHead_gt_two_E (mul_pos (add_pos_of_pos_of_nonneg hq
      (mul_nonneg zero_le_two ht₀.le)) hs)
    rw [mul_comm (q + 2 * t) s] at h ⊢
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr h)

theorem lawPeanoHead_advance_lt {p L θ h v q d : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h)
    (hv : 0 < v) (hq : 0 < q) (hd : 0 < d) (kind : CircleKernelKind) :
    samplingHead (lawPeanoKernel p L θ h kind) (v + d) (q + 2 * d) <
      samplingHead (lawPeanoKernel p L θ h kind) v q := by
  have hq' := add_pos hq (mul_pos two_pos hd)
  obtain ⟨h1, h1E⟩ := lawPeanoHead_sampling hp hp₂ hL hθ hh hv hq kind
  obtain ⟨h2, h2E⟩ := lawPeanoHead_sampling hp hp₂ hL hθ hh (add_pos hv hd) hq' kind
  rw [h1E, h2E]
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  apply integral_strict_of_ae_lt _ h2 h1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := completeHeadExp_strictAnti (v := v) (mem_Ioi.mp hs) hq
    (mem_Ici.mpr (le_refl (0 : ℝ))) (show d ∈ Ici 0 from hd.le) hd
  simp only [add_zero, mul_zero] at h
  have hG := mul_lt_mul_of_pos_left h (lawPeanoDensity_pos (zero_lt_one.trans_le hp) hL hθ hh hs kind)
  simpa only [mul_assoc] using hG

end ACS12.GammaMeasure

end LawPeanoHead

section AdjacentLaw

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

noncomputable def adjacentSourceLaw (p L θ u v m r : ℝ) : ℝ :=
  let D := lawMoment p L θ 0 u + lawSelf p L θ
  samplingTail (lawPeanoKernel p L θ u .b) 0 1 + u * D -
    m * (u * lawMoment p L θ 1 u + D) + samplingHead (lawPeanoKernel p L θ u .a) v r

theorem _root_.ACS12.Configuration.adjacentSourceLaw_nonneg {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) {j k : Fin n}
    (hj : C.source.IsNext C.source.neighbor j) (hk : C.source.IsNext j k) :
    let S := C.source
    0 ≤ adjacentSourceLaw p S.period 1 (S.forwardDistance S.neighbor j) (S.forwardDistance j k)
      (S.mass j) (S.mass k) := by
  let S := C.source
  let L := S.period
  let u := S.forwardDistance S.neighbor j
  let v := S.forwardDistance j k
  let b := S.mass S.neighbor
  let m := S.mass j
  let r := S.mass k
  let A := peanoKernel p L u .a
  let B := peanoKernel p L u .b
  let D := imagePotential p L u + imageSelf p L
  have hp₀ := zero_lt_one.trans_le hp
  have hL : 0 < L := S.period_pos
  have hu : 0 < u := S.forwardDistance_pos _ _
  have hD : 0 < D := add_pos (imagePotential_pos hp₀ hL hu) (imageSelf_pos hp₀ hL)
  have hb : b ≤ u := (S.forwardDistance_caps C.circular_caps (fun he => (lt_irrefl _) (he ▸ hj.1))).1
  have h := F.adjacent_source_necessary hn hp₀ hp₂ C hj hk
  change 0 ≤ samplingTail B 0 1 + b * D - m * (u * imageSlope p L u + D) + samplingHead A v r at h
  change 0 ≤ adjacentSourceLaw p L 1 u v m r
  simp only [adjacentSourceLaw, lawPeanoKernel_one, lawMoment_one_radial, lawMoment_one_slope,
    lawSelf, one_mul]
  change 0 ≤ samplingTail B 0 1 + u * D - m * (u * imageSlope p L u + D) + samplingHead A v r
  linarith only [h, mul_le_mul_of_nonneg_right hb hD.le]

theorem adjacentSourceLaw_mono_r {p L θ u v m r q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < r) (hq : 0 < q) (hrq : r ≤ q) :
    adjacentSourceLaw p L θ u v m r ≤ adjacentSourceLaw p L θ u v m q := by
  unfold adjacentSourceLaw
  exact add_le_add le_rfl (lawPeanoHead_mono_step hp hp₂ hL hθ hu hv hr hq hrq .a)

theorem peanoBose_total {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    (polyA (u * s) + polyB (u * s)) * scaledExpTail s u =
      u * u * s * Real.exp (-s * u) := by
  have hPoly : polyA (u * s) + polyB (u * s) = u * s * (1 - Real.exp (-s * u)) := by
    simp only [polyA, polyB, show -(u * s) = -s * u by ring]
    ring
  rw [hPoly]
  linear_combination -(u * s) * scaledExpTail_bridge hs hu

theorem adjacentSourceLaw_advance_lt {p L θ u x y m r q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hx : 0 < x)
    (hxy : x < y) (hr : 0 < r) (hq : 0 < q) (hqr : q - r ≤ 2 * (y - x)) :
    adjacentSourceLaw p L θ u y m q < adjacentSourceLaw p L θ u x m r := by
  let d := y - x
  have hd : 0 < d := sub_pos.mpr hxy
  have hqd : q ≤ r + 2 * d := by linarith
  have hy := hx.trans hxy
  have hR : 0 < r + 2 * d := add_pos hr (mul_pos two_pos hd)
  have hW := lawPeanoHead_advance_lt hp hp₂ hL hθ hu hx hr hd .a
  have he : x + d = y := by dsimp only [d]; ring
  rw [he] at hW
  unfold adjacentSourceLaw
  exact add_lt_add_right ((lawPeanoHead_mono_step hp hp₂ hL hθ hu hy hq hR hqd .a).trans_lt hW) _

end ACS12.GammaMeasure

end AdjacentLaw

section OuterLaw

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity signedDensity lineDensity_exp_integral gamma_exp_integral)

noncomputable def outerLawDenom (p L θ u : ℝ) : ℝ :=
  u * lawMoment p L θ 1 u + lawMoment p L θ 0 u + lawSelf p L θ

theorem outerLawDenom_pos {p L θ u : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) :
    0 < outerLawDenom p L θ u := by
  unfold outerLawDenom
  exact add_pos_of_pos_of_nonneg (add_pos (mul_pos hu (lawMoment_pos hp hp₂ hL hθ hu 1))
    (lawMoment_pos hp hp₂ hL hθ hu 0)) (lawSelf_nonneg (zero_lt_one.trans_le hp) hL hθ)

noncomputable def outerSourceDensity (u m s : ℝ) : ℝ :=
  polyB (u * s) * scaledExpTail s 1 + polyA (u * s) * scaledExpTail s u -
    u * m * s * Real.exp (-s * u) + (u - m) * Real.exp (-s * u)

theorem outerSourceLaw_integral {p L θ u m : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) :
    IntegrableOn (fun s => lawDensity p L θ s * outerSourceDensity u m s) (Ioi 0) ∧
      adjacentSourceLaw p L θ u u m u =
        (∫ s : ℝ in Ioi 0, lawDensity p L θ s * outerSourceDensity u m s) +
          (u - m) * lawSelf p L θ := by
  let w := lawDensity p L θ
  let f (s : ℝ) := lawPeanoDensity p L θ u .b s * scaledExpTail s 1
  let g (s : ℝ) := lawPeanoDensity p L θ u .a s * scaledExpTail s u
  let h (s : ℝ) := w s * s * Real.exp (-s * u)
  let k (s : ℝ) := w s * Real.exp (-s * u)
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨hf, hfE⟩ := lawPeanoTail_sampling hp hp₂ hL hθ hu (t := 0) le_rfl zero_lt_one .b
  obtain ⟨hg, hgE⟩ := lawPeanoTail_sampling hp hp₂ hL hθ hu (t := 0) le_rfl hu .a
  simp only [mul_zero, Real.exp_zero, mul_one] at hf hfE hg hgE
  have hf' : Integrable f μ := hf
  have hg' : Integrable g μ := hg
  have hh : Integrable h μ := by simpa only [IntegrableOn, pow_one] using lawMoment_integrable hp hp₂ hL hθ hu 1
  have hk : Integrable k μ := by simpa only [IntegrableOn, pow_zero, mul_one] using lawMoment_integrable hp hp₂ hL hθ hu 0
  have hI : Integrable (fun s => 1 * f s + 1 * g s - (u * m) * h s - (-(u - m)) * k s) μ :=
    ((((hf'.const_mul 1).add (hg'.const_mul 1)).sub (hh.const_mul (u * m))).sub (hk.const_mul (-(u - m))))
  have hP (s : ℝ) : w s * outerSourceDensity u m s =
      1 * f s + 1 * g s - (u * m) * h s - (-(u - m)) * k s := by
    simp only [f, g, h, k, w, outerSourceDensity, lawPeanoDensity, densityPolynomial]
    ring
  constructor
  · exact hI.congr (Eventually.of_forall fun s => (hP s).symm)
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hP s),
      integral_four_terms hf' hg' hh hk, adjacentSourceLaw]
    have hA : samplingHead (lawPeanoKernel p L θ u .a) u u =
        samplingTail (lawPeanoKernel p L θ u .a) 0 u := by rw [samplingTail_eq_shift, zero_add]
    rw [hA, hfE, hgE]
    simp only [f, g, h, k, w, μ, lawMoment, pow_one, pow_zero, mul_one, one_mul]
    ring

noncomputable def outerSourceResponse (u m s : ℝ) : ℝ :=
  polyB (u * s) * (scaledExpTail s u - scaledExpTail s 1) + polyA (u * s) * (u - m)

theorem outerSourceResponse_eq {u m s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    outerSourceResponse u m s = (u - m) - outerSourceDensity u m s := by
  unfold outerSourceResponse outerSourceDensity
  have hT := peanoBose_total hu hs
  simp only [polyA, show -(u * s) = -s * u by ring] at *
  linear_combination hT

theorem outerSourceLaw_difference {p L θ₁ θ₂ u m : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hL : 0 < L) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1)
    (hu : 0 < u) :
    let e := signedDensity p L
    let f := outerSourceResponse u m
    IntegrableOn (fun s => e s * f s) (Ioi 0) ∧
      adjacentSourceLaw p L θ₂ u u m u - adjacentSourceLaw p L θ₁ u u m u =
        (θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, e s * f s := by
  let e := signedDensity p L
  let Q := outerSourceDensity u m
  let R := outerSourceResponse u m
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hρ : IntegrableOn (fun s => lineDensity p s * Q s) (Ioi 0) := by
    simpa only [lawDensity, sub_zero, one_mul, zero_mul, add_zero] using
      (outerSourceLaw_integral (m := m) hp hp₂.le hL h0 hu).1
  have hw : IntegrableOn (fun s => imageDensity p L s * Q s) (Ioi 0) := by
    simpa only [lawDensity, sub_self, zero_mul, one_mul, zero_add] using
      (outerSourceLaw_integral (m := m) hp hp₂.le hL h1 hu).1
  obtain ⟨he, heE⟩ := signedDensity_total hp hp₂ hL
  have hP (s : ℝ) : e s * Q s = lineDensity p s * Q s - imageDensity p L s * Q s := by
    dsimp only [e, signedDensity]
    ring
  have hEInt : IntegrableOn (fun s => e s * Q s) (Ioi 0) :=
    (hρ.sub hw).congr (Eventually.of_forall fun s => (hP s).symm)
  have hPE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      e s * R s = (u - m) * e s - e s * Q s := by
    change e s * outerSourceResponse u m s = _
    rw [outerSourceResponse_eq hu hs]
    ring
  constructor
  · apply ((he.const_mul (u - m)).sub hEInt).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hPE s hs).symm
  · rw [(outerSourceLaw_integral hp hp₂.le hL hθ₂ hu).2,
      (outerSourceLaw_integral hp hp₂.le hL hθ₁ hu).2, lawIntegral_eq hρ hw, lawIntegral_eq hρ hw]
    change _ = (θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, e s * R s
    rw [setIntegral_congr_fun measurableSet_Ioi hPE, integral_sub (he.const_mul (u - m)) hEInt,
      integral_const_mul, heE, setIntegral_congr_fun measurableSet_Ioi (fun s _ => hP s), integral_sub hρ hw]
    unfold lawSelf
    ring

end ACS12.GammaMeasure

end OuterLaw
