import ACS12.Mixture

/-! Ordering the normalized kernels and their frequencies. -/

section PoissonKernel

namespace ACS12.Poisson

open MeasureTheory Set
open scoped FourierTransform

noncomputable def kernel (a x : ℝ) : ℝ := a / (Real.pi * (a ^ 2 + x ^ 2))

theorem kernel_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < kernel a x := by
  unfold kernel
  positivity

theorem integrable_kernel {a : ℝ} (ha : 0 < a) : Integrable (kernel a) := by
  have hi := ((integrable_comp_mul_left_iff (fun x : ℝ => (1 + x ^ 2)⁻¹)
    (inv_ne_zero ha.ne')).mpr integrable_inv_one_add_sq).const_mul (1 / (Real.pi * a))
  apply hi.congr
  refine Filter.Eventually.of_forall fun x => ?_
  have hx : 0 < a ^ 2 + x ^ 2 := by positivity
  dsimp only [kernel]
  field_simp [ha.ne', Real.pi_ne_zero, hx.ne']

noncomputable def damping (a t : ℝ) : ℝ := Real.exp (-a * |t|)

theorem integrable_damping {a : ℝ} (ha : 0 < a) : Integrable (damping a) := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hj := integrableOn_exp_mul_Iic ha 0
  have hleft : IntegrableOn (damping a) (Iic 0) := by
    refine hj.congr_fun ?_ measurableSet_Iic
    intro x hx
    unfold damping
    rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]
  have hright : IntegrableOn (damping a) (Ioi 0) := by
    refine hi.congr_fun ?_ measurableSet_Ioi
    intro x hx
    unfold damping
    rw [abs_of_pos hx]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hleft.union hright

private theorem exponential_pair {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (-1 : ℂ) / (-(a : ℂ) + (x : ℂ) * Complex.I) -
      1 / (-(a : ℂ) - (x : ℂ) * Complex.I) =
      ((2 * a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) := by
  have h₁ : (-(a : ℂ) + (x : ℂ) * Complex.I) ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp [Complex.mul_re] at h
    exact ha.ne' h
  have h₂ : (-(a : ℂ) - (x : ℂ) * Complex.I) ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp [Complex.mul_re] at h
    exact ha.ne' h
  have hProd : (-(a : ℂ) + (x : ℂ) * Complex.I) * (-(a : ℂ) - (x : ℂ) * Complex.I) =
      (a : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
    linear_combination -((x : ℂ) ^ 2) * Complex.I_sq
  push_cast
  rw [← hProd]
  field_simp [h₁, h₂]
  ring

theorem integral_damping_exp {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ t : ℝ, (damping a t : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)) =
      ((2 * a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) := by
  let f (t : ℝ) := (damping a t : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)
  have hf : Integrable f := by
    refine (integrable_damping ha).mono' (by unfold f damping; fun_prop) ?_
    exact Filter.Eventually.of_forall fun t => by
      dsimp only [f]
      have hD : 0 ≤ damping a t := (Real.exp_pos _).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD, Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
  let cp : ℂ := -(a : ℂ) + (x : ℂ) * Complex.I
  let cn : ℂ := (a : ℂ) + (x : ℂ) * Complex.I
  have hcp : cp.re < 0 := by simpa [cp, Complex.mul_re] using ha
  have hcn : 0 < cn.re := by simpa [cn, Complex.mul_re] using ha
  have hpE : (∫ t : ℝ in Ioi 0, f t) = ∫ t : ℝ in Ioi 0, Complex.exp (cp * t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [f, damping, cp]
    rw [abs_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hnE : (∫ t : ℝ in Iic 0, f t) = ∫ t : ℝ in Iic 0, Complex.exp (cn * t) := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    dsimp only [f, damping, cn]
    rw [abs_of_nonpos ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsplit := setIntegral_union (Iic_disjoint_Ioi le_rfl)
    (measurableSet_Ioi (a := (0 : ℝ))) hf.integrableOn hf.integrableOn
  rw [Iic_union_Ioi, Measure.restrict_univ] at hsplit
  change (∫ t : ℝ, f t) = _
  rw [hsplit, hnE, hpE, integral_exp_mul_complex_Ioi hcp, integral_exp_mul_complex_Iic hcn]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show cn = -(-(a : ℂ) - (x : ℂ) * Complex.I) by dsimp [cn]; ring, div_neg, add_comm,
    ← sub_eq_add_neg]
  exact exponential_pair ha x

/-- The Poisson law has the exact characteristic function exp(-a |t|). -/
theorem integral_kernel_exp {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ x : ℝ, (kernel a x : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)) =
      (damping a t : ℂ) := by
  let f (x : ℝ) := (damping a x : ℂ)
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hf : Integrable f := (integrable_damping ha).ofReal
  have hFc : 𝓕 f = fun w : ℝ => ((c * kernel a (c * w) : ℝ) : ℂ) := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hE := integral_damping_exp ha (-c * w)
    have hEq :
        (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • f x) =
        ∫ x : ℝ, (damping a x : ℂ) * Complex.exp ((↑(-c * w) : ℂ) * (x : ℂ) * Complex.I) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [f, smul_eq_mul, mul_comm _ (↑(damping a x) : ℂ)]
        congr 2
        dsimp only [c]
        push_cast
        ring
    rw [hEq, hE]
    congr 1
    unfold kernel
    have h₀ : 0 < a ^ 2 + (c * w) ^ 2 := by positivity
    rw [neg_mul, neg_sq]
    dsimp only [c] at h₀ ⊢
    field_simp [Real.pi_ne_zero, h₀.ne']
  have hFi : Integrable (𝓕 f) := by
    rw [hFc]
    exact (((integrable_comp_mul_left_iff (kernel a) hc.ne').mpr
      (integrable_kernel ha)).const_mul c).ofReal
  have hCont : Continuous f := by unfold f damping; fun_prop
  have h := hf.fourierInv_fourier_eq hFi (hCont.continuousAt (x := t))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, hFc] at h
  let g (x : ℝ) := (kernel a x : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)
  have he :
      (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * -t) * Complex.I) •
        (↑(c * kernel a (c * x)) : ℂ)) =
      (c : ℂ) * ∫ x : ℝ, g (c * x) := by
    calc
      _ = ∫ x : ℝ, (c : ℂ) * g (c * x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only [g, c]
          rw [smul_eq_mul]
          push_cast
          rw [show ((-2 : ℂ) * ↑Real.pi * ↑x * -↑t) = 2 * ↑Real.pi * ↑x * ↑t by ring]
          ring
      _ = _ := integral_const_mul (μ := volume) (c : ℂ) (fun x : ℝ => g (c * x))
  rw [he, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc)] at h
  change (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * (∫ y : ℝ, g y)) = f t at h
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul] at h
  exact h

end ACS12.Poisson

end PoissonKernel

section GammaEvenPoisson

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped FourierTransform

noncomputable def evenGammaProfile (t : ℝ) : ℝ :=
  (Real.pi / 2) * gammaDensity 2 (t / (2 * Real.pi))

noncomputable def evenGammaBoundary (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ 2 * betaProfile 2 (2 * Real.pi * x)

theorem evenGammaProfile_integrable : Integrable evenGammaProfile := by
  have h := gammaDensity_exp_integrable (p := 2) (y := 0) (by norm_num) (by simpa using Real.pi_pos)
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have hc : 2 * Real.pi ≠ 0 := by positivity
  exact (((integrable_comp_mul_left_iff (gammaDensity 2) (inv_ne_zero hc)).mpr h).const_mul
    (Real.pi / 2)).congr (Eventually.of_forall fun t => by
      simp only [evenGammaProfile, div_eq_mul_inv, mul_comm t])

theorem integral_evenGammaProfile_exp (x : ℝ) :
    (∫ t : ℝ, (evenGammaProfile t : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)) =
      (evenGammaBoundary x : ℂ) := by
  let f (x : ℝ) := (betaProfile 2 x : ℂ)
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hf : Integrable f := (betaProfile_integrable (p := 2) (by norm_num)).ofReal
  have hFc : 𝓕 f = fun w : ℝ => (evenGammaProfile (c ^ 2 * w) : ℂ) := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hEq :
        (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • f x) =
        ∫ x : ℝ, (betaProfile 2 x : ℂ) * Complex.exp ((↑(-c * w) : ℂ) * (x : ℂ) * Complex.I) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [f, smul_eq_mul, mul_comm _ (↑(betaProfile 2 x) : ℂ)]
        congr 2
        dsimp only [c]
        push_cast
        ring
    rw [hEq, gamma_product_fourier (by norm_num : 0 < (2 : ℝ))]
    have hΓ : Complex.Gamma 2 = 1 := by norm_num [← Complex.Gamma_nat_eq_factorial 1]
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, show (↑(2 : ℝ) : ℂ) = 2 by norm_num,
      hΓ, div_one, evenGammaProfile]
    have hh : c ^ 2 * w / (2 * Real.pi) = c * w := by change c ^ 2 * w / c = _; field_simp
    rw [hh, ← gammaDensity_even (2 : ℝ) (c * w), ← neg_mul]
    unfold gammaDensity
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.Gamma_two, mul_one,
      show (2 : ℝ) / 2 = 1 by norm_num]
    congr 1
    field_simp [Real.pi_ne_zero]
    rw [mul_comm Complex.I, mul_comm w c]
  have hFi : Integrable (𝓕 f) := by
    rw [hFc]
    exact ((integrable_comp_mul_left_iff evenGammaProfile (pow_ne_zero 2 hc.ne')).mpr
      evenGammaProfile_integrable).ofReal
  have hCont : Continuous f := by
    unfold f
    have hForm : betaProfile 2 = fun x : ℝ => ((2 * Real.cosh (x / 2)) ^ (2 : ℕ))⁻¹ := by
      funext x
      rw [betaProfile_eq_cosh, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [hForm]
    apply Complex.continuous_ofReal.comp
    exact Continuous.inv₀ (f := fun x : ℝ => (2 * Real.cosh (x / 2)) ^ (2 : ℕ))
      (by fun_prop) (fun x => by positivity)
  have h := hf.fourierInv_fourier_eq hFi (hCont.continuousAt (x := c * x))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, hFc] at h
  let g (t : ℝ) := (evenGammaProfile t : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)
  have he :
      (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * -(c * x)) * Complex.I) •
        (↑(evenGammaProfile (c ^ 2 * t)) : ℂ)) =
      ∫ t : ℝ, g (c ^ 2 * t) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [g, smul_eq_mul, mul_comm _ (↑(evenGammaProfile (c ^ 2 * t)) : ℂ)]
      congr 2
      dsimp only [c]
      push_cast
      ring
  rw [he, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (pow_pos hc 2))] at h
  change (↑((c ^ 2)⁻¹) : ℂ) * (∫ t : ℝ, g t) = f (c * x) at h
  have hRes : (∫ t : ℝ, g t) = (↑(c ^ 2) : ℂ) * f (c * x) := by
    calc
      _ = (↑(c ^ 2) : ℂ) * ((↑((c ^ 2)⁻¹) : ℂ) * ∫ t : ℝ, g t) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'),
          Complex.ofReal_one, one_mul]
      _ = _ := by rw [h]
  rw [hRes, evenGammaBoundary, ← Complex.ofReal_mul]

theorem evenGammaBoundary_eq (x : ℝ) :
    evenGammaBoundary x = Real.pi ^ 2 / Real.cosh (Real.pi * x) ^ 2 := by
  rw [evenGammaBoundary, betaProfile_eq_cosh, show 2 * Real.pi * x / 2 = Real.pi * x by ring,
    show (-(2 : ℝ)) = -(2 : ℝ) by rfl, Real.rpow_neg (by positivity), Real.rpow_two]
  field_simp [show (2 * Real.cosh (Real.pi * x)) ≠ 0 by positivity]

noncomputable def smoothedEvenGamma (a x : ℝ) : ℝ :=
  ∫ y : ℝ, Poisson.kernel a y * evenGammaBoundary (x - y)

/-- Shift of the real Gamma boundary under the exact Poisson law. -/
theorem smoothedEvenGamma_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (smoothedEvenGamma a x : ℂ) =
      ∫ t : ℝ, ((evenGammaProfile t * Poisson.damping a t : ℝ) : ℂ) *
        Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) := by
  let f (y t : ℝ) := (Poisson.kernel a y : ℂ) *
    ((evenGammaProfile t : ℂ) * Complex.exp (((x - y : ℝ) : ℂ) * (t : ℂ) * Complex.I))
  have hI : Integrable (Function.uncurry f) ((volume : Measure ℝ).prod volume) := by
    refine ((Poisson.integrable_kernel ha).norm.mul_prod evenGammaProfile_integrable.norm).mono' ?_ ?_
    · have hE : Measurable evenGammaProfile :=
        (continuous_const.mul ((continuous_gammaDensity (by norm_num : 0 < (2 : ℝ))).comp
          (by fun_prop))).measurable
      have hK : Measurable (Poisson.kernel a) := by unfold Poisson.kernel; fun_prop
      have hK' : Measurable (fun z : ℝ × ℝ => Poisson.kernel a z.1) := hK.comp measurable_fst
      have hE' : Measurable (fun z : ℝ × ℝ => evenGammaProfile z.2) := hE.comp measurable_snd
      unfold Function.uncurry f
      exact (by fun_prop (disch := assumption) : Measurable _).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        dsimp only [Function.uncurry, f]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
  calc
    _ = ∫ y : ℝ, ((Poisson.kernel a y * evenGammaBoundary (x - y) : ℝ) : ℂ) :=
      (integral_ofReal (μ := volume) (f := fun y : ℝ =>
        Poisson.kernel a y * evenGammaBoundary (x - y))).symm
    _ = ∫ y : ℝ, ∫ t : ℝ, f y t := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only [f]
        rw [Complex.ofReal_mul, ← integral_evenGammaProfile_exp]
        exact (integral_const_mul (μ := volume) (Poisson.kernel a y : ℂ)
          (fun t : ℝ => (evenGammaProfile t : ℂ) *
            Complex.exp (((x - y : ℝ) : ℂ) * (t : ℂ) * Complex.I))).symm
    _ = ∫ t : ℝ, ∫ y : ℝ, f y t := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        let c : ℂ := (evenGammaProfile t : ℂ) *
          Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)
        have he (y : ℝ) : f y t =
            c * ((Poisson.kernel a y : ℂ) * Complex.exp ((y : ℂ) * (-t : ℝ) * Complex.I)) := by
          dsimp only [f, c]
          rw [Complex.ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
          push_cast
          ring_nf
        simp_rw [he]
        calc
          _ = c * (∫ y : ℝ, (Poisson.kernel a y : ℂ) *
              Complex.exp ((y : ℂ) * (-t : ℝ) * Complex.I)) :=
            integral_const_mul (μ := volume) c _
          _ = _ := by
            rw [Poisson.integral_kernel_exp ha (-t), Poisson.damping, abs_neg,
              ← Poisson.damping, Complex.ofReal_mul]
            dsimp only [c]
            ring

end ACS12.GammaMeasure

end GammaEvenPoisson

section GammaPoissonOrder

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter

private theorem evenGammaBoundary_even : Function.Even evenGammaBoundary := by
  intro x
  rw [evenGammaBoundary_eq, evenGammaBoundary_eq, mul_neg, Real.cosh_neg]

private theorem evenGammaBoundary_nonneg (x : ℝ) : 0 ≤ evenGammaBoundary x := by
  rw [evenGammaBoundary_eq]
  positivity

private theorem evenGammaBoundary_bounded (x : ℝ) : evenGammaBoundary x ≤ Real.pi ^ 2 := by
  rw [evenGammaBoundary_eq]
  apply div_le_self (sq_nonneg _)
  exact one_le_pow₀ (Real.one_le_cosh _)

private theorem evenGammaBoundary_antitone : AntitoneOn evenGammaBoundary (Ici 0) := by
  intro x hx y hy hxy
  rw [evenGammaBoundary_eq, evenGammaBoundary_eq]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (Real.cosh_pos _))
  apply pow_le_pow_left₀ (Real.cosh_pos _).le _ 2
  exact Real.cosh_strictMonoOn.monotoneOn (mul_nonneg Real.pi_pos.le hx)
    (mul_nonneg Real.pi_pos.le hy) (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le)

private theorem evenGammaBoundary_abs_le {x y : ℝ} (h : |x| ≤ |y|) :
    evenGammaBoundary y ≤ evenGammaBoundary x := by
  have hE (t : ℝ) : evenGammaBoundary |t| = evenGammaBoundary t := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht), evenGammaBoundary_even]
  rw [← hE x, ← hE y]
  exact evenGammaBoundary_antitone (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y)) h

private theorem kernel_abs_le {a : ℝ} (ha : 0 < a) {x y : ℝ} (h : |x| ≤ |y|) :
    Poisson.kernel a y ≤ Poisson.kernel a x := by
  unfold Poisson.kernel
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((sq_le_sq).mpr h)) Real.pi_pos.le

private theorem kernel_even (a : ℝ) : Function.Even (Poisson.kernel a) := by
  intro x
  simp only [Poisson.kernel, neg_sq]

private theorem subLeft_embedding (x : ℝ) : MeasurableEmbedding (fun y : ℝ => x - y) := by
  let e : ℝ ≃ₜ ℝ := {
    toFun := fun y => x - y
    invFun := fun y => x - y
    left_inv := by intro y; ring
    right_inv := by intro y; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }
  exact e.isClosedEmbedding.measurableEmbedding

private theorem smoothedEvenGamma_flip (a x : ℝ) :
    smoothedEvenGamma a x = ∫ y : ℝ, Poisson.kernel a (x - y) * evenGammaBoundary y := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left x).integral_comp
    (subLeft_embedding x) (fun y : ℝ => Poisson.kernel a y * evenGammaBoundary (x - y))
  simpa only [sub_sub_cancel, smoothedEvenGamma] using h.symm

private theorem kernel_mul_boundary_integrable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (fun y : ℝ => Poisson.kernel a (x - y) * evenGammaBoundary y) := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left x).integrable_comp_of_integrable
    (Poisson.integrable_kernel ha)
  refine (h.mul_const (Real.pi ^ 2)).mono' ?_ ?_
  · simp only [evenGammaBoundary_eq, Poisson.kernel]
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (Poisson.kernel_pos ha _).le (evenGammaBoundary_nonneg _))]
      exact mul_le_mul_of_nonneg_left (evenGammaBoundary_bounded _) (Poisson.kernel_pos ha _).le

theorem smoothedEvenGamma_antitone {a : ℝ} (ha : 0 < a) :
    AntitoneOn (smoothedEvenGamma a) (Ici 0) := by
  intro x hx y hy hxy
  let D (t : ℝ) := Poisson.kernel a (x - t) - Poisson.kernel a (y - t)
  let f (t : ℝ) := D t * evenGammaBoundary t
  have hI : Integrable f := by
    simpa only [f, D, sub_mul, Pi.sub_def] using (kernel_mul_boundary_integrable ha x).sub
      (kernel_mul_boundary_integrable ha y)
  have hreflect (t : ℝ) : D (x + y - t) = -D t := by
    dsimp only [D]
    rw [show x - (x + y - t) = -(y - t) by ring, show y - (x + y - t) = -(x - t) by ring,
      kernel_even, kernel_even]
    ring
  have hsign (t : ℝ) : 0 ≤ f t + f (x + y - t) := by
    change 0 ≤ D t * evenGammaBoundary t + D (x + y - t) * evenGammaBoundary (x + y - t)
    rw [hreflect, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    have hsum : 0 ≤ x + y := add_nonneg hx hy
    by_cases ht : t ≤ (x + y) / 2
    · have hdist : |x - t| ≤ |y - t| := by
        apply (sq_le_sq).mp
        nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y - 2 * t by linarith)]
      have hr : |t| ≤ |x + y - t| := by
        apply (sq_le_sq).mp
        nlinarith [mul_nonneg hsum (show 0 ≤ x + y - 2 * t by linarith)]
      exact mul_nonneg (sub_nonneg.mpr (kernel_abs_le ha hdist))
        (sub_nonneg.mpr (evenGammaBoundary_abs_le hr))
    · have hdist : |y - t| ≤ |x - t| := by
        apply (sq_le_sq).mp
        nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2 * t - (x + y) by linarith)]
      have hr : |x + y - t| ≤ |t| := by
        apply (sq_le_sq).mp
        nlinarith [mul_nonneg hsum (show 0 ≤ 2 * t - (x + y) by linarith)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (kernel_abs_le ha hdist))
        (sub_nonpos.mpr (evenGammaBoundary_abs_le hr))
  let r (t : ℝ) := x + y - t
  have hp : MeasurePreserving r volume volume := (volume : Measure ℝ).measurePreserving_sub_left _
  have hIr : Integrable (f ∘ r) := hp.integrable_comp_of_integrable hI
  have hInt : (∫ t : ℝ, f (r t)) = ∫ t : ℝ, f t :=
    hp.integral_comp (subLeft_embedding _) f
  have h : 0 ≤ ∫ t : ℝ, f t + f (r t) :=
    integral_nonneg (f := fun t : ℝ => f t + f (r t)) hsign
  have hadd : (∫ t : ℝ, f t + f (r t)) = (∫ t : ℝ, f t) + ∫ t : ℝ, f (r t) :=
    integral_add hI hIr
  rw [hadd, hInt] at h
  have hD : (∫ t : ℝ, f t) = smoothedEvenGamma a x - smoothedEvenGamma a y := by
    simpa only [f, D, sub_mul, smoothedEvenGamma_flip] using
      integral_sub (kernel_mul_boundary_integrable ha x) (kernel_mul_boundary_integrable ha y)
  rw [hD] at h
  linarith

end ACS12.GammaMeasure

end GammaPoissonOrder

section GammaCosineMoment

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter

theorem evenGammaProfile_pos (t : ℝ) : 0 < evenGammaProfile t :=
  mul_pos (by positivity) (gammaDensity_pos (by norm_num) _)

theorem evenGammaProfile_eq {t : ℝ} (ht : 0 < t) :
    evenGammaProfile t = t * Real.exp (-(1 / 2 : ℝ) * t) / (1 - Real.exp (-t)) := by
  have h := imageDensity_two (L := 1) zero_lt_one ht
  rw [imageDensity_eq_spectral 2 zero_lt_one] at h
  simp only [div_one, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
  have hS : Real.sinh (t / 2) * 2 * Real.exp (-t / 2) = 1 - Real.exp (-t) := by
    rw [Real.sinh_eq]
    have h₁ : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
      rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
    have h₂ : Real.exp (-(t / 2)) * Real.exp (-t / 2) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination h₁ - h₂
  have hP : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.mpr (by positivity)
  calc
    evenGammaProfile t = t / (2 * Real.sinh (t / 2)) := by
      unfold evenGammaProfile
      apply (eq_div_iff (mul_ne_zero two_ne_zero hP.ne')).mpr
      linarith only [h]
    _ = _ := by
      rw [show -(1 / 2 : ℝ) * t = -t / 2 by ring, ← hS]
      field_simp [hP.ne', (Real.exp_pos (-t / 2)).ne']

private theorem evenGammaProfile_even : Function.Even evenGammaProfile := by
  intro t
  unfold evenGammaProfile
  rw [neg_div, gammaDensity_even]

theorem gammaCosine_moment {q : ℝ} (hq : 1 / 2 < q) (x : ℝ) :
    (∫ t : ℝ in Ioi 0, evenGammaProfile t * Real.exp (-(q - 1 / 2) * t) * Real.cos (x * t)) =
      smoothedEvenGamma (q - 1 / 2) x / 2 := by
  let a := q - 1 / 2
  have ha : 0 < a := sub_pos.mpr hq
  let f (t : ℝ) := ((evenGammaProfile t * Poisson.damping a t : ℝ) : ℂ) *
    Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)
  have hF : Integrable f := by
    have hE : Measurable evenGammaProfile :=
      (continuous_const.mul ((continuous_gammaDensity (by norm_num : 0 < (2 : ℝ))).comp
        (by fun_prop))).measurable
    refine evenGammaProfile_integrable.mono' ?_ ?_
    · unfold f Poisson.damping
      exact (by fun_prop (disch := assumption) : Measurable _).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        dsimp only [f, Poisson.damping]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (evenGammaProfile_pos t).le (Real.exp_pos _).le), Complex.norm_exp]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
          zero_mul, add_zero, sub_zero, Complex.I_im, mul_one, Real.exp_zero]
        exact mul_le_of_le_one_right (evenGammaProfile_pos t).le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _)))
  have hRe (t : ℝ) : (f t).re = evenGammaProfile t * Poisson.damping a t * Real.cos (x * t) := by
    have he : (Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)).re = Real.cos (x * t) := by
      rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    unfold f
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he]
  have hEven : Function.Even (fun t => (f t).re) := by
    intro t
    change (f (-t)).re = (f t).re
    rw [hRe, hRe, evenGammaProfile_even, Poisson.damping, Poisson.damping, abs_neg, mul_neg,
      Real.cos_neg]
  have h := congrArg Complex.re (smoothedEvenGamma_eq ha x)
  change smoothedEvenGamma a x = (∫ t : ℝ, f t).re at h
  have hIR : (∫ t : ℝ, (f t).re) = (∫ t : ℝ, f t).re := integral_re hF
  rw [← hIR] at h
  have hSplit := setIntegral_union (Iic_disjoint_Ioi le_rfl)
    (measurableSet_Ioi (a := (0 : ℝ))) hF.re.integrableOn hF.re.integrableOn
  rw [Iic_union_Ioi, Measure.restrict_univ] at hSplit
  change (∫ t : ℝ, (f t).re) =
    (∫ t : ℝ in Iic 0, (f t).re) + ∫ t : ℝ in Ioi 0, (f t).re at hSplit
  have hReflect : (∫ t : ℝ in Ioi 0, (f t).re) = ∫ t : ℝ in Iic 0, (f t).re := by
    calc
      _ = ∫ t : ℝ in Ioi 0, (f (-t)).re := by
        apply setIntegral_congr_fun measurableSet_Ioi
        exact fun t _ => (hEven t).symm
      _ = _ := by simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) (fun t => (f t).re)
  rw [hSplit, ← hReflect, ← two_mul] at h
  have he : (∫ t : ℝ in Ioi 0, (f t).re) =
      ∫ t : ℝ in Ioi 0, evenGammaProfile t * Real.exp (-(q - 1 / 2) * t) * Real.cos (x * t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [hRe, Poisson.damping, abs_of_pos ht]
  rw [← he]
  linarith

end ACS12.GammaMeasure

end GammaCosineMoment

section LaplaceLog

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology

noncomputable def cosineDifference (r y x t : ℝ) : ℝ :=
  Real.exp (-r * t) * (Real.cos (y * t) - Real.cos (x * t)) / t

private theorem norm_cosineDifference_le (r y x : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖cosineDifference r y x t‖ ≤ |y - x| * Real.exp (-r * t) := by
  rw [cosineDifference, norm_div, norm_mul, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs (Real.cos _ - Real.cos _)]
  apply (div_le_iff₀ ht).mpr
  have h := Real.abs_cos_sub_cos_le (y * t) (x * t)
  rw [← sub_mul, abs_mul, abs_of_pos ht] at h
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)

theorem cosineDifference_integrable {r : ℝ} (hr : 0 < r) (y x : ℝ) :
    IntegrableOn (cosineDifference r y x) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul |y - x|).mono'
  · unfold cosineDifference
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_cosineDifference_le r y x ht

private theorem hasDerivAt_integral_cosineDifference {r : ℝ} (hr : 0 < r) (y x : ℝ) :
    HasDerivAt (fun x => ∫ t : ℝ in Ioi 0, cosineDifference r y x t)
      (x / (r ^ 2 + x ^ 2)) x := by
  have hDer : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ (univ : Set ℝ),
      HasDerivAt (fun w => cosineDifference r y w t)
        (Real.exp (-r * t) * Real.sin (z * t)) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z _
    have ht₀ : 0 < t := ht
    have h := ((((hasDerivAt_id z).mul_const t).cos.const_sub (Real.cos (y * t))).const_mul
      (Real.exp (-r * t))).div_const t
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul]
    field_simp [ht₀.ne']
  have hBound : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ (univ : Set ℝ),
      ‖Real.exp (-r * t) * Real.sin (z * t)‖ ≤ Real.exp (-r * t) := by
    exact Eventually.of_forall fun t z _ => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := univ) (Filter.univ_mem : univ ∈ 𝓝 x)
    (Eventually.of_forall fun z => (cosineDifference_integrable hr y z).aestronglyMeasurable)
    (cosineDifference_integrable hr y x)
    (by fun_prop : Measurable (fun t : ℝ => Real.exp (-r * t) * Real.sin (x * t))).aestronglyMeasurable
    hBound (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0) hDer).2
  rw [GammaDeficit.exp_sine_integral hr x] at h
  exact h

theorem integral_cosineDifference {r : ℝ} (hr : 0 < r) (y x : ℝ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-r * t) * (Real.cos (y * t) - Real.cos (x * t)) / t) =
      (Real.log (r ^ 2 + x ^ 2) - Real.log (r ^ 2 + y ^ 2)) / 2 := by
  let f (x : ℝ) := ∫ t : ℝ in Ioi 0, cosineDifference r y x t
  let g (x : ℝ) := (Real.log (r ^ 2 + x ^ 2) - Real.log (r ^ 2 + y ^ 2)) / 2
  have hD (x : ℝ) : HasDerivAt g (x / (r ^ 2 + x ^ 2)) x := by
    have hN : r ^ 2 + x ^ 2 ≠ 0 := by positivity
    have h := (((((hasDerivAt_id x).pow 2).const_add (r ^ 2)).log hN).sub_const
      (Real.log (r ^ 2 + y ^ 2))).div_const 2
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, id_eq, show (2 - 1 : ℕ) = 1 by decide, pow_one, Nat.cast_ofNat]
    ring
  have hEq : EqOn f g univ :=
    isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun z _ => (hasDerivAt_integral_cosineDifference hr y z).differentiableAt.differentiableWithinAt)
      (fun z _ => (hD z).differentiableAt.differentiableWithinAt)
      (fun z _ => (hasDerivAt_integral_cosineDifference hr y z).deriv.trans (hD z).deriv.symm)
      (mem_univ y) (by simp [f, g, cosineDifference])
  exact hEq (mem_univ x)

end ACS12.GammaMeasure

end LaplaceLog

section GammaLogExact

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology BigOperators

noncomputable def gammaLogContrast (q x y : ℝ) : ℝ :=
  Real.log (‖Complex.Gamma (gammaArgument q y)‖ / ‖Complex.Gamma (gammaArgument q x)‖)

noncomputable def logContrastIntegrand (q x y t : ℝ) : ℝ :=
  evenGammaProfile t * Real.exp (-(q - 1 / 2) * t) *
    ((Real.cos (y * t) - Real.cos (x * t)) / t ^ 2)

private theorem abs_cos_sub_cos_quadratic (x y : ℝ) :
    |Real.cos y - Real.cos x| ≤ (x ^ 2 + y ^ 2) / 2 := by
  have hx₀ := Real.one_sub_sq_div_two_le_cos (x := x)
  have hy₀ := Real.one_sub_sq_div_two_le_cos (x := y)
  have hx₁ := Real.cos_le_one x
  have hy₁ := Real.cos_le_one y
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x, sq_nonneg y]

theorem norm_logContrastIntegrand_le {q : ℝ} (hq : 1 / 2 ≤ q) (x y : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ‖logContrastIntegrand q x y t‖ ≤ ((x ^ 2 + y ^ 2) / 2) * evenGammaProfile t := by
  have hExp : Real.exp (-(q - 1 / 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
  have hcos := abs_cos_sub_cos_quadratic (x * t) (y * t)
  have ht₂ := sq_pos_of_pos ht
  have hB : |Real.cos (y * t) - Real.cos (x * t)| / t ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 := by
    apply (div_le_iff₀ ht₂).mpr
    exact hcos.trans_eq (by ring)
  simp only [logContrastIntegrand, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos
    (evenGammaProfile_pos t), abs_of_pos (Real.exp_pos _), abs_of_pos ht₂]
  calc
    _ ≤ evenGammaProfile t * (|Real.cos (y * t) - Real.cos (x * t)| / t ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_of_le_one_right (evenGammaProfile_pos t).le hExp
    _ = ((|Real.cos (y * t) - Real.cos (x * t)| / t ^ 2) * evenGammaProfile t) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (evenGammaProfile_pos t).le

theorem logContrastIntegrand_integrable {q : ℝ} (hq : 1 / 2 ≤ q) (x y : ℝ) :
    IntegrableOn (logContrastIntegrand q x y) (Ioi 0) := by
  have hE : Measurable evenGammaProfile :=
    (continuous_const.mul ((continuous_gammaDensity (by norm_num : 0 < (2 : ℝ))).comp
      (by fun_prop))).measurable
  refine (evenGammaProfile_integrable.integrableOn.const_mul ((x ^ 2 + y ^ 2) / 2)).mono' ?_ ?_
  · unfold logContrastIntegrand
    exact (by fun_prop (disch := assumption) : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_logContrastIntegrand_le hq x y ht

private theorem gammaArgument_add_norm_pos {q : ℝ} (hq : 0 < q) (x : ℝ) (j : ℕ) :
    0 < ‖gammaArgument q x + (j : ℂ)‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hRe := congrArg Complex.re h
  simp at hRe
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem gammaSeq_logContrast_eq {q : ℝ} (hq : 0 < q) (x y : ℝ)
    {N : ℕ} (hN : 0 < N) :
    Real.log (‖Complex.GammaSeq (gammaArgument q y) N‖ /
        ‖Complex.GammaSeq (gammaArgument q x) N‖) =
      ∑ j ∈ Finset.range (N + 1),
        (Real.log ((q + j) ^ 2 + x ^ 2) - Real.log ((q + j) ^ 2 + y ^ 2)) / 2 := by
  have hp (t : ℝ) : 0 < ∏ j ∈ Finset.range (N + 1), ‖gammaArgument q t + (j : ℂ)‖ :=
    Finset.prod_pos fun j _ => gammaArgument_add_norm_pos hq t j
  have hn : 0 < (N : ℝ) ^ q * (N.factorial : ℝ) := by positivity
  rw [norm_GammaSeq hq, norm_GammaSeq hq]
  rw [show (N : ℝ) ^ q * (N.factorial : ℝ) /
      (∏ j ∈ Finset.range (N + 1), ‖gammaArgument q y + (j : ℂ)‖) /
      ((N : ℝ) ^ q * (N.factorial : ℝ) /
      (∏ j ∈ Finset.range (N + 1), ‖gammaArgument q x + (j : ℂ)‖)) =
      (∏ j ∈ Finset.range (N + 1), ‖gammaArgument q x + (j : ℂ)‖) /
      (∏ j ∈ Finset.range (N + 1), ‖gammaArgument q y + (j : ℂ)‖) by
        field_simp [(hp x).ne', (hp y).ne', hn.ne']]
  rw [Real.log_div (hp x).ne' (hp y).ne', Real.log_prod (fun j _ =>
    (gammaArgument_add_norm_pos hq x j).ne'), Real.log_prod (fun j _ =>
      (gammaArgument_add_norm_pos hq y j).ne'), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← norm_gammaArgument_add, ← norm_gammaArgument_add, Real.log_pow, Real.log_pow]
  ring

private theorem truncatedLog_profile {q : ℝ} (x y : ℝ)
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), cosineDifference (q + j) y x t) =
      logContrastIntegrand q x y t * (1 - Real.exp (-t) ^ (N + 1)) := by
  have htE : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hden : 1 - Real.exp (-t) ≠ 0 := (sub_pos.mpr htE).ne'
  have hE (j : ℕ) : Real.exp (-(q + (j : ℝ)) * t) =
      Real.exp (-q * t) * (Real.exp (-t)) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hGeom : (∑ j ∈ Finset.range (N + 1), Real.exp (-t) ^ j) =
      (1 - Real.exp (-t) ^ (N + 1)) / (1 - Real.exp (-t)) := by
    exact (eq_div_iff hden).mpr (geom_sum_mul_neg _ _)
  have hE' : Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(q - 1 / 2) * t) =
      Real.exp (-q * t) := by rw [← Real.exp_add]; congr 1; ring
  have hF : logContrastIntegrand q x y t =
      Real.exp (-q * t) / (1 - Real.exp (-t)) * ((Real.cos (y * t) - Real.cos (x * t)) / t) := by
    rw [← hE', logContrastIntegrand, evenGammaProfile_eq ht]
    field_simp [ht.ne', hden]
  simp only [cosineDifference, hE, mul_div_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hGeom, hF]
  ring

theorem gammaLogContrast_eq_integral {q : ℝ} (hq : 1 / 2 ≤ q) (x y : ℝ) :
    gammaLogContrast q x y = ∫ t : ℝ in Ioi 0, logContrastIntegrand q x y t := by
  have hq₀ : 0 < q := by linarith
  let F (N : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (N + 1), cosineDifference (q + j) y x t
  have hInt (j : ℕ) : IntegrableOn (cosineDifference (q + j) y x) (Ioi 0) :=
    cosineDifference_integrable (by positivity) y x
  have hlim : Tendsto (fun N : ℕ => ∫ t : ℝ in Ioi 0, F N t) atTop
      (𝓝 (∫ t : ℝ in Ioi 0, logContrastIntegrand q x y t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖logContrastIntegrand q x y t‖)
    · exact Eventually.of_forall fun N =>
        (integrable_finsetSum _ (fun j _ => hInt j)).aestronglyMeasurable
    · exact Eventually.of_forall fun N => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        change 0 < t at ht
        dsimp only [F]
        rw [truncatedLog_profile (q := q) x y ht, norm_mul]
        have hPos := pow_nonneg (Real.exp_pos (-t)).le (N + 1)
        have hLe := pow_le_one₀ (Real.exp_pos (-t)).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)) (n := N + 1)
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hLe)]
        exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)
    · exact (logContrastIntegrand_integrable hq x y).norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      have hZero := tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.exp_pos (-t)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hZero.comp (tendsto_add_atTop_nat 1))).const_mul (logContrastIntegrand q x y t)
      simpa only [F, truncatedLog_profile (q := q) x y ht, sub_zero, mul_one, Function.comp_apply] using h
  have hΓ (t : ℝ) : ‖Complex.Gamma (gammaArgument q t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hq₀))
  have hSeq := ((Complex.GammaSeq_tendsto_Gamma (gammaArgument q y)).norm.div
    (Complex.GammaSeq_tendsto_Gamma (gammaArgument q x)).norm (hΓ x)).log
      (div_ne_zero (hΓ y) (hΓ x))
  have hEq : (fun N : ℕ => ∫ t : ℝ in Ioi 0, F N t) =ᶠ[atTop]
      fun N => Real.log (‖Complex.GammaSeq (gammaArgument q y) N‖ /
        ‖Complex.GammaSeq (gammaArgument q x) N‖) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    dsimp only [F]
    rw [integral_finsetSum _ (fun j _ => hInt j),
      gammaSeq_logContrast_eq hq₀ x y (by omega)]
    exact Finset.sum_congr rfl (fun j _ => integral_cosineDifference (by positivity) y x)
  exact tendsto_nhds_unique ((tendsto_congr' hEq).mpr hSeq) hlim

end ACS12.GammaMeasure

end GammaLogExact

section GammaLogCurvature

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def shiftedProfile (W : ℝ → ℝ) (q t : ℝ) : ℝ :=
  evenGammaProfile t * Real.exp (-(q - 1 / 2) * t) * W t

private noncomputable def shiftedIntegral (W : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, shiftedProfile W q t

private theorem shiftedProfile_measurable {W : ℝ → ℝ} (hW : Measurable W) (q : ℝ) :
    Measurable (shiftedProfile W q) := by
  have hE : Measurable evenGammaProfile :=
    (continuous_const.mul ((continuous_gammaDensity (by norm_num : 0 < (2 : ℝ))).comp
      (by fun_prop))).measurable
  unfold shiftedProfile
  exact (hE.mul (by fun_prop)).mul hW

private theorem shiftedProfile_bound {W : ℝ → ℝ} {C q : ℝ} (hq : 1 / 2 ≤ q)
    (hB : ∀ t > 0, |W t| ≤ C) {t : ℝ} (ht : 0 < t) :
    ‖shiftedProfile W q t‖ ≤ C * evenGammaProfile t := by
  have hE : Real.exp (-(q - 1 / 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
  rw [shiftedProfile, norm_mul, norm_mul, Real.norm_eq_abs (W t),
    Real.norm_of_nonneg (evenGammaProfile_pos t).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ evenGammaProfile t * |W t| := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (evenGammaProfile_pos t).le hE) (abs_nonneg _)
    _ ≤ _ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hB t ht) (evenGammaProfile_pos t).le

private theorem shiftedProfile_integrable {W : ℝ → ℝ} (hW : Measurable W) {C q : ℝ}
    (hB : ∀ t > 0, |W t| ≤ C) (hq : 1 / 2 ≤ q) :
    IntegrableOn (shiftedProfile W q) (Ioi 0) := by
  refine (evenGammaProfile_integrable.integrableOn.const_mul C).mono'
    (shiftedProfile_measurable hW q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact shiftedProfile_bound hq hB ht

private theorem continuousOn_shiftedIntegral {W : ℝ → ℝ} (hW : Measurable W)
    {C : ℝ} (hB : ∀ t > 0, |W t| ≤ C) : ContinuousOn (shiftedIntegral W) (Ici (1 / 2)) := by
  intro q hq
  unfold shiftedIntegral
  apply tendsto_integral_filter_of_dominated_convergence (fun t => C * evenGammaProfile t)
  · exact Eventually.of_forall fun r => (shiftedProfile_measurable hW r).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact shiftedProfile_bound hr hB ht
  · exact evenGammaProfile_integrable.integrableOn.const_mul C
  · exact Eventually.of_forall fun t => by
      have h : Continuous (fun r : ℝ => shiftedProfile W r t) := by unfold shiftedProfile; fun_prop
      exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem hasDerivAt_shiftedIntegral {W : ℝ → ℝ} (hW : Measurable W)
    {C C' : ℝ} (hB : ∀ t > 0, |W t| ≤ C) (hB' : ∀ t > 0, |-t * W t| ≤ C')
    {q : ℝ} (hq : 1 / 2 < q) :
    HasDerivAt (shiftedIntegral W) (shiftedIntegral (fun t => -t * W t) q) q := by
  let W' (t : ℝ) := -t * W t
  have hW' : Measurable W' := measurable_id.neg.mul hW
  have hD : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ r ∈ Ioi (1 / 2 : ℝ),
      HasDerivAt (fun r => shiftedProfile W r t) (shiftedProfile W' r t) r := by
    exact Eventually.of_forall fun t r _ => by
      have hArg : HasDerivAt (fun x : ℝ => -(x - 1 / 2) * t) (-t) r := by
        simpa only [id_eq, neg_one_mul, Pi.neg_apply] using
          (((hasDerivAt_id r).sub_const (1 / 2 : ℝ)).neg.mul_const t)
      have h := (hArg.exp.const_mul (evenGammaProfile t)).mul_const (W t)
      refine h.congr_deriv ?_
      simp only [shiftedProfile, W']
      ring
  have hBound : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ r ∈ Ioi (1 / 2 : ℝ),
      ‖shiftedProfile W' r t‖ ≤ C' * evenGammaProfile t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun r hr => shiftedProfile_bound (mem_Ioi.mp hr).le hB' ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (Ioi_mem_nhds hq)
    (Eventually.of_forall fun r => (shiftedProfile_measurable hW r).aestronglyMeasurable)
    (shiftedProfile_integrable hW hB hq.le)
    (shiftedProfile_measurable hW' q).aestronglyMeasurable hBound
    (evenGammaProfile_integrable.integrableOn.const_mul C') hD).2

private theorem norm_cos_sub_cos_le_two (x y : ℝ) : |Real.cos x - Real.cos y| ≤ 2 := by
  exact (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])

theorem gammaLogContrast_concave_all {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ConcaveOn ℝ (Ici (1 / 2)) (fun q => gammaLogContrast q x y) := by
  let W (t : ℝ) := (Real.cos (y * t) - Real.cos (x * t)) / t ^ 2
  let W₁ (t : ℝ) := -t * W t
  let W₂ (t : ℝ) := -t * W₁ t
  have hW : Measurable W := by unfold W; fun_prop
  have hW₁ : Measurable W₁ := measurable_id.neg.mul hW
  have hW₀ (t : ℝ) (ht : 0 < t) : |W t| ≤ (x ^ 2 + y ^ 2) / 2 := by
    have h := norm_logContrastIntegrand_le (q := 1 / 2) le_rfl x y ht
    change ‖evenGammaProfile t * Real.exp (-((1 / 2 : ℝ) - 1 / 2) * t) * W t‖ ≤ _ at h
    simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one, norm_mul,
      Real.norm_of_nonneg (evenGammaProfile_pos t).le, Real.norm_eq_abs (W t)] at h
    exact (mul_le_mul_iff_right₀ (evenGammaProfile_pos t)).mp (h.trans_eq (mul_comm _ _))
  have hW₁B (t : ℝ) (ht : 0 < t) : |W₁ t| ≤ |y - x| := by
    have h : W₁ t = -(Real.cos (y * t) - Real.cos (x * t)) / t := by
      dsimp [W₁, W]
      field_simp [ht.ne']
    rw [h, abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht]
    have h := Real.abs_cos_sub_cos_le (y * t) (x * t)
    rw [← sub_mul, abs_mul, abs_of_pos ht] at h
    exact h
  have hW₂E (t : ℝ) (ht : 0 < t) : W₂ t = Real.cos (y * t) - Real.cos (x * t) := by
    dsimp [W₂, W₁, W]
    field_simp [ht.ne']
  have hW₂B (t : ℝ) (ht : 0 < t) : |W₂ t| ≤ 2 := by rw [hW₂E t ht]; exact norm_cos_sub_cos_le_two _ _
  have hI (q : ℝ) (hq : 1 / 2 ≤ q) : gammaLogContrast q x y = shiftedIntegral W q :=
    gammaLogContrast_eq_integral hq x y
  have h₁ (q : ℝ) (hq : 1 / 2 < q) :
      HasDerivAt (fun q => gammaLogContrast q x y) (shiftedIntegral W₁ q) q := by
    apply (hasDerivAt_shiftedIntegral hW hW₀ hW₁B hq).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with r hr
    exact hI r (mem_Ioi.mp hr).le
  have h₂ (q : ℝ) (hq : 1 / 2 < q) :
      HasDerivAt (deriv (fun q => gammaLogContrast q x y)) (shiftedIntegral W₂ q) q := by
    apply (hasDerivAt_shiftedIntegral hW₁ hW₁B hW₂B hq).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with r hr
    exact (h₁ r hr).deriv
  have hSign (q : ℝ) (hq : 1 / 2 < q) : shiftedIntegral W₂ q ≤ 0 := by
    have hX := shiftedProfile_integrable (W := fun t => Real.cos (x * t)) (by fun_prop)
      (fun t _ => Real.abs_cos_le_one (x * t)) hq.le
    have hY := shiftedProfile_integrable (W := fun t => Real.cos (y * t)) (by fun_prop)
      (fun t _ => Real.abs_cos_le_one (y * t)) hq.le
    unfold shiftedIntegral
    calc
      _ = ∫ t : ℝ in Ioi 0,
          shiftedProfile (fun t => Real.cos (y * t)) q t -
            shiftedProfile (fun t => Real.cos (x * t)) q t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        rw [shiftedProfile, hW₂E t ht]
        simp only [shiftedProfile, mul_sub]
      _ = (∫ t : ℝ in Ioi 0, shiftedProfile (fun t => Real.cos (y * t)) q t) -
          ∫ t : ℝ in Ioi 0, shiftedProfile (fun t => Real.cos (x * t)) q t :=
        integral_sub hY hX
      _ ≤ _ := by
        simp only [shiftedProfile, gammaCosine_moment hq]
        have h := smoothedEvenGamma_antitone (sub_pos.mpr hq) hx (hx.trans hxy) hxy
        linarith
  apply concaveOn_of_deriv2_nonpos (convex_Ici _)
  · exact (continuousOn_shiftedIntegral hW hW₀).congr (fun q hq => hI q hq)
  · intro q hq
    rw [interior_Ici] at hq
    exact (h₁ q hq).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [interior_Ici] at hq
    exact (h₂ q hq).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [interior_Ici] at hq
    change deriv (deriv (fun q => gammaLogContrast q x y)) q ≤ 0
    rw [(h₂ q hq).deriv]
    exact hSign q hq

theorem gammaLogContrast_concave {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ConcaveOn ℝ (Icc (1 / 2) 1) (fun q => gammaLogContrast q x y) :=
  (gammaLogContrast_concave_all hx hxy).subset (fun _ h => h.1) (convex_Icc _ _)

end ACS12.GammaMeasure

end GammaLogCurvature

section GammaLikelihood

namespace ACS12.GammaMeasure

open Set
open GammaDeficit (lineDensity)

private noncomputable def densityRatio (q x : ℝ) : ℝ :=
  Real.sinh (Real.pi * x) * ‖Complex.Gamma (gammaArgument q x)‖ ^ 2 /
    (Real.pi * x ^ (2 * q - 1))

private theorem gammaArgument_Gamma_pos {q : ℝ} (hq : 0 < q) (x : ℝ) :
    0 < ‖Complex.Gamma (gammaArgument q x)‖ :=
  norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hq))

private theorem densityRatio_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) : 0 < densityRatio q x := by
  unfold densityRatio
  exact div_pos
    (mul_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx))
      (sq_pos_of_pos (gammaArgument_Gamma_pos hq x)))
    (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hx _))

private theorem imageDensity_div_lineDensity {p L s : ℝ} (hp : 0 < p) (hL : 0 < L) (hs : 0 < s) :
    imageDensity p L s / lineDensity p s = densityRatio (p / 2) (L * s / (2 * Real.pi)) := by
  let η := 2 * Real.pi / L
  let x := L * s / (2 * Real.pi)
  have hη : 0 < η := by dsimp [η]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hηx : η * x = s := by dsimp [η, x]; field_simp [hL.ne', Real.pi_ne_zero]
  have hPower : (Real.pi / L) ^ (p - 1) * (2 : ℝ) ^ (p - 1) * x ^ (p - 1) = s ^ (p - 1) := by
    rw [← Real.mul_rpow (div_nonneg Real.pi_pos.le hL.le) (by norm_num),
      show Real.pi / L * 2 = η by dsimp [η]; ring,
      ← Real.mul_rpow hη.le hx.le, hηx]
  have hπx : Real.pi * x = L * s / 2 := by dsimp [x]; field_simp [Real.pi_ne_zero]
  rw [imageDensity_eq_spectral p hL, gammaDensity, densityRatio, lineDensity, gammaArgument]
  change ((Real.pi / L) ^ (p - 1) *
    ((2 : ℝ) ^ (p - 1) * ‖Complex.Gamma ((p / 2 : ℝ) + (x : ℂ) * Complex.I)‖ ^ 2 /
      (Real.pi * Real.Gamma p)) * Real.sinh (L * s / 2)) /
    (s ^ (p - 1) / Real.Gamma p) =
    Real.sinh (Real.pi * x) * ‖Complex.Gamma ((p / 2 : ℝ) + (x : ℂ) * Complex.I)‖ ^ 2 /
      (Real.pi * x ^ (2 * (p / 2) - 1))
  rw [hπx, show 2 * (p / 2) - 1 = p - 1 by ring, ← hPower]
  field_simp [Real.pi_ne_zero, (Real.Gamma_pos_of_pos hp).ne',
    (Real.rpow_pos_of_pos hx (p - 1)).ne', (Real.rpow_pos_of_pos hη (p - 1)).ne',
    (Real.rpow_pos_of_pos (div_pos Real.pi_pos hL) (p - 1)).ne']

private theorem densityRatio_half {x : ℝ} (hx : 0 < x) :
    densityRatio (1 / 2) x = Real.tanh (Real.pi * x) := by
  have hP : 0 < 2 * Real.pi := by positivity
  have hx' : 2 * Real.pi * x / (2 * Real.pi) = x := by field_simp [Real.pi_ne_zero]
  have h := imageDensity_div_lineDensity (p := 1) zero_lt_one hP hx
  rw [hx', imageDensity_one, lineDensity, sub_self, Real.rpow_zero, Real.Gamma_one, div_one] at h
  rw [← h, div_one, show 2 * Real.pi * x / 2 = Real.pi * x by ring]

private theorem densityRatio_one {x : ℝ} (hx : 0 < x) : densityRatio 1 x = 1 := by
  have hP : 0 < 2 * Real.pi := by positivity
  have hx' : 2 * Real.pi * x / (2 * Real.pi) = x := by field_simp [Real.pi_ne_zero]
  have h := imageDensity_div_lineDensity (p := 2) (by norm_num) hP hx
  rw [hx', imageDensity_two hP hx, lineDensity] at h
  norm_num at h
  exact h.symm.trans (div_self hx.ne')

private theorem log_densityRatio {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    Real.log (densityRatio q x) =
      Real.log (Real.sinh (Real.pi * x)) +
        2 * Real.log ‖Complex.Gamma (gammaArgument q x)‖ -
        (Real.log Real.pi + (2 * q - 1) * Real.log x) := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)
  have hG := gammaArgument_Gamma_pos hq x
  unfold densityRatio
  rw [Real.log_div (mul_pos hs (sq_pos_of_pos hG)).ne'
      (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hx _)).ne',
    Real.log_mul hs.ne' (sq_pos_of_pos hG).ne',
    Real.log_mul Real.pi_ne_zero (Real.rpow_pos_of_pos hx _).ne',
    Real.log_pow, Real.log_rpow hx]
  norm_num

private theorem log_densityRatio_sub {q x y : ℝ} (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    Real.log (densityRatio q y) - Real.log (densityRatio q x) =
      2 * gammaLogContrast q x y +
        (Real.log (Real.sinh (Real.pi * y)) - Real.log (Real.sinh (Real.pi * x))) -
        (2 * q - 1) * (Real.log y - Real.log x) := by
  rw [log_densityRatio hq hx, log_densityRatio hq hy, gammaLogContrast,
    Real.log_div (gammaArgument_Gamma_pos hq y).ne' (gammaArgument_Gamma_pos hq x).ne']
  ring

private theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  have ha := Real.exp_lt_exp.mpr hxy
  have hb := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  have h := mul_lt_mul ha hb.le (Real.exp_pos (-y)) (Real.exp_pos y).le
  rw [Real.tanh_eq, Real.tanh_eq]
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [h])

private theorem densityRatio_strictMono {q : ℝ} (hq : 1 / 2 ≤ q) (hq₁ : q < 1) :
    StrictMonoOn (densityRatio q) (Ioi 0) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := hx
  have hy₀ : 0 < y := hy
  have hq₀ : 0 < q := by linarith
  let a := 2 * (1 - q)
  let b := 2 * q - 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hEq : a * (1 / 2) + b * 1 = q := by dsimp [a, b]; ring
  have hG := (gammaLogContrast_concave hx₀.le hxy.le).2 (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1)
    (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1) ha.le hb hab
  simp only [smul_eq_mul, hEq] at hG
  have hX := log_densityRatio_sub (q := q) hq₀ hx₀ hy₀
  have hA := log_densityRatio_sub (q := 1 / 2) (by norm_num) hx₀ hy₀
  have hB := log_densityRatio_sub (q := 1) zero_lt_one hx₀ hy₀
  rw [densityRatio_half hx₀, densityRatio_half hy₀] at hA
  rw [densityRatio_one hx₀, densityRatio_one hy₀, sub_self] at hB
  have hT : Real.log (Real.tanh (Real.pi * x)) < Real.log (Real.tanh (Real.pi * y)) := by
    have hxT := densityRatio_pos (q := 1 / 2) (by norm_num) hx₀
    rw [densityRatio_half hx₀] at hxT
    exact Real.log_lt_log hxT (tanh_strictMono (mul_lt_mul_of_pos_left hxy Real.pi_pos))
  apply (Real.log_lt_log_iff (densityRatio_pos hq₀ hx₀) (densityRatio_pos hq₀ hy₀)).mp
  have hLower := mul_pos ha (sub_pos.mpr hT)
  dsimp only [a, b] at hG hLower
  nlinarith only [hG, hX, hA, hB, hLower,
    congrArg (fun r : ℝ => a * r) hA, congrArg (fun r : ℝ => b * r) hB]

theorem imageDensity_div_lineDensity_strictMono {p L : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hL : 0 < L) : StrictMonoOn (fun s => imageDensity p L s / lineDensity p s) (Ioi 0) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := hx
  have hy₀ : 0 < y := hy
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  dsimp only
  rw [imageDensity_div_lineDensity hp₀ hL hx₀, imageDensity_div_lineDensity hp₀ hL hy₀]
  exact densityRatio_strictMono (by linarith : 1 / 2 ≤ p / 2) (by linarith)
    (show 0 < L * x / (2 * Real.pi) by positivity)
    (show 0 < L * y / (2 * Real.pi) by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hL) (by positivity : (0 : ℝ) < 2 * Real.pi))

theorem imageDensity_div_lineDensity_strictAnti {p L : ℝ} (hp : 2 < p) (hL : 0 < L) :
    StrictAntiOn (fun s => imageDensity p L s / lineDensity p s) (Ioi 0) := by
  let q := p / 2
  have hq : 1 < q := by unfold q; linarith only [hp]
  have hp₀ : 0 < p := by linarith only [hp]
  have hAnti : StrictAntiOn (densityRatio q) (Ioi 0) := by
    intro x hx y hy hxy
    have hx₀ : 0 < x := hx
    have hy₀ : 0 < y := hy
    let a := (q - 1) / (q - 1 / 2)
    let b := (1 / 2) / (q - 1 / 2)
    have hDen : 0 < q - 1 / 2 := by linarith only [hq]
    have ha : 0 < a := div_pos (sub_pos.mpr hq) hDen
    have hb : 0 < b := div_pos (by norm_num) hDen
    have hab : a + b = 1 := by
      unfold a b
      rw [← add_div]
      have hE : q - 1 + 1 / 2 = q - 1 / 2 := by ring
      rw [hE,div_self hDen.ne']
    have hEq : a * (1 / 2) + b * q = 1 := by
      unfold a b
      calc
        _ = (((q - 1) * (1 / 2)) + (1 / 2) * q) / (q - 1 / 2) := by ring
        _ = _ := (div_eq_iff hDen.ne').mpr (by ring)
    have hG := (gammaLogContrast_concave_all hx₀.le hxy.le).2
      (by norm_num : (1 / 2 : ℝ) ∈ Ici (1 / 2))
      (show q ∈ Ici (1 / 2) from by change 1 / 2 ≤ q; linarith only [hq]) ha.le hb.le hab
    simp only [smul_eq_mul,hEq] at hG
    have hX := log_densityRatio_sub (q := q) (zero_lt_one.trans hq) hx₀ hy₀
    have hA := log_densityRatio_sub (q := 1 / 2) (by norm_num) hx₀ hy₀
    have hB := log_densityRatio_sub (q := 1) zero_lt_one hx₀ hy₀
    rw [densityRatio_half hx₀,densityRatio_half hy₀] at hA
    rw [densityRatio_one hx₀,densityRatio_one hy₀,sub_self] at hB
    have hxT := densityRatio_pos (q := 1 / 2) (by norm_num) hx₀
    rw [densityRatio_half hx₀] at hxT
    have hT := Real.log_lt_log hxT (tanh_strictMono (mul_lt_mul_of_pos_left hxy Real.pi_pos))
    have hPos := mul_pos ha (sub_pos.mpr hT)
    have hSum := congrArg (fun r : ℝ => r * (Real.log (Real.sinh (Real.pi * y)) -
      Real.log (Real.sinh (Real.pi * x)))) hab
    have hScale : a * (2 * (1 / 2 : ℝ) - 1) + b * (2 * q - 1) = 1 := by
      linarith only [hEq,hab]
    have hCoef := congrArg (fun r : ℝ => r * (Real.log y - Real.log x)) hScale
    apply (Real.log_lt_log_iff (densityRatio_pos (zero_lt_one.trans hq) hy₀)
      (densityRatio_pos (zero_lt_one.trans hq) hx₀)).mp
    by_contra! h
    have hNonneg := mul_nonneg hb.le (sub_nonneg.mpr h)
    have hAA := congrArg (fun r : ℝ => a * r) hA
    have hXX := congrArg (fun r : ℝ => b * r) hX
    nlinarith only [hG,hB,hPos,hNonneg,hSum,hCoef,hAA,hXX]
  intro x hx y hy hxy
  have hx₀ : 0 < x := hx
  have hy₀ : 0 < y := hy
  dsimp only
  rw [imageDensity_div_lineDensity hp₀ hL hy₀,imageDensity_div_lineDensity hp₀ hL hx₀]
  exact hAnti (show 0 < L * x / (2 * Real.pi) by positivity)
    (show 0 < L * y / (2 * Real.pi) by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hL) (by positivity : (0 : ℝ) < 2 * Real.pi))

end ACS12.GammaMeasure

end GammaLikelihood

section GammaPureLimit

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology
open GammaDeficit (lineDensity lineDensity_exp_integrable lineDensity_exp_integral)

theorem lineDensity_pos {p s : ℝ} (hp : 0 < p) (hs : 0 < s) : 0 < lineDensity p s :=
  div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos hp)

private theorem scaled_deficit_tendsto_zero {p L : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hL : 0 < L) :
    Tendsto (fun t : ℝ => t ^ p * (t ^ (-p) - imagePotential p L t)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have h := ht.mul (tendsto_line_sub_imagePotential_of_lt_two hp hp₂ hL)
  simpa only [Real.zero_rpow hp.ne', zero_mul] using h

private theorem line_power_mul {p t : ℝ} (ht : 0 < t) : t ^ p * t ^ (-p) = 1 := by
  rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]

private theorem eventual_density_lower_impossible {p L c s₀ : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    (hL : 0 < L) (hc : 1 < c) (hs₀ : 0 < s₀)
    (hLower : ∀ s ≥ s₀, c * lineDensity p s ≤ imageDensity p L s) : False := by
  let M := ∫ s : ℝ in Ioo 0 s₀, c * lineDensity p s
  have hM : IntegrableOn (fun s : ℝ => c * lineDensity p s) (Ioo 0 s₀) :=
    ((((intervalIntegral.integrableOn_Ioo_rpow_iff hs₀).mpr
      (show -1 < p - 1 by linarith)).div_const (Real.Gamma p)).const_mul c)
  have hBound (t : ℝ) (ht : 0 < t) :
      c * t ^ (-p) - imagePotential p L t ≤ M := by
    let f (s : ℝ) := c * (lineDensity p s * Real.exp (-s * t)) -
      imageDensity p L s * Real.exp (-s * t)
    have hLine := (lineDensity_exp_integrable hp ht).const_mul c
    have hImage := imagePotential_integrable hp hL ht
    have hI : IntegrableOn f (Ioi 0) := hLine.sub hImage
    have hInt : (∫ s : ℝ in Ioi 0, f s) = c * t ^ (-p) - imagePotential p L t := by
      calc
        _ = (∫ s : ℝ in Ioi 0, c * (lineDensity p s * Real.exp (-s * t))) -
            ∫ s : ℝ in Ioi 0, imageDensity p L s * Real.exp (-s * t) :=
          integral_sub hLine hImage
        _ = _ := by rw [integral_const_mul, lineDensity_exp_integral hp ht, imagePotential]
    have hTailSub : Ici s₀ ⊆ Ioi (0 : ℝ) := fun s hs => hs₀.trans_le hs
    have hHeadSub : Ioo (0 : ℝ) s₀ ⊆ Ioi 0 := fun _ hs => hs.1
    have hUnion : Ioo (0 : ℝ) s₀ ∪ Ici s₀ = Ioi 0 := by
      ext s
      constructor
      · exact fun h => h.elim (hHeadSub ·) (hTailSub ·)
      · intro hs
        rcases lt_or_ge s s₀ with h | h
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr h
    have hDisj : Disjoint (Ioo (0 : ℝ) s₀) (Ici s₀) :=
      Set.disjoint_left.mpr fun s hs hs' => (not_lt_of_ge hs') hs.2
    have hSplit := setIntegral_union hDisj measurableSet_Ici (hI.mono_set hHeadSub) (hI.mono_set hTailSub)
    rw [hUnion, hInt] at hSplit
    have hTail : (∫ s : ℝ in Ici s₀, f s) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      dsimp only [f]
      rw [← mul_assoc, ← sub_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hLower s hs)) (Real.exp_pos _).le
    have hHead : (∫ s : ℝ in Ioo 0 s₀, f s) ≤ M := by
      apply integral_mono_ae (hI.mono_set hHeadSub) hM
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [f]
      have hExp : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hρ : 0 ≤ c * lineDensity p s := mul_nonneg (by linarith) (lineDensity_pos hp hs.1).le
      have hW := mul_nonneg (imageDensity_pos hp hL hs.1).le (Real.exp_pos (-s * t)).le
      linarith [mul_le_of_le_one_right hρ hExp]
    linarith
  have hLim := (scaled_deficit_tendsto_zero hp hp₂ hL).add_const (c - 1)
  have hR := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const M
  have hContr : c - 1 ≤ 0 := by
    simp only [zero_add] at hLim
    simp only [Real.zero_rpow hp.ne', zero_mul] at hR
    apply le_of_tendsto_of_tendsto hLim hR
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    have h := mul_le_mul_of_nonneg_left (hBound t ht₀) (Real.rpow_pos_of_pos ht₀ p).le
    have hEq : t ^ p * (c * t ^ (-p) - imagePotential p L t) =
        t ^ p * (t ^ (-p) - imagePotential p L t) + (c - 1) := by
      ring_nf
      have hP := line_power_mul (p := p) ht₀
      linear_combination (c - 1) * hP
    rwa [hEq] at h
  linarith

theorem imageDensity_lt_lineDensity {p L s : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hL : 0 < L) (hs : 0 < s) :
    imageDensity p L s < lineDensity p s := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let r (t : ℝ) := imageDensity p L t / lineDensity p t
  have hMono : StrictMonoOn r (Ioi 0) := imageDensity_div_lineDensity_strictMono hp hp₂ hL
  by_contra! h
  have h₁ : 1 ≤ r s := (le_div_iff₀ (lineDensity_pos hp₀ hs)).mpr (by simpa using h)
  let t := s + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hst : s < t := by dsimp [t]; linarith
  have hc : 1 < r t := h₁.trans_lt (hMono hs ht hst)
  apply eventual_density_lower_impossible hp₀ hp₂ hL hc ht
  intro u hu
  have hU : 0 < u := ht.trans_le hu
  exact (le_div_iff₀ (lineDensity_pos hp₀ hU)).mp (hMono.monotoneOn ht hU hu)

end ACS12.GammaMeasure

end GammaPureLimit

section GammaLawPath

namespace ACS12.GammaMeasure

open MeasureTheory Set Filter
open scoped Topology
open GammaDeficit (lineDensity signedDensity lineDensity_exp_integrable lineDensity_exp_integral
  gamma_exp_integral integrable_gamma_exp)

noncomputable def lawDensity (p L θ s : ℝ) : ℝ :=
  (1 - θ) * lineDensity p s + θ * imageDensity p L s

noncomputable def lawSelf (p L θ : ℝ) : ℝ := θ * imageSelf p L

theorem lawDensity_pos {p L θ s : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hs : 0 < s) : 0 < lawDensity p L θ s := by
  unfold lawDensity
  rcases lt_or_eq_of_le hθ.2 with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (lineDensity_pos hp hs))
      (mul_nonneg hθ.1 (imageDensity_pos hp hL hs).le)
  · simpa only [h, sub_self, zero_mul, one_mul, zero_add] using imageDensity_pos hp hL hs

theorem lawDensity_div_antitone {p L θ : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (fun s => lawDensity p L θ s / s) (Ioi 0) := by
  have hLine (s : ℝ) (hs : 0 < s) : lineDensity p s / s = s ^ (p - 2) / Real.Gamma p := by
    have hPow : s ^ (p - 1) / s = s ^ (p - 2) := by
      calc
        _ = s ^ (p - 1) / s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hs]; congr 1; ring
    unfold lineDensity
    rw [div_right_comm, hPow]
  have hρ : AntitoneOn (fun s => lineDensity p s / s) (Ioi 0) := by
    intro s hs t ht hst
    dsimp only
    rw [hLine s hs, hLine t ht]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs hst (by linarith))
      (Real.Gamma_pos_of_pos hp).le
  intro s hs t ht hst
  have hw := imageDensity_div_antitone hp hp₂ hL hs ht hst
  dsimp only at hw ⊢
  simp only [lawDensity, add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hρ hs ht hst) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hw hθ.1)

theorem signedDensity_div_lawDensity_antitone {p L θ : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (fun s => signedDensity p L s / lawDensity p L θ s) (Ioi 0) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let r (s : ℝ) := imageDensity p L s / lineDensity p s
  have hEq (s : ℝ) (hs : 0 < s) : signedDensity p L s / lawDensity p L θ s =
      (1 - r s) / (1 - θ + θ * r s) := by
    have hρ := lineDensity_pos hp₀ hs
    have hw := lawDensity_pos hp₀ hL hθ hs
    have he : (1 - θ + θ * r s) * lineDensity p s = lawDensity p L θ s := by
      dsimp [r, lawDensity]
      field_simp [hρ.ne']
    have hd : 1 - θ + θ * r s ≠ 0 := by
      intro h
      rw [h, zero_mul] at he
      exact hw.ne' he.symm
    unfold signedDensity
    apply (div_eq_div_iff hw.ne' hd).mpr
    rw [← he]
    dsimp only [r]
    field_simp [hρ.ne']
  have hR := (imageDensity_div_lineDensity_strictMono hp hp₂ hL).monotoneOn
  intro s hs t ht hst
  dsimp only
  rw [hEq t ht, hEq s hs]
  have hden (x : ℝ) (hx : 0 < x) : 0 < 1 - θ + θ * r x := by
    rcases lt_or_eq_of_le hθ.2 with h | h
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h)
        (mul_nonneg hθ.1 (div_pos (imageDensity_pos hp₀ hL hx) (lineDensity_pos hp₀ hx)).le)
    · simpa only [h, sub_self, one_mul, zero_add] using
        div_pos (imageDensity_pos hp₀ hL hx) (lineDensity_pos hp₀ hx)
  apply (div_le_div_iff₀ (hden t ht) (hden s hs)).mpr
  nlinarith only [show r s ≤ r t from hR hs ht hst]

theorem lawIntegral_eq {p L θ : ℝ} {f : ℝ → ℝ}
    (hρ : IntegrableOn (fun s => lineDensity p s * f s) (Ioi 0))
    (hw : IntegrableOn (fun s => imageDensity p L s * f s) (Ioi 0)) :
    (∫ s : ℝ in Ioi 0, lawDensity p L θ s * f s) =
      (1 - θ) * (∫ s : ℝ in Ioi 0, lineDensity p s * f s) +
        θ * (∫ s : ℝ in Ioi 0, imageDensity p L s * f s) := by
  calc
    _ = ∫ s : ℝ in Ioi 0, (1 - θ) * (lineDensity p s * f s) +
        θ * (imageDensity p L s * f s) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by unfold lawDensity; ring
    _ = _ := by
      have h : (∫ s : ℝ in Ioi 0, (1 - θ) * (lineDensity p s * f s) +
            θ * (imageDensity p L s * f s)) =
          (∫ s : ℝ in Ioi 0, (1 - θ) * (lineDensity p s * f s)) +
            ∫ s : ℝ in Ioi 0, θ * (imageDensity p L s * f s) :=
        integral_add (hρ.const_mul (1 - θ)) (hw.const_mul θ)
      rw [h, integral_const_mul, integral_const_mul]

end ACS12.GammaMeasure

end GammaLawPath

section GammaInterlacing

namespace ACS12.GammaMeasure

noncomputable def interlacingProduct (a b : ℕ → ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∏ i ∈ Finset.range N, (1 + z / a i) / (1 + z / b i)

end ACS12.GammaMeasure

end GammaInterlacing

section GammaEulerLaw

namespace ACS12.GammaMeasure

open Filter
open scoped Topology

noncomputable def gammaEulerSite (q : ℝ) (i : ℕ) : ℝ := (q + (i : ℝ)) ^ 2

private theorem gammaSeq_square_contrast {q : ℝ} (hq : 0 < q) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    (‖Complex.GammaSeq (gammaArgument q x) N‖ / ‖Complex.GammaSeq (gammaArgument q 0) N‖) ^ 2 =
      ∏ j ∈ Finset.range (N + 1), (1 + x ^ 2 / gammaEulerSite q j)⁻¹ := by
  let G (t : ℝ) := ∏ j ∈ Finset.range (N + 1), ‖gammaArgument q t + (j : ℂ)‖
  have hTerm (t : ℝ) (j : ℕ) : 0 < ‖gammaArgument q t + (j : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re,gammaArgument_re,Complex.natCast_re,Complex.zero_re] at h
    linarith only [h,hq,Nat.cast_nonneg (α := ℝ) j]
  have hG (t : ℝ) : 0 < G t := Finset.prod_pos fun j _ => hTerm t j
  let K := (N : ℝ) ^ q * (N.factorial : ℝ)
  have hK : 0 < K := by dsimp only [K]; positivity
  rw [norm_GammaSeq hq,norm_GammaSeq hq]
  change (K / G x / (K / G 0)) ^ 2 = _
  rw [show K / G x / (K / G 0) = G 0 / G x by field_simp [hK.ne',(hG x).ne',(hG 0).ne']]
  rw [div_pow]
  dsimp only [G]
  rw [← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [norm_gammaArgument_add,norm_gammaArgument_add]
  unfold gammaEulerSite
  have hqj : 0 < q + (j : ℝ) := by positivity
  have hs : 0 < (q + (j : ℝ)) ^ 2 + x ^ 2 := by positivity
  have hB : 0 < 1 + x ^ 2 / (q + (j : ℝ)) ^ 2 := by positivity
  field_simp [hqj.ne',hs.ne',hB.ne']
  norm_num

theorem gammaEulerProduct_tendsto {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Tendsto (fun N => interlacingProduct (gammaEulerSite 1) (gammaEulerSite q) N (x ^ 2)) atTop
      (𝓝 (gammaNormalizedRatio q x)) := by
  have hL (c : ℝ) (hc : 0 < c) :=
    (((Complex.GammaSeq_tendsto_Gamma (gammaArgument c x)).norm.div
      (Complex.GammaSeq_tendsto_Gamma (gammaArgument c 0)).norm (norm_gamma_argument_ne hc 0)).pow 2)
  have hD : (‖Complex.Gamma (gammaArgument 1 x)‖ / ‖Complex.Gamma (gammaArgument 1 0)‖) ^ 2 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (norm_gamma_argument_ne zero_lt_one x) (norm_gamma_argument_ne zero_lt_one 0))
  have hQ := (hL q hq).div (hL 1 zero_lt_one) hD
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hQ.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  dsimp only [Pi.div_apply,Pi.pow_apply]
  rw [gammaSeq_square_contrast hq x (by omega),gammaSeq_square_contrast zero_lt_one x (by omega),
    ← Finset.prod_div_distrib]
  unfold interlacingProduct
  exact Finset.prod_congr rfl (fun i _ => by rw [inv_div_inv])

end ACS12.GammaMeasure

end GammaEulerLaw

section GammaSublinear

namespace ACS12.GammaMeasure

open Filter
open scoped Topology

noncomputable def gammaSpectralRatio (q z : ℝ) : ℝ := gammaNormalizedRatio q (Real.sqrt z)

theorem gammaSpectralRatio_pos {q : ℝ} (hq : 0 < q) (z : ℝ) : 0 < gammaSpectralRatio q z := by
  unfold gammaSpectralRatio gammaNormalizedRatio
  exact div_pos (sq_pos_of_ne_zero (div_ne_zero (norm_gamma_argument_ne hq _) (norm_gamma_argument_ne hq _)))
    (sq_pos_of_ne_zero (div_ne_zero (norm_gamma_argument_ne zero_lt_one _) (norm_gamma_argument_ne zero_lt_one _)))

theorem gammaSpectralRatio_euler {q z : ℝ} (hq : 0 < q) (hz : 0 ≤ z) :
    Tendsto (fun N => interlacingProduct (gammaEulerSite 1) (gammaEulerSite q) N z) atTop
      (𝓝 (gammaSpectralRatio q z)) := by
  simpa only [gammaSpectralRatio,Real.sq_sqrt hz] using gammaEulerProduct_tendsto hq (Real.sqrt z)

end ACS12.GammaMeasure

end GammaSublinear

section GammaSpectralOrder

namespace ACS12.GammaMeasure

open Set Filter
open scoped Topology

theorem gammaSpectralRatio_strictMono {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (gammaSpectralRatio q) (Ici 0) := by
  intro x hx y hy hxy
  have hx₀ : 0 ≤ x := hx
  have hy₀ : 0 ≤ y := hy
  let a := gammaEulerSite 1
  let b := gammaEulerSite q
  let F (z : ℝ) (i : ℕ) := (1 + z / a i) / (1 + z / b i)
  have ha (i : ℕ) : 0 < a i := by unfold a gammaEulerSite; positivity
  have hab (i : ℕ) : a i < b i := by
    unfold a b gammaEulerSite
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hq])
  have hb (i : ℕ) := (ha i).trans (hab i)
  have hF (i : ℕ) (z : ℝ) (hz : 0 ≤ z) : 0 < F z i := by
    unfold F
    exact div_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg hz (ha i).le))
      (add_pos_of_pos_of_nonneg one_pos (div_nonneg hz (hb i).le))
  have hGt (i : ℕ) : F x i < F y i := by
    have hEq (z : ℝ) (hz : 0 ≤ z) :
        F z i = 1 + (b i / a i - 1) * (z / (z + b i)) := by
      unfold F
      have hQ : 0 < z + b i := add_pos_of_nonneg_of_pos hz (hb i)
      have hN (v : ℝ) (hv : 0 < v) : 1 + z / v = (z + v) / v := by
        rw [add_div,div_self hv.ne',add_comm]
      rw [hN _ (ha i),hN _ (hb i)]
      field_simp [(ha i).ne',(hb i).ne',hQ.ne']
      ring
    rw [hEq x hx₀,hEq y hy₀]
    have hS : x / (x + b i) < y / (y + b i) := by
      apply (div_lt_div_iff₀ (add_pos_of_nonneg_of_pos hx₀ (hb i))
        (add_pos_of_nonneg_of_pos hy₀ (hb i))).mpr
      nlinarith only [mul_pos (sub_pos.mpr hxy) (hb i)]
    have hT := mul_lt_mul_of_pos_left hS (sub_pos.mpr ((one_lt_div (ha i)).mpr (hab i)))
    linarith only [hT]
  let c := F y 0 / F x 0
  have hc : 1 < c := (one_lt_div (hF 0 x hx₀)).mpr (hGt 0)
  have hP (N : ℕ) (hN : 1 ≤ N) :
      c * interlacingProduct a b N x ≤ interlacingProduct a b N y := by
    unfold interlacingProduct
    change c * (∏ i ∈ Finset.range N, F x i) ≤ ∏ i ∈ Finset.range N, F y i
    have hMem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range N) (F x) hMem,
      ← Finset.mul_prod_erase (Finset.range N) (F y) hMem,← mul_assoc]
    have hEq : c * F x 0 = F y 0 := div_mul_cancel₀ _ (hF 0 x hx₀).ne'
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => (hF i x hx₀).le) (fun i _ => (hGt i).le)) (hF 0 y hy₀).le
  have hL := le_of_tendsto_of_tendsto ((gammaSpectralRatio_euler (zero_lt_one.trans hq) hx₀).const_mul c)
    (gammaSpectralRatio_euler (zero_lt_one.trans hq) hy₀)
    ((eventually_ge_atTop (1 : ℕ)).mono fun N hN => hP N hN)
  exact (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc (gammaSpectralRatio_pos (zero_lt_one.trans hq) x) :
    gammaSpectralRatio q x < c * gammaSpectralRatio q x).trans_le hL

theorem imageDensity_div_strictMono {p L : ℝ} (hp : 2 < p) (hL : 0 < L) :
    StrictMonoOn (fun s => imageDensity p L s / s) (Ioi 0) := by
  let q := p / 2
  let t (s : ℝ) := L * s / (2 * Real.pi)
  let C := (Real.pi / L) ^ (p - 1) * (2 : ℝ) ^ (p - 1) /
        (Real.Gamma p * (Real.pi / L) * 2)
  let A := (‖Complex.Gamma (gammaArgument q 0)‖ / ‖Complex.Gamma (gammaArgument 1 0)‖) ^ 2
  have hq : 1 < q := by unfold q; linarith only [hp]
  have hp₀ : 0 < p := by linarith only [hp]
  have hC : 0 < C := by unfold C; positivity
  have hA : 0 < A := sq_pos_of_ne_zero (div_ne_zero (norm_gamma_argument_ne (zero_lt_one.trans hq) 0)
    (norm_gamma_argument_ne zero_lt_one 0))
  have hEq (s : ℝ) (hs : 0 < s) :
      imageDensity p L s / s = (C * A) * gammaSpectralRatio q ((t s) ^ 2) := by
    rw [imageDensity_div_eq_ratio hp₀ hL hs]
    have hT : 0 ≤ t s := by unfold t; positivity
    unfold gammaSpectralRatio
    rw [Real.sqrt_sq hT]
    unfold gammaNormalizedRatio A
    change C * (‖Complex.Gamma (gammaArgument q (t s))‖ / ‖Complex.Gamma (gammaArgument 1 (t s))‖) ^ 2 = _
    rw [div_pow,div_pow,div_pow,div_pow]
    field_simp [norm_gamma_argument_ne (zero_lt_one.trans hq) 0,norm_gamma_argument_ne zero_lt_one 0,
      norm_gamma_argument_ne zero_lt_one (t s)]
  intro x hx y hy hxy
  have hx₀ : 0 < x := hx
  have hy₀ : 0 < y := hy
  have hT : t x < t y := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hL) (by positivity)
  have hS : (t x) ^ 2 < (t y) ^ 2 := (sq_lt_sq₀ (by unfold t; positivity) (by unfold t; positivity)).mpr hT
  change imageDensity p L x / x < imageDensity p L y / y
  rw [hEq x hx₀,hEq y hy₀]
  exact mul_lt_mul_of_pos_left (gammaSpectralRatio_strictMono hq (mem_Ici.mpr (sq_nonneg _)) (mem_Ici.mpr (sq_nonneg _)) hS) (mul_pos hC hA)

end ACS12.GammaMeasure

end GammaSpectralOrder
