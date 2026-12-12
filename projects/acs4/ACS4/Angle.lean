import ACS4.Envelope

noncomputable section
namespace ACS4

def separationAngle (u v : ℂ) : ℝ :=
  Real.arccos (dot (components u) (components v)/(‖u‖*‖v‖))

def jacobiMagnitude (α : ℝ) (u v : ℂ) : ℝ :=
  Real.arctan (-cross (components u) (components v) /
    (dot (components u) (components v)-α*‖u‖^2))

theorem dot_cross_norm_identity (u v : ℂ) :
    dot (components u) (components v)^2 + cross (components u) (components v)^2 =
      (‖u‖*‖v‖)^2 := by
  rw [mul_pow, ← squareLength_components, ← squareLength_components]
  simp only [components, dot, cross, squareLength]
  ring

theorem dot_norm_bounds (u v : ℂ) :
    -(‖u‖*‖v‖) ≤ dot (components u) (components v) ∧
      dot (components u) (components v) ≤ ‖u‖*‖v‖ := by
  have h := dot_cross_norm_identity u v
  have hp := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  have hs := sq_nonneg (cross (components u) (components v))
  constructor <;> nlinarith

theorem separationAngle_mem (u v : ℂ) : separationAngle u v ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem separationAngle_cos (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    dot (components u) (components v) = ‖u‖*‖v‖*Real.cos (separationAngle u v) := by
  have hp := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hb := dot_norm_bounds u v
  have hc : Real.cos (separationAngle u v) = dot (components u) (components v)/(‖u‖*‖v‖) := by
    apply Real.cos_arccos
    · apply (le_div_iff₀ hp).mpr
      nlinarith [hb.1]
    · apply (div_le_iff₀ hp).mpr
      nlinarith [hb.2]
  rw [hc]
  field_simp

theorem separationAngle_sin (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcross : cross (components u) (components v) ≤ 0) :
    -cross (components u) (components v) = ‖u‖*‖v‖*Real.sin (separationAngle u v) := by
  have hnorm := dot_cross_norm_identity u v
  have hcos := congrArg (fun x : ℝ => x^2) (separationAngle_cos u v hu hv)
  have htrig := congrArg (fun x : ℝ => (‖u‖*‖v‖)^2*x)
    (Real.sin_sq_add_cos_sq (separationAngle u v))
  have hs : 0 ≤ ‖u‖*‖v‖*Real.sin (separationAngle u v) :=
    mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      (Real.sin_nonneg_of_mem_Icc (separationAngle_mem u v))
  have heq : (‖u‖*‖v‖*Real.sin (separationAngle u v))^2 =
      cross (components u) (components v)^2 := by
    nlinarith only [hnorm, hcos, htrig]
  nlinarith only [heq, hs, hcross]

theorem continuousAt_separationAngle (u v : ℝ → ℂ) {t : ℝ}
    (hu : ContinuousAt u t) (hv : ContinuousAt v t) (hu0 : u t ≠ 0) (hv0 : v t ≠ 0) :
    ContinuousAt (fun s => separationAngle (u s) (v s)) t := by
  unfold separationAngle
  apply Real.continuous_arccos.continuousAt.comp
  apply ContinuousAt.div
  · change ContinuousAt (fun s => (u s).re*(v s).re+(u s).im*(v s).im) t
    fun_prop
  · exact hu.norm.mul hv.norm
  · exact mul_ne_zero (norm_ne_zero_iff.mpr hu0) (norm_ne_zero_iff.mpr hv0)

theorem Orbit.continuousAt_separationAngle {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) :
    ContinuousAt (fun s => separationAngle (o.q s 0-o.q s 1) (o.q s 2-o.q s 1)) t := by
  apply ACS4.continuousAt_separationAngle _ _
    (o.relative_position_deriv ht 0 1).continuousAt (o.relative_position_deriv ht 2 1).continuousAt
  · exact sub_ne_zero.mpr (fun h => (by decide : (0 : Body) ≠ 1) (o.noCollision t ht h))
  · exact sub_ne_zero.mpr (fun h => (by decide : (2 : Body) ≠ 1) (o.noCollision t ht h))

theorem physical_nearest_envelope_distance_guard {α : ℝ} (u v : ℂ)
    (ha : 0 ≤ α) (ha4 : α ≤ 1/4) (hu : u ≠ 0) (hn : ‖u‖ ≤ ‖v‖)
    (hcross : cross (components u) (components v) ≤ 0)
    (hθ : separationAngle u v ≤ Real.pi/3)
    (hbound : jacobiMagnitude α u v ≤ angleEnvelope α (Real.pi/12)) : ‖v-u‖ < ‖v‖ := by
  have hv : v ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hu).trans_le hn)
  exact nearest_envelope_distance_guard u v ha ha4 hu hn
    ⟨(separationAngle_mem u v).1, hθ⟩
    (separationAngle_cos u v hu hv) (separationAngle_sin u v hu hv hcross) hbound

theorem cross_scaledJacobi (a b : ℝ) (u v : ℂ) :
    cross (components u) (components (scaledJacobi a b u v)) =
      (a+b)*cross (components u) (components v) := by
  simp only [cross, components, scaledJacobi, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem dot_scaledJacobi (a b : ℝ) (u v : ℂ) :
    dot (components u) (components (scaledJacobi a b u v)) =
      (a+b)*dot (components u) (components v)-a*‖u‖^2 := by
  rw [← squareLength_components]
  simp only [dot, squareLength, components, scaledJacobi, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem jacobiMagnitude_scaled (a b : ℝ) (u v : ℂ) (hab : a+b ≠ 0) :
    jacobiMagnitude (a/(a+b)) u v =
      -Real.arctan (cross (components u) (components (scaledJacobi a b u v)) /
        dot (components u) (components (scaledJacobi a b u v))) := by
  rw [cross_scaledJacobi, dot_scaledJacobi]
  have heq : (a+b)*dot (components u) (components v)-a*‖u‖^2 =
      (a+b)*(dot (components u) (components v)-(a/(a+b))*‖u‖^2) := by
    field_simp
  rw [heq, mul_div_mul_left _ _ hab]
  simp only [jacobiMagnitude, neg_div, Real.arctan_neg]

theorem nearest_angle_guards {α : ℝ} (u v : ℂ)
    (ha : 0 ≤ α) (ha4 : α ≤ 1/4) (hu : u ≠ 0) (hn : ‖u‖ ≤ ‖v‖)
    (hθ : separationAngle u v ≤ Real.pi/3) :
    0 < dot (components u) (components v)-α*‖u‖^2 ∧ ‖v-u‖ ≤ ‖v‖ := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : 0 < ‖v‖ := hr.trans_le hn
  have hd := separationAngle_cos u v hu (norm_pos_iff.mp hs)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (separationAngle_mem u v).1
    (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) hθ
  rw [Real.cos_pi_div_three] at hc
  have hprod : ‖u‖^2 ≤ ‖u‖*‖v‖ := by nlinarith [mul_le_mul_of_nonneg_left hn hr.le]
  have hdot : ‖u‖*‖v‖/2 ≤ dot (components u) (components v) := by
    have hh := mul_le_mul_of_nonneg_left hc (mul_pos hr hs).le
    nlinarith only [hh, hd]
  have halpha : α*‖u‖^2 ≤ (1/4)*‖u‖^2 := mul_le_mul_of_nonneg_right ha4 (sq_nonneg _)
  constructor
  · nlinarith [mul_pos hr hs]
  · have hdist : ‖v-u‖^2 = ‖v‖^2+‖u‖^2-2*dot (components u) (components v) := by
      simp only [← squareLength_components, squareLength, components, dot,
        Complex.sub_re, Complex.sub_im]
      ring
    nlinarith [norm_nonneg (v-u)]

theorem separationAngle_le_jacobiMagnitude {α : ℝ} (u v : ℂ)
    (ha : 0 ≤ α) (ha4 : α ≤ 1/4) (hu : u ≠ 0) (hn : ‖u‖ ≤ ‖v‖)
    (hcross : cross (components u) (components v) ≤ 0)
    (hθ : separationAngle u v ≤ Real.pi/3) :
    separationAngle u v ≤ jacobiMagnitude α u v := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : 0 < ‖v‖ := hr.trans_le hn
  have heq := jacobi_angle_eq_envelope α ‖u‖ ‖v‖ (separationAngle u v)
    (components u) (components v) hr.ne' hs.ne' (squareLength_components u)
    (separationAngle_cos u v hu (norm_pos_iff.mp hs))
    (separationAngle_sin u v hu (norm_pos_iff.mp hs) hcross)
  rw [squareLength_components] at heq
  change separationAngle u v ≤ Real.arctan _
  rw [heq]
  apply physical_angle_le_envelope (by positivity) _ ⟨(separationAngle_mem u v).1, hθ⟩
  have hb : α*‖u‖/‖v‖ ≤ α := (div_le_iff₀ hs).mpr (mul_le_mul_of_nonneg_left hn ha)
  exact hb.trans ha4

theorem Orbit.jacobiMagnitude_deriv_neg {m : Mass} (o : Orbit m)
    (hm : PositiveMass m) {t : ℝ} (ht : t ∈ o.domain)
    (hd : dot (components (o.q t 0-o.q t 1))
      (components (scaledJacobi (m 0) (m 1) (o.q t 0-o.q t 1) (o.q t 2-o.q t 1))) ≠ 0)
    (hl : cross (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) < 0) :
    deriv (fun s => jacobiMagnitude (m 0/(m 0+m 1))
      (o.q s 0-o.q s 1) (o.q s 2-o.q s 1)) t < 0 := by
  have hp := o.jacobi_slope_deriv_pos hm ht hd hl
  have hf := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
  have hg := hf.arctan.neg
  have heq : (fun s => jacobiMagnitude (m 0/(m 0+m 1))
      (o.q s 0-o.q s 1) (o.q s 2-o.q s 1)) =
      (fun s => -Real.arctan (cross (components (o.q s 0-o.q s 1))
        (components (scaledJacobi (m 0) (m 1) (o.q s 0-o.q s 1) (o.q s 2-o.q s 1))) /
        dot (components (o.q s 0-o.q s 1))
        (components (scaledJacobi (m 0) (m 1) (o.q s 0-o.q s 1) (o.q s 2-o.q s 1))))) := by
    funext s
    exact jacobiMagnitude_scaled _ _ _ _ (ne_of_gt (add_pos (hm 0) (hm 1)))
  rw [heq]
  calc
    _ = _ := hg.deriv
    _ < 0 := neg_neg_of_pos (mul_pos (by positivity) hp)

end ACS4
