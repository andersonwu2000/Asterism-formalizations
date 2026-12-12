import ACS4.Relative

noncomputable section
namespace ACS4

def dot (u v : Plane) : ℝ := u.1*v.1 + u.2*v.2

theorem cross_eq_im (u v : ℂ) :
    cross (components u) (components v) = (star u * v).im := by
  simp [cross, components, Complex.mul_im, Complex.star_def]
  ring

theorem mixed_cross_identity (u v du dv : Plane) :
    squareLength v * cross u dv + squareLength u * cross v du =
      (dot v dv - dot u du) * cross u v +
      (cross u du + cross v dv) * dot u v := by
  simp only [squareLength, cross, dot]
  ring

theorem dot_le_square_of_equal (u v : Plane) (heq : squareLength u = squareLength v) :
    dot u v ≤ squareLength u := by
  dsimp [squareLength, dot] at *
  nlinarith [sq_nonneg (u.1-v.1), sq_nonneg (u.2-v.2)]

theorem switch_coefficients_positive (a b c : ℝ) (u v : Plane)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < squareLength u) (heq : squareLength u = squareLength v) :
    0 < a*((b+c)*squareLength u-c*dot u v) ∧
    0 < c*((a+b)*squareLength u-a*dot u v) := by
  have hdot := dot_le_square_of_equal u v heq
  have h1 := mul_nonneg hc.le (sub_nonneg.mpr hdot)
  have h2 := mul_nonneg ha.le (sub_nonneg.mpr hdot)
  have h3 := mul_pos hb hu
  constructor
  · apply mul_pos ha
    nlinarith
  · apply mul_pos hc
    nlinarith

/-- The equal-radius switching identity has no divisions or polar coordinates. -/
theorem equal_radius_angular_identity (a b c : ℝ) (u v du dv : Plane)
    (heq : squareLength u = squareLength v)
    (hL : (a+b+c)*(a*cross u du+c*cross v dv) =
      cross (a*u.1+c*v.1, a*u.2+c*v.2) (a*du.1+c*dv.1, a*du.2+c*dv.2)) :
    a*((b+c)*squareLength u-c*dot u v)*cross u du +
      c*((a+b)*squareLength u-a*dot u v)*cross v dv =
      a*c*(dot v dv-dot u du)*cross u v := by
  have hm := mixed_cross_identity u v du dv
  rw [← heq] at hm
  have hex : cross (a*u.1+c*v.1, a*u.2+c*v.2)
      (a*du.1+c*dv.1, a*du.2+c*dv.2) =
      a^2*cross u du+c^2*cross v dv+a*c*(cross u dv+cross v du) := by
    simp only [cross]
    ring
  rw [hex] at hL
  linear_combination squareLength u * hL + a*c*hm

theorem equal_radius_switch_to_second (a b c : ℝ) (u v du dv : Plane)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < squareLength u) (heq : squareLength u = squareLength v)
    (hL : (a+b+c)*(a*cross u du+c*cross v dv) =
      cross (a*u.1+c*v.1, a*u.2+c*v.2) (a*du.1+c*dv.1, a*du.2+c*dv.2))
    (hcross : cross u v < 0) (hrad : dot v dv-dot u du ≤ 0)
    (hinner : cross u du < 0) : 0 < cross v dv := by
  obtain ⟨h1,h2⟩ := switch_coefficients_positive a b c u v ha hb hc hu heq
  refine switch_to_second _ _ _ _ (a*c*(dot v dv-dot u du)*cross u v) h1 h2 hinner ?_ ?_
  · rw [mul_assoc]
    exact mul_nonneg (mul_pos ha hc).le (mul_nonneg_of_nonpos_of_nonpos hrad hcross.le)
  · exact equal_radius_angular_identity a b c u v du dv heq hL

theorem equal_radius_switch_to_first (a b c : ℝ) (u v du dv : Plane)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < squareLength u) (heq : squareLength u = squareLength v)
    (hL : (a+b+c)*(a*cross u du+c*cross v dv) =
      cross (a*u.1+c*v.1, a*u.2+c*v.2) (a*du.1+c*dv.1, a*du.2+c*dv.2))
    (hcross : cross u v < 0) (hrad : 0 ≤ dot v dv-dot u du)
    (hinner : 0 < cross v dv) : cross u du < 0 := by
  obtain ⟨h1,h2⟩ := switch_coefficients_positive a b c u v ha hb hc hu heq
  refine switch_to_first _ _ _ _ (a*c*(dot v dv-dot u du)*cross u v) h1 h2 hinner ?_ ?_
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_pos ha hc).le hrad) hcross.le
  · exact equal_radius_angular_identity a b c u v du dv heq hL

/-- The exact heliocentric constraint is a consequence of the physical
center-of-mass and zero-angular-momentum conditions. -/
theorem heliocentric_angular_constraint (m : Mass) (q v : State)
    (hcenter : ∑ i : Body, m i • q i = 0)
    (hangular : angularMomentum m q v = 0) :
    (m 0+m 1+m 2) *
      (m 0*cross (components (q 0-q 1)) (components (v 0-v 1)) +
       m 2*cross (components (q 2-q 1)) (components (v 2-v 1))) =
    cross (m 0*(q 0-q 1).re+m 2*(q 2-q 1).re,
           m 0*(q 0-q 1).im+m 2*(q 2-q 1).im)
          (m 0*(v 0-v 1).re+m 2*(v 2-v 1).re,
           m 0*(v 0-v 1).im+m 2*(v 2-v 1).im) := by
  have h := angular_translation_identity (m 0) (m 1) (m 2)
    (q 0) (q 1) (q 2) (v 0) (v 1) (v 2)
  have hL : m 0*cross (components (q 0)) (components (v 0)) +
      m 1*cross (components (q 1)) (components (v 1)) +
      m 2*cross (components (q 2)) (components (v 2)) = 0 := by
    simpa only [angularMomentum, Fin.sum_univ_three, cross_eq_im] using hangular
  simp only [Fin.sum_univ_three] at hcenter
  rw [hL, hcenter] at h
  simp only [mul_zero, components, Complex.zero_re, Complex.zero_im,
    cross, zero_mul, sub_zero, zero_sub, neg_zero] at h
  have h' := sub_eq_zero.mp h.symm
  simpa only [components, cross, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] using h'

theorem Orbit.equal_radius_switch_to_second {m : Mass} (o : Orbit m)
    (hm : PositiveMass m) {t : ℝ} (ht : t ∈ o.domain)
    (heq : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hcross : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hrad : dot (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) -
      dot (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) ≤ 0)
    (hinner : cross (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) < 0) :
    0 < cross (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) := by
  apply ACS4.equal_radius_switch_to_second (m 0) (m 1) (m 2) _ _ _ _
    (hm 0) (hm 1) (hm 2) _ _ _ hcross hrad hinner
  · rw [squareLength_components]
    exact sq_pos_of_pos (o.distance_pos ht (by decide))
  · simp only [squareLength_components, heq]
  · exact heliocentric_angular_constraint m (o.q t) (o.v t)
      (o.centered t ht) (o.zeroAngular t ht)

end ACS4
