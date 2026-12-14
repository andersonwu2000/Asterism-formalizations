import ACS4.Geometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace ACS4
open Filter Topology

/-- A positive scalar multiple of the usual exterior Jacobi vector. -/
def scaledJacobi (a b : ℝ) (u v : ℂ) : ℂ := (a+b) • v - a • u

theorem scaledJacobi_angular_constraint (a b c : ℝ) (u v du dv : ℂ)
    (hL : (a+b+c)*(a*cross (components u) (components du) +
      c*cross (components v) (components dv)) =
      cross (a*u.re+c*v.re, a*u.im+c*v.im) (a*du.re+c*dv.re, a*du.im+c*dv.im)) :
    a*b*(a+b+c)*cross (components u) (components du) +
      c*cross (components (scaledJacobi a b u v))
        (components (scaledJacobi a b du dv)) = 0 := by
  simp only [scaledJacobi, components, cross, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at *
  linear_combination (a+b)*hL

theorem slope_numerator_identity (u y du dy : Plane) :
    (cross du y+cross u dy)*dot u y-cross u y*(dot du y+dot u dy) =
      squareLength u*cross y dy-squareLength y*cross u du := by
  simp only [cross, dot, squareLength]
  ring

theorem cross_hasDerivAt (u y : ℝ → ℂ) (du dy : ℂ) (t : ℝ)
    (hu : HasDerivAt u du t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => cross (components (u s)) (components (y s)))
      (cross (components du) (components (y t)) + cross (components (u t)) (components dy)) t := by
  have ur := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have ui := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have yr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hy
  have yi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hy
  convert (ur.mul yi).sub (ui.mul yr) using 1 <;>
    simp only [components, cross, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] <;>
    first | rfl | ring

theorem dot_hasDerivAt (u y : ℝ → ℂ) (du dy : ℂ) (t : ℝ)
    (hu : HasDerivAt u du t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => dot (components (u s)) (components (y s)))
      (dot (components du) (components (y t)) + dot (components (u t)) (components dy)) t := by
  have ur := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have ui := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have yr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hy
  have yi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hy
  convert (ur.mul yr).add (ui.mul yi) using 1 <;>
    simp only [components, dot, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] <;>
    first | rfl | ring

/-- The tangent of the relative angle, on the chart where the dot product
does not vanish. Its derivative is expressed entirely in Cartesian data. -/
theorem relative_slope_hasDerivAt (u y : ℝ → ℂ) (du dy : ℂ) (t : ℝ)
    (hu : HasDerivAt u du t) (hy : HasDerivAt y dy t)
    (hd : dot (components (u t)) (components (y t)) ≠ 0) :
    HasDerivAt (fun s => cross (components (u s)) (components (y s)) /
      dot (components (u s)) (components (y s)))
      ((squareLength (components (u t))*cross (components (y t)) (components dy) -
        squareLength (components (y t))*cross (components (u t)) (components du)) /
        dot (components (u t)) (components (y t))^2) t := by
  have h := (cross_hasDerivAt u y du dy t hu hy).div (dot_hasDerivAt u y du dy t hu hy) hd
  rwa [slope_numerator_identity] at h

theorem jacobi_slope_rate_pos (κ η : ℝ) (u y du dy : Plane)
    (hk : 0 < κ) (he : 0 < η) (hu : 0 < squareLength u)
    (hd : dot u y ≠ 0) (hinner : cross u du < 0)
    (hL : κ*cross u du+η*cross y dy = 0) :
    0 < (squareLength u*cross y dy-squareLength y*cross u du)/(dot u y)^2 := by
  have hout : 0 < cross y dy := switch_to_second κ η _ _ 0 hk he hinner (by norm_num) hL
  have hp := mul_pos hu hout
  have hn : squareLength y*cross u du ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by dsimp [squareLength]; positivity) hinner.le
  apply div_pos _ (sq_pos_of_ne_zero hd)
  linarith

theorem scaledJacobi_hasDerivAt (a b : ℝ) (u v : ℝ → ℂ) (du dv : ℂ) (t : ℝ)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => scaledJacobi a b (u s) (v s)) (scaledJacobi a b du dv) t :=
  (hv.const_smul (a+b)).sub (hu.const_smul a)

theorem Orbit.jacobi_slope_deriv_pos {m : Mass} (o : Orbit m)
    (hm : PositiveMass m) {t : ℝ} (ht : t ∈ o.domain)
    (hd : dot (components (o.q t 0-o.q t 1))
      (components (scaledJacobi (m 0) (m 1) (o.q t 0-o.q t 1) (o.q t 2-o.q t 1))) ≠ 0)
    (hl : cross (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) < 0) :
    0 < deriv (fun s =>
      cross (components (o.q s 0-o.q s 1))
        (components (scaledJacobi (m 0) (m 1) (o.q s 0-o.q s 1) (o.q s 2-o.q s 1))) /
      dot (components (o.q s 0-o.q s 1))
        (components (scaledJacobi (m 0) (m 1) (o.q s 0-o.q s 1) (o.q s 2-o.q s 1)))) t := by
  have hu := o.relative_position_deriv ht 0 1
  have hv := o.relative_position_deriv ht 2 1
  have hy := scaledJacobi_hasDerivAt (m 0) (m 1) _ _ _ _ t hu hv
  have hderiv := relative_slope_hasDerivAt _ _ _ _ t hu hy hd
  rw [hderiv.deriv]
  refine jacobi_slope_rate_pos (m 0*m 1*(m 0+m 1+m 2)) (m 2) _ _ _ _ ?_ (hm 2) ?_ hd hl ?_
  · have := hm 0; have := hm 1; have := hm 2
    positivity
  · rw [squareLength_components]
    exact sq_pos_of_pos (o.distance_pos ht (by decide))
  · exact scaledJacobi_angular_constraint (m 0) (m 1) (m 2) _ _ _ _
      (heliocentric_angular_constraint m (o.q t) (o.v t) (o.centered t ht) (o.zeroAngular t ht))

theorem distance_lt_of_dot_guard (u v : ℂ)
    (h : ‖u‖^2 < 2*dot (components u) (components v)) : ‖v-u‖ < ‖v‖ := by
  have heq : ‖v-u‖^2 = ‖v‖^2+‖u‖^2-2*dot (components u) (components v) := by
    simp only [← squareLength_components, squareLength, components, dot,
      Complex.sub_re, Complex.sub_im]
    ring
  nlinarith [norm_nonneg (v-u), norm_nonneg v]

theorem derivative_nonpos_of_right_le {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt f d t) (hf : ∀ᶠ s in 𝓝[Set.Ioi t] t, f s ≤ f t) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [hf, self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr (le_of_lt hst))

theorem norm_sq_hasDerivAt (u : ℝ → ℂ) (du : ℂ) (t : ℝ)
    (hu : HasDerivAt u du t) :
    HasDerivAt (fun s => ‖u s‖^2) (2*dot (components (u t)) (components du)) t := by
  have h := dot_hasDerivAt u u du du t hu hu
  have hf : (fun s => dot (components (u s)) (components (u s))) = (fun s => ‖u s‖^2) := by
    funext s
    rw [← squareLength_components]
    simp only [dot, squareLength, pow_two]
  rw [hf] at h
  convert h using 1
  simp only [dot]
  ring

theorem Orbit.radial_switch_sign {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain)
    (heq : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hswitch : ∀ᶠ s in 𝓝[Set.Ioi t] t, ‖o.q s 2-o.q s 1‖ ≤ ‖o.q s 0-o.q s 1‖) :
    dot (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) -
      dot (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) ≤ 0 := by
  have hu := norm_sq_hasDerivAt _ _ t (o.relative_position_deriv ht 0 1)
  have hv := norm_sq_hasDerivAt _ _ t (o.relative_position_deriv ht 2 1)
  have h := derivative_nonpos_of_right_le (hv.sub hu) (by
    filter_upwards [hswitch] with s hs
    simp only [Pi.sub_apply, heq, sub_self]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hs 2))
  linarith

/-- An actual change to the C-nearest side forces the angular sign transfer,
including a tangential crossing of the equal-radius boundary. -/
theorem Orbit.nearest_switch_to_second {m : Mass} (o : Orbit m)
    (hm : PositiveMass m) {t : ℝ} (ht : t ∈ o.domain)
    (heq : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hswitch : ∀ᶠ s in 𝓝[Set.Ioi t] t, ‖o.q s 2-o.q s 1‖ ≤ ‖o.q s 0-o.q s 1‖)
    (hcross : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hinner : cross (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) < 0) :
    0 < cross (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) :=
  o.equal_radius_switch_to_second hm ht heq hcross (o.radial_switch_sign ht heq hswitch) hinner

end ACS4
