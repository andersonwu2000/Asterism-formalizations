import ACS4.Model
import ACS4.Torque
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace ACS4

def components (z : ℂ) : Plane := (z.re, z.im)

theorem force_zero (m : Mass) (q : State) :
    force m q 0 = (m 1 / ‖q 1 - q 0‖ ^ 3) • (q 1 - q 0) +
      (m 2 / ‖q 2 - q 0‖ ^ 3) • (q 2 - q 0) := by
  simp [force, Fin.sum_univ_three]

theorem force_one (m : Mass) (q : State) :
    force m q 1 = (m 0 / ‖q 0 - q 1‖ ^ 3) • (q 0 - q 1) +
      (m 2 / ‖q 2 - q 1‖ ^ 3) • (q 2 - q 1) := by
  simp [force, Fin.sum_univ_three]

/-- The heliocentric formula follows from the original three-body force sum. -/
theorem force_relative_zero_one (m : Mass) (q : State) :
    components (force m q 0 - force m q 1) =
    relativeAcceleration (m 0) (m 1) (m 2)
      (1 / ‖q 0 - q 1‖ ^ 3) (1 / ‖q 2 - q 0‖ ^ 3)
      (1 / ‖q 2 - q 1‖ ^ 3)
      (components (q 0 - q 1)) (components (q 2 - q 1)) := by
  rw [force_zero, force_one, norm_sub_rev (q 1) (q 0)]
  apply Prod.ext <;> simp only [components, relativeAcceleration, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, div_eq_mul_inv] <;> ring

/-- Exact relative torque, now attached to the original Newtonian force. -/
theorem force_relative_torque (m : Mass) (q : State) :
    cross (components (q 0 - q 1)) (components (force m q 0 - force m q 1)) =
      m 2 * cross (components (q 0 - q 1)) (components (q 2 - q 1)) *
        (1 / ‖q 2 - q 0‖ ^ 3 - 1 / ‖q 2 - q 1‖ ^ 3) := by
  rw [force_relative_zero_one, relative_torque]

theorem squareLength_components (z : ℂ) : squareLength (components z) = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [squareLength, components, Complex.normSq_apply, pow_two]

/-- Translation-invariant angular momentum identity, with the barycentric
correction retained until the center and momentum conditions are imposed. -/
theorem angular_translation_identity (a b c : ℝ) (x y z dx dy dz : ℂ) :
    (a + b + c) * (a * cross (components x) (components dx) +
      b * cross (components y) (components dy) + c * cross (components z) (components dz)) -
      cross (components (a • x + b • y + c • z))
        (components (a • dx + b • dy + c • dz)) =
    (a + b + c) * (a * cross (components (x-y)) (components (dx-dy)) +
      c * cross (components (z-y)) (components (dz-dy))) -
      cross (components (a • (x-y) + c • (z-y)))
        (components (a • (dx-dy) + c • (dz-dy))) := by
  simp only [cross, components, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem kinetic_translation_identity (a b c : ℝ) (x y z : ℂ) :
    (a + b + c) * (a * ‖x‖^2 + b * ‖y‖^2 + c * ‖z‖^2) -
      ‖a • x + b • y + c • z‖^2 =
    (a + b + c) * (a * ‖x-y‖^2 + c * ‖z-y‖^2) -
      ‖a • (x-y) + c • (z-y)‖^2 := by
  simp only [← squareLength_components, squareLength, components, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem kinetic_centered_lower_bound (a b c : ℝ) (x y z : ℂ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hcenter : a • x + b • y + c • z = 0) :
    b * (a * ‖x-y‖^2 + c * ‖z-y‖^2) ≤
      (a+b+c) * (a * ‖x‖^2 + b * ‖y‖^2 + c * ‖z‖^2) := by
  have h := kinetic_translation_identity a b c x y z
  rw [hcenter] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at h
  rw [h]
  simpa only [← squareLength_components, components, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] using
    kinetic_lower_bound a b c (components (x-y)) (components (z-y)) ha hc

theorem complex_angular_derivative (u v : ℝ → ℂ) (a : ℂ) (t : ℝ)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => cross (components (u s)) (components (v s)))
      (cross (components (u t)) (components a)) t := by
  have hur := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hui := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hvr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hv
  have hvi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hv
  exact angular_derivative (fun s => (u s).re) (fun s => (u s).im)
    (fun s => (v s).re) (fun s => (v s).im) t a.re a.im hur hui hvr hvi

theorem Orbit.relative_torque_derivative {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) :
    HasDerivAt (fun s => cross (components (o.q s 0 - o.q s 1))
        (components (o.v s 0 - o.v s 1)))
      (m 2 * cross (components (o.q t 0 - o.q t 1))
        (components (o.q t 2 - o.q t 1)) *
        (1 / ‖o.q t 2 - o.q t 0‖^3 - 1 / ‖o.q t 2 - o.q t 1‖^3)) t := by
  have h := complex_angular_derivative (fun s => o.q s 0 - o.q s 1)
    (fun s => o.v s 0 - o.v s 1) (force m (o.q t) 0 - force m (o.q t) 1) t
    (o.relative_position_deriv ht 0 1) (o.relative_velocity_deriv ht 0 1)
  rwa [force_relative_torque] at h

theorem Orbit.relative_torque_rate_neg {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) (hm : 0 < m 2)
    (hcross : cross (components (o.q t 0 - o.q t 1))
      (components (o.q t 2 - o.q t 1)) < 0)
    (hdist : ‖o.q t 2 - o.q t 0‖ < ‖o.q t 2 - o.q t 1‖) :
    deriv (fun s => cross (components (o.q s 0 - o.q s 1))
      (components (o.v s 0 - o.v s 1))) t < 0 := by
  rw [(o.relative_torque_derivative ht).deriv]
  have hp : 0 < ‖o.q t 2 - o.q t 0‖ := o.distance_pos ht (by decide)
  have hc : ‖o.q t 2 - o.q t 0‖^3 < ‖o.q t 2 - o.q t 1‖^3 := by
    exact pow_lt_pow_left₀ hdist hp.le (by decide)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm hcross)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hc))

/-- On an ordinary interval inside the torque-sign region the inner angular
momentum strictly decreases. The geometric guards are local, not a global
cone-invariance assumption. -/
theorem Orbit.relative_angular_strictAntiOn {m : Mass} (o : Orbit m)
    {D : Set ℝ} (hD : Convex ℝ D) (hdom : D ⊆ o.domain) (hm : 0 < m 2)
    (hcross : ∀ t ∈ D, cross (components (o.q t 0 - o.q t 1))
      (components (o.q t 2 - o.q t 1)) < 0)
    (hdist : ∀ t ∈ D, ‖o.q t 2 - o.q t 0‖ < ‖o.q t 2 - o.q t 1‖) :
    StrictAntiOn (fun s => cross (components (o.q s 0 - o.q s 1))
      (components (o.v s 0 - o.v s 1))) D := by
  apply strictAntiOn_of_deriv_neg hD
  · intro t ht
    exact (o.relative_torque_derivative (hdom ht)).continuousAt.continuousWithinAt
  · intro t ht
    have htD : t ∈ D := interior_subset ht
    exact o.relative_torque_rate_neg (hdom htD) hm (hcross t htD) (hdist t htD)

end ACS4
