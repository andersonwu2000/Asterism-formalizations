import ACS4.Angle
import ACS4.Barrier

noncomputable section
namespace ACS4

def Orbit.innerAngular {m : Mass} (o : Orbit m) (t : ℝ) : ℝ :=
  cross (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1))

def Orbit.angularSeparation {m : Mass} (o : Orbit m) (t : ℝ) : ℝ :=
  separationAngle (o.q t 0-o.q t 1) (o.q t 2-o.q t 1)

def Orbit.innerMagnitude {m : Mass} (o : Orbit m) (t : ℝ) : ℝ :=
  jacobiMagnitude (m 0/(m 0+m 1)) (o.q t 0-o.q t 1) (o.q t 2-o.q t 1)

theorem Orbit.innerAngular_deriv_nonpos {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    {t : ℝ} (ht : t ∈ o.domain)
    (hcross : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hd : ‖o.q t 2-o.q t 0‖ ≤ ‖o.q t 2-o.q t 1‖) : deriv o.innerAngular t ≤ 0 := by
  rcases lt_or_eq_of_le hd with hd | hd
  · exact (o.relative_torque_rate_neg ht (hm 2) hcross hd).le
  · change deriv (fun s => cross (components (o.q s 0-o.q s 1))
      (components (o.v s 0-o.v s 1))) t ≤ 0
    rw [(o.relative_torque_derivative ht).deriv, hd]
    simp

theorem Orbit.innerAngular_antitoneOn {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    {D : Set ℝ} (hconv : Convex ℝ D) (hdom : D ⊆ o.domain)
    (hcross : ∀ t ∈ D, cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hd : ∀ t ∈ D, ‖o.q t 2-o.q t 0‖ ≤ ‖o.q t 2-o.q t 1‖) :
    AntitoneOn o.innerAngular D := by
  apply antitoneOn_of_deriv_nonpos hconv
  · intro t ht
    exact (o.relative_torque_derivative (hdom ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (o.relative_torque_derivative (hdom (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    exact o.innerAngular_deriv_nonpos hm (hdom (interior_subset ht))
      (hcross t (interior_subset ht)) (hd t (interior_subset ht))

theorem Orbit.nearest_closed_angle_guards {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (hmass : m 0/(m 0+m 1) ≤ 1/4) {t : ℝ} (ht : t ∈ o.domain)
    (hn : ‖o.q t 0-o.q t 1‖ ≤ ‖o.q t 2-o.q t 1‖)
    (hθ : o.angularSeparation t ≤ Real.pi/3) :
    ‖o.q t 2-o.q t 0‖ ≤ ‖o.q t 2-o.q t 1‖ ∧
    dot (components (o.q t 0-o.q t 1))
      (components (scaledJacobi (m 0) (m 1) (o.q t 0-o.q t 1) (o.q t 2-o.q t 1))) ≠ 0 := by
  have hab : 0 < m 0+m 1 := add_pos (hm 0) (hm 1)
  have hu : o.q t 0-o.q t 1 ≠ 0 := norm_pos_iff.mp (o.distance_pos ht (by decide))
  have h := nearest_angle_guards (o.q t 0-o.q t 1) (o.q t 2-o.q t 1)
    (div_nonneg (hm 0).le hab.le) hmass hu hn hθ
  constructor
  · simpa only [sub_sub_sub_cancel_right] using h.2
  · rw [dot_scaledJacobi]
    have heq : (m 0+m 1)*dot (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) -
        m 0*‖o.q t 0-o.q t 1‖^2 =
        (m 0+m 1)*(dot (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) -
          (m 0/(m 0+m 1))*‖o.q t 0-o.q t 1‖^2) := by field_simp
    rw [heq]
    exact (mul_pos hab h.1).ne'

/-- On a fixed-nearest segment inside the closed angle guard, both quantities
needed by the first-exit argument are controlled by their initial values. -/
theorem Orbit.fixed_nearest_guarded_bounds {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (hmass : m 0/(m 0+m 1) ≤ 1/4) {a b : ℝ} (hab : a ≤ b)
    (hdom : Set.Icc a b ⊆ o.domain)
    (hn : ∀ t ∈ Set.Icc a b, ‖o.q t 0-o.q t 1‖ ≤ ‖o.q t 2-o.q t 1‖)
    (hcross : ∀ t ∈ Set.Icc a b, cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hθ : ∀ t ∈ Set.Icc a b, o.angularSeparation t ≤ Real.pi/3)
    (hl : o.innerAngular a < 0) :
    ∀ t ∈ Set.Icc a b, o.innerAngular t ≤ o.innerAngular a ∧ o.innerMagnitude t ≤ o.innerMagnitude a := by
  have hguards := fun t ht => o.nearest_closed_angle_guards hm hmass (hdom ht) (hn t ht) (hθ t ht)
  have hanti := o.innerAngular_antitoneOn hm (convex_Icc a b) hdom hcross (fun t ht => (hguards t ht).1)
  have hneg : ∀ t ∈ Set.Icc a b, o.innerAngular t < 0 := fun t ht =>
    (hanti ⟨le_rfl,hab⟩ ht ht.1).trans_lt hl
  have hderiv : ∀ t ∈ Set.Icc a b, deriv o.innerMagnitude t < 0 := fun t ht =>
    o.jacobiMagnitude_deriv_neg hm (hdom ht) (hguards t ht).2 (hneg t ht)
  have hmag : StrictAntiOn o.innerMagnitude (Set.Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · intro t ht
      exact (differentiableAt_of_deriv_ne_zero (hderiv t ht).ne).continuousAt.continuousWithinAt
    · intro t ht
      exact hderiv t (interior_subset ht)
  intro t ht
  exact ⟨hanti ⟨le_rfl,hab⟩ ht ht.1, hmag.antitoneOn ⟨le_rfl,hab⟩ ht ht.1⟩

/-- On an ordinary fixed-nearest segment before the next alignment, the
angle and angular-momentum guards follow from the launch data. In particular,
the angle guard is a conclusion, not an assumption on the intervening orbit. -/
theorem Orbit.fixed_nearest_cone_invariance {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (hmass : m 0/(m 0+m 1) ≤ 1/4) {a b : ℝ} (hab : a ≤ b)
    (hdom : Set.Icc a b ⊆ o.domain)
    (hn : ∀ t ∈ Set.Icc a b, ‖o.q t 0-o.q t 1‖ ≤ ‖o.q t 2-o.q t 1‖)
    (hcross : ∀ t ∈ Set.Icc a b, cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (haθ : o.angularSeparation a < Real.pi/3) (hal : o.innerAngular a < 0)
    (ham : o.innerMagnitude a ≤ angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12)) :
    ∀ t ∈ Set.Icc a b, o.angularSeparation t < Real.pi/3 ∧
      o.innerAngular t < 0 ∧ o.innerMagnitude t ≤ o.innerMagnitude a := by
  have hangle : ∀ t ∈ Set.Icc a b, o.angularSeparation t < Real.pi/3 := by
    intro t ht
    by_contra hbad
    obtain ⟨s, hs, heq, hbefore⟩ := first_nonnegative ht.1
      (fun x hx => (o.continuousAt_separationAngle (hdom ⟨hx.1,hx.2.trans ht.2⟩)).sub_const (Real.pi/3))
      (sub_neg.mpr haθ) (sub_nonneg.mpr (le_of_not_gt hbad))
    have hdoms : Set.Icc a s ⊆ o.domain := fun x hx => hdom ⟨hx.1,(hx.2.trans hs.2).trans ht.2⟩
    have hsub : Set.Icc a s ⊆ Set.Icc a b := fun x hx => ⟨hx.1,(hx.2.trans hs.2).trans ht.2⟩
    have hθs : ∀ x ∈ Set.Icc a s, o.angularSeparation x ≤ Real.pi/3 := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with hax | hax
      · subst x
        exact haθ.le
      · rcases lt_or_eq_of_le hx.2 with hxs | hxs
        · have hh := hbefore x ⟨hax,hxs⟩
          exact (sub_neg.mp hh).le
        · subst x
          exact le_of_eq (sub_eq_zero.mp heq)
    have hbounds := o.fixed_nearest_guarded_bounds hm hmass hs.1.le hdoms
      (fun x hx => hn x (hsub hx)) (fun x hx => hcross x (hsub hx)) hθs hal
    have hsas : s ∈ Set.Icc a s := ⟨hs.1.le,le_rfl⟩
    have hsmag := (hbounds s hsas).2
    have hphysical : o.angularSeparation s ≤ o.innerMagnitude s :=
      separationAngle_le_jacobiMagnitude (o.q s 0-o.q s 1) (o.q s 2-o.q s 1)
        (div_nonneg (hm 0).le (add_pos (hm 0) (hm 1)).le) hmass
        (norm_pos_iff.mp (o.distance_pos (hdoms hsas) (by decide)))
        (hn s (hsub hsas)) (hcross s (hsub hsas)).le (hθs s hsas)
    have hlt := ((hphysical.trans hsmag).trans ham).trans_lt (launch_envelope_lt_pi_div_three hmass)
    have hz : o.angularSeparation s = Real.pi/3 := sub_eq_zero.mp heq
    exact (not_lt_of_ge hz.ge) hlt
  have hbounds := o.fixed_nearest_guarded_bounds hm hmass hab hdom hn hcross
    (fun t ht => (hangle t ht).le) hal
  intro t ht
  exact ⟨hangle t ht, ((hbounds t ht).1).trans_lt hal, (hbounds t ht).2⟩

end ACS4
