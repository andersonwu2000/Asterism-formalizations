import ACS4.Cone

noncomputable section
namespace ACS4

def outerSwap : Body ≃ Body := Equiv.swap 0 2
@[simp] theorem outerSwap_zero : outerSwap 0 = 2 := by decide
@[simp] theorem outerSwap_one : outerSwap 1 = 1 := by decide
@[simp] theorem outerSwap_two : outerSwap 2 = 0 := by decide

def flipMass (m : Mass) : Mass := fun i => m (outerSwap i)
def flipState (q : State) : State := fun i => star (q (outerSwap i))

theorem force_relabel (e : Body ≃ Body) (m : Mass) (q : State) (i : Body) :
    force (fun j => m (e j)) (fun j => q (e j)) i = force m q (e i) := by
  unfold force
  simpa only [Equiv.apply_eq_iff_eq] using
    (Equiv.sum_comp e (fun j => if j = e i then (0 : ℂ) else
      (m j/‖q j-q (e i)‖^3) • (q j-q (e i))))

theorem force_conjugate (m : Mass) (q : State) (i : Body) :
    force m (fun j => star (q j)) i = star (force m q i) := by
  simp only [force, star_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j = i
  · simp only [h, ite_true, star_zero]
  · simp only [h, ite_false]
    rw [← star_sub, norm_star, star_smul]
    simp only [star_trivial, star_sub]

theorem force_flip (m : Mass) (q : State) (i : Body) :
    force (flipMass m) (flipState q) i = star (force m q (outerSwap i)) := by
  rw [show flipState q = (fun j => star ((fun k => q (outerSwap k)) j)) from rfl]
  rw [force_conjugate]
  congr 1
  exact force_relabel outerSwap m q i

theorem weighted_flip (m : Mass) (q : State) :
    (∑ i : Body, flipMass m i • flipState q i) = star (∑ i : Body, m i • q i) := by
  simp [Fin.sum_univ_three, flipMass, flipState]
  abel

theorem energy_flip (m : Mass) (q v : State) :
    energy (flipMass m) (flipState q) (flipState v) = energy m q v := by
  simp [energy, Fin.sum_univ_three, flipMass, flipState, ← map_sub, norm_sub_rev]
  ring

theorem angularMomentum_flip (m : Mass) (q v : State) :
    angularMomentum (flipMass m) (flipState q) (flipState v) = -angularMomentum m q v := by
  simp [angularMomentum, Fin.sum_univ_three, flipMass, flipState, Complex.mul_im]
  ring

/-- Exchange the two outer labels and reflect the plane. This preserves the
oriented cross-product convention used by the two nearest-pair charts. -/
def Orbit.flip {m : Mass} (o : Orbit m) : Orbit (flipMass m) where
  domain := o.domain
  isOpen_domain := o.isOpen_domain
  q := fun t => flipState (o.q t)
  v := fun t => flipState (o.v t)
  noCollision := by
    intro t ht i j hij
    exact outerSwap.injective (o.noCollision t ht (star_injective hij))
  position_deriv := by
    intro t ht i
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (o.position_deriv t ht (outerSwap i))
  velocity_deriv := by
    intro t ht i
    rw [force_flip]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (o.velocity_deriv t ht (outerSwap i))
  centered := by
    intro t ht
    rw [weighted_flip, o.centered t ht, star_zero]
  zeroMomentum := by
    intro t ht
    rw [weighted_flip, o.zeroMomentum t ht, star_zero]
  zeroAngular := by
    intro t ht
    rw [angularMomentum_flip, o.zeroAngular t ht, neg_zero]
  negativeEnergy := by
    intro t ht
    rw [energy_flip, o.negativeEnergy t ht]

theorem flipMass_positive {m : Mass} (hm : PositiveMass m) : PositiveMass (flipMass m) :=
  fun i => hm (outerSwap i)

theorem cross_conjugate (u v : ℂ) :
    cross (components (star u)) (components (star v)) = -cross (components u) (components v) := by
  simp [cross, components]
  ring

theorem dot_conjugate (u v : ℂ) :
    dot (components (star u)) (components (star v)) = dot (components u) (components v) := by
  simp [dot, components]

theorem cross_exchange (u v : ℂ) : cross (components v) (components u) = -cross (components u) (components v) := by
  simp only [cross]
  ring

theorem dot_exchange (u v : ℂ) : dot (components v) (components u) = dot (components u) (components v) := by
  simp only [dot]
  ring

theorem separationAngle_conjugate_exchange (u v : ℂ) :
    separationAngle (star v) (star u) = separationAngle u v := by
  simp only [separationAngle, dot_conjugate, dot_exchange, norm_star, mul_comm]

@[simp] theorem Orbit.flip_q01 {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.q t 0-o.flip.q t 1 = star (o.q t 2-o.q t 1) := by
  simp [Orbit.flip, flipState, star_sub]

@[simp] theorem Orbit.flip_q21 {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.q t 2-o.flip.q t 1 = star (o.q t 0-o.q t 1) := by
  simp [Orbit.flip, flipState, star_sub]

@[simp] theorem Orbit.flip_v01 {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.v t 0-o.flip.v t 1 = star (o.v t 2-o.v t 1) := by
  simp [Orbit.flip, flipState, star_sub]

@[simp] theorem Orbit.flip_v21 {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.v t 2-o.flip.v t 1 = star (o.v t 0-o.v t 1) := by
  simp [Orbit.flip, flipState, star_sub]

def Orbit.outerAngular {m : Mass} (o : Orbit m) (t : ℝ) : ℝ :=
  cross (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1))

def Orbit.outerMagnitude {m : Mass} (o : Orbit m) (t : ℝ) : ℝ :=
  Real.arctan (-cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) /
    (dot (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1))-
      (m 2/(m 2+m 1))*‖o.q t 2-o.q t 1‖^2))

@[simp] theorem Orbit.flip_innerAngular {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.innerAngular t = -o.outerAngular t := by
  simp only [Orbit.innerAngular, Orbit.flip_q01, Orbit.flip_v01, cross_conjugate, Orbit.outerAngular]

@[simp] theorem Orbit.flip_angularSeparation {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.angularSeparation t = o.angularSeparation t := by
  simp only [Orbit.angularSeparation, Orbit.flip_q01, Orbit.flip_q21, separationAngle_conjugate_exchange]

@[simp] theorem Orbit.flip_innerMagnitude {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.innerMagnitude t = o.outerMagnitude t := by
  simp only [Orbit.innerMagnitude, jacobiMagnitude, Orbit.flip_q01, Orbit.flip_q21,
    cross_conjugate, dot_conjugate, neg_neg, norm_star,
    flipMass, outerSwap_zero, outerSwap_one, Orbit.outerMagnitude]
  rw [cross_exchange, dot_exchange]

@[simp] theorem Orbit.flip_outerAngular {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.outerAngular t = -o.innerAngular t := by
  simp only [Orbit.outerAngular, Orbit.flip_q21, Orbit.flip_v21, cross_conjugate, Orbit.innerAngular]

@[simp] theorem Orbit.flip_outerMagnitude {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.outerMagnitude t = o.innerMagnitude t := by
  simp only [Orbit.outerMagnitude, Orbit.innerMagnitude, jacobiMagnitude, Orbit.flip_q01,
    Orbit.flip_q21, cross_conjugate, dot_conjugate, neg_neg, norm_star,
    flipMass, outerSwap_two, outerSwap_one]
  rw [cross_exchange, dot_exchange]

theorem Orbit.outer_fixed_nearest_cone_invariance {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (hmass : m 2/(m 2+m 1) ≤ 1/4) {a b : ℝ} (hab : a ≤ b)
    (hdom : Set.Icc a b ⊆ o.domain)
    (hn : ∀ t ∈ Set.Icc a b, ‖o.q t 2-o.q t 1‖ ≤ ‖o.q t 0-o.q t 1‖)
    (hcross : ∀ t ∈ Set.Icc a b, cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (haθ : o.angularSeparation a < Real.pi/3) (hal : 0 < o.outerAngular a)
    (ham : o.outerMagnitude a ≤ angleEnvelope (m 2/(m 2+m 1)) (Real.pi/12)) :
    ∀ t ∈ Set.Icc a b, o.angularSeparation t < Real.pi/3 ∧
      0 < o.outerAngular t ∧ o.outerMagnitude t ≤ o.outerMagnitude a := by
  have h := o.flip.fixed_nearest_cone_invariance (flipMass_positive hm)
    (by simpa only [flipMass, outerSwap_zero, outerSwap_one] using hmass) hab hdom
    (by intro t ht; simpa only [Orbit.flip_q01, Orbit.flip_q21, norm_star] using hn t ht)
    (by
      intro t ht
      simp only [Orbit.flip_q01, Orbit.flip_q21, cross_conjugate]
      rw [cross_exchange, neg_neg]
      exact hcross t ht)
    (by simpa only [Orbit.flip_angularSeparation] using haθ)
    (by simpa only [Orbit.flip_innerAngular, neg_lt_zero] using hal)
    (by simpa only [Orbit.flip_innerMagnitude, flipMass, outerSwap_zero, outerSwap_one] using ham)
  simpa only [Orbit.flip_angularSeparation, Orbit.flip_innerAngular, neg_lt_zero, Orbit.flip_innerMagnitude] using h

end ACS4
