import ACS4.FiniteChain

noncomputable section
namespace ACS4
open Filter Topology

theorem between_dot_neg (x y z : ℂ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hxy : x ≠ y) (hbetween : y = (1-θ) • x+θ • z) :
    dot (components (x-y)) (components (z-y)) < 0 := by
  have hrel : (1-θ) • (x-y)+θ • (z-y) = 0 := calc
    _ = (1-θ) • x+θ • z-y := by module
    _ = 0 := by rw [← hbetween]; simp
  have hid : dot (components (x-y)) (components ((1-θ) • (x-y)+θ • (z-y))) =
      (1-θ)*‖x-y‖^2+θ*dot (components (x-y)) (components (z-y)) := by
    rw [← squareLength_components]
    simp only [dot, components, squareLength, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hrel] at hid
  have hz : dot (components (x-y)) (components (0 : ℂ)) = 0 := by simp [dot, components]
  rw [hz] at hid
  have hp := mul_pos (sub_pos.mpr hθ1) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  nlinarith

theorem middle_one_dot_neg (q : State) (hq : CollisionFree q) (hmid : Middle q 1) :
    dot (components (q 0-q 1)) (components (q 2-q 1)) < 0 := by
  obtain ⟨j,k,hj,hk,hjk,θ,hθ,hθ1,hbetween⟩ := hmid
  fin_cases j <;> fin_cases k <;> try contradiction
  · exact between_dot_neg (q 0) (q 1) (q 2) hθ hθ1
      (fun h => (by decide : (0 : Body) ≠ 1) (hq h)) hbetween
  · have h := between_dot_neg (q 2) (q 1) (q 0) hθ hθ1
      (fun h => (by decide : (2 : Body) ≠ 1) (hq h)) hbetween
    rwa [dot_exchange] at h

theorem middle_one_angle_gt_pi_div_two (q : State) (hq : CollisionFree q) (hmid : Middle q 1) :
    Real.pi/2 < separationAngle (q 0-q 1) (q 2-q 1) := by
  have hdot := middle_one_dot_neg q hq hmid
  have hu : q 0-q 1 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (0 : Body) ≠ 1) (hq h))
  have hv : q 2-q 1 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (2 : Body) ≠ 1) (hq h))
  have hneg := div_neg_of_neg_of_pos hdot (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))
  by_contra h
  exact (not_le_of_gt hneg) (Real.arccos_le_pi_div_two.mp (le_of_not_gt h))

theorem Orbit.coneAt_angle_lt_pi_div_four {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    (side : NearestSide) {t : ℝ} (ht : t ∈ o.domain)
    (hn : o.nearestAt side t)
    (hcross : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hcone : o.coneAt side t) : o.angularSeparation t < Real.pi/4 := by
  have hA : ∀ (p : Mass) (o' : Orbit p), PositiveMass p → p 0/(p 0+p 1) ≤ 1/4 →
      ∀ s ∈ o'.domain, o'.nearestAt .A s →
      cross (components (o'.q s 0-o'.q s 1)) (components (o'.q s 2-o'.q s 1)) < 0 →
      o'.coneAt .A s → o'.angularSeparation s < Real.pi/4 := by
    intro p o' hp hratio s hs hnear hphase hlaunch
    have hphysical := separationAngle_le_jacobiMagnitude (o'.q s 0-o'.q s 1) (o'.q s 2-o'.q s 1)
      (div_nonneg (hp 0).le (add_pos (hp 0) (hp 1)).le) hratio
      (norm_pos_iff.mp (o'.distance_pos hs (by decide))) hnear hphase.le hlaunch.1.le
    exact (hphysical.trans hlaunch.2.2).trans_lt (launch_envelope_lt_pi_div_four hratio)
  cases side with
  | A => exact hA m o hm ha4 t ht hn hcross hcone
  | C =>
    have h := hA (flipMass m) o.flip (flipMass_positive hm)
      (by simpa only [flipMass, outerSwap_zero, outerSwap_one] using hc4) t ht
      (by simpa only [Orbit.nearestAt, Orbit.flip_q01, Orbit.flip_q21, norm_star] using hn)
      (by
        simp only [Orbit.flip_q01, Orbit.flip_q21, cross_conjugate]
        rw [cross_exchange, neg_neg]
        exact hcross)
      (by simpa only [Orbit.coneAt, Orbit.flip_angularSeparation, Orbit.flip_innerAngular,
        neg_lt_zero, Orbit.flip_innerMagnitude, flipMass, outerSwap_zero, outerSwap_one] using hcone)
    simpa only [Orbit.flip_angularSeparation] using h

/-- A controlled approach to an ordinary endpoint cannot end in a B-middle
syzygy, even though the cross product vanishes at that endpoint. -/
theorem Orbit.not_middle_one_at_controlled_endpoint {m : Mass} (o : Orbit m) {a b : ℝ}
    (hab : a < b) (hb : b ∈ o.domain)
    (hangle : ∀ t ∈ Set.Ioo a b, o.angularSeparation t ≤ Real.pi/4) :
    ¬ Middle (o.q b) 1 := by
  have hlim : Tendsto o.angularSeparation (𝓝[Set.Iio b] b) (𝓝 (o.angularSeparation b)) :=
    (o.continuousAt_separationAngle hb).mono_left nhdsWithin_le_nhds
  have hle : o.angularSeparation b ≤ Real.pi/4 := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact hangle t ht)
  intro hmid
  have hgt := middle_one_angle_gt_pi_div_two (o.q b) (o.noCollision b hb) hmid
  change Real.pi/2 < o.angularSeparation b at hgt
  linarith [Real.pi_pos]

/-- Consecutive segments cover the whole interval, independently of the
number of changes of the nearest pair. -/
theorem finite_segments_cover (time : ℕ → ℝ) (n : ℕ) {t : ℝ}
    (ht : time 0 < t) (htn : t ≤ time n) :
    ∃ i < n, t ∈ Set.Icc (time i) (time (i+1)) := by
  induction n with
  | zero => exact (not_lt_of_ge htn ht).elim
  | succ n ih =>
    by_cases h : t ≤ time n
    · obtain ⟨i, hi, hseg⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hseg⟩
    · exact ⟨n, Nat.lt_succ_self n, (lt_of_not_ge h).le, htn⟩

/-- The finite-chain estimate controls every time, not only its switching
points. This is the interface used on compact truncations before a syzygy. -/
theorem Orbit.finite_chain_angle_bound {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    (n : ℕ) (time : ℕ → ℝ) (side : ℕ → NearestSide)
    (hstep : ∀ i < n, time i < time (i+1))
    (hdom : ∀ i < n, Set.Icc (time i) (time (i+1)) ⊆ o.domain)
    (hn : ∀ i < n, ∀ t ∈ Set.Icc (time i) (time (i+1)), o.nearestAt (side i) t)
    (hcross : ∀ i < n, ∀ t ∈ Set.Icc (time i) (time (i+1)),
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hstart : o.coneAt (side 0) (time 0)) :
    ∀ t ∈ Set.Ioc (time 0) (time n), o.angularSeparation t < Real.pi/4 := by
  intro t ht
  obtain ⟨i, hi, hseg⟩ := finite_segments_cover time n ht.1 ht.2
  exact o.coneAt_angle_lt_pi_div_four hm ha4 hc4 (side i) (hdom i hi hseg)
    (hn i hi t hseg) (hcross i hi t hseg)
    (o.finite_cone_chain hm ha4 hc4 n time side hstep hdom hn hcross hstart i hi t hseg)

end ACS4
