import ACS4.Relative

noncomputable section
namespace ACS4

def potential (m : Mass) (q : State) : ℝ :=
  ∑ i : Body, ∑ j : Body, if i < j then m i * m j / ‖q j - q i‖ else 0

theorem potential_three (m : Mass) (q : State) :
    potential m q = m 0 * m 1 / ‖q 1-q 0‖ +
      m 0 * m 2 / ‖q 2-q 0‖ + m 1 * m 2 / ‖q 2-q 1‖ := by
  simp [potential, Fin.sum_univ_three]

theorem Orbit.kinetic_lt_potential {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) :
    m 0 * ‖o.v t 0‖^2 + m 1 * ‖o.v t 1‖^2 + m 2 * ‖o.v t 2‖^2 <
      2 * potential m (o.q t) := by
  have h := o.negativeEnergy t ht
  change (∑ i : Body, m i * ‖o.v t i‖ ^ 2) / 2 - potential m (o.q t) = -1 at h
  simp only [Fin.sum_univ_three] at h
  linarith

theorem Orbit.relative_kinetic_bound {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    {t : ℝ} (ht : t ∈ o.domain) :
    m 1 * (m 0 * ‖o.v t 0 - o.v t 1‖^2 + m 2 * ‖o.v t 2 - o.v t 1‖^2) <
      2 * (m 0 + m 1 + m 2) * potential m (o.q t) := by
  have hmoment := o.zeroMomentum t ht
  simp only [Fin.sum_univ_three] at hmoment
  have hbound := kinetic_centered_lower_bound (m 0) (m 1) (m 2)
    (o.v t 0) (o.v t 1) (o.v t 2) (hm 0).le (hm 2).le hmoment
  have hM : 0 < m 0 + m 1 + m 2 := by have := hm 0; have := hm 1; have := hm 2; linarith
  have h := mul_lt_mul_of_pos_left (o.kinetic_lt_potential ht) hM
  nlinarith

theorem potential_gap_bound (m : Mass) (q : State) (hm : PositiveMass m)
    {γ : ℝ} (hγ : 0 < γ)
    (h01 : γ ≤ ‖q 1-q 0‖) (h02 : γ ≤ ‖q 2-q 0‖) (h12 : γ ≤ ‖q 2-q 1‖) :
    potential m q ≤ (m 0*m 1 + m 0*m 2 + m 1*m 2) / γ := by
  rw [potential_three, add_div, add_div]
  have ha := div_le_div_of_nonneg_left (mul_pos (hm 0) (hm 1)).le hγ h01
  have hb := div_le_div_of_nonneg_left (mul_pos (hm 0) (hm 2)).le hγ h02
  have hc := div_le_div_of_nonneg_left (mul_pos (hm 1) (hm 2)).le hγ h12
  linarith

/-- This state-level bound only requires negative energy; hence it also applies
after a spatial normalization that changes the energy value. -/
theorem negative_energy_relative_bound (m : Mass) (q v : State) (hm : PositiveMass m)
    (hv : ∑ i : Body, m i • v i = 0) (hE : energy m q v < 0) :
    m 1 * (m 0 * ‖v 0-v 1‖^2 + m 2 * ‖v 2-v 1‖^2) <
      2 * (m 0+m 1+m 2) * potential m q := by
  simp only [Fin.sum_univ_three] at hv
  have hb := kinetic_centered_lower_bound (m 0) (m 1) (m 2)
    (v 0) (v 1) (v 2) (hm 0).le (hm 2).le hv
  change (∑ i : Body, m i * ‖v i‖^2) / 2 - potential m q < 0 at hE
  simp only [Fin.sum_univ_three] at hE
  have hM : 0 < m 0+m 1+m 2 := by have := hm 0; have := hm 1; have := hm 2; linarith
  have hkin : m 0*‖v 0‖^2 + m 1*‖v 1‖^2 + m 2*‖v 2‖^2 < 2*potential m q := by linarith
  have h := mul_lt_mul_of_pos_left hkin hM
  nlinarith

/-- The arbitrary-phase velocity bound is uniform as the two outer masses
vanish, provided all launch distances have a fixed positive lower bound. -/
theorem dominant_launch_velocity_bound (a c ε γ : ℝ) (q v : State)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < ε) (he1 : ε ≤ 1) (hγ : 0 < γ)
    (hv : ∑ i : Body, dominantMass a c ε i • v i = 0)
    (hE : energy (dominantMass a c ε) q v < 0)
    (h01 : γ ≤ ‖q 1-q 0‖) (h02 : γ ≤ ‖q 2-q 0‖) (h12 : γ ≤ ‖q 2-q 1‖) :
    a * ‖v 0-v 1‖^2 + c * ‖v 2-v 1‖^2 <
      2 * (1+a+c) * (a+c+a*c) / γ := by
  have hm := dominantMass_positive a c ε ha hc he
  have hk := negative_energy_relative_bound (dominantMass a c ε) q v hm hv hE
  have hp := potential_gap_bound (dominantMass a c ε) q hm hγ h01 h02 h12
  dsimp [dominantMass] at hk hp
  simp only [one_mul, mul_one] at hk hp
  have hnum : ε*a + ε*a*(ε*c) + ε*c ≤ ε*(a+c+a*c) := by
    have hmul := mul_le_mul_of_nonneg_right he1 (mul_pos ha hc).le
    have hmul2 := mul_le_mul_of_nonneg_left hmul he.le
    nlinarith
  have hpot : potential (dominantMass a c ε) q ≤ ε*(a+c+a*c)/γ :=
    hp.trans (div_le_div_of_nonneg_right hnum hγ.le)
  have hmass : ε*a+1+ε*c ≤ 1+a+c := by
    have h1 := mul_le_mul_of_nonneg_right he1 ha.le
    have h2 := mul_le_mul_of_nonneg_right he1 hc.le
    linarith
  have h : ε * (a*‖v 0-v 1‖^2 + c*‖v 2-v 1‖^2) <
      ε * (2*(1+a+c)*(a+c+a*c)/γ) := calc
    _ < 2*(ε*a+1+ε*c)*potential (dominantMass a c ε) q := by
      simpa only [dominantMass, mul_add, mul_assoc] using hk
    _ ≤ 2*(ε*a+1+ε*c)*(ε*(a+c+a*c)/γ) :=
      mul_le_mul_of_nonneg_left hpot (by positivity)
    _ ≤ 2*(1+a+c)*(ε*(a+c+a*c)/γ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by norm_num)) (by positivity)
    _ = _ := by ring
  nlinarith [h]

end ACS4
