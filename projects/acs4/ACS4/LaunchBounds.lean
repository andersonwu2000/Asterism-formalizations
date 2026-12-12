import ACS4.Model

noncomputable section

namespace ACS4

/-- Real kinetic identity in Jacobi coordinates. -/
theorem kinetic_real (m0 m1 m2 a b c : ℝ) (h0 : 0 < m0) (h1 : 0 < m1) (h2 : 0 < m2)
    (hp : m0 * a + m1 * b + m2 * c = 0) :
    m0 * a ^ 2 + m1 * b ^ 2 + m2 * c ^ 2 =
      m0 * m1 / (m0 + m1) * (a - b) ^ 2 +
      m2 * (m0 + m1) / (m0 + m1 + m2) *
        ((c - b) - m0 / (m0 + m1) * (a - b)) ^ 2 := by
  have hb : b = -(m0 * a + m2 * c) / m1 := by field_simp; linarith
  subst hb
  have : m0 + m1 + m2 ≠ 0 := by positivity
  have : m0 + m1 ≠ 0 := by positivity
  field_simp
  ring

/-- Goal 1: kinetic identity (velocities only need zero total momentum). -/
theorem kinetic_jacobi (m : Mass) (hm : PositiveMass m) (w : State)
    (hp : ∑ i : Body, (m i) • w i = 0) :
    (∑ i : Body, m i * ‖w i‖ ^ 2) / 2 =
      m 0 * m 1 / (m 0 + m 1) * ‖w 0 - w 1‖ ^ 2 / 2 +
      m 2 * (m 0 + m 1) / (m 0 + m 1 + m 2) *
        ‖(w 2 - w 1) - ((m 0 / (m 0 + m 1) : ℝ) : ℂ) * (w 0 - w 1)‖ ^ 2 / 2 := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have hr := congrArg Complex.re hp
  have hi := congrArg Complex.im hp
  simp [Fin.sum_univ_three] at hr hi
  have kr := kinetic_real (m 0) (m 1) (m 2) (w 0).re (w 1).re (w 2).re h0 h1 h2 hr
  have ki := kinetic_real (m 0) (m 1) (m 2) (w 0).im (w 1).im (w 2).im h0 h1 h2 hi
  simp only [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [kr, ki]

/-- Goal 2: energy split in Jacobi coordinates.  `‖q 1 - q 0‖ = ‖u‖`, `‖q 2 - q 0‖ = ‖v - u‖`,
`‖q 2 - q 1‖ = ‖v‖`. -/
theorem energy_split (m : Mass) (hm : PositiveMass m) (q w : State)
    (hp : ∑ i : Body, (m i) • w i = 0) :
    energy m q w =
      m 0 * m 1 / (m 0 + m 1) * ‖w 0 - w 1‖ ^ 2 / 2 - m 0 * m 1 / ‖q 0 - q 1‖
      + (m 2 * (m 0 + m 1) / (m 0 + m 1 + m 2) *
          ‖(w 2 - w 1) - ((m 0 / (m 0 + m 1) : ℝ) : ℂ) * (w 0 - w 1)‖ ^ 2 / 2
        - m 1 * m 2 / ‖q 2 - q 1‖ - m 0 * m 2 / ‖(q 2 - q 1) - (q 0 - q 1)‖) := by
  have := kinetic_jacobi m hm w hp
  unfold energy
  rw [this]
  have e1 : (q 2 - q 1) - (q 0 - q 1) = q 2 - q 0 := by ring
  rw [e1]
  simp [Fin.sum_univ_three, norm_sub_rev (q 0) (q 1)]
  ring

/-- the inner potential equals `κ_in * μ / ‖u‖`. -/
theorem inner_potential_eq (m0 m1 r : ℝ) (h0 : 0 < m0) (h1 : 0 < m1) :
    m0 * m1 / r = m0 * m1 / (m0 + m1) * (m0 + m1) / r := by
  have : m0 + m1 ≠ 0 := by positivity
  field_simp

/-- Goal 3(c): inner energy bound (general positive masses). -/
theorem inner_energy_bound (m : Mass) (hm : PositiveMass m) (q w : State)
    (hp : ∑ i : Body, (m i) • w i = 0) (he : energy m q w ≤ 0)
    (x y : ℝ) (hx : 0 < x) (_hy : 0 < y)
    (hu : ‖q 0 - q 1‖ = x) (hv : ‖q 2 - q 1‖ = y)
    (hvu : ‖(q 2 - q 1) - (q 0 - q 1)‖ = x + y) :
    x * (‖w 0 - w 1‖ ^ 2 / 2) - (m 0 + m 1) ≤
      x * (m 1 * m 2 / y + m 0 * m 2 / (x + y)) / (m 0 * m 1 / (m 0 + m 1)) := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have hs := energy_split m hm q w hp
  rw [hu, hv, hvu] at hs
  set D := ‖w 0 - w 1‖ ^ 2 with hD
  have hDpos : 0 ≤ ‖(w 2 - w 1) - ((m 0 / (m 0 + m 1) : ℝ) : ℂ) * (w 0 - w 1)‖ ^ 2 := by positivity
  have hk : 0 ≤ m 2 * (m 0 + m 1) / (m 0 + m 1 + m 2) *
      ‖(w 2 - w 1) - ((m 0 / (m 0 + m 1) : ℝ) : ℂ) * (w 0 - w 1)‖ ^ 2 / 2 := by positivity
  have hk0 : 0 < m 0 * m 1 / (m 0 + m 1) := by positivity
  rw [le_div_iff₀ hk0]
  have key : m 0 * m 1 / (m 0 + m 1) * D / 2 - m 0 * m 1 / x ≤
      m 1 * m 2 / y + m 0 * m 2 / (x + y) := by linarith
  have hx' : x * (m 0 * m 1 / x) = m 0 * m 1 := by field_simp
  have : (x * (D / 2) - (m 0 + m 1)) * (m 0 * m 1 / (m 0 + m 1)) =
      x * (m 0 * m 1 / (m 0 + m 1) * D / 2 - m 0 * m 1 / x) := by
    have : m 0 + m 1 ≠ 0 := by positivity
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left key hx.le

/-- Goal 3(a): bound on `x ‖du‖²` for dominant masses. -/
theorem dominant_inner_velocity_bound (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε)
    (q w : State)
    (hp : ∑ i : Body, (dominantMass a c ε i) • w i = 0)
    (hE : energy (dominantMass a c ε) q w ≤ 0)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : ‖q 0 - q 1‖ = x) (hv : ‖q 2 - q 1‖ = y)
    (hvu : ‖(q 2 - q 1) - (q 0 - q 1)‖ = x + y) :
    x * ‖w 0 - w 1‖ ^ 2 ≤
      2 * (1 + ε * a) * (1 + (c / a) * (x / y) + ε * c * x / (x + y)) := by
  have h := inner_energy_bound _ (dominantMass_positive a c ε ha hc he) q w hp hE x y hx hy
    hu hv hvu
  simp [dominantMass] at h
  have hea : 0 < ε * a := by positivity
  have e : x * (ε * c / y + ε * a * (ε * c) / (x + y)) / (ε * a / (ε * a + 1)) =
      (1 + ε * a) * ((c / a) * (x / y) + ε * c * x / (x + y)) := by
    have : x + y ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h
  have : (ε * a + 1) = 1 + ε * a := by ring
  nlinarith [h]

/-- Exterior kinetic bound (general positive masses). -/
theorem exterior_energy_bound (m : Mass) (hm : PositiveMass m) (q w : State)
    (hp : ∑ i : Body, (m i) • w i = 0) (he : energy m q w ≤ 0)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : ‖q 0 - q 1‖ = x) (hv : ‖q 2 - q 1‖ = y)
    (hvu : ‖(q 2 - q 1) - (q 0 - q 1)‖ = x + y) :
    m 2 * (m 0 + m 1) / (m 0 + m 1 + m 2) *
        ‖(w 2 - w 1) - ((m 0 / (m 0 + m 1) : ℝ) : ℂ) * (w 0 - w 1)‖ ^ 2 / 2 ≤
      m 0 * m 1 / x + m 1 * m 2 / y + m 0 * m 2 / (x + y) := by
  have h0 := hm 0
  have h1 := hm 1
  have hs := energy_split m hm q w hp
  rw [hu, hv, hvu] at hs
  have hin : 0 ≤ m 0 * m 1 / (m 0 + m 1) * ‖w 0 - w 1‖ ^ 2 / 2 := by positivity
  have : 0 ≤ m 0 * m 1 / x := by positivity
  linarith

/-- `‖dY + α du‖² ≤ 2‖dY‖² + 2 α² ‖du‖²`. -/
theorem norm_sq_add_le (z d : ℂ) (α : ℝ) :
    ‖z + (α : ℂ) * d‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * α ^ 2 * ‖d‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [sq_nonneg (z.re - α * d.re), sq_nonneg (z.im - α * d.im)]

/-- Goal 3(b): bound on `x ‖dv‖²` for dominant masses. -/
theorem dominant_outer_velocity_bound (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε)
    (q w : State)
    (hp : ∑ i : Body, (dominantMass a c ε i) • w i = 0)
    (hE : energy (dominantMass a c ε) q w ≤ 0)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : ‖q 0 - q 1‖ = x) (hv : ‖q 2 - q 1‖ = y)
    (hvu : ‖(q 2 - q 1) - (q 0 - q 1)‖ = x + y) :
    x * ‖w 2 - w 1‖ ^ 2 ≤
      4 * (1 + ε * a + ε * c) * (a + x * c / y + ε * a * c * x / (x + y)) / (c * (1 + ε * a))
      + 4 * (ε * a) ^ 2 / (1 + ε * a) * (1 + (c / a) * (x / y) + ε * c * x / (x + y)) := by
  have hA := dominant_inner_velocity_bound a c ε ha hc he q w hp hE x y hx hy hu hv hvu
  have hB := exterior_energy_bound _ (dominantMass_positive a c ε ha hc he) q w hp hE x y hx hy
    hu hv hvu
  simp [dominantMass] at hB
  set Y := ‖(w 2 - w 1) - ((ε * a / (ε * a + 1) : ℝ) : ℂ) * (w 0 - w 1)‖ with hY
  set D := ‖w 0 - w 1‖ with hD
  have hB' : ε * c * (ε * a + 1) / (ε * a + 1 + ε * c) * Y ^ 2 / 2 ≤
      ε * a / x + ε * c / y + ε * a * (ε * c) / (x + y) := by
    rw [hY]; push_cast; exact hB
  have hdec := norm_sq_add_le ((w 2 - w 1) - ((ε * a / (ε * a + 1) : ℝ) : ℂ) * (w 0 - w 1))
    (w 0 - w 1) (ε * a / (ε * a + 1))
  rw [sub_add_cancel] at hdec
  have hea : 0 < ε * a := by positivity
  have hec : 0 < ε * c := by positivity
  -- exterior: x Y² ≤ explicit
  have hY2 : x * Y ^ 2 ≤
      2 * (1 + ε * a + ε * c) * (a + x * c / y + ε * a * c * x / (x + y)) / (c * (1 + ε * a)) := by
    have hk : 0 < ε * c * (ε * a + 1) / (ε * a + 1 + ε * c) := by positivity
    have h2 : ε * c * (ε * a + 1) / (ε * a + 1 + ε * c) * Y ^ 2 / 2 * x ≤
        (ε * a / x + ε * c / y + ε * a * (ε * c) / (x + y)) * x :=
      mul_le_mul_of_nonneg_right hB' hx.le
    have e1 : (ε * a / x + ε * c / y + ε * a * (ε * c) / (x + y)) * x =
        ε * (a + x * c / y + ε * a * c * x / (x + y)) := by
      have : x + y ≠ 0 := by positivity
      field_simp
    have e2 : 2 * (1 + ε * a + ε * c) * (a + x * c / y + ε * a * c * x / (x + y)) /
        (c * (1 + ε * a)) = 2 * ((ε * a + 1 + ε * c) / (ε * c * (ε * a + 1))) *
        (ε * (a + x * c / y + ε * a * c * x / (x + y))) := by
      field_simp
      ring
    rw [e2]
    rw [e1] at h2
    have hkinv : 0 < (ε * a + 1 + ε * c) / (ε * c * (ε * a + 1)) := by positivity
    have hq : ε * c * (ε * a + 1) / (ε * a + 1 + ε * c) *
        ((ε * a + 1 + ε * c) / (ε * c * (ε * a + 1))) = 1 := by
      field_simp
    have := mul_le_mul_of_nonneg_left h2 hkinv.le
    have e4 : x * Y ^ 2 = 2 * ((ε * a + 1 + ε * c) / (ε * c * (ε * a + 1))) *
        (ε * c * (ε * a + 1) / (ε * a + 1 + ε * c) * Y ^ 2 / 2 * x) := by
      field_simp
    rw [e4]
    linarith [this]
  have hα : x * (2 * (ε * a / (ε * a + 1)) ^ 2 * D ^ 2) ≤
      4 * (ε * a) ^ 2 / (1 + ε * a) * (1 + (c / a) * (x / y) + ε * c * x / (x + y)) := by
    have hpos : 0 ≤ (ε * a / (ε * a + 1)) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hA hpos
    have e3 : 4 * (ε * a) ^ 2 / (1 + ε * a) * (1 + (c / a) * (x / y) + ε * c * x / (x + y)) =
        2 * ((ε * a / (ε * a + 1)) ^ 2 * (2 * (1 + ε * a) * (1 + (c / a) * (x / y) +
          ε * c * x / (x + y)))) := by
      field_simp
      ring
    rw [e3]
    nlinarith [this]
  rw [← hY, ← hD] at hdec
  have := mul_le_mul_of_nonneg_left hdec hx.le
  have e5 : 2 * (2 * (1 + ε * a + ε * c) * (a + x * c / y + ε * a * c * x / (x + y)) /
      (c * (1 + ε * a))) = 4 * (1 + ε * a + ε * c) * (a + x * c / y + ε * a * c * x / (x + y)) /
      (c * (1 + ε * a)) := by ring
  have e6 : x * (2 * Y ^ 2 + 2 * (ε * a / (ε * a + 1)) ^ 2 * D ^ 2) =
      2 * (x * Y ^ 2) + x * (2 * (ε * a / (ε * a + 1)) ^ 2 * D ^ 2) := by ring
  rw [e6] at this
  linarith [this, hY2, hα, e5]

end ACS4
