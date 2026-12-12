import ACS4.OrbitTransform
import ACS4.LaunchBounds
import ACS4.RadialReference

noncomputable section
namespace ACS4

/-! ## Scaling lemmas -/

theorem bm_angularMomentum_smul (m : Mass) (c d : ℝ) (q v : State) :
    angularMomentum m (c • q) (d • v) = c * d * angularMomentum m q v := by
  unfold angularMomentum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, star_smul, smul_mul_smul_comm, Complex.smul_im, smul_eq_mul, star_trivial]
  ring

theorem bm_energy_smul (m : Mass) (c d : ℝ) (hc : 0 < c) (hd : d ^ 2 = c⁻¹) (q v : State) :
    energy m (c • q) (d • v) = c⁻¹ * energy m q v := by
  unfold energy
  have hk : (∑ i : Body, m i * ‖(d • v) i‖ ^ 2) / 2 =
      c⁻¹ * ((∑ i : Body, m i * ‖v i‖ ^ 2) / 2) := by
    rw [← hd, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hp : (∑ i : Body, ∑ j : Body, if i < j then m i * m j / ‖(c • q) j - (c • q) i‖ else 0) =
      c⁻¹ * ∑ i : Body, ∑ j : Body, if i < j then m i * m j / ‖q j - q i‖ else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      rw [div_mul_eq_div_div, inv_mul_eq_div]
      ring
    · simp
  rw [hk, hp]; ring


/-! ## Definitions -/

/-- Physical rescaling to unit adjacent sum. -/
def bmLam (x y : ℝ) : ℝ := 1 / (x + y)

def bmKapLam (x y : ℝ) : ℝ := simKappa (bmLam x y)

def bmq {m : Mass} (o : Orbit m) (t₀ x y s : ℝ) : State :=
  bmLam x y • o.q (t₀ + s / bmKapLam x y)

def bmv {m : Mass} (o : Orbit m) (t₀ x y s : ℝ) : State :=
  (bmLam x y / bmKapLam x y) • o.v (t₀ + s / bmKapLam x y)

def bmSigma (x y : ℝ) : ℝ := x / (x + y)

def bmAlpha (m : Mass) : ℝ := m 0 / (m 0 + m 1)

def bmY (m : Mass) (x y : ℝ) : ℝ := (y + bmAlpha m * x) / (x + y)

def bmKappa (x y : ℝ) : ℝ := bmSigma x y * Real.sqrt (bmSigma x y)

def bmdu {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : ℂ :=
  bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1

def bmdY {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : ℂ :=
  (bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) - (bmAlpha m : ℂ) * bmdu o t₀ x y

def bmA {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : ℝ :=
  (bmKappa x y / bmSigma x y) * (bmdu o t₀ x y).re

def bmP {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : ℝ :=
  (bmKappa x y / bmSigma x y) * (bmdu o t₀ x y).im

def bmB {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : ℝ :=
  bmKappa x y * (bmdY o t₀ x y).re

def bmk {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : ℝ :=
  bmKappa x y * (bmdY o t₀ x y).im / bmP o t₀ x y

/-! ## Elementary facts -/

section facts
variable {x y : ℝ}

theorem bmLam_pos (hx : 0 < x) (hy : 0 < y) : 0 < bmLam x y := by
  unfold bmLam; positivity

theorem bmKapLam_pos (hx : 0 < x) (hy : 0 < y) : 0 < bmKapLam x y :=
  simKappa_pos (bmLam_pos hx hy)

theorem bmKapLam_div_sq (hx : 0 < x) (hy : 0 < y) :
    (bmLam x y / bmKapLam x y) ^ 2 = (bmLam x y)⁻¹ := by
  have hl := bmLam_pos hx hy
  have h2 : bmKapLam x y ^ 2 = bmLam x y ^ 3 := simKappa_sq hl
  rw [div_pow, h2]
  field_simp

theorem bmSigma_pos (hx : 0 < x) (hy : 0 < y) : 0 < bmSigma x y := by
  unfold bmSigma; positivity

theorem bmSigma_lt_one (hx : 0 < x) (hy : 0 < y) : bmSigma x y < 1 := by
  unfold bmSigma
  rw [div_lt_one (by positivity)]; linarith

theorem bmKappa_eq (x y : ℝ) : bmKappa x y = simKappa (bmSigma x y) := rfl

theorem bmKappa_pos (hx : 0 < x) (hy : 0 < y) : 0 < bmKappa x y :=
  simKappa_pos (bmSigma_pos hx hy)

theorem bmKappa_sq (hx : 0 < x) (hy : 0 < y) : bmKappa x y ^ 2 = bmSigma x y ^ 3 :=
  simKappa_sq (bmSigma_pos hx hy)

end facts

theorem bmAlpha_pos {m : Mass} (hm : PositiveMass m) : 0 < bmAlpha m := by
  have := hm 0; have := hm 1; unfold bmAlpha; positivity

theorem bmY_pos {m : Mass} (hm : PositiveMass m) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < bmY m x y := by
  have := bmAlpha_pos hm; unfold bmY; positivity

theorem bm_mass_vec (m : Mass) : (![m 0, m 1, m 2] : Mass) = m := by
  funext i; fin_cases i <;> rfl

theorem bm_mass_sum_ne {m : Mass} (hm : PositiveMass m) : m 0 + m 1 + m 2 ≠ 0 := by
  have := hm 0; have := hm 1; have := hm 2; positivity

/-! ## Goal 1: the scaled trajectory -/

theorem bm_newton {m : Mass} (o : Orbit m) (t₀ x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (s : ℝ) (hs : t₀ + s / bmKapLam x y ∈ o.domain) (i : Body) :
    HasDerivAt (fun r => bmq o t₀ x y r i) (bmv o t₀ x y s i) s ∧
    HasDerivAt (fun r => bmv o t₀ x y r i) (force m (bmq o t₀ x y s) i) s := by
  have hl := bmLam_pos hx hy
  have key := newton_similarity m hl (fun r => o.q (t₀ + r)) (fun r => o.v (t₀ + r))
    {r | t₀ + r ∈ o.domain}
    (by
      intro t ht i
      refine ⟨?_, ?_⟩
      · exact (o.position_deriv _ ht i).comp_const_add t₀ t
      · exact (o.velocity_deriv _ ht i).comp_const_add t₀ t) s hs i
  exact key

theorem bm_collisionFree {m : Mass} (o : Orbit m) (t₀ x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (s : ℝ) (hs : t₀ + s / bmKapLam x y ∈ o.domain) :
    CollisionFree (bmq o t₀ x y s) :=
  (collisionFree_smul_iff _ (bmLam_pos hx hy).ne' _).2 (o.noCollision _ hs)

theorem bm_area {m : Mass} (o : Orbit m) (t₀ x y s : ℝ) :
    area (bmq o t₀ x y s) = bmLam x y ^ 2 * area (o.q (t₀ + s / bmKapLam x y)) :=
  area_smul _ _

theorem bm_middle_iff {m : Mass} (o : Orbit m) (t₀ x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (s : ℝ) (j : Body) :
    Middle (bmq o t₀ x y s) j ↔ Middle (o.q (t₀ + s / bmKapLam x y)) j :=
  middle_smul_iff _ (bmLam_pos hx hy).ne' _ j

/-! ## State at the B mark -/

section atZero
variable {m : Mass} (o : Orbit m) {t₀ : ℝ} (ht : t₀ ∈ o.domain) (x y : ℝ)

theorem bmq_zero : bmq o t₀ x y 0 = bmLam x y • o.q t₀ := by simp [bmq]

theorem bmv_zero : bmv o t₀ x y 0 = (bmLam x y / bmKapLam x y) • o.v t₀ := by simp [bmv]

include ht in
theorem bm_centered : ∑ i : Body, m i • bmq o t₀ x y 0 i = 0 := by
  rw [bmq_zero]
  have : ∑ i : Body, m i • (bmLam x y • o.q t₀) i = bmLam x y • ∑ i : Body, m i • o.q t₀ i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply]; exact smul_comm _ _ _)
  rw [this, o.centered t₀ ht, smul_zero]

include ht in
theorem bm_zeroMomentum : ∑ i : Body, m i • bmv o t₀ x y 0 i = 0 := by
  rw [bmv_zero]
  have : ∑ i : Body, m i • ((bmLam x y / bmKapLam x y) • o.v t₀) i =
      (bmLam x y / bmKapLam x y) • ∑ i : Body, m i • o.v t₀ i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply]; exact smul_comm _ _ _)
  rw [this, o.zeroMomentum t₀ ht, smul_zero]

include ht in
theorem bm_angularMomentum :
    angularMomentum m (bmq o t₀ x y 0) (bmv o t₀ x y 0) = 0 := by
  rw [bmq_zero, bmv_zero, bm_angularMomentum_smul, o.zeroAngular t₀ ht, mul_zero]

include ht in
theorem bm_energy (hx : 0 < x) (hy : 0 < y) :
    energy m (bmq o t₀ x y 0) (bmv o t₀ x y 0) = -(x + y) := by
  rw [bmq_zero, bmv_zero,
    bm_energy_smul m _ _ (bmLam_pos hx hy) (bmKapLam_div_sq hx hy), o.negativeEnergy t₀ ht]
  unfold bmLam
  rw [inv_div]; ring

end atZero

/-! ## Goal 2: initial data in LC launch form -/

theorem bmq_zero_diff0 {m : Mass} (o : Orbit m) {t₀ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) :
    bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1 = -(bmSigma x y : ℂ) := by
  rw [bmq_zero]
  have hxy : (x + y) ≠ 0 := by positivity
  have : (bmLam x y • o.q t₀) 0 - (bmLam x y • o.q t₀) 1 =
      bmLam x y • (o.q t₀ 0 - o.q t₀ 1) := by simp [smul_sub]
  rw [this, h0, Complex.real_smul]
  unfold bmLam bmSigma
  push_cast
  field_simp

theorem bmq_zero_diff2 {m : Mass} (o : Orbit m) {t₀ x y : ℝ}
    (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1 = ((bmLam x y * y : ℝ) : ℂ) := by
  rw [bmq_zero]
  have : (bmLam x y • o.q t₀) 2 - (bmLam x y • o.q t₀) 1 =
      bmLam x y • (o.q t₀ 2 - o.q t₀ 1) := by simp [smul_sub]
  rw [this, h2, Complex.real_smul]
  push_cast; rfl

theorem bm_position_data {m : Mass} (hm : PositiveMass m) (o : Orbit m) {t₀ x y : ℝ}
    (ht : t₀ ∈ o.domain) (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    bmq o t₀ x y 0 = jacobiPositions (m 0) (m 1) (m 2)
      (-(bmSigma x y : ℂ)) (bmY m x y : ℂ) := by
  have hr := centeredRelativeState_recover m (bmq o t₀ x y 0) (bm_mass_sum_ne hm)
    (bm_centered o ht x y)
  rw [← hr, bmq_zero_diff0 o hx hy h0, bmq_zero_diff2 o h2]
  unfold jacobiPositions
  congr 1
  have hxy : (x + y) ≠ 0 := by positivity
  have hmm : m 0 + m 1 ≠ 0 := by have := hm 0; have := hm 1; positivity
  rw [Complex.real_smul]
  unfold bmLam bmY bmSigma bmAlpha
  push_cast
  field_simp
  ring

theorem bm_du_eq {m : Mass} (o : Orbit m) (t₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (bmSigma x y / bmKappa x y) •
      ((bmA o t₀ x y : ℂ) + (bmP o t₀ x y : ℂ) * Complex.I) = bmdu o t₀ x y := by
  have hs := (bmSigma_pos hx hy).ne'
  have hk := (bmKappa_pos hx hy).ne'
  apply Complex.ext
  · simp [bmA, bmP]
    field_simp
  · simp [bmA, bmP]
    field_simp

theorem bm_dY_eq {m : Mass} (o : Orbit m) (t₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hP : bmP o t₀ x y ≠ 0) :
    (bmKappa x y)⁻¹ • ((bmB o t₀ x y : ℂ) + ((bmk o t₀ x y * bmP o t₀ x y : ℝ) : ℂ) *
      Complex.I) = bmdY o t₀ x y := by
  have hk := (bmKappa_pos hx hy).ne'
  have hkP : bmk o t₀ x y * bmP o t₀ x y = bmKappa x y * (bmdY o t₀ x y).im := by
    unfold bmk; field_simp
  rw [hkP]
  apply Complex.ext
  · simp [bmB]
    field_simp
  · simp
    field_simp

theorem bm_velocity_data {m : Mass} (hm : PositiveMass m) (o : Orbit m) {t₀ x y : ℝ}
    (ht : t₀ ∈ o.domain) (hx : 0 < x) (hy : 0 < y) (hP : bmP o t₀ x y ≠ 0) :
    bmv o t₀ x y 0 = jacobiPositions (m 0) (m 1) (m 2)
      ((bmSigma x y / bmKappa x y) •
        ((bmA o t₀ x y : ℂ) + (bmP o t₀ x y : ℂ) * Complex.I))
      ((bmKappa x y)⁻¹ • ((bmB o t₀ x y : ℂ) +
        ((bmk o t₀ x y * bmP o t₀ x y : ℝ) : ℂ) * Complex.I)) := by
  have hr := centeredRelativeState_recover m (bmv o t₀ x y 0) (bm_mass_sum_ne hm)
    (bm_zeroMomentum o ht x y)
  rw [bm_du_eq o t₀ hx hy, bm_dY_eq o t₀ hx hy hP]
  conv_lhs => rw [← hr]
  unfold jacobiPositions
  congr 1
  unfold bmdY
  rw [Complex.real_smul]
  unfold bmAlpha
  ring

/-! ## Goal 3: zero angular momentum fixes the slope -/

theorem bm_slope {m : Mass} (hm : PositiveMass m) (o : Orbit m) {t₀ x y : ℝ}
    (ht : t₀ ∈ o.domain) (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hP : bmP o t₀ x y ≠ 0) :
    bmk o t₀ x y = lcZeroAngularSlope (m 0) (m 1) (m 2) (bmSigma x y) (bmY m x y) := by
  have h0m := hm 0
  have h1m := hm 1
  have h2m := hm 2
  have hab : m 0 + m 1 ≠ 0 := by positivity
  have hM := bm_mass_sum_ne hm
  have hAM := bm_angularMomentum o ht x y
  rw [bm_position_data hm o ht hx hy h0 h2, bm_velocity_data hm o ht hx hy hP] at hAM
  have hl := jacobi_launch_angularMomentum (m 0) (m 1) (m 2) (bmSigma x y) (bmKappa x y)
    (bmA o t₀ x y) (bmY m x y) (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) hab hM
  rw [bm_mass_vec] at hl
  rw [hl] at hAM
  have hκ := (bmKappa_pos hx hy).ne'
  have hbr : -(m 0 * m 1 * bmSigma x y ^ 2 / (m 0 + m 1)) +
      m 2 * (m 0 + m 1) * bmY m x y * bmk o t₀ x y / (m 0 + m 1 + m 2) = 0 := by
    rcases mul_eq_zero.1 hAM with h | h
    · exact absurd (div_eq_zero_iff.1 h |>.resolve_right hκ) hP
    · exact h
  have hY := (bmY_pos hm hx hy).ne'
  unfold lcZeroAngularSlope
  rw [eq_div_iff (by positivity)]
  field_simp at hbr
  nlinarith [hbr]

/-! ## Goal 4: sign of P -/

theorem bmP_eq {m : Mass} (o : Orbit m) (t₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bmP o t₀ x y = (bmKappa x y / bmSigma x y) * (bmLam x y / bmKapLam x y) *
      (o.v t₀ 0 - o.v t₀ 1).im := by
  unfold bmP bmdu
  rw [bmv_zero]
  have : ((bmLam x y / bmKapLam x y) • o.v t₀) 0 - ((bmLam x y / bmKapLam x y) • o.v t₀) 1 =
      (bmLam x y / bmKapLam x y) • (o.v t₀ 0 - o.v t₀ 1) := by simp [smul_sub]
  rw [this, Complex.smul_im, smul_eq_mul]
  ring

theorem bmP_pos_iff {m : Mass} (o : Orbit m) (t₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < bmP o t₀ x y ↔ 0 < (o.v t₀ 0 - o.v t₀ 1).im := by
  have := bmKappa_pos hx hy
  have := bmSigma_pos hx hy
  have := bmLam_pos hx hy
  have := bmKapLam_pos hx hy
  rw [bmP_eq o t₀ hx hy]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem bmP_eq_zero_iff {m : Mass} (o : Orbit m) (t₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bmP o t₀ x y = 0 ↔ (o.v t₀ 0 - o.v t₀ 1).im = 0 := by
  have := bmKappa_pos hx hy
  have := bmSigma_pos hx hy
  have := bmLam_pos hx hy
  have := bmKapLam_pos hx hy
  rw [bmP_eq o t₀ hx hy]
  have hne : (bmKappa x y / bmSigma x y) * (bmLam x y / bmKapLam x y) ≠ 0 := by positivity
  exact mul_eq_zero_iff_left hne

/-! ## Goal 5: bounds -/

/-- Right-hand side of the inner bound (5a). -/
def bmAv (a c ε σ : ℝ) : ℝ := 2 * (1 + ε * a) * (1 + (c / a) * (σ / (1 - σ)) + ε * c * σ)

/-- Right-hand side of the outer bound (dominant_outer_velocity_bound at `x = σ`, `y = 1-σ`). -/
def bmBv (a c ε σ : ℝ) : ℝ :=
  4 * (1 + ε * a + ε * c) * (a + σ * c / (1 - σ) + ε * a * c * σ) / (c * (1 + ε * a))
    + 4 * (ε * a) ^ 2 / (1 + ε * a) * (1 + (c / a) * (σ / (1 - σ)) + ε * c * σ)

/-- The explicit bound `σ * C` of (5c). -/
def bmBBound (a c ε σ : ℝ) : ℝ :=
  σ * Real.sqrt (2 * bmBv a c ε σ + 2 * (ε * a / (ε * a + 1)) ^ 2 * bmAv a c ε σ)

theorem bm_AP_sq {m : Mass} (o : Orbit m) (t₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bmA o t₀ x y ^ 2 + bmP o t₀ x y ^ 2 = bmSigma x y * ‖bmdu o t₀ x y‖ ^ 2 := by
  have hs := (bmSigma_pos hx hy).ne'
  have hk2 := bmKappa_sq hx hy
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold bmA bmP
  have : (bmKappa x y / bmSigma x y) ^ 2 = bmSigma x y := by
    rw [div_pow, hk2]; field_simp
  calc (bmKappa x y / bmSigma x y * (bmdu o t₀ x y).re) ^ 2 +
        (bmKappa x y / bmSigma x y * (bmdu o t₀ x y).im) ^ 2
      = (bmKappa x y / bmSigma x y) ^ 2 *
        ((bmdu o t₀ x y).re * (bmdu o t₀ x y).re + (bmdu o t₀ x y).im * (bmdu o t₀ x y).im) := by
        ring
    _ = _ := by rw [this]

section bounds
variable {m : Mass} (o : Orbit m) {t₀ x y : ℝ}

theorem bm_unit_norms (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    ‖bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1‖ = bmSigma x y ∧
    ‖bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1‖ = 1 - bmSigma x y ∧
    ‖(bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1) - (bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1)‖ =
      bmSigma x y + (1 - bmSigma x y) := by
  have hxy : (x + y) ≠ 0 := by positivity
  have hs := bmSigma_pos hx hy
  have hs1 := bmSigma_lt_one hx hy
  have hly : bmLam x y * y = 1 - bmSigma x y := by
    unfold bmLam bmSigma; field_simp; ring
  rw [bmq_zero_diff0 o hx hy h0, bmq_zero_diff2 o h2, hly]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  · have : ((1 - bmSigma x y : ℝ) : ℂ) - -(bmSigma x y : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos one_pos]; ring

theorem bm_energy_nonpos (ht : t₀ ∈ o.domain) (hx : 0 < x) (hy : 0 < y) :
    energy m (bmq o t₀ x y 0) (bmv o t₀ x y 0) ≤ 0 := by
  rw [bm_energy o ht x y hx hy]; linarith

/-- (5a), equality part and inner bound. -/
theorem bm_inner_bound (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ x y : ℝ}
    (ht : t₀ ∈ o.domain) (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    bmA o t₀ x y ^ 2 + bmP o t₀ x y ^ 2 = bmSigma x y * ‖bmdu o t₀ x y‖ ^ 2 ∧
    bmA o t₀ x y ^ 2 + bmP o t₀ x y ^ 2 ≤
      2 * (1 + ε * a) * (1 + (c / a) * (bmSigma x y / (1 - bmSigma x y)) +
        ε * c * bmSigma x y) := by
  refine ⟨bm_AP_sq o t₀ hx hy, ?_⟩
  obtain ⟨hu, hv, hvu⟩ := bm_unit_norms o hx hy h0 h2
  have hs := bmSigma_pos hx hy
  have hs1 := bmSigma_lt_one hx hy
  have h := dominant_inner_velocity_bound a c ε ha hc he (bmq o t₀ x y 0) (bmv o t₀ x y 0)
    (bm_zeroMomentum o ht x y) (bm_energy_nonpos o ht hx hy) (bmSigma x y) (1 - bmSigma x y)
    hs (by linarith) hu hv hvu
  have e : bmSigma x y + (1 - bmSigma x y) = 1 := by ring
  rw [e] at h
  simp only [div_one] at h
  rw [bm_AP_sq o t₀ hx hy]
  exact h

/-- (5b) for arbitrary positive masses. -/
theorem bm_inner_energy_bound (hm : PositiveMass m) (ht : t₀ ∈ o.domain) (hx : 0 < x)
    (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    (bmA o t₀ x y ^ 2 + bmP o t₀ x y ^ 2) / 2 - (m 0 + m 1) ≤
      bmSigma x y * (m 1 * m 2 / (1 - bmSigma x y) + m 0 * m 2) /
        (m 0 * m 1 / (m 0 + m 1)) := by
  obtain ⟨hu, hv, hvu⟩ := bm_unit_norms o hx hy h0 h2
  have hs := bmSigma_pos hx hy
  have hs1 := bmSigma_lt_one hx hy
  have h := inner_energy_bound m hm (bmq o t₀ x y 0) (bmv o t₀ x y 0)
    (bm_zeroMomentum o ht x y) (bm_energy_nonpos o ht hx hy) (bmSigma x y) (1 - bmSigma x y)
    hs (by linarith) hu hv hvu
  have e : bmSigma x y + (1 - bmSigma x y) = 1 := by ring
  rw [e] at h
  simp only [div_one] at h
  rw [bm_AP_sq o t₀ hx hy]
  have : bmSigma x y * ‖bmdu o t₀ x y‖ ^ 2 / 2 =
      bmSigma x y * (‖bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1‖ ^ 2 / 2) := by
    unfold bmdu; ring
  rw [this]
  exact h

/-- (5c): `|B'| ≤ σ * C` with `C` bounded as `ε → 0`, `σ → 0`. -/
theorem bm_outer_bound (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ x y : ℝ}
    (ht : t₀ ∈ o.domain) (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    |bmB o t₀ x y| ≤ bmBBound a c ε (bmSigma x y) := by
  obtain ⟨hu, hv, hvu⟩ := bm_unit_norms o hx hy h0 h2
  have hs := bmSigma_pos hx hy
  have hs1 := bmSigma_lt_one hx hy
  have hAv := (bm_inner_bound a c ε ha hc he o ht hx hy h0 h2).2
  rw [bm_AP_sq o t₀ hx hy] at hAv
  have hBv := dominant_outer_velocity_bound a c ε ha hc he (bmq o t₀ x y 0) (bmv o t₀ x y 0)
    (bm_zeroMomentum o ht x y) (bm_energy_nonpos o ht hx hy) (bmSigma x y) (1 - bmSigma x y)
    hs (by linarith) hu hv hvu
  have e : bmSigma x y + (1 - bmSigma x y) = 1 := by ring
  rw [e] at hBv
  simp only [div_one] at hBv
  set σ := bmSigma x y with hσ
  have hdec := norm_sq_add_le (bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) (bmdu o t₀ x y)
    (-(ε * a / (ε * a + 1)))
  have hdY : (bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) +
      ((-(ε * a / (ε * a + 1)) : ℝ) : ℂ) * bmdu o t₀ x y = bmdY o t₀ x y := by
    unfold bmdY bmAlpha
    simp [dominantMass]
    ring
  rw [hdY] at hdec
  have hBv' : σ * ‖bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1‖ ^ 2 ≤ bmBv a c ε σ := by
    unfold bmBv; exact hBv
  have hAv' : σ * ‖bmdu o t₀ x y‖ ^ 2 ≤ bmAv a c ε σ := by
    unfold bmAv; exact hAv
  have hC : σ * ‖bmdY o t₀ x y‖ ^ 2 ≤
      2 * bmBv a c ε σ + 2 * (ε * a / (ε * a + 1)) ^ 2 * bmAv a c ε σ := by
    have h1 := mul_le_mul_of_nonneg_left hdec hs.le
    have h2' : (ε * a / (ε * a + 1)) ^ 2 * (σ * ‖bmdu o t₀ x y‖ ^ 2) ≤
        (ε * a / (ε * a + 1)) ^ 2 * bmAv a c ε σ :=
      mul_le_mul_of_nonneg_left hAv' (by positivity)
    nlinarith [h1, h2', hBv']
  set C := 2 * bmBv a c ε σ + 2 * (ε * a / (ε * a + 1)) ^ 2 * bmAv a c ε σ with hCdef
  have hC0 : 0 ≤ C := le_trans (mul_nonneg hs.le (sq_nonneg _)) hC
  have hre : (bmdY o t₀ x y).re ^ 2 ≤ ‖bmdY o t₀ x y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (bmdY o t₀ x y).im]
  have hk2 : bmKappa x y ^ 2 = σ ^ 3 := bmKappa_sq hx hy
  have hB2 : bmB o t₀ x y ^ 2 ≤ (σ * Real.sqrt C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]
    unfold bmB
    rw [mul_pow, hk2]
    calc σ ^ 3 * (bmdY o t₀ x y).re ^ 2 ≤ σ ^ 3 * ‖bmdY o t₀ x y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hre (by positivity)
      _ = σ ^ 2 * (σ * ‖bmdY o t₀ x y‖ ^ 2) := by ring
      _ ≤ σ ^ 2 * C := mul_le_mul_of_nonneg_left hC (by positivity)
  exact abs_le_of_sq_le_sq hB2 (mul_nonneg hs.le (Real.sqrt_nonneg _))

end bounds

end ACS4
