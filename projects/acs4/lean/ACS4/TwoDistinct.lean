import ACS4.TwoOrbit
import ACS4.TwoFlow
import ACS4.TwoReal

/-! The word `BA` (Section 5.5; the window is
taken forward, `ωt ∈ [3π/4, 9π/4]`, so no backward continuation is needed; `AB` then follows by
the relabelling `swap 0 1`). -/

noncomputable section
open Filter Topology Set
namespace ACS4.Two
open ACS4.Short

/-- The δ-scaled field in `(u, u̇, Z, Ż)`, `Z = δY` (Section 5.5: replace `K(Y-βu)` by
`δ²K(Z-δβu)`, ..., multiply the second equation by `δ`). Smooth through `δ = 0`. -/
def jfS (m : Mass) (δ : ℝ) (s : HS) : HS :=
  (s.2.1,
   -(mu m) • K s.1 +
     (m 2 * δ ^ 2) • (K (s.2.2.1 - (δ * be m) • s.1) - K (s.2.2.1 + (δ * al m) • s.1)),
   s.2.2.2,
   -(Mt m * δ ^ 3) • (al m • K (s.2.2.1 - (δ * be m) • s.1) + be m • K (s.2.2.1 + (δ * al m) • s.1)))

/-- Open domain in `(δ, s)`: `u ≠ 0`, `Z ≠ 0`, `Z - δβu ≠ 0`, `Z + δαu ≠ 0`. -/
def VS (m : Mass) : Set (ℝ × HS) :=
  {p | p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0 ∧ p.2.2.2.1 - (p.1 * be m) • p.2.1 ≠ 0 ∧
    p.2.2.2.1 + (p.1 * al m) • p.2.1 ≠ 0}

theorem isOpen_VS (m : Mass) : IsOpen (VS m) := by
  unfold VS
  simp only [Set.ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
    exact isOpen_ne_fun (by fun_prop) continuous_const

theorem contDiffAt_jfS (m : Mass) {p : ℝ × HS} (hp : p ∈ VS m) :
    ContDiffAt ℝ 1 (fun x : ℝ × HS => jfS m x.1 x.2) p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hu : ContDiffAt ℝ 1 (fun x : ℝ × HS => x.2.1) p := by fun_prop
  have hZ : ContDiffAt ℝ 1 (fun x : ℝ × HS => x.2.2.2.1) p := by fun_prop
  have hdu : ContDiffAt ℝ 1 (fun x : ℝ × HS => x.2.2.1) p := by fun_prop
  have hdZ : ContDiffAt ℝ 1 (fun x : ℝ × HS => x.2.2.2.2) p := by fun_prop
  have hδ : ContDiffAt ℝ 1 (fun x : ℝ × HS => x.1) p := by fun_prop
  have k0 := contDiffAt_K' hu h1
  have k1 := contDiffAt_K' (f := fun x : ℝ × HS => x.2.2.2.1 - (x.1 * be m) • x.2.1)
    (hZ.sub ((hδ.mul contDiffAt_const).smul hu)) h3
  have k2 := contDiffAt_K' (f := fun x : ℝ × HS => x.2.2.2.1 + (x.1 * al m) • x.2.1)
    (hZ.add ((hδ.mul contDiffAt_const).smul hu)) h4
  unfold jfS
  refine hdu.prodMk (ContDiffAt.prodMk ?_ (hdZ.prodMk ?_))
  · exact ((contDiffAt_const (c := -(mu m))).smul k0).add
      ((((contDiffAt_const (c := m 2)).mul (hδ.pow 2)).smul (k1.sub k2)))
  · exact (((contDiffAt_const (c := Mt m)).mul (hδ.pow 3)).neg).smul
      (((contDiffAt_const (c := al m)).smul k1).add ((contDiffAt_const (c := be m)).smul k2))

def unscale (δ : ℝ) (s : HS) : HS := (s.1, s.2.1, δ⁻¹ • s.2.2.1, δ⁻¹ • s.2.2.2)

private theorem K_inv_smul {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : K (δ⁻¹ • w) = (δ ^ 2) • K w := by
  by_cases hw : w = 0
  · simp [K, hw]
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [K, norm_smul, smul_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
  congr 1
  field_simp

private theorem scale_sub {δ : ℝ} (hδ : 0 < δ) (Z u : ℂ) (c : ℝ) :
    δ⁻¹ • Z - c • u = δ⁻¹ • (Z - (δ * c) • u) := by
  rw [smul_sub, smul_smul]
  congr 2
  field_simp

private theorem scale_add {δ : ℝ} (hδ : 0 < δ) (Z u : ℂ) (c : ℝ) :
    δ⁻¹ • Z + c • u = δ⁻¹ • (Z + (δ * c) • u) := by
  rw [smul_add, smul_smul]
  congr 2
  field_simp

theorem jf_unscale (m : Mass) {δ : ℝ} (hδ : 0 < δ) (s : HS) :
    jf m (unscale δ s) = unscale δ (jfS m δ s) := by
  have hne : δ ≠ 0 := hδ.ne'
  unfold jf jfS unscale
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · simp only
    rw [scale_sub hδ, scale_add hδ, K_inv_smul hδ, K_inv_smul hδ]
    module
  · simp only
    rw [scale_sub hδ, scale_add hδ, K_inv_smul hδ, K_inv_smul hδ]
    simp only [Complex.real_smul]
    push_cast
    field_simp

theorem JFree_unscale {m : Mass} {δ : ℝ} (hδ : 0 < δ) {s : HS} (h : (δ, s) ∈ VS m) :
    JFree m (unscale δ s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · show δ⁻¹ • s.2.2.1 - be m • s.1 ≠ 0
    rw [scale_sub hδ]
    exact smul_ne_zero (inv_ne_zero hδ.ne') h3
  · show δ⁻¹ • s.2.2.1 + al m • s.1 ≠ 0
    rw [scale_add hδ]
    exact smul_ne_zero (inv_ne_zero hδ.ne') h4

private theorem cr_smul_left (r : ℝ) (a b : ℂ) : cr (r • a) b = r * cr a b := by
  simp only [cr, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
private theorem dt_smul_left (r : ℝ) (a b : ℂ) : dt (r • a) b = r * dt a b := by
  simp only [dt, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem norm_inv_smul {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ‖δ⁻¹ • z‖ = δ⁻¹ * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]

theorem fA_unscale {δ : ℝ} (hδ : 0 < δ) (s : HS) : fA (unscale δ s) = fA s := by
  unfold fA unscale
  simp only [cr_smul_left, norm_inv_smul hδ]
  by_cases hz : ‖s.2.2.1‖ = 0
  · simp [hz]
  by_cases hu : ‖s.1‖ = 0
  · simp [hu]
  field_simp

theorem gA_unscale {δ : ℝ} (hδ : 0 < δ) (s : HS) : gA (unscale δ s) = gA s := by
  unfold gA unscale
  simp only [dt_smul_left, norm_inv_smul hδ]
  by_cases hz : ‖s.2.2.1‖ = 0
  · simp [hz]
  by_cases hu : ‖s.1‖ = 0
  · simp [hu]
  field_simp

theorem fdot_unscale {δ : ℝ} (hδ : 0 < δ) (s : HS) : fdot (unscale δ s) = fdot s := by
  unfold fdot
  rw [fA_unscale hδ]
  unfold unscale
  simp only [cr_smul_left, cr_smul_right, dt_smul_left, dt_smul_right, norm_inv_smul hδ]
  by_cases hz : ‖s.2.2.1‖ = 0
  · simp [hz, fA]
  by_cases hu : ‖s.1‖ = 0
  · simp [hu, fA]
  field_simp

private theorem mu_pos {m : Mass} (hm : PositiveMass m) : 0 < mu m := by
  have := hm 0; have := hm 1; unfold mu; linarith
private theorem Mt_pos {m : Mass} (hm : PositiveMass m) : 0 < Mt m := by
  have := hm 0; have := hm 1; have := hm 2; unfold Mt; linarith
private theorem eta_pos {m : Mass} (hm : PositiveMass m) : 0 < eta m := by
  have := mu_pos hm; have := Mt_pos hm; have := hm 2; unfold eta; positivity
private theorem nu_pos {m : Mass} (hm : PositiveMass m) : 0 < nu m := by
  have := mu_pos hm; have := hm 0; have := hm 1; unfold nu; positivity

/-- `ω = √μ`. -/
def om (m : Mass) : ℝ := Real.sqrt (mu m)

private theorem om_sq {m : Mass} (hm : PositiveMass m) : om m ^ 2 = mu m :=
  Real.sq_sqrt (mu_pos hm).le
private theorem om_pos {m : Mass} (hm : PositiveMass m) : 0 < om m :=
  Real.sqrt_pos.2 (mu_pos hm)

/-- Limiting solution at `δ = 0`: `u = e^{iωt}`, `Z = 1`. -/
def refAB (m : Mass) (t : ℝ) : HS :=
  (Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I),
   (om m : ℂ) * Complex.I * Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I), 1, 0)

theorem refAB_solves {m : Mass} (hm : PositiveMass m) (t : ℝ) :
    HasDerivAt (refAB m) (jfS m 0 (refAB m t)) t ∧ ((0 : ℝ), refAB m t) ∈ VS m := by
  have hnorm : ‖Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  refine ⟨?_, ?_⟩
  · have hθ : HasDerivAt (fun t : ℝ => ((om m * t : ℝ) : ℂ)) ((om m : ℝ) : ℂ) t := by
      have := ((hasDerivAt_id t).const_mul (om m)).ofReal_comp
      simpa using this
    have hE : HasDerivAt (fun t : ℝ => Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I))
        ((om m : ℂ) * Complex.I * Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I)) t := by
      have := (hθ.mul_const Complex.I).cexp
      convert this using 1; ring
    have hE2 := hE.const_mul ((om m : ℂ) * Complex.I)
    have key := hE.prodMk (hE2.prodMk ((hasDerivAt_const t (1 : ℂ)).prodMk
      (hasDerivAt_const t (0 : ℂ))))
    refine key.congr_deriv ?_
    have hK : K (Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I) := by
      unfold K; rw [hnorm]; simp
    have h2 : ((om m : ℝ) : ℂ) ^ 2 = ((mu m : ℝ) : ℂ) := by exact_mod_cast om_sq hm
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · simp only [jfS, refAB]
      rw [hK]
      generalize Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I) = E
      simp only [Complex.real_smul]
      push_cast
      linear_combination (-E) * h2 + (((om m : ℝ) : ℂ) ^ 2 * E) * Complex.I_sq
    · simp [jfS, refAB]
  · refine ⟨Complex.exp_ne_zero _, one_ne_zero, ?_, ?_⟩ <;> simp [refAB]

theorem refAB_values (m : Mass) (t : ℝ) :
    fA (refAB m t) = Real.sin (om m * t) ∧ gA (refAB m t) = Real.cos (om m * t) ∧
      fdot (refAB m t) = om m * Real.cos (om m * t) := by
  have hnorm : ‖Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hre : (Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I)).re = Real.cos (om m * t) :=
    Complex.exp_ofReal_mul_I_re _
  have him : (Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I)).im = Real.sin (om m * t) :=
    Complex.exp_ofReal_mul_I_im _
  have hsc := Real.sin_sq_add_cos_sq (om m * t)
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (((om m * t : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hrefE : refAB m t = (E, (om m : ℂ) * Complex.I * E, 1, 0) := by rw [hE]; rfl
  rw [← hE] at hnorm hre him
  rw [hrefE]
  refine ⟨?_, ?_, ?_⟩
  · simp [fA, cr, hnorm, him]
  · simp [gA, dt, hnorm, hre]
  · simp [fdot, fA, cr, dt, hnorm, hre, him]
    right; ring

/-- Scaled initial data: `u = 1`, `u̇ = iω`, `Z = 1`, `Ż = -(ν/η) ω δ² i`. -/
def datAB (m : Mass) (δ : ℝ) : HS :=
  (1, (om m : ℂ) * Complex.I, 1, -(((nu m / eta m) * om m * δ ^ 2 : ℝ) : ℂ) * Complex.I)

theorem datAB_dist (m : Mass) (δ : ℝ) :
    dist (datAB m δ) (refAB m 0) ≤ |nu m / eta m * om m| * δ ^ 2 := by
  have h0 : refAB m 0 = (1, (om m : ℂ) * Complex.I, 1, 0) := by simp [refAB]
  rw [h0]
  have h4 : dist (-(((nu m / eta m * om m * δ ^ 2 : ℝ)) : ℂ) * Complex.I) 0 =
      |nu m / eta m * om m| * δ ^ 2 := by
    rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
  simp only [datAB, Prod.dist_eq, dist_self, h4]
  have : (0 : ℝ) ≤ |nu m / eta m * om m| * δ ^ 2 := by positivity
  simp only [max_le_iff]
  exact ⟨this, this, this, le_rfl⟩

theorem Jang_datAB {m : Mass} (hm : PositiveMass m) {δ : ℝ} (hδ : 0 < δ) :
    Jang m (unscale δ (datAB m δ)) = 0 := by
  have hη := (eta_pos hm).ne'
  have hδ' := hδ.ne'
  have c1 : cr 1 ((om m : ℂ) * Complex.I) = om m := by simp [cr]
  have c2 : ∀ r : ℝ, cr 1 (-(r : ℂ) * Complex.I) = -r := by intro r; simp [cr]
  simp only [Jang, unscale, datAB, cr_smul_left, cr_smul_right, c1, c2]
  field_simp
  ring

theorem energyJ_datAB {m : Mass} (hm : PositiveMass m) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : eta m * (nu m / eta m * om m * δ) ^ 2 < m 0 * m 1) :
    energyJ m (unscale δ (datAB m δ)) < 0 := by
  have hη := (eta_pos hm).ne'
  have hδ' := hδ.ne'
  have hω := om_pos hm
  have hnuω : nu m * om m ^ 2 = m 0 * m 1 := by
    rw [om_sq hm]; unfold nu; field_simp [(mu_pos hm).ne']
  have h1 : ‖(unscale δ (datAB m δ)).1‖ = 1 := by simp [unscale, datAB]
  have h2 : ‖(unscale δ (datAB m δ)).2.1‖ ^ 2 = om m ^ 2 := by
    simp [unscale, datAB, abs_of_pos hω]
  have h4 : ‖(unscale δ (datAB m δ)).2.2.2‖ ^ 2 = (nu m / eta m * om m * δ) ^ 2 := by
    simp only [unscale, datAB]
    rw [norm_inv_smul hδ]
    have hn := nu_pos hm
    have he := eta_pos hm
    simp [abs_mul, abs_div, abs_of_pos hδ, abs_of_pos hn, abs_of_pos he, abs_of_pos hω]
    field_simp
  have hp : 0 ≤ m 0 * m 2 / ‖(unscale δ (datAB m δ)).2.2.1 - be m • (unscale δ (datAB m δ)).1‖ +
      m 1 * m 2 / ‖(unscale δ (datAB m δ)).2.2.1 + al m • (unscale δ (datAB m δ)).1‖ := by
    have := hm 0; have := hm 1; have := hm 2
    positivity
  unfold energyJ
  rw [h1, h2, h4]
  nlinarith

private def Nset : Set (ℝ × HS) := {p | p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0}

private theorem isOpen_cond {φ : HS → ℝ}
    (hφ : ContinuousOn φ {s : HS | s.1 ≠ 0 ∧ s.2.2.1 ≠ 0}) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {p : ℝ × HS | (p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0) ∧ φ p.2 ∈ U} := by
  have hN : IsOpen (Nset) := by
    unfold Nset
    simp only [Set.ofPred_and]
    exact IsOpen.inter (isOpen_ne_fun (by fun_prop) continuous_const)
      (isOpen_ne_fun (by fun_prop) continuous_const)
  have hc : ContinuousOn (fun p : ℝ × HS => φ p.2) Nset :=
    hφ.comp continuous_snd.continuousOn (fun p hp => hp)
  exact hc.isOpen_inter_preimage hN hU

private theorem sin_pos_34 : 0 < Real.sin (3 * Real.pi / 4) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
private theorem sin_pos_94 : 0 < Real.sin (9 * Real.pi / 4) := by
  have : 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi := by ring
  rw [this, Real.sin_add_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
private theorem cos_neg_w {θ : ℝ} (h : θ ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) :
    Real.cos θ < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1, Real.pi_pos])
    (by linarith [h.2, Real.pi_pos])
private theorem sin_neg_w {θ : ℝ} (h : θ ∈ Icc (5 * Real.pi / 4) (7 * Real.pi / 4)) :
    Real.sin θ < 0 := by
  have h1 : Real.sin (θ - Real.pi) = - Real.sin θ := Real.sin_sub_pi θ
  have h2 : 0 < Real.sin (θ - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1, Real.pi_pos])
      (by linarith [h.2, Real.pi_pos])
  linarith
private theorem cos_pos_w {θ : ℝ} (h : θ ∈ Icc (7 * Real.pi / 4) (9 * Real.pi / 4)) :
    0 < Real.cos θ := by
  have : Real.cos (θ - 2 * Real.pi) = Real.cos θ := Real.cos_sub_two_pi θ
  rw [← this]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩

private theorem om_t {ω : ℝ} (hω : 0 < ω) {k l t : ℝ}
    (ht : t ∈ Icc (k * Real.pi / (4 * ω)) (l * Real.pi / (4 * ω))) :
    ω * t ∈ Icc (k * Real.pi / 4) (l * Real.pi / 4) := by
  obtain ⟨h1, h2⟩ := ht
  have e1 : ω * (k * Real.pi / (4 * ω)) = k * Real.pi / 4 := by field_simp
  have e2 : ω * (l * Real.pi / (4 * ω)) = l * Real.pi / 4 := by field_simp
  exact ⟨e1 ▸ mul_le_mul_of_nonneg_left h1 hω.le, e2 ▸ mul_le_mul_of_nonneg_left h2 hω.le⟩

/-- Perturbed scaled solution on `[0, 9π/(4ω)]` with all sign conditions (five applications of
`parameterized_open_condition` with `J ∈ {[3π/4,5π/4], [5π/4,7π/4], [7π/4,9π/4], {3π/4},
{9π/4}}/ω` and `J = [0,T]` for `|Z| > δ|u|`). -/
theorem ab_scaled {m : Mass} (hm : PositiveMass m) :
    ∃ δ > (0:ℝ), eta m * (nu m / eta m * om m * δ) ^ 2 < m 0 * m 1 ∧
      ∃ ε > (0:ℝ), ∃ ζ : ℝ → HS, ζ 0 = datAB m δ ∧
        (∀ t ∈ Ioo (-ε) (9 * Real.pi / (4 * om m) + ε),
          HasDerivAt ζ (jfS m δ (ζ t)) t ∧ (δ, ζ t) ∈ VS m) ∧
        (∀ t ∈ Icc 0 (9 * Real.pi / (4 * om m)), δ * ‖(ζ t).1‖ < ‖(ζ t).2.2.1‖) ∧
        0 < fA (ζ (3 * Real.pi / (4 * om m))) ∧ 0 < fA (ζ (9 * Real.pi / (4 * om m))) ∧
        (∀ t ∈ Icc (3 * Real.pi / (4 * om m)) (5 * Real.pi / (4 * om m)),
          gA (ζ t) < 0 ∧ fdot (ζ t) < 0) ∧
        (∀ t ∈ Icc (5 * Real.pi / (4 * om m)) (7 * Real.pi / (4 * om m)), fA (ζ t) < 0) ∧
        (∀ t ∈ Icc (7 * Real.pi / (4 * om m)) (9 * Real.pi / (4 * om m)),
          0 < gA (ζ t) ∧ 0 < fdot (ζ t)) := by
  have hω := om_pos hm
  have hη := eta_pos hm
  have hab : 0 < m 0 * m 1 := mul_pos (hm 0) (hm 1)
  have hTpos : 0 < 9 * Real.pi / (4 * om m) := by positivity
  have hpt : ∀ k : ℝ, 0 ≤ k → k ≤ 9 → k * Real.pi / (4 * om m) ∈ Icc 0 (9 * Real.pi / (4 * om m)) := by
    intro k hk0 hk9
    refine ⟨by positivity, ?_⟩
    gcongr
  obtain ⟨δ₁, hδ₁, ε, hε, Ξ, hΞ, -⟩ := parameterized_finite_continuation (jfS m) (VS m)
    (isOpen_VS m) (fun x hx => contDiffAt_jfS m hx) 0 (refAB m) hTpos one_pos
    (fun t _ => refAB_solves hm t)
  have key : ∀ (J : Set ℝ) (O : Set (ℝ × HS)), IsCompact J → J ⊆ Icc 0 (9 * Real.pi / (4 * om m)) →
      IsOpen O → (∀ t ∈ J, ((0 : ℝ), refAB m t) ∈ O) →
      ∃ r > (0 : ℝ), ∀ p ∈ Metric.ball (0 : ℝ) r, ∀ ζ : ℝ → HS,
        ζ 0 ∈ Metric.ball (refAB m 0) r →
        (∀ t ∈ Icc (0 : ℝ) (9 * Real.pi / (4 * om m)), HasDerivAt ζ (jfS m p (ζ t)) t) →
        ∀ t ∈ J, (p, ζ t) ∈ O :=
    fun J O hJ hJT hO hJO => parameterized_open_condition (jfS m) (VS m) (isOpen_VS m)
      (fun x hx => contDiffAt_jfS m hx) 0 (refAB m) hTpos one_pos (fun t _ => refAB_solves hm t)
      hJ hJT hO hJO
  have Nref : ∀ t, ((0 : ℝ), refAB m t) ∈ Nset := fun t => ⟨Complex.exp_ne_zero _, one_ne_zero⟩
  -- the open sets
  have hOfA : IsOpen {p : ℝ × HS | (p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0) ∧ fA p.2 ∈ Ioi (0 : ℝ)} :=
    isOpen_cond continuousOn_fA isOpen_Ioi
  have hOfAn : IsOpen {p : ℝ × HS | (p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0) ∧ fA p.2 ∈ Iio (0 : ℝ)} :=
    isOpen_cond continuousOn_fA isOpen_Iio
  have hOgn : IsOpen {p : ℝ × HS | (p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0) ∧ gA p.2 ∈ Iio (0 : ℝ)} :=
    isOpen_cond continuousOn_gA isOpen_Iio
  have hOgp : IsOpen {p : ℝ × HS | (p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0) ∧ gA p.2 ∈ Ioi (0 : ℝ)} :=
    isOpen_cond continuousOn_gA isOpen_Ioi
  have hOdn : IsOpen {p : ℝ × HS | (p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0) ∧ fdot p.2 ∈ Iio (0 : ℝ)} :=
    isOpen_cond continuousOn_fdot isOpen_Iio
  have hOdp : IsOpen {p : ℝ × HS | (p.2.1 ≠ 0 ∧ p.2.2.2.1 ≠ 0) ∧ fdot p.2 ∈ Ioi (0 : ℝ)} :=
    isOpen_cond continuousOn_fdot isOpen_Ioi
  have hOe : IsOpen {p : ℝ × HS | p.1 * ‖p.2.1‖ < ‖p.2.2.2.1‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have ha := hpt 3 (by norm_num) (by norm_num)
  have hb := hpt 9 (by norm_num) (by norm_num)
  have hab5 := hpt 5 (by norm_num) (by norm_num)
  have hab7 := hpt 7 (by norm_num) (by norm_num)
  -- J1 : the two endpoints, fA > 0
  obtain ⟨r1, hr1, H1⟩ := key {3 * Real.pi / (4 * om m), 9 * Real.pi / (4 * om m)}
    _ (Set.toFinite _).isCompact (by
      intro t ht
      rcases ht with rfl | rfl
      · exact ha
      · exact hb) hOfA (by
      intro t ht
      refine ⟨Nref t, ?_⟩
      rcases ht with rfl | rfl
      · show 0 < fA (refAB m _)
        rw [(refAB_values m _).1]
        have := sin_pos_34
        rwa [show om m * (3 * Real.pi / (4 * om m)) = 3 * Real.pi / 4 by field_simp]
      · show 0 < fA (refAB m _)
        rw [(refAB_values m _).1]
        have := sin_pos_94
        rwa [show om m * (9 * Real.pi / (4 * om m)) = 9 * Real.pi / 4 by field_simp])
  -- J2 : gA < 0, fdot < 0
  obtain ⟨r2, hr2, H2⟩ := key (Icc (3 * Real.pi / (4 * om m)) (5 * Real.pi / (4 * om m)))
    _ isCompact_Icc (fun t ht => ⟨(ha.1.trans ht.1), ht.2.trans hab5.2⟩) (hOgn.inter hOdn) (by
      intro t ht
      have hθ := om_t hω ht
      have hc := cos_neg_w hθ
      refine ⟨⟨Nref t, ?_⟩, ⟨Nref t, ?_⟩⟩
      · show gA (refAB m t) < 0
        rw [(refAB_values m t).2.1]; exact hc
      · show fdot (refAB m t) < 0
        rw [(refAB_values m t).2.2]; exact mul_neg_of_pos_of_neg hω hc)
  -- J3 : fA < 0
  obtain ⟨r3, hr3, H3⟩ := key (Icc (5 * Real.pi / (4 * om m)) (7 * Real.pi / (4 * om m)))
    _ isCompact_Icc (fun t ht => ⟨(hab5.1.trans ht.1), ht.2.trans hab7.2⟩) hOfAn (by
      intro t ht
      have hθ := om_t hω ht
      refine ⟨Nref t, ?_⟩
      show fA (refAB m t) < 0
      rw [(refAB_values m t).1]; exact sin_neg_w hθ)
  -- J4 : gA > 0, fdot > 0
  obtain ⟨r4, hr4, H4⟩ := key (Icc (7 * Real.pi / (4 * om m)) (9 * Real.pi / (4 * om m)))
    _ isCompact_Icc (fun t ht => ⟨(hab7.1.trans ht.1), ht.2.trans hb.2⟩) (hOgp.inter hOdp) (by
      intro t ht
      have hθ := om_t hω ht
      have hc := cos_pos_w hθ
      refine ⟨⟨Nref t, ?_⟩, ⟨Nref t, ?_⟩⟩
      · show 0 < gA (refAB m t)
        rw [(refAB_values m t).2.1]; exact hc
      · show 0 < fdot (refAB m t)
        rw [(refAB_values m t).2.2]; exact mul_pos hω hc)
  -- J5 : δ ‖u‖ < ‖Z‖ on [0, T]
  obtain ⟨r5, hr5, H5⟩ := key (Icc 0 (9 * Real.pi / (4 * om m))) _ isCompact_Icc
    (fun t ht => ht) hOe (by
      intro t _
      show (0 : ℝ) * ‖(refAB m t).1‖ < ‖(refAB m t).2.2.1‖
      simp [refAB])
  -- choice of δ
  set r0 := min δ₁ (min r1 (min r2 (min r3 (min r4 r5)))) with hr0def
  have hr0 : 0 < r0 := lt_min hδ₁ (lt_min hr1 (lt_min hr2 (lt_min hr3 (lt_min hr4 hr5))))
  set k := |nu m / eta m * om m| with hk
  have hE : ∀ᶠ δ : ℝ in nhds 0, δ ∈ Metric.ball (0 : ℝ) r0 ∧ k * δ ^ 2 < r0 ∧
      eta m * (nu m / eta m * om m * δ) ^ 2 < m 0 * m 1 := by
    have hb : ∀ᶠ δ : ℝ in nhds 0, δ ∈ Metric.ball (0 : ℝ) r0 := Metric.ball_mem_nhds 0 hr0
    refine hb.and (Filter.Eventually.and ?_ ?_)
    · have hc : Continuous fun δ : ℝ => k * δ ^ 2 := by fun_prop
      have := hc.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      exact this.eventually_lt_const hr0
    · have hc : Continuous fun δ : ℝ => eta m * (nu m / eta m * om m * δ) ^ 2 := by fun_prop
      have := hc.tendsto 0
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.eventually_lt_const hab
  obtain ⟨δ, ⟨hδb, hδk, hδs⟩, hδpos⟩ :=
    ((hE.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hδpos' : 0 < δ := hδpos
  have hb0 : ∀ r, r0 ≤ r → δ ∈ Metric.ball (0 : ℝ) r := fun r hr =>
    Metric.ball_subset_ball hr hδb
  have hdat : ∀ r, r0 ≤ r → datAB m δ ∈ Metric.ball (refAB m 0) r := by
    intro r hr
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (datAB_dist m δ) (lt_of_lt_of_le hδk hr)
  obtain ⟨hζ0, hζ⟩ := hΞ δ (hb0 _ (min_le_left _ _)) (datAB m δ) (hdat _ (min_le_left _ _))
  set ζ := Ξ δ (datAB m δ) with hζdef
  have hsol : ∀ t ∈ Icc (0 : ℝ) (9 * Real.pi / (4 * om m)), HasDerivAt ζ (jfS m δ (ζ t)) t :=
    fun t ht => (hζ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have le1 : r0 ≤ r1 := (min_le_right _ _).trans (min_le_left _ _)
  have le2 : r0 ≤ r2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have le3 : r0 ≤ r3 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have le4 : r0 ≤ r4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have le5 : r0 ≤ r5 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have G1 := H1 δ (hb0 _ le1) ζ (hζ0 ▸ hdat _ le1) hsol
  have G2 := H2 δ (hb0 _ le2) ζ (hζ0 ▸ hdat _ le2) hsol
  have G3 := H3 δ (hb0 _ le3) ζ (hζ0 ▸ hdat _ le3) hsol
  have G4 := H4 δ (hb0 _ le4) ζ (hζ0 ▸ hdat _ le4) hsol
  have G5 := H5 δ (hb0 _ le5) ζ (hζ0 ▸ hdat _ le5) hsol
  refine ⟨δ, hδpos', hδs, ε, hε, ζ, hζ0, fun t ht => ⟨(hζ t ht).2, (hζ t ht).1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht => G5 t ht
  · exact (G1 _ (by simp)).2
  · exact (G1 _ (by simp)).2
  · exact fun t ht => ⟨(G2 t ht).1.2, (G2 t ht).2.2⟩
  · exact fun t ht => (G3 t ht).2
  · exact fun t ht => ⟨(G4 t ht).1.2, (G4 t ht).2.2⟩

private theorem hasDerivAt_unscale {δ : ℝ} {ζ : ℝ → HS} {ζ' : HS} {t : ℝ}
    (h : HasDerivAt ζ ζ' t) : HasDerivAt (fun s => unscale δ (ζ s)) (unscale δ ζ') t := by
  obtain ⟨d1, d2, d3, d4⟩ := hs_comp h
  exact d1.prodMk (d2.prodMk ((d3.const_smul δ⁻¹).prodMk (d4.const_smul δ⁻¹)))

private theorem al_lt_one {m : Mass} (hm : PositiveMass m) : al m < 1 := by
  have := al_add_be hm
  have : 0 < be m := div_pos (hm 1) (mu_pos hm)
  linarith
private theorem be_lt_one {m : Mass} (hm : PositiveMass m) : be m < 1 := by
  have := al_add_be hm
  have : 0 < al m := div_pos (hm 0) (mu_pos hm)
  linarith

/-- The word `BA` (`unscale`, `two_zeros`, `middle_one_jq`, `middle_zero_jq`,
`wordRealizable_of_jac` with `times = ![t₁, t₂]`). -/
theorem distinct_word_10 (m : Mass) (hm : PositiveMass m) : WordRealizable m ![1, 0] := by
  obtain ⟨δ, hδ, hsmall, ε, hε, ζ, hζ0, hsol, hnorm, hfa1, hfa2, hw1, hw2, hw3⟩ := ab_scaled hm
  have hω := om_pos hm
  have hpi := Real.pi_pos
  -- the five times
  have o1 : 3 * Real.pi / (4 * om m) < 5 * Real.pi / (4 * om m) := by gcongr; norm_num
  have o2 : 5 * Real.pi / (4 * om m) < 7 * Real.pi / (4 * om m) := by gcongr; norm_num
  have o3 : 7 * Real.pi / (4 * om m) < 9 * Real.pi / (4 * om m) := by gcongr; norm_num
  have o0 : 0 < 3 * Real.pi / (4 * om m) := by positivity
  set a₁ := 3 * Real.pi / (4 * om m) with ha₁
  set b₁ := 5 * Real.pi / (4 * om m) with hb₁
  set a₂ := 7 * Real.pi / (4 * om m) with ha₂
  set b₂ := 9 * Real.pi / (4 * om m) with hb₂
  have hI : ∀ t ∈ Icc a₁ b₂, t ∈ Ioo (-ε) (b₂ + ε) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI0 : (0 : ℝ) ∈ Ioo (-ε) (b₂ + ε) := ⟨by linarith, by linarith⟩
  have hT0 : ∀ t ∈ Icc a₁ b₂, t ∈ Icc 0 b₂ := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  -- the unscaled solution
  have hdz : ∀ t ∈ Ioo (-ε) (b₂ + ε), HasDerivAt (fun s => unscale δ (ζ s)) (jf m (unscale δ (ζ t))) t := by
    intro t ht
    rw [jf_unscale m hδ]
    exact hasDerivAt_unscale (hsol t ht).1
  have hfree : ∀ t ∈ Ioo (-ε) (b₂ + ε), JFree m (unscale δ (ζ t)) := fun t ht =>
    JFree_unscale hδ (hsol t ht).2
  have huZ : ∀ t ∈ Ioo (-ε) (b₂ + ε), (ζ t).1 ≠ 0 ∧ (ζ t).2.2.1 ≠ 0 := fun t ht =>
    ⟨(hsol t ht).2.1, (hsol t ht).2.2.1⟩
  have hnn : ∀ t ∈ Ioo (-ε) (b₂ + ε),
      0 < ‖(unscale δ (ζ t)).2.2.1‖ * ‖(unscale δ (ζ t)).1‖ := by
    intro t ht
    obtain ⟨h1, h2⟩ := huZ t ht
    refine mul_pos (norm_pos_iff.2 ?_) (norm_pos_iff.2 h1)
    exact smul_ne_zero (inv_ne_zero hδ.ne') h2
  have hcr : ∀ t, cr (unscale δ (ζ t)).2.2.1 (unscale δ (ζ t)).1 =
      ‖(unscale δ (ζ t)).2.2.1‖ * ‖(unscale δ (ζ t)).1‖ * fA (ζ t) := by
    intro t; rw [cr_eq_fA, fA_unscale hδ]
  have hdt : ∀ t, dt (unscale δ (ζ t)).2.2.1 (unscale δ (ζ t)).1 =
      ‖(unscale δ (ζ t)).2.2.1‖ * ‖(unscale δ (ζ t)).1‖ * gA (ζ t) := by
    intro t; rw [dt_eq_gA, gA_unscale hδ]
  have hR : ∀ t ∈ Icc a₁ b₂, ‖(ζ t).1‖ < ‖(unscale δ (ζ t)).2.2.1‖ := by
    intro t ht
    have h := hnorm t (hT0 t ht)
    have : ‖(unscale δ (ζ t)).2.2.1‖ = δ⁻¹ * ‖(ζ t).2.2.1‖ := norm_inv_smul hδ _
    rw [this]
    rw [inv_mul_eq_div, lt_div_iff₀ hδ]
    linarith
  have hnu : ∀ t ∈ Icc a₁ b₂, 0 < ‖(unscale δ (ζ t)).1‖ := fun t ht =>
    norm_pos_iff.2 (huZ t (hI t ht)).1
  -- zeros of fA
  obtain ⟨t₁, t₂, ht1a, ht1b, ht2a, ht2b, hz, hd1, hd2⟩ := two_zeros (f := fun t => fA (ζ t))
    (f' := fun t => fdot (ζ t)) o1 o2 o3
    (by
      intro t ht
      have ht' := hI t ht
      exact hasDerivAt_fA (hsol t ht').1 rfl rfl (huZ t ht').1 (huZ t ht').2)
    (fun t ht => (hw1 t ht).2) (fun t ht => (hw3 t ht).2) hfa1
    (fun t ht => hw2 t ht) hfa2
  have hmem1 : t₁ ∈ Icc a₁ b₁ := ⟨ht1a.le, ht1b.le⟩
  have hmem2 : t₂ ∈ Icc a₂ b₂ := ⟨ht2a.le, ht2b.le⟩
  have hin1 : t₁ ∈ Icc a₁ b₂ := ⟨ht1a.le, by linarith⟩
  have hin2 : t₂ ∈ Icc a₁ b₂ := ⟨by linarith, ht2b.le⟩
  have hf1 : fA (ζ t₁) = 0 := (hz t₁ hin1).2 (Or.inl rfl)
  have hf2 : fA (ζ t₂) = 0 := (hz t₂ hin2).2 (Or.inr rfl)
  refine wordRealizable_of_jac hm (a := -ε) (b := b₂ + ε) (ζ := fun s => unscale δ (ζ s))
    hdz hfree (t₁ := 0) hI0 ?_ ?_ ![1, 0] (lo := a₁) (hi := b₂) (by linarith)
    (fun t ht => hI t ht) ?_ ?_ ![t₁, t₂] ?_ ?_ ?_ ?_ ?_
  · rw [hζ0]; exact Jang_datAB hm hδ
  · rw [hζ0]; exact energyJ_datAB hm hδ hsmall
  · show cr (unscale δ (ζ a₁)).2.2.1 (unscale δ (ζ a₁)).1 ≠ 0
    rw [hcr]
    exact mul_ne_zero (hnn a₁ (hI a₁ ⟨le_rfl, by linarith⟩)).ne' hfa1.ne'
  · show cr (unscale δ (ζ b₂)).2.2.1 (unscale δ (ζ b₂)).1 ≠ 0
    rw [hcr]
    exact mul_ne_zero (hnn b₂ (hI b₂ ⟨by linarith, le_rfl⟩)).ne' hfa2.ne'
  · -- strict monotonicity
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · show t₁ < t₂
      linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro i
    fin_cases i
    · show a₁ < t₁ ∧ t₁ < b₂
      exact ⟨ht1a, by linarith⟩
    · show a₁ < t₂ ∧ t₂ < b₂
      exact ⟨by linarith, ht2b⟩
  · intro t ht
    show cr (unscale δ (ζ t)).2.2.1 (unscale δ (ζ t)).1 = 0 ↔ _
    rw [hcr]
    have hne := (hnn t (hI t ht)).ne'
    rw [mul_eq_zero, or_iff_right hne, hz t ht]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro i
    fin_cases i
    · show Middle (jq m (unscale δ (ζ t₁))) 1
      refine middle_one_jq hm (hfree t₁ (hI t₁ hin1)) ?_ ?_ ?_
      · rw [hcr, hf1, mul_zero]
      · rw [hdt]
        exact mul_neg_of_pos_of_neg (hnn t₁ (hI t₁ hin1)) (hw1 t₁ hmem1).1
      · calc al m * ‖(unscale δ (ζ t₁)).1‖ < 1 * ‖(unscale δ (ζ t₁)).1‖ :=
            mul_lt_mul_of_pos_right (al_lt_one hm) (hnu t₁ hin1)
          _ < _ := by rw [one_mul]; exact hR t₁ hin1
    · show Middle (jq m (unscale δ (ζ t₂))) 0
      refine middle_zero_jq hm (hfree t₂ (hI t₂ hin2)) ?_ ?_ ?_
      · rw [hcr, hf2, mul_zero]
      · rw [hdt]
        exact mul_pos (hnn t₂ (hI t₂ hin2)) (hw3 t₂ hmem2).1
      · calc be m * ‖(unscale δ (ζ t₂)).1‖ < 1 * ‖(unscale δ (ζ t₂)).1‖ :=
            mul_lt_mul_of_pos_right (be_lt_one hm) (hnu t₂ hin2)
          _ < _ := by rw [one_mul]; exact hR t₂ hin2
  · intro i
    have key : ∀ t ∈ Icc a₁ b₂, fA (ζ t) = 0 → fdot (ζ t) ≠ 0 →
        ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => cr (unscale δ (ζ t)).2.2.1 (unscale δ (ζ t)).1) d t := by
      intro t ht hf hfd
      have hd := hasDerivAt_area (ζ := fun s => unscale δ (ζ s))
        (ζ' := jf m (unscale δ (ζ t))) (hdz t (hI t ht)) rfl rfl
      have hc : cr (unscale δ (ζ t)).2.2.1 (unscale δ (ζ t)).1 = 0 := by
        rw [hcr, hf, mul_zero]
      have hu' : (unscale δ (ζ t)).1 ≠ 0 := (huZ t (hI t ht)).1
      have hY' : (unscale δ (ζ t)).2.2.1 ≠ 0 := smul_ne_zero (inv_ne_zero hδ.ne') (huZ t (hI t ht)).2
      refine ⟨‖(unscale δ (ζ t)).2.2.1‖ * ‖(unscale δ (ζ t)).1‖ * fdot (ζ t), ?_, ?_⟩
      · exact mul_ne_zero (hnn t (hI t ht)).ne' hfd
      · have := area_rate_at_zero hu' hY' hc
        rw [fdot_unscale hδ] at this
        exact this ▸ hd
    fin_cases i
    · exact key t₁ hin1 hf1 hd1.ne
    · exact key t₂ hin2 hf2 hd2.ne'

end ACS4.Two
