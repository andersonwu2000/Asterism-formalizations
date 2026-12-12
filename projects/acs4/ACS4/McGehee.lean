import ACS4.HelioField
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Exact identities along solutions of the heliocentric field (McGehee-type quantities)

State `(u, du, v, dv)`.  Angular momenta of the two relative orbits, radial rates, Kepler
energies, the anti-alignment angle, and the exact derivative identities along any solution of
`helioField a c ε`, together with the relative-variable form of the total angular momentum.
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-- Angular momentum of `u` about body 1. -/
def ell1 (s : HState) : ℝ := (star s.1 * s.2.1).im
/-- Angular momentum of `v` about body 1. -/
def ell2 (s : HState) : ℝ := (star s.2.2.1 * s.2.2.2).im
/-- Radial velocity of `u`. -/
def rad1 (s : HState) : ℝ := (star s.1 * s.2.1).re / ‖s.1‖
/-- Radial velocity of `v`. -/
def rad2 (s : HState) : ℝ := (star s.2.2.1 * s.2.2.2).re / ‖s.2.2.1‖
/-- Kepler energy of the first relative orbit. -/
def eKep1 (a ε : ℝ) (s : HState) : ℝ := ‖s.2.1‖ ^ 2 / 2 - (1 + ε * a) / ‖s.1‖
/-- Kepler energy of the second relative orbit. -/
def eKep2 (c ε : ℝ) (s : HState) : ℝ := ‖s.2.2.2‖ ^ 2 / 2 - (1 + ε * c) / ‖s.2.2.1‖
/-- Angle departure from anti-alignment of `u` and `v`. -/
def antiAngle (s : HState) : ℝ := Complex.arg (-(star s.1 * s.2.2.1))

/-! ### Calculus helpers -/

theorem hasDerivAt_fst' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E × F} {g' : E × F} {t : ℝ}
    (h : HasDerivAt g g' t) : HasDerivAt (fun s => (g s).1) g'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := F) (p := g t)).comp_hasDerivAt t h

theorem hasDerivAt_snd' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E × F} {g' : E × F} {t : ℝ}
    (h : HasDerivAt g g' t) : HasDerivAt (fun s => (g s).2) g'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := F) (p := g t)).comp_hasDerivAt t h

theorem hstate_comp {ζ : ℝ → HState} {t : ℝ} {f' : HState} (h : HasDerivAt ζ f' t) :
    HasDerivAt (fun s => (ζ s).1) f'.1 t ∧
    HasDerivAt (fun s => (ζ s).2.1) f'.2.1 t ∧
    HasDerivAt (fun s => (ζ s).2.2.1) f'.2.2.1 t ∧
    HasDerivAt (fun s => (ζ s).2.2.2) f'.2.2.2 t := by
  have h2 := hasDerivAt_snd' h
  have h22 := hasDerivAt_snd' h2
  exact ⟨hasDerivAt_fst' h, hasDerivAt_fst' h2, hasDerivAt_fst' h22, hasDerivAt_snd' h22⟩

theorem helio_comp {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) :
    HasDerivAt (fun s => (ζ s).1) (ζ t).2.1 t ∧
    HasDerivAt (fun s => (ζ s).2.1) (helioField a c ε (ζ t)).2.1 t ∧
    HasDerivAt (fun s => (ζ s).2.2.1) (ζ t).2.2.2 t ∧
    HasDerivAt (fun s => (ζ s).2.2.2) (helioField a c ε (ζ t)).2.2.2 t :=
  hstate_comp h

theorem inner_cplx (x y : ℂ) : inner ℝ x y = (star x * y).re := by
  simp [Complex.inner]
  ring

theorem hasDerivAt_norm_cplx {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t)
    (hf : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) ((star (f t) * f').re / ‖f t‖) t := by
  have hn : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hf)
  have h3 := h.norm_sq.sqrt hn
  have e1 : (fun s => Real.sqrt (‖f s‖ ^ 2)) = fun s => ‖f s‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [e1] at h3
  convert h3 using 1
  have hr : Real.sqrt (‖f t‖ ^ 2) = ‖f t‖ := Real.sqrt_sq (norm_nonneg _)
  rw [hr]
  rw [inner_cplx]
  have : ‖f t‖ ≠ 0 := norm_ne_zero_iff.2 hf
  field_simp

theorem hasDerivAt_cross {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (star (f s) * g s).im) ((star f' * g t + star (f t) * g').im) t := by
  have H := (HasDerivAt.star hf).mul hg
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H)

theorem hasDerivAt_dot {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (star (f s) * g s).re) ((star f' * g t + star (f t) * g').re) t := by
  have H := (HasDerivAt.star hf).mul hg
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H)

/-! ### 1. Radial rates -/

theorem hasDerivAt_norm_u {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hu : (ζ t).1 ≠ 0) :
    HasDerivAt (fun s => ‖(ζ s).1‖) (rad1 (ζ t)) t :=
  hasDerivAt_norm_cplx (helio_comp h).1 hu

theorem hasDerivAt_norm_v {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hv : (ζ t).2.2.1 ≠ 0) :
    HasDerivAt (fun s => ‖(ζ s).2.2.1‖) (rad2 (ζ t)) t :=
  hasDerivAt_norm_cplx (helio_comp h).2.2.1 hv

/-! ### 2. Relative torques -/

theorem hasDerivAt_ell1 {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hu : (ζ t).1 ≠ 0) :
    HasDerivAt (ell1 ∘ ζ)
      (ε * c * (star (ζ t).1 * (ζ t).2.2.1).im *
        (‖(ζ t).2.2.1 - (ζ t).1‖⁻¹ ^ 3 - ‖(ζ t).2.2.1‖⁻¹ ^ 3)) t := by
  obtain ⟨h1, h2, -, -⟩ := helio_comp h
  have H := hasDerivAt_cross h1 h2
  refine HasDerivAt.congr_deriv H ?_
  generalize ζ t = s at *
  obtain ⟨u, du, v, dv⟩ := s
  simp only [helioField, kern]
  simp only [mul_add, Complex.add_im, mul_smul_comm, Complex.smul_im, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_im, smul_eq_mul, mul_sub,
    inv_pow]
  ring

theorem hasDerivAt_ell2 {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hv : (ζ t).2.2.1 ≠ 0) :
    HasDerivAt (ell2 ∘ ζ)
      (-ε * a * (star (ζ t).1 * (ζ t).2.2.1).im *
        (‖(ζ t).1 - (ζ t).2.2.1‖⁻¹ ^ 3 - ‖(ζ t).1‖⁻¹ ^ 3)) t := by
  obtain ⟨-, -, h3, h4⟩ := helio_comp h
  have H := hasDerivAt_cross h3 h4
  refine HasDerivAt.congr_deriv H ?_
  generalize ζ t = s at *
  obtain ⟨u, du, v, dv⟩ := s
  simp only [helioField, kern]
  simp only [mul_add, Complex.add_im, mul_smul_comm, Complex.smul_im, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_im, smul_eq_mul, mul_sub,
    inv_pow]
  ring

/-! ### 3. Angle rate -/

theorem hasDerivAt_antiAngle {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hu : (ζ t).1 ≠ 0)
    (hv : (ζ t).2.2.1 ≠ 0)
    (hw : -(star (ζ t).1 * (ζ t).2.2.1) ∈ Complex.slitPlane) :
    HasDerivAt (antiAngle ∘ ζ)
      (ell2 (ζ t) / ‖(ζ t).2.2.1‖ ^ 2 - ell1 (ζ t) / ‖(ζ t).1‖ ^ 2) t := by
  obtain ⟨h1, -, h3, -⟩ := helio_comp h
  have H : HasDerivAt (fun s => -(star (ζ s).1 * (ζ s).2.2.1))
      (-(star (ζ t).2.1 * (ζ t).2.2.1 + star (ζ t).1 * (ζ t).2.2.2)) t :=
    ((HasDerivAt.star h1).mul h3).neg
  have L := H.clog_real hw
  have I := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t L
  have e : (antiAngle ∘ ζ) =
      (Complex.imCLM ∘ fun s => Complex.log (-(star (ζ s).1 * (ζ s).2.2.1))) := by
    funext s; simp [antiAngle, Complex.log_im]
  rw [e]
  refine HasDerivAt.congr_deriv I ?_
  generalize ζ t = s at *
  obtain ⟨u, du, v, dv⟩ := s
  simp only [ell1, ell2] at *
  have hA : u.re * u.re + u.im * u.im ≠ 0 := by
    intro h0; apply hu; apply Complex.ext <;> simp <;> nlinarith [mul_self_nonneg u.re,
      mul_self_nonneg u.im]
  have hB : v.re * v.re + v.im * v.im ≠ 0 := by
    intro h0; apply hv; apply Complex.ext <;> simp <;> nlinarith [mul_self_nonneg v.re,
      mul_self_nonneg v.im]
  have hn : Complex.normSq (-(star u * v)) =
      (u.re * u.re + u.im * u.im) * (v.re * v.re + v.im * v.im) := by
    simp [Complex.normSq_apply]; ring
  simp only [Complex.imCLM_apply]
  rw [Complex.div_im, hn]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  generalize hAd : u.re * u.re + u.im * u.im = A at *
  generalize hBd : v.re * v.re + v.im * v.im = B at *
  simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp
  rw [← hAd, ← hBd]
  ring

/-! ### 4. Tidal work -/

theorem hasDerivAt_eKep1 {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hu : (ζ t).1 ≠ 0) :
    HasDerivAt (eKep1 a ε ∘ ζ)
      (ε * c * (star (ζ t).2.1 *
        (kern ((ζ t).2.2.1 - (ζ t).1) - kern (ζ t).2.2.1)).re) t := by
  obtain ⟨h1, h2, -, -⟩ := helio_comp h
  have hr := hasDerivAt_norm_cplx h1 hu
  have hi := hr.inv (norm_ne_zero_iff.2 hu)
  have hk := (h2.norm_sq.div_const 2).sub (hi.const_mul (1 + ε * a))
  have e : (eKep1 a ε ∘ ζ) = fun s => ‖(ζ s).2.1‖ ^ 2 / 2 - (1 + ε * a) * (‖(ζ s).1‖)⁻¹ := by
    funext s; simp [eKep1, Function.comp, div_eq_mul_inv]
  rw [e]
  convert hk using 1
  have hn : ‖(ζ t).1‖ ≠ 0 := norm_ne_zero_iff.2 hu
  generalize ζ t = s at *
  obtain ⟨u, du, v, dv⟩ := s
  simp only [helioField, kern]
  simp only [inner_cplx]
  simp only [mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re, smul_eq_mul, mul_sub,
    Complex.sub_re]
  have e2 : (star u * du).re = (star du * u).re := by
    simp [Complex.mul_re]; ring
  rw [e2]
  ring

theorem hasDerivAt_eKep2 {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hv : (ζ t).2.2.1 ≠ 0) :
    HasDerivAt (eKep2 c ε ∘ ζ)
      (ε * a * (star (ζ t).2.2.2 *
        (kern ((ζ t).1 - (ζ t).2.2.1) - kern (ζ t).1)).re) t := by
  obtain ⟨-, -, h3, h4⟩ := helio_comp h
  have hr := hasDerivAt_norm_cplx h3 hv
  have hi := hr.inv (norm_ne_zero_iff.2 hv)
  have hk := (h4.norm_sq.div_const 2).sub (hi.const_mul (1 + ε * c))
  have e : (eKep2 c ε ∘ ζ) =
      fun s => ‖(ζ s).2.2.2‖ ^ 2 / 2 - (1 + ε * c) * (‖(ζ s).2.2.1‖)⁻¹ := by
    funext s; simp [eKep2, Function.comp, div_eq_mul_inv]
  rw [e]
  convert hk using 1
  have hn : ‖(ζ t).2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hv
  generalize ζ t = s at *
  obtain ⟨u, du, v, dv⟩ := s
  simp only [helioField, kern]
  simp only [inner_cplx]
  simp only [mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re, smul_eq_mul, mul_sub,
    Complex.sub_re]
  have e2 : (star v * dv).re = (star dv * v).re := by
    simp [Complex.mul_re]; ring
  rw [e2]
  ring

/-! ### 5. Angular momentum in relative variables -/

theorem angularMomentum_dominant_rel {a c ε : ℝ} (o : Orbit (dominantMass a c ε)) {t : ℝ}
    (ht : t ∈ o.domain) :
    angularMomentum (dominantMass a c ε) (o.q t) (o.v t) =
      ε * a * ell1 (relState o t) + ε * c * ell2 (relState o t) -
        (ε ^ 2 / (1 + ε * (a + c))) *
          (star (a • (relState o t).1 + c • (relState o t).2.2.1) *
            (a • (relState o t).2.1 + c • (relState o t).2.2.2)).im := by
  have hc := o.centered t ht
  have hm := o.zeroMomentum t ht
  simp only [Fin.sum_univ_three, dominantMass, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul] at hc hm
  have hq1 : o.q t 1 = -((ε * a) • o.q t 0) - (ε * c) • o.q t 2 := by
    linear_combination (norm := module) hc
  have hv1 : o.v t 1 = -((ε * a) • o.v t 0) - (ε * c) • o.v t 2 := by
    linear_combination (norm := module) hm
  unfold angularMomentum ell1 ell2 relState
  simp only [Fin.sum_univ_three, dominantMass, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  generalize o.q t 0 = q0 at *
  generalize o.q t 2 = q2 at *
  generalize o.v t 0 = v0 at *
  generalize o.v t 2 = v2 at *
  generalize o.q t 1 = q1 at *
  generalize o.v t 1 = v1 at *
  subst hq1 hv1
  have hP : a • (q0 - (-((ε * a) • q0) - (ε * c) • q2)) +
      c • (q2 - (-((ε * a) • q0) - (ε * c) • q2)) =
      (1 + ε * (a + c)) • (a • q0 + c • q2) := by module
  have hQ : a • (v0 - (-((ε * a) • v0) - (ε * c) • v2)) +
      c • (v2 - (-((ε * a) • v0) - (ε * c) • v2)) =
      (1 + ε * (a + c)) • (a • v0 + c • v2) := by module
  rw [hP, hQ]
  have hX : ∀ (M : ℝ) (p r : ℂ), (star (M • p) * (M • r)).im = M ^ 2 * (star p * r).im := by
    intro M p r
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hX]
  have hM : ε ^ 2 / (1 + ε * (a + c)) * ((1 + ε * (a + c)) ^ 2 * (star (a • q0 + c • q2) *
      (a • v0 + c • v2)).im) =
      ε ^ 2 * (1 + ε * (a + c)) * (star (a • q0 + c • q2) * (a • v0 + c • v2)).im := by
    rcases eq_or_ne (1 + ε * (a + c)) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [hM]
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- With zero angular momentum: `ε (a ℓ₁ + c ℓ₂) = ε²/M · Im(conj(a u + c v)(a u' + c v'))`. -/
theorem orbit_ell_balance {a c ε : ℝ} (o : Orbit (dominantMass a c ε)) {t : ℝ}
    (ht : t ∈ o.domain) :
    ε * (a * ell1 (relState o t) + c * ell2 (relState o t)) =
      (ε ^ 2 / (1 + ε * (a + c))) *
        (star (a • (relState o t).1 + c • (relState o t).2.2.1) *
          (a • (relState o t).2.1 + c • (relState o t).2.2.2)).im := by
  have h := angularMomentum_dominant_rel o ht
  rw [o.zeroAngular t ht] at h
  linarith

/-- Same, divided by `ε ≠ 0`: `a ℓ₁ + c ℓ₂ = ε/M · Im(...)`. -/
theorem orbit_ell_balance' {a c ε : ℝ} (hε : ε ≠ 0) (o : Orbit (dominantMass a c ε)) {t : ℝ}
    (ht : t ∈ o.domain) :
    a * ell1 (relState o t) + c * ell2 (relState o t) =
      (ε / (1 + ε * (a + c))) *
        (star (a • (relState o t).1 + c • (relState o t).2.2.1) *
          (a • (relState o t).2.1 + c • (relState o t).2.2.2)).im := by
  have h := orbit_ell_balance o ht
  apply mul_left_cancel₀ hε
  rw [h]
  ring

end ACS4
