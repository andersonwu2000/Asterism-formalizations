import ACS4.HelioField
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
namespace ACS4
open Filter Topology Set

/-- Polar form of `conj u * v` along two curves, from the angular-rate identity. -/
theorem kpe_polar (u v u' v' : ℝ → ℂ) (Θ Θ' : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hu0 : ∀ t, u t ≠ 0) (hv0 : ∀ t, v t ≠ 0)
    (hΘ : ∀ t, HasDerivAt Θ (Θ' t) t)
    (hΘ' : ∀ t, Θ' t * (‖u t‖^2 * ‖v t‖^2) =
      -(star (u t) * u' t).im * ‖v t‖^2 + (star (v t) * v' t).im * ‖u t‖^2)
    (h0 : star (u 0) * v 0 =
      ((‖star (u 0) * v 0‖ : ℝ) : ℂ) * Complex.exp ((Θ 0 : ℝ) * Complex.I)) :
    ∀ t, star (u t) * v t =
      ((‖star (u t) * v t‖ : ℝ) : ℂ) * Complex.exp ((Θ t : ℝ) * Complex.I) := by
  set w : ℝ → ℂ := fun t => star (u t) * v t with hwdef
  set w' : ℝ → ℂ := fun t => star (u' t) * v t + star (u t) * v' t with hw'def
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t =>
    (HasDerivAt.star (hu t)).mul (hv t)
  have hwne : ∀ t, w t ≠ 0 := fun t => mul_ne_zero (star_ne_zero.mpr (hu0 t)) (hv0 t)
  have hnw : ∀ t, 0 < ‖w t‖ := fun t => norm_pos_iff.mpr (hwne t)
  have hNn : ∀ t, ‖w t‖^2 = (w t).re * (w t).re + (w t).im * (w t).im := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  set R : ℝ → ℝ := fun t => (w t).re * (w' t).re + (w t).im * (w' t).im with hR
  set I' : ℝ → ℝ := fun t => (w t).re * (w' t).im - (w t).im * (w' t).re with hI'
  have hN : ∀ t, HasDerivAt (fun t => ‖w t‖^2) (2 * R t) t := by
    intro t
    have := (hw t).norm_sq
    convert this using 1
    simp [Complex.inner, hR]
    ring
  have hs : ∀ t, HasDerivAt (fun t => Real.sqrt (‖w t‖^2)) (2 * R t / (2 * Real.sqrt (‖w t‖^2))) t :=
    fun t => (hN t).sqrt (pow_ne_zero 2 (hnw t).ne')
  have hsq : ∀ t, Real.sqrt (‖w t‖^2) = ‖w t‖ := fun t => Real.sqrt_sq (norm_nonneg _)
  -- angular rate identity
  have hIr : ∀ t, I' t = Θ' t * ‖w t‖^2 := by
    intro t
    have h1 := hΘ' t
    have hnu : ‖w t‖^2 = ‖u t‖^2 * ‖v t‖^2 := by
      simp only [hwdef, norm_mul, norm_star]; ring
    rw [hnu, h1]
    simp only [hI', hwdef, hw'def, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  set e : ℝ → ℂ := fun t => Complex.exp (-(Θ t : ℂ) * Complex.I) with hedef
  have he : ∀ t, HasDerivAt e (e t * (-(Θ' t : ℂ) * Complex.I)) t := fun t =>
    ((hΘ t).ofReal_comp.neg.mul_const Complex.I).cexp
  have hψ : ∀ t, HasDerivAt (fun t => w t * e t) (w' t * e t + w t * (e t * (-(Θ' t : ℂ) * Complex.I))) t :=
    fun t => (hw t).mul (he t)
  set s : ℝ → ℝ := fun t => Real.sqrt (‖w t‖^2) with hsdef
  have hsne : ∀ t, s t ≠ 0 := fun t => by simp only [hsdef, hsq]; exact (hnw t).ne'
  have hφ : ∀ t, HasDerivAt (fun t => (s t)⁻¹ • (w t * e t)) 0 t := by
    intro t
    have h1 := ((hs t).inv (hsne t)).smul (hψ t)
    convert h1 using 1
    have hsq2 : s t * s t = (w t).re * (w t).re + (w t).im * (w t).im := by
      simp only [hsdef]; rw [← hNn]; exact Real.mul_self_sqrt (by positivity)
    have hsn : (s t : ℝ) ≠ 0 := hsne t
    have hI2 : (w t).re * (w' t).im - (w t).im * (w' t).re =
        Θ' t * ((w t).re * (w t).re + (w t).im * (w t).im) := by
      have := hIr t
      rw [hNn] at this
      simpa [hI'] using this
    have key : (w' t - (Θ' t : ℂ) * Complex.I * w t) * ((s t : ℝ) : ℂ)^2 = (R t : ℂ) * w t := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, pow_two,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hR]
        linear_combination ((w' t).re + Θ' t * (w t).im) * hsq2 - (w t).im * hI2
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, pow_two,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hR]
        linear_combination ((w' t).im - Θ' t * (w t).re) * hsq2 + (w t).re * hI2
    have hsd : √(‖w t‖ ^ 2) = s t := rfl
    rw [hsd]
    have hs0 : ((s t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsn
    have eq1 : s⁻¹ t • (w' t * e t + w t * (e t * (-(Θ' t : ℂ) * Complex.I))) +
        (-(2 * R t / (2 * s t)) / s t ^ 2) • (w t * e t) =
        (e t / ((s t : ℝ) : ℂ)^3) *
          ((w' t - (Θ' t : ℂ) * Complex.I * w t) * ((s t : ℝ) : ℂ)^2 - (R t : ℂ) * w t) := by
      simp only [Complex.real_smul, Pi.inv_apply]
      push_cast
      field_simp
      ring
    rw [key, sub_self, mul_zero] at eq1
    exact eq1.symm
  have hconst : ∀ t, (s t)⁻¹ • (w t * e t) = (s 0)⁻¹ • (w 0 * e 0) := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt) (fun t => (hφ t).deriv) t 0
  have hs0' : ∀ t, s t = ‖w t‖ := fun t => hsq t
  have hφ0 : (s 0)⁻¹ • (w 0 * e 0) = 1 := by
    have hn0 : (‖w 0‖ : ℝ) ≠ 0 := (hnw 0).ne'
    have hexp : Complex.exp ((Θ 0 : ℝ) * Complex.I) * e 0 = 1 := by
      simp only [hedef]
      rw [← Complex.exp_add]; simp
    have h0' : w 0 = ((‖w 0‖ : ℝ) : ℂ) * Complex.exp ((Θ 0 : ℝ) * Complex.I) := h0
    have h2 : w 0 * e 0 = (‖w 0‖ : ℂ) := by
      conv_lhs => rw [h0']
      rw [mul_assoc, hexp, mul_one]
    rw [hs0', Complex.real_smul, h2]
    have : (‖w 0‖ : ℂ) ≠ 0 := by exact_mod_cast hn0
    push_cast
    field_simp
  intro t
  have h1 := hconst t
  rw [hφ0, hs0'] at h1
  have hn : (‖w t‖ : ℂ) ≠ 0 := by exact_mod_cast (hnw t).ne'
  rw [Complex.real_smul] at h1
  have h2 : w t * e t = (‖w t‖ : ℂ) := by
    push_cast at h1
    field_simp at h1
    exact h1
  have hexp : e t * Complex.exp ((Θ t : ℝ) * Complex.I) = 1 := by
    simp only [hedef]
    rw [← Complex.exp_add]; simp
  calc w t = w t * (e t * Complex.exp ((Θ t : ℝ) * Complex.I)) := by rw [hexp, mul_one]
    _ = (w t * e t) * Complex.exp ((Θ t : ℝ) * Complex.I) := by ring
    _ = _ := by rw [h2]

/-- Bounded orbit: the travelled angle is unbounded. -/
theorem kpe_reach_ell (G : ℝ → ℝ) (X : ℝ → ℂ) (ℓ R : ℝ) (hℓ : ℓ ≠ 0)
    (hG : ∀ t, HasDerivAt G (|ℓ| / ‖X t‖^2) t) (hX : ∀ t, X t ≠ 0)
    (hb : ∀ t, ‖X t‖ ≤ R) (G0 : G 0 = 0) : ∀ θ : ℝ, ∃ t > (0:ℝ), θ < G t := by
  have hn : ∀ t, 0 < ‖X t‖ := fun t => norm_pos_iff.mpr (hX t)
  have hR : 0 < R := lt_of_lt_of_le (hn 0) (hb 0)
  have hℓ' : 0 < |ℓ| := abs_pos.mpr hℓ
  set c : ℝ := |ℓ| / R^2 with hc
  have hcpos : 0 < c := by positivity
  have hd : ∀ t, HasDerivAt (fun t => G t - c * t) (|ℓ| / ‖X t‖^2 - c) t := fun t => by
    have := (hG t).sub ((hasDerivAt_id' t).const_mul c)
    rwa [mul_one] at this
  have hmono : Monotone (fun t => G t - c * t) := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv, sub_nonneg, hc]
    apply div_le_div_of_nonneg_left hℓ'.le (by have := hn t; positivity)
    exact pow_le_pow_left₀ (hn t).le (hb t) 2
  intro θ
  refine ⟨max θ 0 / c + 1, by positivity, ?_⟩
  have h1 := hmono (show (0:ℝ) ≤ max θ 0 / c + 1 by positivity)
  simp only [G0, mul_zero, sub_zero] at h1
  have h2 : c * (max θ 0 / c + 1) = max θ 0 + c := by field_simp
  have := le_max_left θ 0
  nlinarith

theorem kpe_strictMono (G f : ℝ → ℝ) (hG : ∀ t, HasDerivAt G (f t) t) (hf : ∀ t, 0 < f t) :
    StrictMono G :=
  strictMono_of_deriv_pos fun t => by rw [(hG t).deriv]; exact hf t

/-- One unit Kepler body with its travelled angle, and the reach of the angle. -/
theorem kpe_body (X₀ V₀ : ℂ) (hX : X₀ ≠ 0) (hℓ : (star X₀ * V₀).im ≠ 0) :
    ∃ (X V : ℝ → ℂ) (G : ℝ → ℝ), X 0 = X₀ ∧ V 0 = V₀ ∧ G 0 = 0 ∧
      (∀ t, X t ≠ 0 ∧ HasDerivAt X (V t) t ∧ HasDerivAt V (-(1/‖X t‖^3) • X t) t ∧
        (star (X t) * V t).im = (star X₀ * V₀).im ∧
        HasDerivAt G (|(star X₀ * V₀).im| / ‖X t‖^2) t) ∧
      ((‖V₀‖^2/2 - 1/‖X₀‖ < 0 ∨ (‖V₀‖^2/2 - 1/‖X₀‖ = 0 ∧ (star X₀ * V₀).re ≤ 0)) →
        ∀ θ : ℝ, θ < Real.pi → ∃ t > (0:ℝ), θ < G t) := by
  obtain ⟨X, V, G, h0, h1, hG0, h, hb, hpar⟩ := kepler_reference_full 1 one_pos X₀ V₀ hX hℓ
  refine ⟨X, V, G, h0, h1, hG0, fun t => ⟨(h t).1, (h t).2.1, (h t).2.2.1, (h t).2.2.2.1,
    (h t).2.2.2.2.2⟩, ?_⟩
  rintro (hE | ⟨hE, hre⟩) θ hθ
  · exact kpe_reach_ell G X _ _ hℓ (fun t => (h t).2.2.2.2.2) (fun t => (h t).1) (hb hE) hG0 θ
  · exact hpar hE hre θ hθ

theorem kepler_pair_cone_entry (a c x₀ y₀ A B p σ₀ : ℝ) (hx : 0 < x₀) (hy : 0 < y₀)
    (hp : 0 < p) (hσ : 0 < σ₀)
    (hgood : ‖(A : ℂ) + p * Complex.I‖^2/2 - 1/x₀ < 0 ∨
             ‖(B : ℂ) + σ₀ * p * Complex.I‖^2/2 - 1/y₀ < 0 ∨
             (‖(A : ℂ) + p * Complex.I‖^2/2 - 1/x₀ = 0 ∧ 0 ≤ A) ∨
             (‖(B : ℂ) + σ₀ * p * Complex.I‖^2/2 - 1/y₀ = 0 ∧ B ≤ 0)) :
    ∃ γ : ℝ → HState,
      γ 0 = (-(x₀ : ℂ), (A : ℂ) + p * Complex.I, (y₀ : ℂ), (B : ℂ) + σ₀ * p * Complex.I) ∧
      (∀ t, HasDerivAt γ (helioField a c 0 (γ t)) t) ∧
      ∃ T > (0 : ℝ), ∃ η > (0 : ℝ),
        (∀ t ∈ Set.Ioo (-η) (T+η), HelioFree (γ t)) ∧
        (∀ t ∈ Set.Ioc 0 T, (star (γ t).1 * (γ t).2.2.1).im < 0) ∧
        0 < (star (γ T).1 * (γ T).2.2.1).re ∧
        -(star (γ T).1 * (γ T).2.2.1).im <
          Real.tan (Real.pi/24) * (star (γ T).1 * (γ T).2.2.1).re := by
  have hx0 : (-(x₀:ℂ)) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hx.ne')
  have hy0 : ((y₀:ℂ)) ≠ 0 := by exact_mod_cast hy.ne'
  have hlu : (star (-(x₀:ℂ)) * ((A:ℂ) + p * Complex.I)).im = -(x₀*p) := by
    simp [Complex.mul_im]
  have hru : (star (-(x₀:ℂ)) * ((A:ℂ) + p * Complex.I)).re = -(x₀*A) := by
    simp [Complex.mul_re]
  have hlv : (star (y₀:ℂ) * ((B:ℂ) + σ₀ * p * Complex.I)).im = y₀*(σ₀*p) := by
    simp [Complex.mul_im]
  have hrv : (star (y₀:ℂ) * ((B:ℂ) + σ₀ * p * Complex.I)).re = y₀*B := by
    simp [Complex.mul_re]
  have hnx : ‖-(x₀:ℂ)‖ = x₀ := by simp [abs_of_pos hx]
  have hny : ‖(y₀:ℂ)‖ = y₀ := by simp [abs_of_pos hy]
  have hlu0 : (star (-(x₀:ℂ)) * ((A:ℂ) + p * Complex.I)).im ≠ 0 := by
    rw [hlu]; have := mul_pos hx hp; linarith
  have hlv0 : (star (y₀:ℂ) * ((B:ℂ) + σ₀ * p * Complex.I)).im ≠ 0 := by
    rw [hlv]; have := mul_pos hy (mul_pos hσ hp); exact this.ne'
  obtain ⟨u, u', Gu, hu0, hu0', hGu0, hu, hreachu⟩ := kpe_body _ _ hx0 hlu0
  obtain ⟨v, v', Gv, hv0, hv0', hGv0, hv, hreachv⟩ := kpe_body _ _ hy0 hlv0
  have hGu : ∀ t, HasDerivAt Gu (x₀*p / ‖u t‖^2) t := fun t => by
    have := (hu t).2.2.2.2
    rwa [hlu, abs_neg, abs_of_pos (mul_pos hx hp)] at this
  have hGv : ∀ t, HasDerivAt Gv (y₀*(σ₀*p) / ‖v t‖^2) t := fun t => by
    have := (hv t).2.2.2.2
    rwa [hlv, abs_of_pos (mul_pos hy (mul_pos hσ hp))] at this
  have hune : ∀ t, 0 < ‖u t‖ := fun t => norm_pos_iff.mpr (hu t).1
  have hvne : ∀ t, 0 < ‖v t‖ := fun t => norm_pos_iff.mpr (hv t).1
  have hGum := kpe_strictMono Gu _ hGu (fun t => by have := hune t; have := mul_pos hx hp; positivity)
  have hGvm := kpe_strictMono Gv _ hGv (fun t => by
    have := hvne t; have := mul_pos hy (mul_pos hσ hp); positivity)
  set S : ℝ → ℝ := fun t => Gu t + Gv t with hS
  have hSd : ∀ t, HasDerivAt S (x₀*p / ‖u t‖^2 + y₀*(σ₀*p) / ‖v t‖^2) t := fun t => (hGu t).add (hGv t)
  have hSm : StrictMono S := kpe_strictMono S _ hSd (fun t => by
    have := hune t; have := hvne t; have := mul_pos hx hp; have := mul_pos hy (mul_pos hσ hp)
    positivity)
  have hS0 : S 0 = 0 := by simp [hS, hGu0, hGv0]
  have hSc : Continuous S := continuous_iff_continuousAt.mpr fun t => (hSd t).continuousAt
  -- the hit
  have hpi48 : 0 < Real.pi / 48 := by positivity
  obtain ⟨t₁, ht₁, hSt₁⟩ : ∃ t₁ > (0:ℝ), Real.pi - Real.pi/48 < S t₁ := by
    rcases hgood with h | h | h | h
    · obtain ⟨t, ht, hlt⟩ := hreachu (Or.inl (by rw [hnx]; exact h)) (Real.pi - Real.pi/48)
        (by linarith)
      refine ⟨t, ht, ?_⟩
      have := hGvm ht
      simp only [hS]; rw [hGv0] at this; linarith
    · obtain ⟨t, ht, hlt⟩ := hreachv (Or.inl (by rw [hny]; exact h)) (Real.pi - Real.pi/48)
        (by linarith)
      refine ⟨t, ht, ?_⟩
      have := hGum ht
      simp only [hS]; rw [hGu0] at this; linarith
    · obtain ⟨t, ht, hlt⟩ := hreachu (Or.inr ⟨by rw [hnx]; exact h.1, by rw [hru]; nlinarith [h.2]⟩)
        (Real.pi - Real.pi/48) (by linarith)
      refine ⟨t, ht, ?_⟩
      have := hGvm ht
      simp only [hS]; rw [hGv0] at this; linarith
    · obtain ⟨t, ht, hlt⟩ := hreachv (Or.inr ⟨by rw [hny]; exact h.1, by rw [hrv]; nlinarith [h.2]⟩)
        (Real.pi - Real.pi/48) (by linarith)
      refine ⟨t, ht, ?_⟩
      have := hGum ht
      simp only [hS]; rw [hGu0] at this; linarith
  obtain ⟨T, hT, hTS⟩ := intermediate_value_Icc ht₁.le hSc.continuousOn
    (show Real.pi - Real.pi/48 ∈ Icc (S 0) (S t₁) from ⟨by rw [hS0]; linarith, hSt₁.le⟩)
  have hTpos : 0 < T := by
    rcases hT.1.eq_or_lt with h | h
    · rw [← h, hS0] at hTS; linarith
    · exact h
  -- polar form
  set Θ : ℝ → ℝ := fun t => -Real.pi + S t with hΘdef
  have hΘ : ∀ t, HasDerivAt Θ (x₀*p / ‖u t‖^2 + y₀*(σ₀*p) / ‖v t‖^2) t := fun t => by
    exact (hSd t).const_add (-Real.pi)
  have hpolar := kpe_polar u v u' v' Θ _ (fun t => (hu t).2.1) (fun t => (hv t).2.1)
    (fun t => (hu t).1) (fun t => (hv t).1) hΘ
    (fun t => by
      rw [(hu t).2.2.2.1, (hv t).2.2.2.1, hlu, hlv]
      have := hune t; have := hvne t
      field_simp)
    (by
      have hw0 : star (u 0) * v 0 = -((x₀ * y₀ : ℝ) : ℂ) := by
        rw [hu0, hv0]; simp
      rw [hw0]
      have : Θ 0 = -Real.pi := by simp [hΘdef, hS0]
      rw [this]
      have hn : ‖-((x₀ * y₀ : ℝ) : ℂ)‖ = x₀ * y₀ := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hx hy)]
      rw [hn]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      simp)
  have hΘT : Θ T = -(Real.pi/48) := by simp only [hΘdef]; rw [hTS]; ring
  have hΘrange : ∀ t ∈ Ioc 0 T, -Real.pi < Θ t ∧ Θ t ≤ -(Real.pi/48) := by
    intro t ht
    have h1 : S 0 < S t := hSm ht.1
    have h2 : S t ≤ S T := hSm.monotone ht.2
    simp only [hΘdef]; rw [hS0] at h1; constructor <;> linarith
  have hwim : ∀ t, (star (u t) * v t).im = ‖star (u t) * v t‖ * Real.sin (Θ t) := fun t => by
    conv_lhs => rw [hpolar t]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hwre : ∀ t, (star (u t) * v t).re = ‖star (u t) * v t‖ * Real.cos (Θ t) := fun t => by
    conv_lhs => rw [hpolar t]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hwn : ∀ t, 0 < ‖star (u t) * v t‖ := fun t => by
    rw [norm_mul, norm_star]; exact mul_pos (hune t) (hvne t)
  have hneg : ∀ t ∈ Ioc 0 T, (star (u t) * v t).im < 0 := fun t ht => by
    rw [hwim]
    obtain ⟨h1, h2⟩ := hΘrange t ht
    exact mul_neg_of_pos_of_neg (hwn t) (Real.sin_neg_of_neg_of_neg_pi_lt (by
      have := Real.pi_pos; linarith) h1)
  -- collision-freeness
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).2.1.continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).2.1.continuousAt
  have hO : IsOpen {t : ℝ | v t ≠ u t} := isOpen_ne_fun hvc huc
  have hO0 : (0:ℝ) ∈ {t : ℝ | v t ≠ u t} := by
    show v 0 ≠ u 0
    rw [hu0, hv0]
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hOpos : ∀ t ∈ Ioc 0 T, t ∈ {t : ℝ | v t ≠ u t} := fun t ht h => by
    have h1 := hneg t ht
    have h2 : star (u t) * v t = ((‖u t‖^2 : ℝ) : ℂ) := by
      show star (u t) * v t = _
      have : v t = u t := h
      rw [this]; exact kepler_star_mul_self _
    rw [h2, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  have hOT := hOpos T ⟨hTpos, le_rfl⟩
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.1 hO 0 hO0
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hO T hOT
  have hfreeO : ∀ t ∈ Ioo (-(min ε₀ ε₁)) (T + min ε₀ ε₁), v t ≠ u t := by
    intro t ht
    have m0 := min_le_left ε₀ ε₁
    have m1 := min_le_right ε₀ ε₁
    rcases lt_or_ge t 0 with h | h
    · exact hb₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
    · rcases le_or_gt t T with h' | h'
      · rcases h.eq_or_lt with h'' | h''
        · rw [← h'']; exact hO0
        · exact hOpos t ⟨h'', h'⟩
      · exact hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  refine ⟨fun t => (u t, u' t, v t, v' t), ?_, ?_, T, hTpos, min ε₀ ε₁, lt_min hε₀ hε₁,
    ?_, ?_, ?_, ?_⟩
  · simp only [hu0, hu0', hv0, hv0']
  · intro t
    exact kepler_pair_hasDerivAt a c u u' v v' t (hu t).2.1 (hu t).2.2.1 (hv t).2.1 (hv t).2.2.1
  · intro t ht
    exact ⟨(hu t).1, (hv t).1, hfreeO t ht⟩
  · intro t ht
    exact hneg t ht
  · show 0 < (star (u T) * v T).re
    rw [hwre, hΘT]
    refine mul_pos (hwn T) (Real.cos_pos_of_mem_Ioo ⟨by
      have := Real.pi_pos; linarith, by have := Real.pi_pos; linarith⟩)
  · show -(star (u T) * v T).im < Real.tan (Real.pi/24) * (star (u T) * v T).re
    rw [hwre, hwim, hΘT, Real.sin_neg, Real.cos_neg]
    have hpi := Real.pi_pos
    have hc : 0 < Real.cos (Real.pi/48) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have htan : Real.tan (Real.pi/48) < Real.tan (Real.pi/24) :=
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    have hsin : Real.sin (Real.pi/48) < Real.tan (Real.pi/24) * Real.cos (Real.pi/48) := by
      rw [← Real.tan_mul_cos hc.ne']
      exact mul_lt_mul_of_pos_right htan hc
    have := hwn T
    nlinarith

end ACS4
