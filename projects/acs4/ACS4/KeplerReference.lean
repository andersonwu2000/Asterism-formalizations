import ACS4.RadialReference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace ACS4
open Filter Topology

/-- Real "cosine/sine" pair for the oscillator with curvature `k`:
`C' = k S`, `S' = C`, `C 0 = 1`, `S 0 = 0`. -/
theorem kepler_cs_exists (k : ℝ) :
    ∃ C S : ℝ → ℝ, C 0 = 1 ∧ S 0 = 0 ∧
      ∀ s, HasDerivAt C (k * S s) s ∧ HasDerivAt S (C s) s := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hω0 : 0 < Real.sqrt (-k) := Real.sqrt_pos.mpr (by linarith)
    have hω2 : Real.sqrt (-k) * Real.sqrt (-k) = -k := Real.mul_self_sqrt (by linarith)
    set ω := Real.sqrt (-k)
    refine ⟨fun s => Real.cos (ω*s), fun s => Real.sin (ω*s)/ω, by simp, by simp,
      fun s => ⟨?_, ?_⟩⟩
    · have h := ((hasDerivAt_id' s).const_mul ω).cos
      convert h using 1
      field_simp
      rw [show k = -(ω*ω) by linarith]; ring
    · have h := (((hasDerivAt_id' s).const_mul ω).sin).div_const ω
      convert h using 1
      field_simp
  · subst hk
    exact ⟨fun _ => 1, fun s => s, rfl, rfl, fun s => ⟨by simpa using hasDerivAt_const s (1:ℝ),
      hasDerivAt_id s⟩⟩
  · have hω0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hω2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
    set ω := Real.sqrt k
    refine ⟨fun s => Real.cosh (ω*s), fun s => Real.sinh (ω*s)/ω, by simp, by simp,
      fun s => ⟨?_, ?_⟩⟩
    · have h := HasDerivAt.cosh ((hasDerivAt_id' s).const_mul ω)
      convert h using 1
      field_simp
      rw [show k = ω*ω by linarith]; ring
    · have h := (HasDerivAt.sinh ((hasDerivAt_id' s).const_mul ω)).div_const ω
      convert h using 1
      field_simp

/-- The explicit Levi-Civita oscillator `Z'' = (h/2) Z` with its constraint
and angular-momentum integrals, for all regularized time. -/
theorem kepler_lc_solution (μ h : ℝ) (Z₀ W₀ : ℂ)
    (h0 : 2*‖W₀‖^2 - μ = h*‖Z₀‖^2) :
    ∃ Z W : ℝ → ℂ, Z 0 = Z₀ ∧ W 0 = W₀ ∧
      (∀ s, HasDerivAt Z (W s) s) ∧ (∀ s, HasDerivAt W ((h/2) • Z s) s) ∧
      (∀ s, 2*‖W s‖^2 - μ = h*‖Z s‖^2) ∧
      (∀ s, (star (Z s) * W s).im = (star Z₀ * W₀).im) ∧
      (h = 0 → ∀ s, Z s = Z₀ + (s : ℂ) * W₀) := by
  obtain ⟨C, S, hC0, hS0, hCS⟩ := kepler_cs_exists (h/2)
  have hI : ∀ s, C s ^ 2 - (h/2) * S s ^ 2 = 1 := by
    have hd : ∀ s, HasDerivAt (fun s => C s ^ 2 - (h/2) * S s ^ 2) 0 s := by
      intro s
      have := ((hCS s).1.pow 2).sub (((hCS s).2.pow 2).const_mul (h/2))
      convert this using 1
      simp only [Nat.cast_ofNat]
      ring
    intro s
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) s 0
    simp only [hC0, hS0] at this
    linarith
  refine ⟨fun s => (C s : ℂ) * Z₀ + (S s : ℂ) * W₀,
    fun s => ((h/2 * S s : ℝ) : ℂ) * Z₀ + (C s : ℂ) * W₀,
    by simp [hC0, hS0], by simp [hC0, hS0], ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact (((hCS s).1.ofReal_comp).mul_const Z₀).add (((hCS s).2.ofReal_comp).mul_const W₀)
  · intro s
    have h1 := ((((hCS s).2.const_mul (h/2)).ofReal_comp).mul_const Z₀).add
      (((hCS s).1.ofReal_comp).mul_const W₀)
    convert h1 using 1
    simp only [Complex.real_smul]
    push_cast
    ring
  · intro s
    simp only [Complex.sq_norm, Complex.normSq_apply] at h0 ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination (2*(W₀.re*W₀.re+W₀.im*W₀.im) - h*(Z₀.re*Z₀.re+Z₀.im*Z₀.im)) * hI s + h0
  · intro s
    simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination ((Z₀.re * W₀.im - Z₀.im * W₀.re)) * hI s
  · intro hh0 s
    subst hh0
    have hC1 : ∀ s, C s = 1 := fun s => by
      have := is_const_of_deriv_eq_zero (f := C) (fun s => (hCS s).1.differentiableAt)
        (fun s => by rw [(hCS s).1.deriv]; simp) s 0
      simpa [hC0] using this
    have hS1 : ∀ s, S s = s := fun s => by
      have hd : ∀ s, HasDerivAt (fun s => S s - s) 0 s := fun s => by
        have h2 : HasDerivAt (fun s => S s - s) (C s - 1) s :=
          (hCS s).2.sub (hasDerivAt_id' s)
        rw [hC1, sub_self] at h2
        exact h2
      have := is_const_of_deriv_eq_zero (f := fun s => S s - s)
        (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
      simp only [hS0] at this
      linarith
    simp [hC1, hS1]

theorem kepler_star_mul_self (Z : ℂ) : star Z * Z = ((‖Z‖^2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

theorem kepler_velocity_init (Z V : ℂ) (hZ : Z ≠ 0) :
    (‖Z‖^2)⁻¹ • (2*Z*(star Z * V / 2)) = V := by
  have hn : ((‖Z‖^2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
  rw [Complex.real_smul]
  have : 2*Z*(star Z * V / 2) = ((‖Z‖^2 : ℝ) : ℂ) * V := by
    rw [← kepler_star_mul_self]; ring
  rw [this]
  have hn' : ((‖Z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hZ
  push_cast at hn ⊢
  field_simp

theorem kepler_angular_phys (Z W : ℂ) (hZ : Z ≠ 0) :
    star (Z^2) * ((‖Z‖^2)⁻¹ • (2*Z*W)) = 2*(star Z * W) := by
  have hn : ((‖Z‖^2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
  rw [Complex.real_smul]
  have h1 : star (Z^2) * (((‖Z‖^2)⁻¹ : ℝ) : ℂ) * (2*Z*W)
      = 2*(star Z * W) * ((star Z * Z) * (((‖Z‖^2)⁻¹ : ℝ) : ℂ)) := by
    rw [star_pow]; ring
  rw [← mul_assoc, h1, kepler_star_mul_self]
  have hn' : ((‖Z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hZ
  push_cast at hn ⊢
  field_simp

/-- Lower bound on `|Z|^2` from nonzero angular momentum. -/
theorem kepler_norm_lower (μ h : ℝ) (hμ : 0 < μ) (Z W : ℂ) (c : ℝ)
    (hcZW : (star Z * W).im = c) (hcon : 2*‖W‖^2 - μ = h*‖Z‖^2) :
    min 1 (2*c^2/(μ+|h|)) ≤ ‖Z‖^2 := by
  have hpos : 0 < μ + |h| := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have hq1 : ‖Z‖^2 < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hq2 : ‖Z‖^2 < 2*c^2/(μ+|h|) := lt_of_lt_of_le hlt (min_le_right _ _)
  rw [lt_div_iff₀ hpos] at hq2
  have hlag : c^2 ≤ ‖Z‖^2 * ‖W‖^2 := by
    rw [← hcZW]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (Z.re*W.re + Z.im*W.im)]
  have hq0 : 0 ≤ ‖Z‖^2 := sq_nonneg _
  have hW : 2*‖W‖^2 = μ + h*‖Z‖^2 := by linarith
  have e1 : h*‖Z‖^2*‖Z‖^2 ≤ |h| * ‖Z‖^2*‖Z‖^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self h) hq0) hq0
  have e2 : |h| * ‖Z‖^2*‖Z‖^2 ≤ |h| * ‖Z‖^2 := by
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg h) hq0) (sub_nonneg.mpr hq1.le)]
  have e3 : 2*c^2 ≤ ‖Z‖^2*(μ + h*‖Z‖^2) := by rw [← hW]; nlinarith
  nlinarith

theorem kepler_clock_hasDerivAt (Z : ℝ → ℂ) (hZ : Continuous Z) (t : ℝ) :
    HasDerivAt (lcClock Z 0) (‖Z t‖^2) t := by
  have hc : Continuous (fun s => ‖Z s‖^2) := hZ.norm.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem kepler_clock_lower (Z : ℝ → ℂ) (hZ : Continuous Z) (r : ℝ)
    (hr : ∀ s, r ≤ ‖Z s‖^2) (s : ℝ) (hs : 0 ≤ s) : r * s ≤ lcClock Z 0 s := by
  have hc : Continuous (fun s => ‖Z s‖^2) := hZ.norm.pow 2
  have := intervalIntegral.integral_mono_on hs (intervalIntegrable_const (μ := MeasureTheory.volume) (c := r))
    (hc.intervalIntegrable _ _) (fun x _ => hr x)
  simpa [lcClock, mul_comm] using this

theorem kepler_clock_upper (Z : ℝ → ℂ) (hZ : Continuous Z) (r : ℝ)
    (hr : ∀ s, r ≤ ‖Z s‖^2) (s : ℝ) (hs : 0 ≤ s) : lcClock Z 0 (-s) ≤ -(r * s) := by
  have hc : Continuous (fun s => ‖Z s‖^2) := hZ.norm.pow 2
  have h := intervalIntegral.integral_mono_on (neg_nonpos.mpr hs : -s ≤ 0)
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := r)) (hc.intervalIntegrable (-s) 0) (fun x _ => hr x)
  have h2 : lcClock Z 0 (-s) = -∫ x in (-s)..0, ‖Z x‖^2 := by
    unfold lcClock
    rw [intervalIntegral.integral_symm]
  rw [h2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at h
  linarith

/-- Time change of the oscillator at one point: both physical equations. -/
theorem kepler_time_change (Z W : ℝ → ℂ) (τ : ℝ → ℝ) (μ h : ℝ) (s t : ℝ)
    (hZ : HasDerivAt Z (W s) s) (hW : HasDerivAt W ((h/2) • Z s) s)
    (hne : Z s ≠ 0) (hc : 2*‖W s‖^2 - μ = h*‖Z s‖^2)
    (hdτ : HasDerivAt τ (‖Z s‖^2)⁻¹ t) (hτ : τ t = s) :
    HasDerivAt (fun t => Z (τ t)^2) ((‖Z s‖^2)⁻¹ • (2*Z s*W s)) t ∧
    HasDerivAt (fun t => (‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)))
      (-(μ/‖Z s^2‖^3) • Z s^2) t := by
  have hW' : HasDerivAt W (lcAcceleration (Z s) h 0) s := by
    convert hW using 1
    simp [lcAcceleration]
  constructor
  · have hd := (hZ.mul hZ).scomp_of_eq t hdτ hτ.symm
    convert hd using 1
    · funext u; simp only [Function.comp_apply, Pi.mul_apply, pow_two]
    · congr 1
      ring
  · have hd := (lc_velocity_hasDerivAt Z W h μ s 0 hZ hW' hne hc).scomp_of_eq
      t hdτ hτ.symm
    rw [lc_acceleration_clock_cancellation _ _ _ _
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))] at hd
    convert hd using 1
    · funext u; rfl
    · rw [norm_pow, add_zero, neg_div]

/-- Planar Kepler solutions in physical time with nonzero angular momentum,
on an arbitrarily long window, with conservation laws. -/
theorem kepler_reference_conserved (μ : ℝ) (hμ : 0 < μ) (X₀ V₀ : ℂ) (hX : X₀ ≠ 0)
    (hℓ : (star X₀ * V₀).im ≠ 0) (T : ℝ) (hT : 0 < T) :
    ∃ X V : ℝ → ℂ, X 0 = X₀ ∧ V 0 = V₀ ∧
      ∀ t ∈ Set.Ioo (-T) T, X t ≠ 0 ∧ HasDerivAt X (V t) t ∧
        HasDerivAt V (-(μ/‖X t‖^3) • X t) t ∧
        (star (X t) * V t).im = (star X₀ * V₀).im ∧
        ‖V t‖^2/2 - μ/‖X t‖ = ‖V₀‖^2/2 - μ/‖X₀‖ := by
  obtain ⟨Z₀, hZ₀⟩ := IsAlgClosed.exists_pow_nat_eq X₀ (two_pos : 0 < 2)
  subst hZ₀
  have hZ₀ne : Z₀ ≠ 0 := by rintro rfl; simp at hX
  have hn₀ : 0 < ‖Z₀‖^2 := by positivity
  set W₀ : ℂ := star Z₀ * V₀ / 2 with hW₀
  set h : ℝ := ‖V₀‖^2/2 - μ/‖Z₀^2‖ with hh
  have hnX : ‖Z₀^2‖ = ‖Z₀‖^2 := norm_pow _ _
  have hc0 : 2*‖W₀‖^2 - μ = h*‖Z₀‖^2 := by
    have hW0n : ‖W₀‖ = ‖Z₀‖*‖V₀‖/2 := by
      rw [hW₀, norm_div, norm_mul, norm_star]; norm_num
    have : ‖W₀‖^2 = ‖Z₀‖^2*‖V₀‖^2/4 := by rw [hW0n]; ring
    rw [this, hh, hnX]
    field_simp
    ring
  have hang0 : (star Z₀ * W₀).im = (star (Z₀^2) * V₀).im / 2 := by
    rw [hW₀]
    simp only [Complex.star_def, pow_two, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  set c := (star Z₀ * W₀).im with hcdef
  have hc : c ≠ 0 := by rw [hang0]; exact div_ne_zero hℓ two_ne_zero
  obtain ⟨Z, W, hZ0, hW0, hZd, hWd, hcon, hang, -⟩ := kepler_lc_solution μ h Z₀ W₀ hc0
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun s => (hZd s).continuousAt
  have hne : ∀ s, Z s ≠ 0 := by
    intro s hs
    have := hang s
    rw [hs, star_zero, zero_mul, Complex.zero_im] at this
    exact hc this.symm
  set r₀ := min 1 (2*c^2/(μ+|h|)) with hr₀
  have hr₀pos : 0 < r₀ := by
    have : 0 < μ + |h| := by positivity
    exact lt_min one_pos (by positivity)
  have hlow : ∀ s, r₀ ≤ ‖Z s‖^2 := fun s =>
    kepler_norm_lower μ h hμ (Z s) (W s) c (hang s) (hcon s)
  set Tm := lcClock Z 0 with hTm
  have hTd : ∀ t, HasDerivAt Tm (‖Z t‖^2) t := kepler_clock_hasDerivAt Z hZc
  set S := T / r₀ + 1 with hS
  have hSpos : 0 < S := by positivity
  have hrS : r₀ * S = T + r₀ := by rw [hS]; field_simp
  have hTa : Tm (-S) < -T := by
    have := kepler_clock_upper Z hZc r₀ hlow S hSpos.le
    linarith
  have hTb : T < Tm S := by
    have := kepler_clock_lower Z hZc r₀ hlow S hSpos.le
    linarith
  have hab : -S ≤ S := by linarith
  have hcont : ContinuousOn Tm (Set.Icc (-S) S) :=
    fun t _ => (hTd t).continuousAt.continuousWithinAt
  have hm : StrictMonoOn Tm (Set.Icc (-S) S) :=
    lc_clock_strictMonoOn Z Tm hcont (fun t _ => hTd t) (fun t _ => hne t)
  obtain ⟨hleft, hright⟩ := lc_window_inverse Tm hab hcont hm
  set τ := lcWindowInverse Tm (-S) S with hτdef
  have hTm0 : Tm 0 = 0 := by simp [hTm, lcClock]
  have h0mem : (0:ℝ) ∈ Set.Ioo (-S) S := ⟨by linarith, hSpos⟩
  have hτ0 : τ 0 = 0 := by
    have := hleft 0 h0mem
    rwa [hTm0] at this
  refine ⟨fun t => Z (τ t) ^ 2, fun t => (‖Z (τ t)‖^2)⁻¹ • (2 * Z (τ t) * W (τ t)),
    ?_, ?_, ?_⟩
  · simp [hτ0, hZ0]
  · simp only [hτ0, hZ0, hW0, hW₀]
    exact kepler_velocity_init Z₀ V₀ hZ₀ne
  · intro t ht
    have hu : t ∈ Set.Ioo (Tm (-S)) (Tm S) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hs, hTs⟩ := hright t hu
    set s := τ t with hsdef
    have hdτ : HasDerivAt τ (‖Z s‖^2)⁻¹ t := by
      have := lc_window_inverse_hasDerivAt Z Tm hm hs hZc.continuousAt (hne s)
        (Filter.Eventually.of_forall hTd)
      rwa [hTs] at this
    obtain ⟨hX', hV'⟩ := kepler_time_change Z W τ μ h s t (hZd s) (hWd s) (hne s) (hcon s)
      hdτ rfl
    have hn : (‖Z s‖^2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne s))
    have hnX : ‖Z s^2‖ = ‖Z s‖^2 := norm_pow _ _
    refine ⟨pow_ne_zero 2 (hne s), hX', ?_, ?_, ?_⟩
    · simpa [hnX] using hV'
    · have hkey := kepler_angular_phys (Z s) (W s) (hne s)
      show (star (Z s ^ 2) * ((‖Z s‖^2)⁻¹ • (2 * Z s * W s))).im = _
      have h2 : (2 * (star (Z s) * W s)).im = 2*(star (Z s) * W s).im := by simp
      rw [hkey, h2, hang s, ← hcdef, hang0]
      ring
    · show _ = h
      have hV2 : ‖(‖Z s‖^2)⁻¹ • (2 * Z s * W s)‖^2 = 4*‖W s‖^2/‖Z s‖^2 := by
        rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity)]
        have hZn : ‖Z s‖ ≠ 0 := norm_ne_zero_iff.mpr (hne s)
        simp only [Complex.norm_ofNat]
        field_simp
        ring
      show ‖(‖Z s‖^2)⁻¹ • (2 * Z s * W s)‖^2/2 - μ/‖Z s ^ 2‖ = h
      rw [hV2, hnX]
      have hcs := hcon s
      rw [show 4*‖W s‖^2/‖Z s‖^2/2 - μ/‖Z s‖^2 = (2*‖W s‖^2 - μ)/‖Z s‖^2 by
        field_simp; ring, hcs]
      exact mul_div_cancel_right₀ h hn

end ACS4

namespace ACS4

theorem kepler_reference (μ : ℝ) (hμ : 0 < μ) (X₀ V₀ : ℂ) (hX : X₀ ≠ 0)
    (hℓ : (star X₀ * V₀).im ≠ 0) (T : ℝ) (hT : 0 < T) :
    ∃ X V : ℝ → ℂ, X 0 = X₀ ∧ V 0 = V₀ ∧
      ∀ t ∈ Set.Ioo (-T) T, X t ≠ 0 ∧ HasDerivAt X (V t) t ∧
        HasDerivAt V (-(μ/‖X t‖^3) • X t) t := by
  obtain ⟨X, V, h0, h1, h⟩ := kepler_reference_conserved μ hμ X₀ V₀ hX hℓ T hT
  exact ⟨X, V, h0, h1, fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.1⟩⟩

end ACS4

namespace ACS4
open Filter Topology

theorem kepler_phys_conserved (μ h : ℝ) (Z W : ℂ) (hZ : Z ≠ 0)
    (hcon : 2*‖W‖^2 - μ = h*‖Z‖^2) :
    (star (Z^2) * ((‖Z‖^2)⁻¹ • (2*Z*W))).im = 2*(star Z * W).im ∧
    ‖(‖Z‖^2)⁻¹ • (2*Z*W)‖^2/2 - μ/‖Z^2‖ = h := by
  have hn : (‖Z‖^2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
  have hnX : ‖Z^2‖ = ‖Z‖^2 := norm_pow _ _
  constructor
  · have hkey := kepler_angular_phys Z W hZ
    have h2 : (2 * (star Z * W)).im = 2*(star Z * W).im := by simp
    rw [hkey, h2]
  · have hV2 : ‖(‖Z‖^2)⁻¹ • (2 * Z * W)‖^2 = 4*‖W‖^2/‖Z‖^2 := by
      rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity)]
      have hZn : ‖Z‖ ≠ 0 := norm_ne_zero_iff.mpr hZ
      simp only [Complex.norm_ofNat]
      field_simp
      ring
    rw [hV2, hnX, show 4*‖W‖^2/‖Z‖^2/2 - μ/‖Z‖^2 = (2*‖W‖^2 - μ)/‖Z‖^2 by
      field_simp; ring, hcon]
    exact mul_div_cancel_right₀ h hn

theorem kepler_norm_line (Z₀ W₀ : ℂ) (s : ℝ) :
    ‖Z₀ + (s : ℂ) * W₀‖^2 = ‖Z₀‖^2 + 2*(star Z₀ * W₀).re*s + ‖W₀‖^2*s^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem kepler_lagrange (Z₀ W₀ : ℂ) :
    ‖W₀‖^2*‖Z₀‖^2 - (star Z₀ * W₀).re^2 = (star Z₀ * W₀).im^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem kepler_arctan_deriv (w a b k : ℝ) (hw : 0 < w) (hk : 0 < k)
    (hid : w*a - b^2 = k^2) (s : ℝ) :
    HasDerivAt (fun s => 2*Real.arctan ((w*s+b)/k)) (2*k/(a+2*b*s+w*s^2)) s := by
  have hf : HasDerivAt (fun s => (w*s+b)/k) (w/k) s :=
    by simpa using (((hasDerivAt_id' s).const_mul w).add_const b).div_const k
  have h1 := (hf.arctan).const_mul 2
  convert h1 using 1
  have hden : w*(a+2*b*s+w*s^2) = (w*s+b)^2+k^2 := by linear_combination hid
  have hpos : 0 < a+2*b*s+w*s^2 := by
    by_contra hle
    rw [not_lt] at hle
    nlinarith [sq_nonneg (w*s+b), mul_nonpos_of_nonneg_of_nonpos hw.le hle]
  field_simp
  have hpos' : 0 < a + 2 * b * s + s ^ 2 * w := by nlinarith [hpos]
  rw [div_eq_iff hpos'.ne']
  nlinarith [hden]

end ACS4

namespace ACS4
open Filter Topology

/-- Global regularized solution together with a global inverse of its clock. -/
theorem kepler_global_core (μ h : ℝ) (hμ : 0 < μ) (Z₀ W₀ : ℂ) (c : ℝ) (hc : c ≠ 0)
    (hcc : (star Z₀ * W₀).im = c) (h0 : 2*‖W₀‖^2 - μ = h*‖Z₀‖^2) :
    ∃ (Z W : ℝ → ℂ) (τ : ℝ → ℝ), Z 0 = Z₀ ∧ W 0 = W₀ ∧ τ 0 = 0 ∧
      (h = 0 → ∀ s, Z s = Z₀ + (s : ℂ) * W₀) ∧ (∀ s, Z s ≠ 0) ∧
      (∀ s, HasDerivAt Z (W s) s) ∧ (∀ s, HasDerivAt W ((h/2) • Z s) s) ∧
      (∀ s, 2*‖W s‖^2 - μ = h*‖Z s‖^2) ∧
      (∀ s, (star (Z s) * W s).im = c) ∧
      (∀ t, HasDerivAt τ (‖Z (τ t)‖^2)⁻¹ t) ∧ Tendsto τ atTop atTop := by
  obtain ⟨Z, W, hZ0, hW0, hZd, hWd, hcon, hang, hzero⟩ := kepler_lc_solution μ h Z₀ W₀ h0
  have hang' : ∀ s, (star (Z s) * W s).im = c := fun s => (hang s).trans hcc
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun s => (hZd s).continuousAt
  have hne : ∀ s, Z s ≠ 0 := by
    intro s hs
    have := hang' s
    rw [hs, star_zero, zero_mul, Complex.zero_im] at this
    exact hc this.symm
  set r₀ := min 1 (2*c^2/(μ+|h|)) with hr₀
  have hr₀pos : 0 < r₀ := by
    have : 0 < μ + |h| := by positivity
    exact lt_min one_pos (by positivity)
  have hlow : ∀ s, r₀ ≤ ‖Z s‖^2 := fun s =>
    kepler_norm_lower μ h hμ (Z s) (W s) c (hang' s) (hcon s)
  set Tm := lcClock Z 0 with hTm
  have hTd : ∀ t, HasDerivAt Tm (‖Z t‖^2) t := kepler_clock_hasDerivAt Z hZc
  have hmono : StrictMono Tm := strictMono_of_deriv_pos fun x => by
    rw [(hTd x).deriv]; exact pow_pos (norm_pos_iff.mpr (hne x)) 2
  have htop : Tendsto Tm atTop atTop :=
    tendsto_atTop_mono' atTop
      (eventually_of_mem (Ici_mem_atTop (0:ℝ))
        fun s hs => kepler_clock_lower Z hZc r₀ hlow s hs)
      (tendsto_id.const_mul_atTop hr₀pos)
  have hbot : Tendsto Tm atBot atBot :=
    tendsto_atBot_mono' atBot
      (eventually_of_mem (Iic_mem_atBot (0:ℝ)) fun s hs => by
        have := kepler_clock_upper Z hZc r₀ hlow (-s) (neg_nonneg.mpr hs)
        simpa using this)
      (tendsto_id.const_mul_atBot hr₀pos)
  have hsurj : Function.Surjective Tm :=
    (continuous_iff_continuousAt.mpr fun t => (hTd t).continuousAt).surjective htop hbot
  set τ := Function.invFun Tm with hτdef
  have hleft : ∀ s, τ (Tm s) = s := Function.leftInverse_invFun hmono.injective
  have hright : ∀ u, Tm (τ u) = u := fun u => Function.invFun_eq (hsurj u)
  have hTm0 : Tm 0 = 0 := by simp [hTm, lcClock]
  refine ⟨Z, W, τ, hZ0, hW0, ?_, hzero, hne, hZd, hWd, hcon, hang', ?_, ?_⟩
  · have := hleft 0
    rwa [hTm0] at this
  · intro t
    obtain ⟨τ', hτ', hdτ', _, hr'⟩ := lc_clock_local_inverse Z Tm (τ t) hZc.continuousAt
      (hne _) (Eventually.of_forall hTd)
    rw [hright t] at hdτ' hr'
    refine hdτ'.congr_of_eventuallyEq ?_
    filter_upwards [hr'] with u hu
    have := hleft (τ' u)
    rw [hu] at this
    exact this
  · rw [tendsto_atTop]
    intro s
    filter_upwards [eventually_ge_atTop (Tm s)] with t ht
    by_contra hlt
    rw [not_le] at hlt
    have := hmono hlt
    rw [hright t] at this
    linarith

end ACS4

namespace ACS4
open Filter Topology

/-- Abstract angle growth for the parabolic line `|Z(s)|^2 = a + 2bs + w s^2`. -/
theorem kepler_angle_growth (w a b k : ℝ) (hw : 0 < w) (hk : 0 < k)
    (hid : w*a - b^2 = k^2) (hb : b ≤ 0) (Z : ℝ → ℂ) (τ G : ℝ → ℝ)
    (hZn : ∀ s, ‖Z s‖^2 = a + 2*b*s + w*s^2) (hpos : ∀ s, ‖Z s‖^2 ≠ 0)
    (hdτ : ∀ t, HasDerivAt τ (‖Z (τ t)‖^2)⁻¹ t) (hτ0 : τ 0 = 0)
    (hτtop : Tendsto τ atTop atTop)
    (hG : ∀ t, HasDerivAt G (2*k/(‖Z (τ t)‖^2)^2) t) (hG0 : G 0 = 0)
    (θ : ℝ) (hθ : θ < Real.pi) : ∃ t > 0, θ < G t := by
  set g : ℝ → ℝ := fun s => 2*Real.arctan ((w*s+b)/k) with hgdef
  have hg : ∀ s, HasDerivAt g (2*k/‖Z s‖^2) s := fun s => by
    have := kepler_arctan_deriv w a b k hw hk hid s
    rwa [← hZn s] at this
  have hD : ∀ t, HasDerivAt (fun t => g (τ t) - g 0 - G t) 0 t := fun t => by
    have h2 := (((hg (τ t)).scomp t (hdτ t)).sub_const (g 0)).sub (hG t)
    refine h2.congr_deriv ?_
    have hn := hpos (τ t)
    rw [smul_eq_mul, sub_eq_zero]
    field_simp
  have hGeq : ∀ t, G t = g (τ t) - g 0 := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
      (fun t => (hD t).deriv) t 0
    simp only [hτ0, hG0, sub_self] at this
    linarith
  have hlin : Tendsto (fun s => (w*s+b)/k) atTop atTop :=
    (tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop hw)).atTop_div_const hk
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hlin
  have hg2 := har.const_mul 2
  have hpi : (2:ℝ) * (Real.pi/2) = Real.pi := by ring
  rw [hpi] at hg2
  have hτg : Tendsto (fun t => g (τ t)) atTop (𝓝 Real.pi) := hg2.comp hτtop
  have hg0 : g 0 ≤ 0 := by
    have : Real.arctan ((w*0+b)/k) ≤ 0 :=
      Real.arctan_le_zero.2 (div_nonpos_of_nonpos_of_nonneg (by simpa using hb) hk.le)
    simp only [hgdef]
    linarith
  have hev := (tendsto_order.1 hτg).1 θ hθ
  obtain ⟨t, h1, h2⟩ := (hev.and (eventually_gt_atTop 0)).exists
  exact ⟨t, h2, by rw [hGeq]; linarith⟩

end ACS4

namespace ACS4
open Filter Topology

/-- Global planar Kepler solution in physical time (all `t`), with conservation
laws, the elliptic bound, and the travelled angle `G`. -/
theorem kepler_reference_full (μ : ℝ) (hμ : 0 < μ) (X₀ V₀ : ℂ) (hX : X₀ ≠ 0)
    (hℓ : (star X₀ * V₀).im ≠ 0) :
    ∃ (X V : ℝ → ℂ) (G : ℝ → ℝ), X 0 = X₀ ∧ V 0 = V₀ ∧ G 0 = 0 ∧
      (∀ t, X t ≠ 0 ∧ HasDerivAt X (V t) t ∧ HasDerivAt V (-(μ/‖X t‖^3) • X t) t ∧
        (star (X t) * V t).im = (star X₀ * V₀).im ∧
        ‖V t‖^2/2 - μ/‖X t‖ = ‖V₀‖^2/2 - μ/‖X₀‖ ∧
        HasDerivAt G (|(star X₀ * V₀).im| / ‖X t‖^2) t) ∧
      (‖V₀‖^2/2 - μ/‖X₀‖ < 0 → ∀ t, ‖X t‖ ≤ μ/(-(‖V₀‖^2/2 - μ/‖X₀‖))) ∧
      (‖V₀‖^2/2 - μ/‖X₀‖ = 0 → (star X₀ * V₀).re ≤ 0 →
        ∀ θ : ℝ, θ < Real.pi → ∃ t > 0, θ < G t) := by
  obtain ⟨Z₀, hZ₀⟩ := IsAlgClosed.exists_pow_nat_eq X₀ (two_pos : 0 < 2)
  subst hZ₀
  have hZ₀ne : Z₀ ≠ 0 := by rintro rfl; simp at hX
  have hn₀ : 0 < ‖Z₀‖^2 := by positivity
  set W₀ : ℂ := star Z₀ * V₀ / 2 with hW₀
  set h : ℝ := ‖V₀‖^2/2 - μ/‖Z₀^2‖ with hh
  have hnX : ‖Z₀^2‖ = ‖Z₀‖^2 := norm_pow _ _
  have hc0 : 2*‖W₀‖^2 - μ = h*‖Z₀‖^2 := by
    have hW0n : ‖W₀‖ = ‖Z₀‖*‖V₀‖/2 := by
      rw [hW₀, norm_div, norm_mul, norm_star]; norm_num
    have : ‖W₀‖^2 = ‖Z₀‖^2*‖V₀‖^2/4 := by rw [hW0n]; ring
    rw [this, hh, hnX]
    field_simp
    ring
  have hang0 : (star Z₀ * W₀).im = (star (Z₀^2) * V₀).im / 2 := by
    rw [hW₀]
    simp only [Complex.star_def, pow_two, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have hre0 : (star Z₀ * W₀).re = (star (Z₀^2) * V₀).re / 2 := by
    rw [hW₀]
    simp only [Complex.star_def, pow_two, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have hc : (star Z₀ * W₀).im ≠ 0 := by rw [hang0]; exact div_ne_zero hℓ two_ne_zero
  obtain ⟨Z, W, τ, hZ0, hW0, hτ0, hzero, hne, hZd, hWd, hcon, hang, hdτ, hτtop⟩ :=
    kepler_global_core μ h hμ Z₀ W₀ _ hc rfl hc0
  have hphys : ∀ t, HasDerivAt (fun t => Z (τ t)^2)
      ((‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t))) t ∧
      HasDerivAt (fun t => (‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)))
        (-(μ/‖Z (τ t)^2‖^3) • Z (τ t)^2) t := fun t =>
    kepler_time_change Z W τ μ h (τ t) t (hZd _) (hWd _) (hne _) (hcon _) (hdτ t) rfl
  have hXne : ∀ t, Z (τ t)^2 ≠ 0 := fun t => pow_ne_zero 2 (hne _)
  have hXc : Continuous (fun t => Z (τ t)^2) :=
    continuous_iff_continuousAt.mpr fun t => (hphys t).1.continuousAt
  have hfc : Continuous (fun s => |(star (Z₀^2) * V₀).im| / ‖Z (τ s)^2‖^2) :=
    continuous_const.div (hXc.norm.pow 2)
      (fun s => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hXne s)))
  have hGd : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, |(star (Z₀^2) * V₀).im| / ‖Z (τ s)^2‖^2)
      (|(star (Z₀^2) * V₀).im| / ‖Z (τ t)^2‖^2) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
  have hcons : ∀ t, (star (Z (τ t)^2) * ((‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)))).im
        = (star (Z₀^2) * V₀).im ∧
      ‖(‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t))‖^2/2 - μ/‖Z (τ t)^2‖ = h := fun t => by
    obtain ⟨h1, h2⟩ := kepler_phys_conserved μ h (Z (τ t)) (W (τ t)) (hne _) (hcon _)
    refine ⟨?_, h2⟩
    rw [h1, hang, hang0]; ring
  refine ⟨fun t => Z (τ t)^2, fun t => (‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)),
    fun t => ∫ s in (0:ℝ)..t, |(star (Z₀^2) * V₀).im| / ‖Z (τ s)^2‖^2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hτ0, hZ0]
  · simp only [hτ0, hZ0, hW0, hW₀]
    exact kepler_velocity_init Z₀ V₀ hZ₀ne
  · simp
  · intro t
    refine ⟨hXne t, (hphys t).1, (hphys t).2, (hcons t).1, (hcons t).2, hGd t⟩
  · intro hE t
    have hn : 0 < ‖Z (τ t)^2‖ := norm_pos_iff.mpr (hXne t)
    have h2 := (hcons t).2
    have h1 : -h ≤ μ/‖Z (τ t)^2‖ := by
      nlinarith [sq_nonneg ‖(‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t))‖]
    have h3 := (le_div_iff₀ hn).1 h1
    show ‖Z (τ t)^2‖ ≤ μ/(-h)
    rw [le_div_iff₀ (neg_pos.mpr hE)]
    linarith
  · intro hE hre θ hθ
    have hh0 : h = 0 := hE
    have hZf := hzero hh0
    have hk : 0 < |(star Z₀ * W₀).im| := abs_pos.2 hc
    have hid : ‖W₀‖^2*‖Z₀‖^2 - (star Z₀ * W₀).re^2 = |(star Z₀ * W₀).im|^2 := by
      rw [sq_abs]; exact kepler_lagrange Z₀ W₀
    have hw : 0 < ‖W₀‖^2 := by
      rw [hh0] at hc0
      linarith
    have hb : (star Z₀ * W₀).re ≤ 0 := by rw [hre0]; linarith
    have hℓabs : |(star (Z₀^2) * V₀).im| = 2*|(star Z₀ * W₀).im| := by
      rw [hang0, abs_div]; norm_num; ring
    refine kepler_angle_growth (‖W₀‖^2) (‖Z₀‖^2) ((star Z₀ * W₀).re) (|(star Z₀ * W₀).im|)
      hw hk hid hb Z τ (fun t => ∫ s in (0:ℝ)..t, |(star (Z₀^2) * V₀).im| / ‖Z (τ s)^2‖^2)
      ?_ (fun s => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne s))) hdτ hτ0 hτtop ?_ (by simp) θ hθ
    · intro s
      rw [hZf s, kepler_norm_line]
    · intro t
      refine (hGd t).congr_deriv ?_
      rw [hℓabs, norm_pow]

end ACS4

namespace ACS4

theorem kepler_reference_global (μ : ℝ) (hμ : 0 < μ) (X₀ V₀ : ℂ) (hX : X₀ ≠ 0)
    (hℓ : (star X₀ * V₀).im ≠ 0) :
    ∃ X V : ℝ → ℂ, X 0 = X₀ ∧ V 0 = V₀ ∧
      ∀ t, X t ≠ 0 ∧ HasDerivAt X (V t) t ∧ HasDerivAt V (-(μ/‖X t‖^3) • X t) t ∧
        (star (X t) * V t).im = (star X₀ * V₀).im ∧
        ‖V t‖^2/2 - μ/‖X t‖ = ‖V₀‖^2/2 - μ/‖X₀‖ := by
  obtain ⟨X, V, G, h0, h1, -, h, -, -⟩ := kepler_reference_full μ hμ X₀ V₀ hX hℓ
  exact ⟨X, V, h0, h1, fun t => ⟨(h t).1, (h t).2.1, (h t).2.2.1, (h t).2.2.2.1,
    (h t).2.2.2.2.1⟩⟩

theorem kepler_reference_elliptic_bound (μ : ℝ) (hμ : 0 < μ) (X₀ V₀ : ℂ) (hX : X₀ ≠ 0)
    (hℓ : (star X₀ * V₀).im ≠ 0) (hE : ‖V₀‖^2/2 - μ/‖X₀‖ < 0) :
    ∃ X V : ℝ → ℂ, X 0 = X₀ ∧ V 0 = V₀ ∧
      ∀ t, X t ≠ 0 ∧ HasDerivAt X (V t) t ∧ HasDerivAt V (-(μ/‖X t‖^3) • X t) t ∧
        ‖X t‖ ≤ μ/(-(‖V₀‖^2/2 - μ/‖X₀‖)) := by
  obtain ⟨X, V, G, h0, h1, -, h, hb, -⟩ := kepler_reference_full μ hμ X₀ V₀ hX hℓ
  exact ⟨X, V, h0, h1, fun t => ⟨(h t).1, (h t).2.1, (h t).2.2.1, hb hE t⟩⟩

end ACS4
