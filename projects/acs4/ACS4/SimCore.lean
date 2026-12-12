import ACS4.CoreSeparated
import ACS4.McGeheeDynamics
import ACS4.RadialAssembly

/-!
# The core contradiction of the simultaneous-radial assembly

Along a sequence of orbits whose rescaled rotated core states sit on the boundary of the McGehee
strip with small Kepler energies and bounded `ν`, `A`, `C`, a subsequence converges; the limit is
either in the positive-`J` regime (`cone_orbit_general`) or collinear (`core_separated_wing`, for the
exchanged orbit when the second body is the nearer one).
-/

noncomputable section
namespace ACS4
open Filter Topology Set

/-! ## 1. The separated wing with a mass equation, and the exchanged orbit -/

theorem core_separated_wing' (a c ρ₁ ρ₂ U₁ V₂ μu μdu μv μdv : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hU : 0 < U₁) (hV : V₂ < 0)
    (hUe : U₁^2/2 = 1/ρ₁) (hVe : V₂^2/2 = 1/ρ₂)
    (hin : 0 < ρ₁*μdu + U₁*μu) (hext : 0 ≤ ρ₂*μdv - V₂*μv) (hang : 0 ≤ ρ₁*μv + ρ₂*μu) :
    ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε < δ → ∀ (m : Mass), m = dominantMass a c ε →
      ∀ (o : Orbit m) (s t₂ lam : ℝ) (ω : ℂ) (J : ℝ),
      0 < lam → ‖ω‖ = 1 → 0 < J → s < t₂ →
      Set.Icc s t₂ ⊆ o.domain → (∀ t ∈ Set.Ioo s t₂, area (o.q t) ≠ 0) → area (o.q t₂) = 0 →
      dist (relRS o s lam ω) (-(ρ₁:ℂ), (U₁:ℂ), (ρ₂:ℂ), (V₂:ℂ)) < δ →
      |(relRS o s lam ω).1.im / J - μu| < δ → |(relRS o s lam ω).2.1.im / J - μdu| < δ →
      |(relRS o s lam ω).2.2.1.im / J - μv| < δ →
      |(relRS o s lam ω).2.2.2.im / J - μdv| < δ →
      (star (relRS o s lam ω).1 * (relRS o s lam ω).2.2.1).im ≤ 0 →
      ¬ Middle (o.q t₂) 1 := by
  obtain ⟨δ, hδ, h⟩ := core_separated_wing a c ρ₁ ρ₂ U₁ V₂ μu μdu μv μdv ha hc hρ₁ hρ hU hV hUe hVe
    hin hext hang
  refine ⟨δ, hδ, fun ε hε hlt m hm => ?_⟩
  subst hm
  exact h ε hε hlt

/-- Sequence form of the separated wing: it contradicts the body-1-middle syzygies. -/
theorem seq_wing (a c ρ₁ ρ₂ U₁ V₂ μu μdu μv μdv : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hU : 0 < U₁) (hV : V₂ < 0)
    (hUe : U₁^2/2 = 1/ρ₁) (hVe : V₂^2/2 = 1/ρ₂)
    (hin : 0 < ρ₁*μdu + U₁*μu) (hext : 0 ≤ ρ₂*μdv - V₂*μv) (hang : 0 ≤ ρ₁*μv + ρ₂*μu)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε0 : Tendsto ε atTop (𝓝 0))
    (m : ℕ → Mass) (hm : ∀ j, m j = dominantMass a c (ε j)) (o : (j : ℕ) → Orbit (m j))
    (s t₂ lam J : ℕ → ℝ) (ω : ℕ → ℂ)
    (hlam : ∀ j, 0 < lam j) (hω : ∀ j, ‖ω j‖ = 1) (hJ : ∀ j, 0 < J j) (hst : ∀ j, s j < t₂ j)
    (hdom : ∀ j, Set.Icc (s j) (t₂ j) ⊆ (o j).domain)
    (harea : ∀ j, ∀ t ∈ Set.Ioo (s j) (t₂ j), area ((o j).q t) ≠ 0)
    (hzero : ∀ j, area ((o j).q (t₂ j)) = 0)
    (hC : Tendsto (fun j => relRS (o j) (s j) (lam j) (ω j)) atTop
      (𝓝 (-(ρ₁:ℂ), (U₁:ℂ), (ρ₂:ℂ), (V₂:ℂ))))
    (h1 : Tendsto (fun j => (relRS (o j) (s j) (lam j) (ω j)).1.im / J j) atTop (𝓝 μu))
    (h2 : Tendsto (fun j => (relRS (o j) (s j) (lam j) (ω j)).2.1.im / J j) atTop (𝓝 μdu))
    (h3 : Tendsto (fun j => (relRS (o j) (s j) (lam j) (ω j)).2.2.1.im / J j) atTop (𝓝 μv))
    (h4 : Tendsto (fun j => (relRS (o j) (s j) (lam j) (ω j)).2.2.2.im / J j) atTop (𝓝 μdv))
    (hw : ∀ j, (star (relRS (o j) (s j) (lam j) (ω j)).1 *
      (relRS (o j) (s j) (lam j) (ω j)).2.2.1).im ≤ 0)
    (hmid : ∀ j, Middle ((o j).q (t₂ j)) 1) : False := by
  obtain ⟨δ, hδ, h⟩ := core_separated_wing' a c ρ₁ ρ₂ U₁ V₂ μu μdu μv μdv ha hc hρ₁ hρ hU hV hUe
    hVe hin hext hang
  have e0 : ∀ᶠ j in atTop, ε j < δ := hε0.eventually (gt_mem_nhds hδ)
  have eC : ∀ᶠ j in atTop, dist (relRS (o j) (s j) (lam j) (ω j))
      (-(ρ₁:ℂ), (U₁:ℂ), (ρ₂:ℂ), (V₂:ℂ)) < δ := Metric.tendsto_nhds.1 hC δ hδ
  have e1 := Metric.tendsto_nhds.1 h1 δ hδ
  have e2 := Metric.tendsto_nhds.1 h2 δ hδ
  have e3 := Metric.tendsto_nhds.1 h3 δ hδ
  have e4 := Metric.tendsto_nhds.1 h4 δ hδ
  obtain ⟨j, hj0, hjC, hj1, hj2, hj3, hj4⟩ := (e0.and (eC.and (e1.and (e2.and (e3.and e4))))).exists
  rw [Real.dist_eq] at hj1 hj2 hj3 hj4
  exact h (ε j) (hε j) hj0 (m j) (hm j) (o j) (s j) (t₂ j) (lam j) (ω j) (J j) (hlam j) (hω j)
    (hJ j) (hst j) (hdom j) (harea j) (hzero j) hjC hj1 hj2 hj3 hj4 (hw j) (hmid j)

theorem exch_area (m : Mass) (o : Orbit m) (t : ℝ) : area ((exch o).q t) = area (o.q t) := by
  have h : (exch o).q t = fun i => (-1 : ℂ) * flipState (o.q t) i := rfl
  rw [h, area_rotate (-1) (by simp), area_flipState]

theorem exch_middle (m : Mass) (o : Orbit m) (t : ℝ) :
    Middle ((exch o).q t) 1 ↔ Middle (o.q t) 1 := by
  have h : (exch o).q t = fun i => (-1 : ℂ) * flipState (o.q t) i := rfl
  rw [h, middle_rotate_iff (-1) (by simp), middle_one_flipState_iff]

theorem relRS_exch (m : Mass) (o : Orbit m) (s l : ℝ) (ω : ℂ) :
    relRS (exch o) s l (star ω) = swapSt (relRS o s l ω) := by
  simp only [relRS, relState, swapSt, exch_q, exch_v, outerSwap_zero, outerSwap_one,
    outerSwap_two, Complex.real_smul, star_mul', star_sub, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring


/-! ## 2. Elementary facts on a state with `rr = 1` -/

theorem state_rr1 {s : HState} (hG : Geo s) (h : rr s = 1) :
    2/3 ≤ ‖s.1‖ ∧ ‖s.1‖ ≤ 4/3 ∧ 2/3 ≤ ‖s.2.2.1‖ ∧ ‖s.2.2.1‖ ≤ 4/3 ∧
    ell1 s = -Aq s ∧ ell2 s = Cq s ∧ rad1 s = -nu1 s ∧ rad2 s = -nu2 s := by
  obtain ⟨-, -, hr, l1, u1, l2, u2⟩ := strip_norms (strip_of_geo' hG)
  obtain ⟨e1, e2, e3, e4, -, -⟩ := ell_rad_eq hr
  rw [h] at l1 u1 l2 u2 e1 e2 e3 e4
  simp only [Real.sqrt_one, neg_mul, one_mul, div_one] at e1 e2 e3 e4
  refine ⟨by linarith, by linarith, by linarith, by linarith, e1, e2, e3, e4⟩

/-- For `z ≠ 0`: the imaginary part of `w` in terms of the angular momentum `Im (z̄ w)`. -/
theorem im_vel_bound (z w : ℂ) (hz : z ≠ 0) :
    |w.im| * ‖z‖ ≤ |(star z * w).im| + |z.im| * ‖w‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have key : w.im * ‖z‖ ^ 2 = z.re * (star z * w).im + z.im * (star z * w).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have b1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have b2 : |(star z * w).re| ≤ ‖z‖ * ‖w‖ := by
    have := Complex.abs_re_le_norm (star z * w)
    rwa [norm_mul, norm_star] at this
  have h3 : |w.im| * ‖z‖ ^ 2 ≤ ‖z‖ * |(star z * w).im| + |z.im| * (‖z‖ * ‖w‖) := by
    have := congrArg abs key
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)] at this
    rw [this]
    calc |z.re * (star z * w).im + z.im * (star z * w).re|
        ≤ |z.re * (star z * w).im| + |z.im * (star z * w).re| := abs_add_le _ _
      _ = |z.re| * |(star z * w).im| + |z.im| * |(star z * w).re| := by rw [abs_mul, abs_mul]
      _ ≤ ‖z‖ * |(star z * w).im| + |z.im| * (‖z‖ * ‖w‖) := by
          gcongr
  have h4 : (|w.im| * ‖z‖) * ‖z‖ ≤ (|(star z * w).im| + |z.im| * ‖w‖) * ‖z‖ := by nlinarith
  exact le_of_mul_le_mul_right h4 hz0

theorem norm_vel_sq {z w : ℂ} (hz : z ≠ 0) :
    ‖w‖ ^ 2 = ((star z * w).re / ‖z‖) ^ 2 + (star z * w).im ^ 2 / ‖z‖ ^ 2 :=
  norm_sq_split z w hz

/-- Velocity bound from `ν`, `A`: `‖du‖ ≤ 2B`. -/
theorem vel_bound {z w : ℂ} {B : ℝ} (hz : z ≠ 0) (hB : 0 ≤ B) (hn : 2/3 ≤ ‖z‖)
    (hx : |(star z * w).re / ‖z‖| ≤ B) (hy : |(star z * w).im| ≤ B) : ‖w‖ ≤ 2 * B := by
  have h := norm_vel_sq (w := w) hz
  have hz0 : 0 < ‖z‖ := by linarith
  have h1 : ((star z * w).re / ‖z‖) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 : (star z * w).im ^ 2 / ‖z‖ ^ 2 ≤ B ^ 2 * (9/4) := by
    rw [div_le_iff₀ (by positivity)]
    have : (star z * w).im ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith [sq_nonneg (‖z‖ - 2/3)]
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg w]

/-- For a state with `v` real positive: the imaginary part of `u` is `‖u‖ sin δ`. -/
theorem im_u_eq {s : HState} (hv0 : s.2.2.1.im = 0) (hvr : 0 < s.2.2.1.re) :
    s.1.im * s.2.2.1.re = ‖s.1‖ * s.2.2.1.re * Real.sin (antiAngle s) := by
  have h := im_syzygy s
  have hn : ‖s.2.2.1‖ = s.2.2.1.re := by
    have : s.2.2.1 = ((s.2.2.1.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hv0])
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvr]
    simp
  rw [hn] at h
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hv0] at h
  nlinarith

theorem im_u_bounds {s : HState} (hG : Geo s) (hv0 : s.2.2.1.im = 0) (hvr : 0 < s.2.2.1.re) :
    0 ≤ s.1.im ∧ s.1.im ≤ ‖s.1‖ * antiAngle s := by
  have h := im_u_eq hv0 hvr
  have hδ0 := hG.2.2.2.2.1
  have hδ1 := hG.2.2.2.2.2.1
  have hs0 : 0 ≤ Real.sin (antiAngle s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_gt_three])
  have hs1 : Real.sin (antiAngle s) ≤ antiAngle s := Real.sin_le hδ0
  have hu := norm_nonneg s.1
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (mul_nonneg hu hvr.le) hs0]
  · by_contra hc
    push Not at hc
    have : ‖s.1‖ * s.2.2.1.re * Real.sin (antiAngle s) ≤ ‖s.1‖ * s.2.2.1.re * antiAngle s :=
      mul_le_mul_of_nonneg_left hs1 (mul_nonneg hu hvr.le)
    nlinarith


theorem abs_div_le_of {x J M : ℝ} (hJ : 0 < J) (h : |x| ≤ M * J) : |x / J| ≤ M := by
  rw [abs_div, abs_of_pos hJ, div_le_iff₀ hJ]; exact h

/-- Static bounds for one core state. -/
theorem core_bounds {a c k B : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) {s : HState}
    (hG : Geo s) (hrr : rr s = 1) (hv0 : s.2.2.1.im = 0) (hvr : 0 < s.2.2.1.re)
    (hn1 : nu1 s ≤ B) (hn2 : nu2 s ≤ B) (hA : |Aq s| ≤ B) (hC : |Cq s| ≤ B)
    (hδ : 0 < antiAngle s) (hJ : k * antiAngle s ≤ Jq a c s)
    (hA1 : Jq a c s / 4 ≤ a * Aq s) (hA2 : a * Aq s ≤ 3 * Jq a c s / 4)
    (hC1 : Jq a c s / 4 ≤ c * Cq s) (hC2 : c * Cq s ≤ 3 * Jq a c s / 4) :
    0 < Jq a c s ∧ Jq a c s ≤ (a + c) * B ∧ 0 ≤ s.1.im / Jq a c s ∧
    s.1.im / Jq a c s ≤ 4 / (3 * k) ∧
    |s.2.1.im / Jq a c s| ≤ 3 / 2 * (3 / (4 * a) + 8 * B / (3 * k)) ∧
    |s.2.2.2.im / Jq a c s| ≤ 9 / (8 * c) ∧ ‖s.2.1‖ ≤ 2 * B ∧ ‖s.2.2.2‖ ≤ 2 * B := by
  obtain ⟨hu1, hu2, hv1, hv2, he1, he2, hr1, hr2⟩ := state_rr1 hG hrr
  have hB : 0 ≤ B := by linarith [hG.2.2.2.2.2.2.1]
  have hJ0 : 0 < Jq a c s := lt_of_lt_of_le (mul_pos hk hδ) hJ
  have hδJ : antiAngle s ≤ Jq a c s / k := by rw [le_div_iff₀ hk]; linarith
  obtain ⟨hi0, hi1⟩ := im_u_bounds hG hv0 hvr
  have hAq : 0 < Aq s := by
    by_contra hcon; have := not_lt.1 hcon; nlinarith
  have hCq : 0 < Cq s := by
    by_contra hcon; have := not_lt.1 hcon; nlinarith
  have hJle : Jq a c s ≤ (a + c) * B := by
    have h1 : a * Aq s ≤ a * B := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA) ha.le
    have h2 : c * Cq s ≤ c * B := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hC) hc.le
    unfold Jq; linarith
  -- imaginary part of u
  have hiu : s.1.im ≤ 4 / 3 * (Jq a c s / k) := by
    calc s.1.im ≤ ‖s.1‖ * antiAngle s := hi1
      _ ≤ 4 / 3 * (Jq a c s / k) :=
        mul_le_mul hu2 hδJ hδ.le (by norm_num)
  have hiu' : s.1.im / Jq a c s ≤ 4 / (3 * k) := by
    rw [div_le_iff₀ hJ0]
    calc s.1.im ≤ 4 / 3 * (Jq a c s / k) := hiu
      _ = 4 / (3 * k) * Jq a c s := by field_simp
  -- velocity bounds
  have hdu : ‖s.2.1‖ ≤ 2 * B := by
    refine vel_bound hG.1 hB hu1 ?_ ?_
    · have : (star s.1 * s.2.1).re / ‖s.1‖ = rad1 s := rfl
      rw [this, hr1, abs_neg, abs_of_nonneg (by linarith [hG.2.2.2.2.2.2.1])]; exact hn1
    · have : (star s.1 * s.2.1).im = ell1 s := rfl
      rw [this, he1, abs_neg]; exact hA
  have hdv : ‖s.2.2.2‖ ≤ 2 * B := by
    refine vel_bound hG.2.1 hB hv1 ?_ ?_
    · have : (star s.2.2.1 * s.2.2.2).re / ‖s.2.2.1‖ = rad2 s := rfl
      rw [this, hr2, abs_neg, abs_of_nonneg (by linarith [hG.2.2.2.2.2.2.2])]; exact hn2
    · have : (star s.2.2.1 * s.2.2.2).im = ell2 s := rfl
      rw [this, he2]; exact hC
  -- Im du
  have hIdu : |s.2.1.im / Jq a c s| ≤ 3 / 2 * (3 / (4 * a) + 8 * B / (3 * k)) := by
    apply abs_div_le_of hJ0
    have h := im_vel_bound s.1 s.2.1 hG.1
    have e1 : |(star s.1 * s.2.1).im| ≤ 3 / (4 * a) * Jq a c s := by
      have : (star s.1 * s.2.1).im = ell1 s := rfl
      rw [this, he1, abs_neg, abs_of_pos hAq, show 3 / (4 * a) * Jq a c s = (3 * Jq a c s / 4) / a
        by field_simp, le_div_iff₀ ha]
      linarith
    have e2 : |s.1.im| * ‖s.2.1‖ ≤ 4 / 3 * (Jq a c s / k) * (2 * B) := by
      rw [abs_of_nonneg hi0]
      exact mul_le_mul hiu hdu (norm_nonneg _) (by positivity)
    have e3 : 4 / 3 * (Jq a c s / k) * (2 * B) = 8 * B / (3 * k) * Jq a c s := by
      field_simp; ring
    have e4 : |s.2.1.im| * (2 / 3) ≤ |s.2.1.im| * ‖s.1‖ :=
      mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)
    nlinarith [abs_nonneg s.2.1.im]
  -- Im dv
  have hIdv : |s.2.2.2.im / Jq a c s| ≤ 9 / (8 * c) := by
    apply abs_div_le_of hJ0
    have h := im_vel_bound s.2.2.1 s.2.2.2 hG.2.1
    have e1 : |(star s.2.2.1 * s.2.2.2).im| ≤ 3 / (4 * c) * Jq a c s := by
      have : (star s.2.2.1 * s.2.2.2).im = ell2 s := rfl
      rw [this, he2, abs_of_pos hCq, show 3 / (4 * c) * Jq a c s = (3 * Jq a c s / 4) / c
        by field_simp, le_div_iff₀ hc]
      linarith
    rw [hv0, abs_zero, zero_mul, add_zero] at h
    have e4 : |s.2.2.2.im| * (2 / 3) ≤ |s.2.2.2.im| * ‖s.2.2.1‖ :=
      mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
    have e5 : 9 / (8 * c) * Jq a c s = 3 / 2 * (3 / (4 * c) * Jq a c s) := by field_simp; ring
    nlinarith [abs_nonneg s.2.2.2.im]
  exact ⟨hJ0, hJle, div_nonneg hi0 hJ0.le, hiu', hIdu, hIdv, hdu, hdv⟩


/-! ## 3. A core sequence -/

/-- A sequence of cores satisfying all the per-index hypotheses (including the cone estimates). -/
structure CoreSeq (a c k B : ℝ) where
  ε : ℕ → ℝ
  o : (j : ℕ) → Orbit (dominantMass a c (ε j))
  s : ℕ → ℝ
  t₂ : ℕ → ℝ
  Λ : ℕ → ℝ
  ω : ℕ → ℂ
  C : ℕ → HState
  hC : ∀ j, C j = relRS (o j) (s j) (Λ j) (ω j)
  ε_pos : ∀ j, 0 < ε j
  Λ_pos : ∀ j, 0 < Λ j
  ω_norm : ∀ j, ‖ω j‖ = 1
  s_lt : ∀ j, s j < t₂ j
  dom : ∀ j, Icc (s j) (t₂ j) ⊆ (o j).domain
  area_ne : ∀ j, ∀ t ∈ Ioo (s j) (t₂ j), area ((o j).q t) ≠ 0
  area_zero : ∀ j, area ((o j).q (t₂ j)) = 0
  middle : ∀ j, Middle ((o j).q (t₂ j)) 1
  geo : ∀ j, Geo (C j)
  v_im : ∀ j, (C j).2.2.1.im = 0
  v_re : ∀ j, 0 < (C j).2.2.1.re
  rr_one : ∀ j, rr (C j) = 1
  face : ∀ j, ‖(C j).1‖ / ‖(C j).2.2.1‖ = 1 / 2 ∨ ‖(C j).1‖ / ‖(C j).2.2.1‖ = 2 ∨
    antiAngle (C j) = 1 / 10 ∨ nu1 (C j) = 1 / 2 ∨ nu2 (C j) = 1 / 2
  anti_pos : ∀ j, 0 < antiAngle (C j)
  cone_J : ∀ j, k * antiAngle (C j) ≤ Jq a c (C j)
  nu1_le : ∀ j, nu1 (C j) ≤ B
  nu2_le : ∀ j, nu2 (C j) ≤ B
  A_le : ∀ j, |Aq (C j)| ≤ B
  C_le : ∀ j, |Cq (C j)| ≤ B
  coneA1 : ∀ j, Jq a c (C j) / 4 ≤ a * Aq (C j)
  coneA2 : ∀ j, a * Aq (C j) ≤ 3 * Jq a c (C j) / 4
  coneC1 : ∀ j, Jq a c (C j) / 4 ≤ c * Cq (C j)
  coneC2 : ∀ j, c * Cq (C j) ≤ 3 * Jq a c (C j) / 4

/-- Reindexing of a core sequence. -/
def CoreSeq.comp {a c k B : ℝ} (S : CoreSeq a c k B) (φ : ℕ → ℕ) : CoreSeq a c k B where
  ε := fun j => S.ε (φ j)
  o := fun j => S.o (φ j)
  s := fun j => S.s (φ j)
  t₂ := fun j => S.t₂ (φ j)
  Λ := fun j => S.Λ (φ j)
  ω := fun j => S.ω (φ j)
  C := fun j => S.C (φ j)
  hC := fun j => S.hC (φ j)
  ε_pos := fun j => S.ε_pos (φ j)
  Λ_pos := fun j => S.Λ_pos (φ j)
  ω_norm := fun j => S.ω_norm (φ j)
  s_lt := fun j => S.s_lt (φ j)
  dom := fun j => S.dom (φ j)
  area_ne := fun j => S.area_ne (φ j)
  area_zero := fun j => S.area_zero (φ j)
  middle := fun j => S.middle (φ j)
  geo := fun j => S.geo (φ j)
  v_im := fun j => S.v_im (φ j)
  v_re := fun j => S.v_re (φ j)
  rr_one := fun j => S.rr_one (φ j)
  face := fun j => S.face (φ j)
  anti_pos := fun j => S.anti_pos (φ j)
  cone_J := fun j => S.cone_J (φ j)
  nu1_le := fun j => S.nu1_le (φ j)
  nu2_le := fun j => S.nu2_le (φ j)
  A_le := fun j => S.A_le (φ j)
  C_le := fun j => S.C_le (φ j)
  coneA1 := fun j => S.coneA1 (φ j)
  coneA2 := fun j => S.coneA2 (φ j)
  coneC1 := fun j => S.coneC1 (φ j)
  coneC2 := fun j => S.coneC2 (φ j)

theorem relRS_cross {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) (hω : ‖ω‖ = 1) :
    (star (relRS o s l ω).1 * (relRS o s l ω).2.2.1).im =
      l ^ 2 * (star (relState o s).1 * (relState o s).2.2.1).im := by
  rw [relRS_fst, relRS_dv]
  have h : star (((l : ℝ) : ℂ) * (ω * (o.q s 0 - o.q s 1))) * (((l : ℝ) : ℂ) * (ω * (o.q s 2 - o.q s 1)))
      = ((l ^ 2 : ℝ) : ℂ) * ((star ω * ω) * (star (o.q s 0 - o.q s 1) * (o.q s 2 - o.q s 1))) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [h, star_mul_self_of_norm_eq_one hω, one_mul, Complex.im_ofReal_mul]
  rfl

theorem continuous_swapSt : Continuous swapSt := by
  unfold swapSt; fun_prop

theorem limit_basic {a c k B : ℝ} (S : CoreSeq a c k B) (hε0 : Tendsto S.ε atTop (𝓝 0))
    (hE1 : Tendsto (fun j => eKep1 a (S.ε j) (S.C j)) atTop (𝓝 0))
    (hE2 : Tendsto (fun j => eKep2 c (S.ε j) (S.C j)) atTop (𝓝 0))
    {Cs : HState} (hCt : Tendsto S.C atTop (𝓝 Cs)) :
    Cs.1 ≠ 0 ∧ Cs.2.2.1 ≠ 0 ∧ Geo Cs ∧ rr Cs = 1 ∧ ‖Cs.2.1‖ ^ 2 / 2 = 1 / ‖Cs.1‖ ∧
      ‖Cs.2.2.2‖ ^ 2 / 2 = 1 / ‖Cs.2.2.1‖ ∧ Cs.2.2.1.im = 0 ∧ 2 / 3 ≤ Cs.2.2.1.re := by
  have tu : Tendsto (fun j => ‖(S.C j).1‖) atTop (𝓝 ‖Cs.1‖) :=
    (continuous_norm.tendsto _).comp ((continuous_fst.tendsto _).comp hCt)
  have tdu : Tendsto (fun j => ‖(S.C j).2.1‖) atTop (𝓝 ‖Cs.2.1‖) :=
    (continuous_norm.tendsto _).comp ((continuous_fst.tendsto _).comp
      ((continuous_snd.tendsto _).comp hCt))
  have tv : Tendsto (fun j => ‖(S.C j).2.2.1‖) atTop (𝓝 ‖Cs.2.2.1‖) :=
    (continuous_norm.tendsto _).comp ((continuous_fst.tendsto _).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hCt)))
  have tdv : Tendsto (fun j => ‖(S.C j).2.2.2‖) atTop (𝓝 ‖Cs.2.2.2‖) :=
    (continuous_norm.tendsto _).comp ((continuous_snd.tendsto _).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hCt)))
  have hu23 : 2 / 3 ≤ ‖Cs.1‖ :=
    ge_of_tendsto' tu (fun j => (state_rr1 (S.geo j) (S.rr_one j)).1)
  have hv23 : 2 / 3 ≤ ‖Cs.2.2.1‖ :=
    ge_of_tendsto' tv (fun j => (state_rr1 (S.geo j) (S.rr_one j)).2.2.1)
  have hu0 : Cs.1 ≠ 0 := fun h => by rw [h, norm_zero] at hu23; linarith
  have hv0 : Cs.2.2.1 ≠ 0 := fun h => by rw [h, norm_zero] at hv23; linarith
  have hG : Geo Cs := geo_of_limit hCt hu0 hv0 (Eventually.of_forall S.geo)
  have hrr : rr Cs = 1 :=
    tendsto_nhds_unique ((continuousAt_rr Cs).tendsto.comp hCt)
      (by simp only [Function.comp_def, S.rr_one]; exact tendsto_const_nhds)
  have hn1 : ‖Cs.1‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hn2 : ‖Cs.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have hk1 : Tendsto (fun j => ‖(S.C j).2.1‖ ^ 2 / 2 - (1 + S.ε j * a) / ‖(S.C j).1‖) atTop
      (𝓝 (‖Cs.2.1‖ ^ 2 / 2 - (1 + 0 * a) / ‖Cs.1‖)) :=
    ((tdu.pow 2).div_const 2).sub ((tendsto_const_nhds.add (hε0.mul_const a)).div tu hn1)
  have hk2 : Tendsto (fun j => ‖(S.C j).2.2.2‖ ^ 2 / 2 - (1 + S.ε j * c) / ‖(S.C j).2.2.1‖) atTop
      (𝓝 (‖Cs.2.2.2‖ ^ 2 / 2 - (1 + 0 * c) / ‖Cs.2.2.1‖)) :=
    ((tdv.pow 2).div_const 2).sub ((tendsto_const_nhds.add (hε0.mul_const c)).div tv hn2)
  have e1 := tendsto_nhds_unique hk1 hE1
  have e2 := tendsto_nhds_unique hk2 hE2
  have hvim : Cs.2.2.1.im = 0 := by
    have t : Tendsto (fun j => (S.C j).2.2.1.im) atTop (𝓝 Cs.2.2.1.im) :=
      (Complex.continuous_im.tendsto _).comp ((continuous_fst.tendsto _).comp
        ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hCt)))
    exact tendsto_nhds_unique t (by simp only [S.v_im]; exact tendsto_const_nhds)
  have hvre : 2 / 3 ≤ Cs.2.2.1.re := by
    have t : Tendsto (fun j => (S.C j).2.2.1.re) atTop (𝓝 Cs.2.2.1.re) :=
      (Complex.continuous_re.tendsto _).comp ((continuous_fst.tendsto _).comp
        ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hCt)))
    refine ge_of_tendsto' t (fun j => ?_)
    have hn : ‖(S.C j).2.2.1‖ = (S.C j).2.2.1.re := by
      have : (S.C j).2.2.1 = (((S.C j).2.2.1.re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [S.v_im j])
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (S.v_re j)]
      simp
    rw [← hn]; exact (state_rr1 (S.geo j) (S.rr_one j)).2.2.1
  refine ⟨hu0, hv0, hG, hrr, ?_, ?_, hvim, hvre⟩
  · simp only [zero_mul, add_zero] at e1
    have : ‖Cs.2.1‖ ^ 2 / 2 - 1 / ‖Cs.1‖ = 0 := by simpa using e1
    linarith
  · simp only [zero_mul, add_zero] at e2
    have : ‖Cs.2.2.2‖ ^ 2 / 2 - 1 / ‖Cs.2.2.1‖ = 0 := by simpa using e2
    linarith


theorem cross_im_nonpos {s : HState} (hG : Geo s) : (star s.1 * s.2.2.1).im ≤ 0 := by
  rw [im_syzygy]
  have hδ0 := hG.2.2.2.2.1
  have hδ1 := hG.2.2.2.2.2.1
  have hs0 : 0 ≤ Real.sin (antiAngle s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_gt_three])
  have := mul_nonneg (mul_nonneg (norm_nonneg s.1) (norm_nonneg s.2.2.1)) hs0
  linarith

theorem core_limit_pos {a c k B : ℝ} (ha : 0 < a) (hc : 0 < c) (S : CoreSeq a c k B)
    (hε0 : Tendsto S.ε atTop (𝓝 0))
    (hE1 : Tendsto (fun j => eKep1 a (S.ε j) (S.C j)) atTop (𝓝 0))
    (hE2 : Tendsto (fun j => eKep2 c (S.ε j) (S.C j)) atTop (𝓝 0))
    {Cs : HState} (Js : ℝ) (hCt : Tendsto S.C atTop (𝓝 Cs))
    (hJt : Tendsto (fun j => Jq a c (S.C j)) atTop (𝓝 Js)) (hJs : 0 < Js) : False := by
  obtain ⟨hu0, hv0, hG, hrr, he1, he2, hvim, hvre⟩ := limit_basic S hε0 hE1 hE2 hCt
  have hcl1 : Continuous ell1 := by unfold ell1; fun_prop
  have hcl2 : Continuous ell2 := by unfold ell2; fun_prop
  have t1 : Tendsto (fun j => a * ell1 (S.C j)) atTop (𝓝 (a * ell1 Cs)) :=
    ((hcl1.tendsto _).comp hCt).const_mul a
  have t2 : Tendsto (fun j => c * ell2 (S.C j)) atTop (𝓝 (c * ell2 Cs)) :=
    ((hcl2.tendsto _).comp hCt).const_mul c
  have l1 : a * ell1 Cs ≤ -(Js / 4) :=
    le_of_tendsto_of_tendsto' t1 (hJt.div_const 4).neg (fun j => by
      have := (state_rr1 (S.geo j) (S.rr_one j)).2.2.2.2.1
      have h2 := S.coneA1 j
      show a * ell1 (S.C j) ≤ -(Jq a c (S.C j) / 4)
      rw [this]; linarith)
  have l2 : Js / 4 ≤ c * ell2 Cs :=
    le_of_tendsto_of_tendsto' (hJt.div_const 4) t2 (fun j => by
      have := (state_rr1 (S.geo j) (S.rr_one j)).2.2.2.2.2.1
      have h2 := S.coneC1 j
      show Jq a c (S.C j) / 4 ≤ c * ell2 (S.C j)
      rw [this]; linarith)
  have hℓu : (star Cs.1 * Cs.2.1).im < 0 := by
    have : ell1 Cs = (star Cs.1 * Cs.2.1).im := rfl
    rw [← this]
    by_contra hcon
    have := not_lt.1 hcon
    nlinarith
  have hℓv : 0 < (star Cs.2.2.1 * Cs.2.2.2).im := by
    have : ell2 Cs = (star Cs.2.2.1 * Cs.2.2.2).im := rfl
    rw [← this]
    by_contra hcon
    have := not_lt.1 hcon
    nlinarith
  have hre : (star Cs.1 * Cs.2.1).re ≤ 0 := by
    have hc3 : Continuous fun s : HState => (star s.1 * s.2.1).re := by fun_prop
    refine le_of_tendsto' ((hc3.tendsto _).comp hCt) (fun j => ?_)
    have h1 : (star (S.C j).1 * (S.C j).2.1).re / ‖(S.C j).1‖ = -nu1 (S.C j) :=
      (state_rr1 (S.geo j) (S.rr_one j)).2.2.2.2.2.2.1
    have h2 : 0 < ‖(S.C j).1‖ := by
      have := (state_rr1 (S.geo j) (S.rr_one j)).1; linarith
    have h3 : (star (S.C j).1 * (S.C j).2.1).re ≤ 0 := by
      have := (S.geo j).2.2.2.2.2.2.1
      rw [div_eq_iff h2.ne'] at h1
      nlinarith
    exact h3
  have hgood : ‖Cs.2.1‖ ^ 2 / 2 - 1 / ‖Cs.1‖ < 0 ∨ ‖Cs.2.2.2‖ ^ 2 / 2 - 1 / ‖Cs.2.2.1‖ < 0 ∨
      (‖Cs.2.1‖ ^ 2 / 2 - 1 / ‖Cs.1‖ = 0 ∧ (star Cs.1 * Cs.2.1).re ≤ 0) ∨
      (‖Cs.2.2.2‖ ^ 2 / 2 - 1 / ‖Cs.2.2.1‖ = 0 ∧ (star Cs.2.2.1 * Cs.2.2.2).re ≤ 0) :=
    Or.inr (Or.inr (Or.inl ⟨by linarith, hre⟩))
  have hw : (star Cs.1 * Cs.2.2.1).im ≤ 0 := cross_im_nonpos hG
  have hwr : (star Cs.1 * Cs.2.2.1).re < 0 := by
    have h := geo_re_lower hG
    have p1 : 0 < ‖Cs.1‖ := norm_pos_iff.2 hu0
    have p2 : 0 < ‖Cs.2.2.1‖ := norm_pos_iff.2 hv0
    nlinarith [mul_pos p1 p2]
  obtain ⟨δ, hδ, hcone⟩ := cone_orbit_general a c ha hc Cs.1 Cs.2.1 Cs.2.2.1 Cs.2.2.2 hu0 hv0 hℓu
    hℓv hgood hw hwr
  have e0 : ∀ᶠ j in atTop, S.ε j < δ := hε0.eventually (gt_mem_nhds hδ)
  have eC : ∀ᶠ j in atTop, dist (S.C j) Cs < δ := Metric.tendsto_nhds.1 hCt δ hδ
  obtain ⟨j, hj0, hjC⟩ := (e0.and eC).exists
  refine hcone (S.ε j) (S.ε_pos j) hj0 (S.o j) (S.s j) (S.t₂ j) (S.Λ j) (S.ω j) (S.Λ_pos j)
    (S.ω_norm j) (S.s_lt j) (S.dom j) (S.area_ne j) (S.area_zero j) ?_ ?_ (S.middle j)
  · have h := relRS_cross (S.o j) (S.s j) (S.Λ j) (S.ω j) (S.ω_norm j)
    rw [← S.hC j] at h
    have h1 := cross_im_nonpos (S.geo j)
    have h2 : 0 < S.Λ j ^ 2 := by have := S.Λ_pos j; positivity
    by_contra hcon
    have := not_le.1 hcon
    nlinarith
  · rw [← S.hC j]; exact hjC


theorem norm_of_im_zero {z : ℂ} (h : z.im = 0) : ‖z‖ = |z.re| := by
  have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  simp

set_option maxHeartbeats 1600000 in
theorem core_limit_zero {a c k B : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (S : CoreSeq a c k B)
    (hε0 : Tendsto S.ε atTop (𝓝 0))
    (hE1 : Tendsto (fun j => eKep1 a (S.ε j) (S.C j)) atTop (𝓝 0))
    (hE2 : Tendsto (fun j => eKep2 c (S.ε j) (S.C j)) atTop (𝓝 0))
    {Cs : HState} (μ1 μ2 μ3 : ℝ) (hCt : Tendsto S.C atTop (𝓝 Cs))
    (hJt : Tendsto (fun j => Jq a c (S.C j)) atTop (𝓝 0))
    (h1 : Tendsto (fun j => (S.C j).1.im / Jq a c (S.C j)) atTop (𝓝 μ1))
    (h2 : Tendsto (fun j => (S.C j).2.1.im / Jq a c (S.C j)) atTop (𝓝 μ2))
    (h3 : Tendsto (fun j => (S.C j).2.2.2.im / Jq a c (S.C j)) atTop (𝓝 μ3)) : False := by
  obtain ⟨hu0, hv0, hG, hrr, he1, he2, hvim, hvre⟩ := limit_basic S hε0 hE1 hE2 hCt
  have hJpos : ∀ j, 0 < Jq a c (S.C j) := fun j =>
    lt_of_lt_of_le (mul_pos hk (S.anti_pos j)) (S.cone_J j)
  -- the imaginary parts of the limit vanish
  have hu_im : Cs.1.im = 0 := by
    have t : Tendsto (fun j => (S.C j).1.im) atTop (𝓝 Cs.1.im) :=
      (Complex.continuous_im.tendsto _).comp ((continuous_fst.tendsto _).comp hCt)
    have t' : Tendsto (fun j => (S.C j).1.im) atTop (𝓝 (μ1 * 0)) :=
      (h1.mul hJt).congr (fun j => div_mul_cancel₀ _ (hJpos j).ne')
    rw [mul_zero] at t'
    exact tendsto_nhds_unique t t'
  have hdu_im : Cs.2.1.im = 0 := by
    have t : Tendsto (fun j => (S.C j).2.1.im) atTop (𝓝 Cs.2.1.im) :=
      (Complex.continuous_im.tendsto _).comp ((continuous_fst.tendsto _).comp
        ((continuous_snd.tendsto _).comp hCt))
    have t' : Tendsto (fun j => (S.C j).2.1.im) atTop (𝓝 (μ2 * 0)) :=
      (h2.mul hJt).congr (fun j => div_mul_cancel₀ _ (hJpos j).ne')
    rw [mul_zero] at t'
    exact tendsto_nhds_unique t t'
  have hdv_im : Cs.2.2.2.im = 0 := by
    have t : Tendsto (fun j => (S.C j).2.2.2.im) atTop (𝓝 Cs.2.2.2.im) :=
      (Complex.continuous_im.tendsto _).comp ((continuous_snd.tendsto _).comp
        ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hCt)))
    have t' : Tendsto (fun j => (S.C j).2.2.2.im) atTop (𝓝 (μ3 * 0)) :=
      (h3.mul hJt).congr (fun j => div_mul_cancel₀ _ (hJpos j).ne')
    rw [mul_zero] at t'
    exact tendsto_nhds_unique t t'
  -- real coordinates
  obtain ⟨ρ₁, hρ₁d⟩ : ∃ ρ₁ : ℝ, ρ₁ = -Cs.1.re := ⟨_, rfl⟩
  obtain ⟨ρ₂, hρ₂d⟩ : ∃ ρ₂ : ℝ, ρ₂ = Cs.2.2.1.re := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁d⟩ : ∃ U₁ : ℝ, U₁ = Cs.2.1.re := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂d⟩ : ∃ V₂ : ℝ, V₂ = Cs.2.2.2.re := ⟨_, rfl⟩
  have hρ₂2 : 2 / 3 ≤ ρ₂ := by rw [hρ₂d]; exact hvre
  have hρ₂pos : 0 < ρ₂ := by linarith
  have hlow := geo_re_lower hG
  have hsre : (star Cs.1 * Cs.2.2.1).re = Cs.1.re * Cs.2.2.1.re := by
    simp [Complex.mul_re, hu_im, hvim]
  have hρ₁pos : 0 < ρ₁ := by
    have p1 : 0 < ‖Cs.1‖ := norm_pos_iff.2 hu0
    have p2 : 0 < ‖Cs.2.2.1‖ := norm_pos_iff.2 hv0
    rw [hsre] at hlow
    have : Cs.1.re * Cs.2.2.1.re < 0 := by nlinarith [mul_pos p1 p2]
    rw [hρ₁d]
    by_contra hcon
    have h0 : 0 ≤ Cs.1.re := by linarith [not_lt.1 hcon]
    nlinarith
  have hnu : ‖Cs.1‖ = ρ₁ := by
    rw [norm_of_im_zero hu_im, hρ₁d, abs_of_neg (by linarith)]
  have hnv : ‖Cs.2.2.1‖ = ρ₂ := by rw [norm_of_im_zero hvim, hρ₂d, abs_of_pos (by linarith)]
  have hsum : ρ₁ + ρ₂ = 2 := by
    have : rr Cs = (‖Cs.1‖ + ‖Cs.2.2.1‖) / 2 := rfl
    rw [hrr, hnu, hnv] at this; linarith
  have hr1 := hG.2.2.1
  have hr2 := hG.2.2.2.1
  rw [hnu, hnv, le_div_iff₀ hρ₂pos] at hr1
  rw [hnu, hnv, div_le_iff₀ hρ₂pos] at hr2
  have hρ₁lo : 2 / 3 ≤ ρ₁ := by linarith
  have hρ₁hi : ρ₁ ≤ 4 / 3 := by linarith
  have hρ₂hi : ρ₂ ≤ 4 / 3 := by linarith
  have hdu_n : ‖Cs.2.1‖ ^ 2 = U₁ ^ 2 := by
    rw [norm_of_im_zero hdu_im, sq_abs, hU₁d]
  have hdv_n : ‖Cs.2.2.2‖ ^ 2 = V₂ ^ 2 := by
    rw [norm_of_im_zero hdv_im, sq_abs, hV₂d]
  have hUe : U₁ ^ 2 / 2 = 1 / ρ₁ := by rw [← hdu_n, ← hnu]; exact he1
  have hVe : V₂ ^ 2 / 2 = 1 / ρ₂ := by rw [← hdv_n, ← hnv]; exact he2
  have hUsq : 3 / 2 ≤ U₁ ^ 2 := by
    have : 3 / 4 ≤ 1 / ρ₁ := by rw [le_div_iff₀ hρ₁pos]; linarith
    linarith
  have hVsq : 3 / 2 ≤ V₂ ^ 2 := by
    have : 3 / 4 ≤ 1 / ρ₂ := by rw [le_div_iff₀ hρ₂pos]; linarith
    linarith
  -- the radial parameters
  have hn1 : nu1 Cs = U₁ := by
    have e : (star Cs.1 * Cs.2.1).re = Cs.1.re * Cs.2.1.re := by
      simp [Complex.mul_re, hu_im, hdu_im]
    unfold nu1 rad1
    rw [hrr, Real.sqrt_one, e, hnu, hU₁d]
    have : Cs.1.re = -ρ₁ := by linarith
    rw [this]
    field_simp
  have hn2 : nu2 Cs = -V₂ := by
    have e : (star Cs.2.2.1 * Cs.2.2.2).re = Cs.2.2.1.re * Cs.2.2.2.re := by
      simp [Complex.mul_re, hvim, hdv_im]
    unfold nu2 rad2
    rw [hrr, Real.sqrt_one, e, hnv, hV₂d]
    rw [← hρ₂d]
    field_simp
  have hU12 : 1 / 2 < U₁ := by
    have := hG.2.2.2.2.2.2.1
    rw [hn1] at this
    nlinarith
  have hV12 : V₂ < -(1 / 2) := by
    have := hG.2.2.2.2.2.2.2
    rw [hn2] at this
    nlinarith
  -- eventual face
  have ev1 : ∀ᶠ j in atTop, antiAngle (S.C j) < 1 / 10 := by
    have : ∀ᶠ j in atTop, Jq a c (S.C j) / k < 1 / 10 := by
      have := (hJt.div_const k).eventually (gt_mem_nhds (show (0:ℝ) / k < 1 / 10 by
        rw [zero_div]; norm_num))
      exact this
    filter_upwards [this] with j hj
    have h := S.cone_J j
    have : antiAngle (S.C j) ≤ Jq a c (S.C j) / k := by rw [le_div_iff₀ hk]; linarith
    linarith
  have ev2 : ∀ᶠ j in atTop, 1 / 2 < nu1 (S.C j) := by
    have t : Tendsto (fun j => nu1 (S.C j)) atTop (𝓝 (nu1 Cs)) :=
      (continuousAt_nu1 hu0).tendsto.comp hCt
    rw [hn1] at t
    exact t.eventually (lt_mem_nhds hU12)
  have ev3 : ∀ᶠ j in atTop, 1 / 2 < nu2 (S.C j) := by
    have t : Tendsto (fun j => nu2 (S.C j)) atTop (𝓝 (nu2 Cs)) :=
      (continuousAt_nu2 hv0).tendsto.comp hCt
    rw [hn2] at t
    exact t.eventually (lt_mem_nhds (by linarith))
  have hratio : ρ₁ / ρ₂ = 1 / 2 ∨ ρ₁ / ρ₂ = 2 := by
    have t : Tendsto (fun j => ‖(S.C j).1‖ / ‖(S.C j).2.2.1‖) atTop (𝓝 (‖Cs.1‖ / ‖Cs.2.2.1‖)) :=
      (continuousAt_ratio hv0).tendsto.comp hCt
    rw [hnu, hnv] at t
    have hcl : IsClosed ({1 / 2, 2} : Set ℝ) := (Set.toFinite _).isClosed
    have hm : ρ₁ / ρ₂ ∈ ({1 / 2, 2} : Set ℝ) := by
      refine hcl.mem_of_tendsto t ?_
      filter_upwards [ev1, ev2, ev3] with j e1 e2 e3
      rcases S.face j with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · linarith
      · linarith
      · linarith
    simpa using hm
  -- the divided angular momenta
  have F3 : 0 ≤ μ1 := by
    refine ge_of_tendsto' h1 (fun j => ?_)
    exact div_nonneg (im_u_bounds (S.geo j) (S.v_im j) (S.v_re j)).1 (hJpos j).le
  have tdu_re : Tendsto (fun j => (S.C j).2.1.re) atTop (𝓝 Cs.2.1.re) :=
    (Complex.continuous_re.tendsto _).comp ((continuous_fst.tendsto _).comp
      ((continuous_snd.tendsto _).comp hCt))
  have tu_re : Tendsto (fun j => (S.C j).1.re) atTop (𝓝 Cs.1.re) :=
    (Complex.continuous_re.tendsto _).comp ((continuous_fst.tendsto _).comp hCt)
  have tv_re : Tendsto (fun j => (S.C j).2.2.1.re) atTop (𝓝 Cs.2.2.1.re) :=
    (Complex.continuous_re.tendsto _).comp ((continuous_fst.tendsto _).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hCt)))
  have F1 : 1 / (4 * a) ≤ ρ₁ * μ2 + U₁ * μ1 := by
    have t : Tendsto (fun j => (S.C j).1.im / Jq a c (S.C j) * (S.C j).2.1.re -
        (S.C j).1.re * ((S.C j).2.1.im / Jq a c (S.C j))) atTop
        (𝓝 (μ1 * Cs.2.1.re - Cs.1.re * μ2)) :=
      (h1.mul tdu_re).sub (tu_re.mul h2)
    have key : ∀ j, 1 / (4 * a) ≤ (S.C j).1.im / Jq a c (S.C j) * (S.C j).2.1.re -
        (S.C j).1.re * ((S.C j).2.1.im / Jq a c (S.C j)) := by
      intro j
      have hAq : Aq (S.C j) = (S.C j).1.im * (S.C j).2.1.re - (S.C j).1.re * (S.C j).2.1.im := by
        have := (state_rr1 (S.geo j) (S.rr_one j)).2.2.2.2.1
        have e : ell1 (S.C j) = (S.C j).1.re * (S.C j).2.1.im - (S.C j).1.im * (S.C j).2.1.re := by
          simp [ell1, Complex.mul_im]; ring
        linarith
      have hJ := hJpos j
      have e : (S.C j).1.im / Jq a c (S.C j) * (S.C j).2.1.re -
          (S.C j).1.re * ((S.C j).2.1.im / Jq a c (S.C j)) = Aq (S.C j) / Jq a c (S.C j) := by
        rw [hAq]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) hJ]
      have := S.coneA1 j
      nlinarith
    have hle := ge_of_tendsto' t key
    have : μ1 * Cs.2.1.re - Cs.1.re * μ2 = ρ₁ * μ2 + U₁ * μ1 := by
      rw [hρ₁d, hU₁d]; ring
    rw [this] at hle; exact hle
  have F2 : 1 / (4 * c) ≤ ρ₂ * μ3 := by
    have t : Tendsto (fun j => (S.C j).2.2.1.re * ((S.C j).2.2.2.im / Jq a c (S.C j))) atTop
        (𝓝 (Cs.2.2.1.re * μ3)) := tv_re.mul h3
    have key : ∀ j, 1 / (4 * c) ≤ (S.C j).2.2.1.re * ((S.C j).2.2.2.im / Jq a c (S.C j)) := by
      intro j
      have hCq : Cq (S.C j) = (S.C j).2.2.1.re * (S.C j).2.2.2.im := by
        have := (state_rr1 (S.geo j) (S.rr_one j)).2.2.2.2.2.1
        have e : ell2 (S.C j) = (S.C j).2.2.1.re * (S.C j).2.2.2.im := by
          simp [ell2, Complex.mul_im, S.v_im j]
        linarith
      have hJ := hJpos j
      have e : (S.C j).2.2.1.re * ((S.C j).2.2.2.im / Jq a c (S.C j)) =
          Cq (S.C j) / Jq a c (S.C j) := by
        rw [hCq]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) hJ]
      have := S.coneC1 j
      nlinarith
    have hle := ge_of_tendsto' t key
    rw [← hρ₂d] at hle; exact hle
  have hF1 : 0 < ρ₁ * μ2 + U₁ * μ1 := lt_of_lt_of_le (by positivity) F1
  have hF2 : 0 < ρ₂ * μ3 := lt_of_lt_of_le (by positivity) F2
  have hCs : Cs = (-(ρ₁ : ℂ), (U₁ : ℂ), (ρ₂ : ℂ), (V₂ : ℂ)) := by
    refine Prod.ext (Complex.ext (by simp [hρ₁d]) (by simp [hu_im])) (Prod.ext
      (Complex.ext (by simp [hU₁d]) (by simp [hdu_im])) (Prod.ext
      (Complex.ext (by simp [hρ₂d]) (by simp [hvim])) (Complex.ext (by simp [hV₂d])
        (by simp [hdv_im]))))
  have hJt' : ∀ j, 0 < Jq a c (S.C j) := hJpos
  have hcross : ∀ j, (star (S.C j).1 * (S.C j).2.2.1).im ≤ 0 := fun j => cross_im_nonpos (S.geo j)
  rcases hratio with hA | hA
  · -- the first body is closer
    have hlt : ρ₁ < ρ₂ := by
      rw [div_eq_iff hρ₂pos.ne'] at hA; linarith
    refine seq_wing a c ρ₁ ρ₂ U₁ V₂ μ1 μ2 0 μ3 ha hc hρ₁pos hlt (by linarith) (by linarith) hUe
      hVe hF1 (by rw [mul_zero, sub_zero]; exact hF2.le)
      (by rw [mul_zero, zero_add]; exact mul_nonneg hρ₂pos.le F3) S.ε S.ε_pos hε0 (fun j => dominantMass a c (S.ε j))
      (fun j => rfl) S.o S.s S.t₂ S.Λ (fun j => Jq a c (S.C j)) S.ω S.Λ_pos S.ω_norm hJt' S.s_lt
      S.dom S.area_ne S.area_zero ?_ ?_ ?_ ?_ ?_ ?_ S.middle
    · rw [← hCs]; exact hCt.congr (fun j => S.hC j)
    · exact h1.congr (fun j => by rw [S.hC j])
    · exact h2.congr (fun j => by rw [S.hC j])
    · refine tendsto_const_nhds.congr (fun j => ?_)
      rw [← S.hC j]
      simp [S.v_im j]
    · exact h3.congr (fun j => by rw [S.hC j])
    · intro j; rw [← S.hC j]; exact hcross j
  · -- the second body is closer: exchange the outer bodies
    have hlt : ρ₂ < ρ₁ := by
      rw [div_eq_iff hρ₂pos.ne'] at hA; linarith
    have hsw : ∀ j, relRS (exch (S.o j)) (S.s j) (S.Λ j) (star (S.ω j)) = swapSt (S.C j) :=
      fun j => by rw [relRS_exch, S.hC]
    have hCs' : swapSt Cs = (-(ρ₂ : ℂ), ((-V₂ : ℝ) : ℂ), (ρ₁ : ℂ), ((-U₁ : ℝ) : ℂ)) := by
      rw [hCs]; simp [swapSt]
    refine seq_wing c a ρ₂ ρ₁ (-V₂) (-U₁) 0 μ3 μ1 μ2 hc ha hρ₂pos hlt (by linarith) (by linarith)
      (by rw [neg_sq]; exact hVe) (by rw [neg_sq]; exact hUe) (by rw [mul_zero, add_zero]; exact hF2)
      (by rw [neg_mul, sub_neg_eq_add]; exact hF1.le)
      (by rw [mul_zero, add_zero]; exact mul_nonneg hρ₂pos.le F3) S.ε S.ε_pos hε0 (fun j => flipMass (dominantMass a c (S.ε j)))
      (fun j => flipMass_dominantMass a c (S.ε j)) (fun j => exch (S.o j)) S.s S.t₂ S.Λ
      (fun j => Jq a c (S.C j)) (fun j => star (S.ω j)) S.Λ_pos (fun j => by simp [S.ω_norm j])
      hJt' S.s_lt (fun j => S.dom j) (fun j t ht => by rw [exch_area]; exact S.area_ne j t ht)
      (fun j => by rw [exch_area]; exact S.area_zero j) ?_ ?_ ?_ ?_ ?_ ?_
      (fun j => (exch_middle _ _ _).2 (S.middle j))
    · rw [← hCs']
      exact (((continuous_swapSt.tendsto Cs).comp hCt).congr (fun j => (hsw j).symm))
    · refine tendsto_const_nhds.congr (fun j => ?_)
      rw [hsw j]
      simp [swapSt, S.v_im j]
    · refine h3.congr (fun j => ?_)
      rw [hsw j]
      simp [swapSt]
    · refine h1.congr (fun j => ?_)
      rw [hsw j]
      simp [swapSt]
    · refine h2.congr (fun j => ?_)
      rw [hsw j]
      simp [swapSt]
    · intro j
      rw [hsw j]
      have := hcross j
      simp only [swapSt, Complex.mul_im, Complex.star_def, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im] at this ⊢
      linarith


/-- The limit analysis: a convergent core sequence with convergent divided data is impossible. -/
theorem core_limit {a c k B : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (S : CoreSeq a c k B)
    (hε0 : Tendsto S.ε atTop (𝓝 0))
    (hE1 : Tendsto (fun j => eKep1 a (S.ε j) (S.C j)) atTop (𝓝 0))
    (hE2 : Tendsto (fun j => eKep2 c (S.ε j) (S.C j)) atTop (𝓝 0))
    (Cs : HState) (Js μ1 μ2 μ3 : ℝ)
    (hCt : Tendsto S.C atTop (𝓝 Cs))
    (hJt : Tendsto (fun j => Jq a c (S.C j)) atTop (𝓝 Js))
    (h1 : Tendsto (fun j => (S.C j).1.im / Jq a c (S.C j)) atTop (𝓝 μ1))
    (h2 : Tendsto (fun j => (S.C j).2.1.im / Jq a c (S.C j)) atTop (𝓝 μ2))
    (h3 : Tendsto (fun j => (S.C j).2.2.2.im / Jq a c (S.C j)) atTop (𝓝 μ3)) : False := by
  have hJ0 : 0 ≤ Js := ge_of_tendsto' hJt (fun j =>
    (lt_of_lt_of_le (mul_pos hk (S.anti_pos j)) (S.cone_J j)).le)
  rcases hJ0.lt_or_eq with h | h
  · exact core_limit_pos ha hc S hε0 hE1 hE2 Js hCt hJt h
  · subst h
    exact core_limit_zero ha hc hk S hε0 hE1 hE2 μ1 μ2 μ3 hCt hJt h1 h2 h3

/-- Compactness: a subsequence of a core sequence converges together with its divided data. -/
theorem core_seq_false {a c k B : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (hB : 0 < B)
    (S : CoreSeq a c k B) (hε0 : Tendsto S.ε atTop (𝓝 0))
    (hE1 : Tendsto (fun j => eKep1 a (S.ε j) (S.C j)) atTop (𝓝 0))
    (hE2 : Tendsto (fun j => eKep2 c (S.ε j) (S.C j)) atTop (𝓝 0)) : False := by
  have hb : ∀ j, 0 < Jq a c (S.C j) ∧ Jq a c (S.C j) ≤ (a + c) * B ∧
      0 ≤ (S.C j).1.im / Jq a c (S.C j) ∧ (S.C j).1.im / Jq a c (S.C j) ≤ 4 / (3 * k) ∧
      |(S.C j).2.1.im / Jq a c (S.C j)| ≤ 3 / 2 * (3 / (4 * a) + 8 * B / (3 * k)) ∧
      |(S.C j).2.2.2.im / Jq a c (S.C j)| ≤ 9 / (8 * c) ∧ ‖(S.C j).2.1‖ ≤ 2 * B ∧
      ‖(S.C j).2.2.2‖ ≤ 2 * B := fun j =>
    core_bounds ha hc hk (S.geo j) (S.rr_one j) (S.v_im j) (S.v_re j) (S.nu1_le j) (S.nu2_le j)
      (S.A_le j) (S.C_le j) (S.anti_pos j) (S.cone_J j) (S.coneA1 j) (S.coneA2 j) (S.coneC1 j)
      (S.coneC2 j)
  set R : ℝ := 2 * B + 4 / (3 * k) + 3 / 2 * (3 / (4 * a) + 8 * B / (3 * k)) + 9 / (8 * c) +
    (a + c) * B + 2 with hR
  have hmem : ∀ j, ((S.C j, ((S.C j).1.im / Jq a c (S.C j), (S.C j).2.1.im / Jq a c (S.C j),
      (S.C j).2.2.2.im / Jq a c (S.C j), Jq a c (S.C j))) : HState × ℝ × ℝ × ℝ × ℝ) ∈
      Metric.closedBall (0 : HState × ℝ × ℝ × ℝ × ℝ) R := by
    intro j
    obtain ⟨hJ0, hJle, hm1, hm1', hm2, hm3, hdu, hdv⟩ := hb j
    obtain ⟨-, hu2, -, hv2, -⟩ := state_rr1 (S.geo j) (S.rr_one j)
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    have p1 : 0 ≤ 4 / (3 * k) := by positivity
    have p2 : 0 ≤ 3 / 2 * (3 / (4 * a) + 8 * B / (3 * k)) := by positivity
    have p3 : 0 ≤ 9 / (8 * c) := by positivity
    have p4 : 0 ≤ (a + c) * B := by positivity
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hR]; linarith
    · rw [hR]; linarith
    · rw [hR]; linarith
    · rw [hR]; linarith
    · rw [abs_of_nonneg hm1]; rw [hR]; linarith
    · rw [hR]; linarith
    · rw [hR]; linarith
    · rw [abs_of_pos hJ0]; rw [hR]; linarith
  obtain ⟨⟨Cs, μ1, μ2, μ3, Js⟩, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have t0 : Tendsto (fun j => S.C (φ j)) atTop (𝓝 Cs) := (continuous_fst.tendsto _).comp hlim
  have t1 : Tendsto (fun j => (S.C (φ j)).1.im / Jq a c (S.C (φ j))) atTop (𝓝 μ1) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
  have t2 : Tendsto (fun j => (S.C (φ j)).2.1.im / Jq a c (S.C (φ j))) atTop (𝓝 μ2) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp
      ((continuous_snd.tendsto _).comp hlim))
  have t3 : Tendsto (fun j => (S.C (φ j)).2.2.2.im / Jq a c (S.C (φ j))) atTop (𝓝 μ3) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)))
  have t4 : Tendsto (fun j => Jq a c (S.C (φ j))) atTop (𝓝 Js) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)))
  exact core_limit ha hc hk (S.comp φ) (hε0.comp hφt) (hE1.comp hφt) (hE2.comp hφt) Cs Js μ1 μ2 μ3
    t0 t4 t1 t2 t3

/-- **The core contradiction.** -/
theorem sim_core_contradiction (a c k B : ℝ) (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (hB : 0 < B)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε0 : Tendsto ε atTop (𝓝 0))
    (o : (j : ℕ) → Orbit (dominantMass a c (ε j)))
    (s t₂ Λ : ℕ → ℝ) (ω : ℕ → ℂ) (C : ℕ → HState)
    (hCdef : ∀ j, C j = relRS (o j) (s j) (Λ j) (ω j))
    (hΛ : ∀ j, 0 < Λ j) (hω : ∀ j, ‖ω j‖ = 1) (hst : ∀ j, s j < t₂ j)
    (hdom : ∀ j, Icc (s j) (t₂ j) ⊆ (o j).domain)
    (harea : ∀ j, ∀ t ∈ Ioo (s j) (t₂ j), area ((o j).q t) ≠ 0)
    (hzero : ∀ j, area ((o j).q (t₂ j)) = 0)
    (hmid : ∀ j, Middle ((o j).q (t₂ j)) 1)
    (hgeo : ∀ j, Geo (C j))
    (hvim : ∀ j, (C j).2.2.1.im = 0) (hvre : ∀ j, 0 < (C j).2.2.1.re)
    (hrr : ∀ j, rr (C j) = 1)
    (hface : ∀ j, ‖(C j).1‖ / ‖(C j).2.2.1‖ = 1 / 2 ∨ ‖(C j).1‖ / ‖(C j).2.2.1‖ = 2 ∨
      antiAngle (C j) = 1 / 10 ∨ nu1 (C j) = 1 / 2 ∨ nu2 (C j) = 1 / 2)
    (hδ : ∀ j, 0 < antiAngle (C j)) (hJ : ∀ j, k * antiAngle (C j) ≤ Jq a c (C j))
    (hbal : ∀ j, Balance a c (ε j) (C j))
    (hn1 : ∀ j, nu1 (C j) ≤ B) (hn2 : ∀ j, nu2 (C j) ≤ B)
    (hA : ∀ j, |Aq (C j)| ≤ B) (hC' : ∀ j, |Cq (C j)| ≤ B)
    (hE1 : Tendsto (fun j => eKep1 a (ε j) (C j)) atTop (𝓝 0))
    (hE2 : Tendsto (fun j => eKep2 c (ε j) (C j)) atTop (𝓝 0)) : False := by
  obtain ⟨ε₁, hε₁, hcone⟩ := cone_AC a c B k ha hc hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hε0.eventually (ge_mem_nhds hε₁))
  have hcj : ∀ j, ε (j + N) ≤ ε₁ → |Dq a c (C (j + N))| ≤ Jq a c (C (j + N)) / 2 ∧
      Jq a c (C (j + N)) / 4 ≤ a * Aq (C (j + N)) ∧
      a * Aq (C (j + N)) ≤ 3 * Jq a c (C (j + N)) / 4 ∧
      Jq a c (C (j + N)) / 4 ≤ c * Cq (C (j + N)) ∧
      c * Cq (C (j + N)) ≤ 3 * Jq a c (C (j + N)) / 4 ∧ 0 < Aq (C (j + N)) ∧
      0 < Cq (C (j + N)) := fun j hj =>
    hcone (ε (j + N)) (C (j + N)) (hε _).le hj (strip_of_geo (hgeo _) (hn1 _) (hn2 _)) (hbal _)
      (hδ _) (hJ _)
  have hcj' : ∀ j, ε (j + N) ≤ ε₁ := fun j => hN _ (by omega)
  let S : CoreSeq a c k B :=
    { ε := fun j => ε (j + N)
      o := fun j => o (j + N)
      s := fun j => s (j + N)
      t₂ := fun j => t₂ (j + N)
      Λ := fun j => Λ (j + N)
      ω := fun j => ω (j + N)
      C := fun j => C (j + N)
      hC := fun j => hCdef _
      ε_pos := fun j => hε _
      Λ_pos := fun j => hΛ _
      ω_norm := fun j => hω _
      s_lt := fun j => hst _
      dom := fun j => hdom _
      area_ne := fun j => harea _
      area_zero := fun j => hzero _
      middle := fun j => hmid _
      geo := fun j => hgeo _
      v_im := fun j => hvim _
      v_re := fun j => hvre _
      rr_one := fun j => hrr _
      face := fun j => hface _
      anti_pos := fun j => hδ _
      cone_J := fun j => hJ _
      nu1_le := fun j => hn1 _
      nu2_le := fun j => hn2 _
      A_le := fun j => hA _
      C_le := fun j => hC' _
      coneA1 := fun j => (hcj j (hcj' j)).2.1
      coneA2 := fun j => (hcj j (hcj' j)).2.2.1
      coneC1 := fun j => (hcj j (hcj' j)).2.2.2.1
      coneC2 := fun j => (hcj j (hcj' j)).2.2.2.2.1 }
  have hsh : Tendsto (fun j : ℕ => j + N) atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right j N)
    tendsto_id
  exact core_seq_false ha hc hk hB S (hε0.comp hsh) (hE1.comp hsh) (hE2.comp hsh)

end ACS4
