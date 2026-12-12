import ACS4.SimInitial
import ACS4.McGeheeDynamics
import ACS4.ConeOrbitGeneral
import ACS4.RadialAssembly

/-!
# From a counterexample of the simultaneous radial fall to core exit data

For `a, c > 0` and `A` with `A²/2 - 2 ≤ 0`, a counterexample to the body of
`SimultaneousRadialExclusion` yields a sequence of orbits (`SimCoreSeq`) which, after the
rescaling and rotation `relRS`, leave the geometric strip with `rr = 1`, `v` real positive, the
cone condition, balance and small Kepler energies.

Structure: scaling lemmas (`rsc`), a near-collision radial reference, the abstract exit theorem
`sim_exit_abstract` (initial segment, first exit, exit radius `→ 0`), the orbit wrapper
`sim_orbit_step`, the seed extraction `sim_seed`, and `simCoreSeq_of_counterexample`.
-/

noncomputable section
open Filter Topology Set
namespace ACS4

/-- Scaling by `s` (positions `s²`, velocities `s⁻¹`) composed with a rotation. -/
def rsc (s : ℝ) (ω : ℂ) (z : HState) : HState :=
  (s ^ 2 • (ω * z.1), s⁻¹ • (ω * z.2.1), s ^ 2 • (ω * z.2.2.1), s⁻¹ • (ω * z.2.2.2))

theorem relRS_eq_rsc {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) (hl : 0 < l) :
    relRS o s l ω = rsc (Real.sqrt l) ω (relState o s) := by
  have hs := Real.sqrt_pos.2 hl
  have h2 : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  have hk : l / simKappa l = (Real.sqrt l)⁻¹ := by
    unfold simKappa
    have : l = Real.sqrt l * Real.sqrt l := by nlinarith
    field_simp
  unfold relRS rsc
  rw [hk, h2]

theorem relScaled_eq_rsc {m : Mass} (o : Orbit m) (s l : ℝ) (hl : 0 < l) :
    relScaled o s l = rsc (Real.sqrt l) 1 (relState o s) := by
  have := relRS_eq_rsc o s l 1 hl
  simpa [relRS, relScaled, rsc] using this

theorem rsc_rsc (s s' : ℝ) (ω ω' : ℂ) (z : HState) :
    rsc s ω (rsc s' ω' z) = rsc (s * s') (ω * ω') z := by
  unfold rsc
  simp only [Prod.mk.injEq, Complex.real_smul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp

theorem star_rsc_mul {ω : ℂ} (hω : ‖ω‖ = 1) (μ ν : ℝ) (x y : ℂ) :
    star ((μ : ℂ) * (ω * x)) * ((ν : ℂ) * (ω * y)) = ((μ * ν : ℝ) : ℂ) * (star x * y) := by
  have h1 : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω]; simp
  have : star ((μ : ℂ) * (ω * x)) = (μ : ℂ) * (star ω * star x) := by
    simp [star_mul', Complex.star_def]
  rw [this]
  push_cast
  calc (μ : ℂ) * (star ω * star x) * ((ν : ℂ) * (ω * y))
      = (μ : ℂ) * ν * ((star ω * ω) * (star x * y)) := by ring
    _ = _ := by rw [h1]; ring


section Inv
variable {s : ℝ} {ω : ℂ} {z : HState}

theorem norm1_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : ‖(rsc s ω z).1‖ = s ^ 2 * ‖z.1‖ := by
  simp [rsc, norm_smul, hω, abs_of_pos hs]

theorem norm2_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : ‖(rsc s ω z).2.2.1‖ = s ^ 2 * ‖z.2.2.1‖ := by
  simp [rsc, norm_smul, hω, abs_of_pos hs]

theorem rr_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : rr (rsc s ω z) = s ^ 2 * rr z := by
  unfold rr; rw [norm1_rsc hs hω, norm2_rsc hs hω]; ring

theorem sqrt_rr_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) :
    Real.sqrt (rr (rsc s ω z)) = s * Real.sqrt (rr z) := by
  rw [rr_rsc hs hω, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

theorem ratio_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) :
    ‖(rsc s ω z).1‖ / ‖(rsc s ω z).2.2.1‖ = ‖z.1‖ / ‖z.2.2.1‖ := by
  rw [norm1_rsc hs hω, norm2_rsc hs hω]
  exact mul_div_mul_left _ _ (by positivity)

theorem cross_rsc (hω : ‖ω‖ = 1) (x y : ℂ) (μ ν : ℝ) :
    star (μ • (ω * x)) * (ν • (ω * y)) = ((μ * ν : ℝ) : ℂ) * (star x * y) := by
  simp only [Complex.real_smul]
  exact star_rsc_mul hω μ ν x y

theorem ell1_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : ell1 (rsc s ω z) = s * ell1 z := by
  unfold ell1 rsc
  simp only
  rw [cross_rsc hω, Complex.im_ofReal_mul]
  congr 1; field_simp

theorem ell2_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : ell2 (rsc s ω z) = s * ell2 z := by
  unfold ell2 rsc
  simp only
  rw [cross_rsc hω, Complex.im_ofReal_mul]
  congr 1; field_simp

theorem re1_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) :
    (star (rsc s ω z).1 * (rsc s ω z).2.1).re = s * (star z.1 * z.2.1).re := by
  unfold rsc
  simp only
  rw [cross_rsc hω, Complex.re_ofReal_mul]
  congr 1; field_simp

theorem re2_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) :
    (star (rsc s ω z).2.2.1 * (rsc s ω z).2.2.2).re = s * (star z.2.2.1 * z.2.2.2).re := by
  unfold rsc
  simp only
  rw [cross_rsc hω, Complex.re_ofReal_mul]
  congr 1; field_simp

theorem nu1_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : nu1 (rsc s ω z) = nu1 z := by
  unfold nu1 rad1
  rw [sqrt_rr_rsc hs hω, re1_rsc hs hω, norm1_rsc hs hω]
  field_simp

theorem nu2_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : nu2 (rsc s ω z) = nu2 z := by
  unfold nu2 rad2
  rw [sqrt_rr_rsc hs hω, re2_rsc hs hω, norm2_rsc hs hω]
  field_simp

theorem Aq_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : Aq (rsc s ω z) = Aq z := by
  unfold Aq
  rw [sqrt_rr_rsc hs hω, ell1_rsc hs hω]
  by_cases h : Real.sqrt (rr z) = 0
  · simp [h]
  · field_simp

theorem Cq_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : Cq (rsc s ω z) = Cq z := by
  unfold Cq
  rw [sqrt_rr_rsc hs hω, ell2_rsc hs hω]
  by_cases h : Real.sqrt (rr z) = 0
  · simp [h]
  · field_simp

theorem Jq_rsc (a c : ℝ) (hs : 0 < s) (hω : ‖ω‖ = 1) : Jq a c (rsc s ω z) = Jq a c z := by
  unfold Jq; rw [Aq_rsc hs hω, Cq_rsc hs hω]

theorem antiAngle_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) : antiAngle (rsc s ω z) = antiAngle z := by
  unfold antiAngle
  have : star (rsc s ω z).1 * (rsc s ω z).2.2.1 = ((s ^ 2 * s ^ 2 : ℝ) : ℂ) * (star z.1 * z.2.2.1) := by
    unfold rsc; simp only; exact cross_rsc hω _ _ _ _
  rw [this, show -(((s ^ 2 * s ^ 2 : ℝ) : ℂ) * (star z.1 * z.2.2.1)) =
    ((s ^ 2 * s ^ 2 : ℝ) : ℂ) * (-(star z.1 * z.2.2.1)) by ring]
  exact Complex.arg_ofReal_mul (by positivity) _

theorem eKep1_rsc (a ε : ℝ) (hs : 0 < s) (hω : ‖ω‖ = 1) :
    eKep1 a ε (rsc s ω z) = eKep1 a ε z / s ^ 2 := by
  unfold eKep1
  have : ‖(rsc s ω z).2.1‖ = s⁻¹ * ‖z.2.1‖ := by
    simp [rsc, norm_smul, hω, abs_of_pos hs]
  rw [this, norm1_rsc hs hω]
  by_cases h : ‖z.1‖ = 0
  · simp [h]; field_simp
  · field_simp

theorem eKep2_rsc (c ε : ℝ) (hs : 0 < s) (hω : ‖ω‖ = 1) :
    eKep2 c ε (rsc s ω z) = eKep2 c ε z / s ^ 2 := by
  unfold eKep2
  have : ‖(rsc s ω z).2.2.2‖ = s⁻¹ * ‖z.2.2.2‖ := by
    simp [rsc, norm_smul, hω, abs_of_pos hs]
  rw [this, norm2_rsc hs hω]
  by_cases h : ‖z.2.2.1‖ = 0
  · simp [h]; field_simp
  · field_simp

theorem rr_eKep1_rsc (a ε : ℝ) (hs : 0 < s) (hω : ‖ω‖ = 1) :
    rr (rsc s ω z) * eKep1 a ε (rsc s ω z) = rr z * eKep1 a ε z := by
  rw [rr_rsc hs hω, eKep1_rsc a ε hs hω]; field_simp

theorem rr_eKep2_rsc (c ε : ℝ) (hs : 0 < s) (hω : ‖ω‖ = 1) :
    rr (rsc s ω z) * eKep2 c ε (rsc s ω z) = rr z * eKep2 c ε z := by
  rw [rr_rsc hs hω, eKep2_rsc c ε hs hω]; field_simp

theorem balance_rsc (a c ε : ℝ) (hs : 0 < s) (hω : ‖ω‖ = 1) :
    Balance a c ε (rsc s ω z) ↔ Balance a c ε z := by
  have e1 : (star (rsc s ω z).1 * (rsc s ω z).2.2.2).im = s * (star z.1 * z.2.2.2).im := by
    unfold rsc; simp only; rw [cross_rsc hω, Complex.im_ofReal_mul]; congr 1; field_simp
  have e2 : (star (rsc s ω z).2.2.1 * (rsc s ω z).2.1).im = s * (star z.2.2.1 * z.2.1).im := by
    unfold rsc; simp only; rw [cross_rsc hω, Complex.im_ofReal_mul]; congr 1; field_simp
  have e : (star (a • (rsc s ω z).1 + c • (rsc s ω z).2.2.1) *
      (a • (rsc s ω z).2.1 + c • (rsc s ω z).2.2.2)).im =
      s * (star (a • z.1 + c • z.2.2.1) * (a • z.2.1 + c • z.2.2.2)).im := by
    rw [im_expand, im_expand]
    have e3 : (star (rsc s ω z).1 * (rsc s ω z).2.1).im = s * (star z.1 * z.2.1).im := ell1_rsc hs hω
    have e4 : (star (rsc s ω z).2.2.1 * (rsc s ω z).2.2.2).im = s * (star z.2.2.1 * z.2.2.2).im :=
      ell2_rsc hs hω
    rw [e1, e2, e3, e4]; ring
  unfold Balance
  rw [e, ell1_rsc hs hω, ell2_rsc hs hω,
    show a * (s * ell1 z) + c * (s * ell2 z) = s * (a * ell1 z + c * ell2 z) by ring,
    show ε / (1 + ε * (a + c)) * (s * (star (a • z.1 + c • z.2.2.1) * (a • z.2.1 + c • z.2.2.2)).im) =
      s * (ε / (1 + ε * (a + c)) * (star (a • z.1 + c • z.2.2.1) * (a • z.2.1 + c • z.2.2.2)).im)
      by ring]
  exact mul_right_inj' hs.ne'

theorem geo_rsc (hs : 0 < s) (hω : ‖ω‖ = 1) (h : Geo z) : Geo (rsc s ω z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have n1 : (rsc s ω z).1 ≠ 0 := by
    intro h0; have := norm1_rsc (z := z) hs hω
    rw [h0, norm_zero] at this
    have : ‖z.1‖ = 0 := by
      have hp : 0 < s ^ 2 := by positivity
      nlinarith [norm_nonneg z.1]
    exact h1 (norm_eq_zero.1 this)
  have n2 : (rsc s ω z).2.2.1 ≠ 0 := by
    intro h0; have := norm2_rsc (z := z) hs hω
    rw [h0, norm_zero] at this
    have : ‖z.2.2.1‖ = 0 := by
      have hp : 0 < s ^ 2 := by positivity
      nlinarith [norm_nonneg z.2.2.1]
    exact h2 (norm_eq_zero.1 this)
  refine ⟨n1, n2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ratio_rsc hs hω]; exact h3
  · rw [ratio_rsc hs hω]; exact h4
  · rw [antiAngle_rsc hs hω]; exact h5
  · rw [antiAngle_rsc hs hω]; exact h6
  · rw [nu1_rsc hs hω]; exact h7
  · rw [nu2_rsc hs hω]; exact h8

end Inv

/-- Pre-collision existence in physical time for an abstract radial LC solution. -/
theorem radialLC_window_val {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) {l : ℝ} (hl : 0 < l)
    (hne : ∀ s ∈ Icc 0 l, ζ s ≠ 0) :
    ∃ η > 0, ∃ R Rv : ℝ → ℝ, R 0 = ζ 0 ^ 2 ∧ Rv 0 = 2 * v 0 / ζ 0 ∧
      (∀ t ∈ Ioo (-η) ((∫ r in (0:ℝ)..l, ζ r ^ 2) + η),
        0 < R t ∧ HasDerivAt R (Rv t) t ∧ HasDerivAt Rv (-μ / R t ^ 2) t ∧
        Rv t ^ 2 / 2 - μ / R t = 2 * k) ∧
      ∀ l' ∈ Icc 0 l, R (∫ r in (0:ℝ)..l', ζ r ^ 2) = ζ l' ^ 2 := by
  obtain ⟨hμ, hζ, hv, hI⟩ := h
  have hζc : Continuous ζ := continuous_iff_continuousAt.mpr fun s => (hζ s).continuousAt
  have hnb : ∀ x, ζ x ≠ 0 → ∃ δ > 0, ∀ y, |y - x| < δ → ζ y ≠ 0 := by
    intro x hx
    have : ∀ᶠ y in 𝓝 x, ζ y ≠ 0 := hζc.continuousAt.eventually_ne hx
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp this
    exact ⟨δ, hδ, fun y hy => hb (by simpa [Real.dist_eq] using hy)⟩
  obtain ⟨a, b, ha0, hlb, hne'⟩ : ∃ a b : ℝ, a < 0 ∧ l < b ∧ ∀ s ∈ Icc a b, ζ s ≠ 0 := by
    obtain ⟨δ₀, hδ₀, h₀⟩ := hnb 0 (hne 0 ⟨le_rfl, hl.le⟩)
    obtain ⟨δ₁, hδ₁, h₁⟩ := hnb l (hne l ⟨hl.le, le_rfl⟩)
    refine ⟨-(δ₀/2), l + δ₁/2, by linarith, by linarith, ?_⟩
    intro s hs
    by_cases h1 : s ≤ 0
    · apply h₀; rw [sub_zero, abs_lt]; constructor <;> linarith [hs.1]
    · by_cases h2 : s ≤ l
      · exact hne s ⟨by linarith, h2⟩
      · apply h₁; rw [abs_lt]; constructor <;> linarith [hs.2]
  have hab : a < b := ha0.trans (hl.trans hlb)
  set Z : ℝ → ℂ := fun s => (ζ s : ℂ) with hZ
  have hZn : ∀ s, ‖Z s‖ ^ 2 = ζ s ^ 2 := by
    intro s; simp [hZ, Complex.norm_real]
  have hZc : Continuous Z := Complex.continuous_ofReal.comp hζc
  have hTd : ∀ t, HasDerivAt (lcClock Z 0) (ζ t ^ 2) t := fun t => by
    have := kepler_clock_hasDerivAt Z hZc t
    rwa [hZn] at this
  set T := lcClock Z 0 with hT
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun t => (hTd t).continuousAt
  have hm : StrictMonoOn T (Icc a b) :=
    lc_clock_strictMonoOn Z T hTc.continuousOn (fun t _ => by rw [hZn]; exact hTd t)
      (fun t ht => Complex.ofReal_ne_zero.mpr (hne' t (Ioo_subset_Icc_self ht)))
  have hT0 : T 0 = 0 := by simp [hT, lcClock]
  have hTl : T l = ∫ r in (0:ℝ)..l, ζ r ^ 2 := by simp only [hT, lcClock, hZn]
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have h0I : (0:ℝ) ∈ Icc a b := ⟨ha0.le, (hl.trans hlb).le⟩
  have hlI : l ∈ Icc a b := ⟨(ha0.trans hl).le, hlb.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hTa : T a < 0 := by have := hm haI h0I ha0; rwa [hT0] at this
  have hTb : T l < T b := hm hlI hbI hlb
  obtain ⟨hleft, hright⟩ := lc_window_inverse T hab.le hTc.continuousOn hm
  set τ := lcWindowInverse T a b with hτ
  have hτ0 : τ 0 = 0 := by
    have := hleft 0 ⟨ha0, hl.trans hlb⟩
    rwa [hT0] at this
  have hη : 0 < min (-T a) (T b - T l) := lt_min (by linarith) (by linarith)
  refine ⟨min (-T a) (T b - T l), hη, fun t => ζ (τ t) ^ 2, fun t => 2 * v (τ t) / ζ (τ t),
    by simp [hτ0], by simp [hτ0], ?_, ?_⟩
  swap
  · intro l' hl'
    have hlI : l' ∈ Ioo a b := ⟨by linarith [hl'.1], by linarith [hl'.2]⟩
    have hTl' : T l' = ∫ r in (0:ℝ)..l', ζ r ^ 2 := by simp only [hT, lcClock, hZn]
    show ζ (τ (∫ r in (0:ℝ)..l', ζ r ^ 2)) ^ 2 = ζ l' ^ 2
    rw [← hTl', hleft l' hlI]
  intro t ht
  rw [← hTl] at ht
  have h1 := min_le_left (-T a) (T b - T l)
  have h2 := min_le_right (-T a) (T b - T l)
  have htw : t ∈ Ioo (T a) (T b) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hs, hTs⟩ := hright t htw
  have hZs : ζ (τ t) ≠ 0 := hne' _ (Ioo_subset_Icc_self hs)
  have hdτ : HasDerivAt τ (ζ (τ t) ^ 2)⁻¹ t := by
    have := lc_window_inverse_hasDerivAt Z T hm hs hZc.continuousAt
      (Complex.ofReal_ne_zero.mpr hZs) (Eventually.of_forall fun r => by rw [hZn]; exact hTd r)
    rw [hTs, hZn] at this
    exact this
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have h3 : HasDerivAt (fun t => ζ (τ t) ^ 2) _ t := ((hζ (τ t)).pow 2).comp t hdτ
    convert h3 using 1
    norm_num
    field_simp
  · have h3 : HasDerivAt (fun t => 2 * v (τ t) / ζ (τ t)) _ t :=
      (((hv (τ t)).const_mul 2).div (hζ (τ t)) hZs).comp t hdτ
    convert h3 using 1
    have hnum : 2 * (k * ζ (τ t)) * ζ (τ t) - 2 * v (τ t) * v (τ t) = -μ := by
      linear_combination (-2) * hI (τ t)
    rw [hnum]
    field_simp
  · have := hI (τ t)
    field_simp
    linear_combination 2 * this

/-! ### References near the collision -/

theorem simRef_small {A : ℝ} (hE : A ^ 2 / 2 - 2 ≤ 0) (hE0 : A ^ 2 / 2 - 2 = 0 → 0 < A)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T > (0:ℝ), ∃ η > (0:ℝ), ∃ r rv : ℝ → ℝ, SimRef A T η r rv ∧ r T < ρ := by
  obtain ⟨l, hcol⟩ := sim_collision_exists hE hE0
  obtain ⟨-, hl, hz, -, hb, -⟩ := hcol
  have hR0 : (0:ℝ) < 1 / 2 := by norm_num
  have hc := radialZeta_continuous 1 (1 / 2) (-A) one_pos hR0
  have hev : ∀ᶠ s in 𝓝 l, radialZeta 1 (1 / 2) (-A) s ^ 2 < ρ :=
    (show ContinuousAt (fun s => radialZeta 1 (1 / 2) (-A) s ^ 2) l from
      (hc.continuousAt).pow 2).eventually_lt continuousAt_const (by show radialZeta 1 (1 / 2) (-A) l ^ 2 < ρ; rw [hz]; simpa using hρ)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set l₁ : ℝ := max (l / 2) (l - e / 2) with hl₁
  have hl1a : l / 2 ≤ l₁ := le_max_left _ _
  have hl1b : l - e / 2 ≤ l₁ := le_max_right _ _
  have hl1pos : 0 < l₁ := by linarith
  have hl1lt : l₁ < l := max_lt (by linarith) (by linarith)
  have hne : ∀ s ∈ Icc (0:ℝ) l₁, radialZeta 1 (1 / 2) (-A) s ≠ 0 := fun s hs =>
    (hb s ⟨hs.1, lt_of_le_of_lt hs.2 hl1lt⟩).ne'
  obtain ⟨η, hη, R, Rv, h0, hv0, hwin, hval⟩ :=
    radialLC_window_val (radialZeta_lc 1 (1 / 2) (-A) one_pos hR0) hl1pos hne
  have hTpos : 0 < ∫ r in (0:ℝ)..l₁, radialZeta 1 (1 / 2) (-A) r ^ 2 := by
    have hcont : Continuous fun r => radialZeta 1 (1 / 2) (-A) r ^ 2 := hc.pow 2
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 l₁) (fun x hx => ?_) hl1pos
    exact pow_pos (hb x ⟨hx.1.le, lt_of_le_of_lt hx.2.le hl1lt⟩) 2
  refine ⟨_, hTpos, η, hη, R, Rv, ⟨?_, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [h0, radialZeta_zero]; exact Real.sq_sqrt hR0.le
  · rw [hv0, radialZetaV_zero, radialZeta_zero]
    have : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 hR0).ne'
    field_simp
  · obtain ⟨a1, a2, a3, a4⟩ := hwin t ht
    refine ⟨a1, a2, a3, ?_⟩
    rw [a4]; simp only [radialK]; ring
  · rw [hval l₁ ⟨hl1pos.le, le_rfl⟩]
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

theorem simRef_eq {A T η T' η' : ℝ} {r rv r' rv' : ℝ → ℝ} (h : SimRef A T η r rv)
    (h' : SimRef A T' η' r' rv') (hT : 0 < T) (hT' : 0 < T') (hη : 0 < η) (hη' : 0 < η') :
    ∀ t ∈ Icc (0:ℝ) (min T T'), r t = r' t ∧ rv t = rv' t := by
  have hm : 0 < min T T' := lt_min hT hT'
  have hEq := helio_unique 1 1 0 hm (simGamma r rv) (simGamma r' rv')
    (fun t ht => simGamma_hasDerivAt 1 1 h (t := t)
      ⟨by linarith [ht.1], by linarith [ht.2, min_le_left T T']⟩)
    (fun t ht => simGamma_hasDerivAt 1 1 h' (t := t)
      ⟨by linarith [ht.1], by linarith [ht.2, min_le_right T T']⟩)
    (fun t ht => simGamma_free (h.2.2 t ⟨by linarith [ht.1], by linarith [ht.2, min_le_left T T']⟩).1)
    (by simp only [simGamma, h.1, h.2.1, h'.1, h'.2.1])
  intro t ht
  have e := hEq ht
  simp only [simGamma, Prod.mk.injEq, Complex.ofReal_inj, neg_inj] at e
  exact ⟨e.1, e.2.2.2⟩

theorem simRef_anti {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) (hA : 0 ≤ A) (hT : 0 < T)
    (hη : 0 < η) : StrictAntiOn r (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 T)
  · intro t ht
    exact (h.2.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hI : t ∈ Ioo (-η) (T + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [(h.2.2 t hI).2.1.deriv]
    exact simRef_rv_neg h hA hT hη hI ht.1

theorem nu_ref_gt {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) (hA : 0 ≤ A) (hT : 0 < T)
    (hη : 0 < η) {t : ℝ} (ht : t ∈ Ioc 0 T) (hr : r t < 1 / 4) : 1 < simNu r rv t := by
  have hI : t ∈ Ioo (-η) (T + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos := (h.2.2 t hI).1
  apply simNu_gt_one h hA hT hη hI ht.1
  nlinarith [sq_nonneg A]

theorem rr_simGamma {r rv : ℝ → ℝ} {t : ℝ} (hr : 0 < r t) : rr (simGamma r rv t) = r t := by
  simp [rr, simGamma, abs_of_pos hr]

theorem ratio_simGamma {r rv : ℝ → ℝ} {t : ℝ} (hr : 0 < r t) :
    ‖(simGamma r rv t).1‖ / ‖(simGamma r rv t).2.2.1‖ = 1 := by
  simp [simGamma, abs_of_pos hr, hr.ne']

theorem nu1_simGamma {r rv : ℝ → ℝ} {t : ℝ} (hr : 0 < r t) :
    nu1 (simGamma r rv t) = simNu r rv t := by
  unfold nu1 rad1 simNu
  rw [rr_simGamma hr]
  simp [simGamma, abs_of_pos hr, Complex.mul_re]
  try field_simp
  try simp

theorem nu2_simGamma {r rv : ℝ → ℝ} {t : ℝ} (hr : 0 < r t) :
    nu2 (simGamma r rv t) = simNu r rv t := by
  unfold nu2 rad2 simNu
  rw [rr_simGamma hr]
  simp [simGamma, abs_of_pos hr, Complex.mul_re]
  try field_simp
  try simp

theorem eKep1_simGamma {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) (a : ℝ) :
    eKep1 a 0 (simGamma r rv t) = A ^ 2 / 2 - 2 := by
  have hr := (h.2.2 t ht).1
  have he := (h.2.2 t ht).2.2.2
  unfold eKep1
  simp [simGamma, abs_of_pos hr]
  rw [one_div] at he
  linarith

theorem eKep2_simGamma {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) (c : ℝ) :
    eKep2 c 0 (simGamma r rv t) = A ^ 2 / 2 - 2 := by
  have hr := (h.2.2 t ht).1
  have he := (h.2.2 t ht).2.2.2
  unfold eKep2
  simp [simGamma, abs_of_pos hr]
  rw [one_div] at he
  linarith

/-- The open set of states with all the strip inequalities strict (except the angle). -/
def OM : Set HState :=
  {s | s.1 ≠ 0 ∧ s.2.2.1 ≠ 0 ∧ 1 / 2 < ‖s.1‖ / ‖s.2.2.1‖ ∧ ‖s.1‖ / ‖s.2.2.1‖ < 2 ∧
    1 / 2 < nu1 s ∧ 1 / 2 < nu2 s}

theorem isOpen_OM : IsOpen OM := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨h0, h1, f1, f2, f5, f6⟩ := hx
  have c0 : ContinuousAt (fun s : HState => s.1) x := by fun_prop
  have c1 : ContinuousAt (fun s : HState => s.2.2.1) x := by fun_prop
  have e0 : ∀ᶠ s in 𝓝 x, s.1 ≠ 0 := c0.eventually_ne h0
  have e1 : ∀ᶠ s in 𝓝 x, s.2.2.1 ≠ 0 := c1.eventually_ne h1
  have r := continuousAt_ratio h1
  have n1 := continuousAt_nu1 h0
  have n2 := continuousAt_nu2 h1
  have g1 : ∀ᶠ s in 𝓝 x, 1 / 2 < ‖s.1‖ / ‖s.2.2.1‖ := continuousAt_const.eventually_lt r f1
  have g2 : ∀ᶠ s in 𝓝 x, ‖s.1‖ / ‖s.2.2.1‖ < 2 := r.eventually_lt continuousAt_const f2
  have g5 : ∀ᶠ s in 𝓝 x, 1 / 2 < nu1 s := continuousAt_const.eventually_lt n1 f5
  have g6 : ∀ᶠ s in 𝓝 x, 1 / 2 < nu2 s := continuousAt_const.eventually_lt n2 f6
  filter_upwards [e0, e1, g1, g2, g5, g6] with s a1 a2 a3 a4 a5 a6
  exact ⟨a1, a2, a3, a4, a5, a6⟩

theorem margin_near {γ : ℝ → HState} {a b : ℝ} (hγc : ContinuousOn γ (Icc a b))
    (h : ∀ t ∈ Icc a b, γ t ∈ OM) :
    ∃ ρ₁ > (0:ℝ), ∀ t ∈ Icc a b, ∀ z : HState, dist z (γ t) < ρ₁ → z ∈ OM := by
  have hK : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγc
  obtain ⟨δ, hδ, hs⟩ := hK.exists_cthickening_subset_open isOpen_OM (by
    rintro _ ⟨t, ht, rfl⟩; exact h t ht)
  refine ⟨δ, hδ, fun t ht z hz => ?_⟩
  exact hs (Metric.mem_cthickening_of_dist_le z (γ t) δ _ (mem_image_of_mem γ ht) hz.le)

theorem simGamma_OM {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) (hA : 0 ≤ A) (hT : 0 < T)
    (hη : 0 < η) {t : ℝ} (ht : t ∈ Ioc 0 T) (hr : r t < 1 / 4) : simGamma r rv t ∈ OM := by
  have hI : t ∈ Ioo (-η) (T + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos := (h.2.2 t hI).1
  have hn := nu_ref_gt h hA hT hη ht hr
  refine ⟨(simGamma_free hpos).1, (simGamma_free hpos).2.1, ?_, ?_, ?_, ?_⟩
  · rw [ratio_simGamma hpos]; norm_num
  · rw [ratio_simGamma hpos]; norm_num
  · rw [nu1_simGamma hpos]; linarith
  · rw [nu2_simGamma hpos]; linarith

theorem simGamma_continuous {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) (a c : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) : ContinuousAt (simGamma r rv) t :=
  (simGamma_hasDerivAt a c h ht).continuousAt

/-- On `[0,T]` the divided angle of a nearby solution is bounded by `M p`. -/
theorem sim_anti_bound (a c : ℝ) {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv)
    (hT : 0 < T) (hη : 0 < η) :
    ∃ M : ℝ, ∃ δ > (0:ℝ), ∀ ε : ℝ, |ε| < δ → ∀ x : HState,
      dist x (simGamma r rv 0) < δ → dist (helioReflect x) (simGamma r rv 0) < δ →
      ∀ p : ℝ, 0 < p → ‖(2 * p)⁻¹ • (x - helioReflect x) - simVar r rv (a / c) 0‖ ≤ δ →
      ∀ ζ : ℝ → HState, (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (helioField a c ε (ζ t)) t) →
      ζ 0 = x → ∀ t ∈ Icc (0:ℝ) T, antiAngle (ζ t) ≤ M * p := by
  set γ := simGamma r rv with hγdef
  set v := simVar r rv (a / c) with hvdef
  have hIcc : ∀ t ∈ Icc (0:ℝ) T, t ∈ Ioo (-η) (T + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt γ (helioField a c 0 (γ t)) t ∧ HelioFree (γ t) := fun t ht =>
    ⟨simGamma_hasDerivAt a c h ht, simGamma_free (h.2.2 t ht).1⟩
  have hRγ : ∀ t ∈ Icc (0:ℝ) T, helioReflect (γ t) = γ t := fun t _ => simGamma_reflect r rv t
  have hvd : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt v ((fderiv ℝ (helioField a c 0) (γ t)) (v t)) t := fun t ht =>
    simVar_hasDerivAt a c h hT hη (a / c) ht
  have hvc : ContinuousOn v (Icc 0 T) := fun t ht => (hvd t (hIcc t ht)).continuousAt.continuousWithinAt
  have hdv : ∀ t ∈ Ico 0 T, HasDerivAt v ((fderiv ℝ (helioField a c 0) (γ t)) (v t)) t :=
    fun t ht => hvd t (hIcc t (Ico_subset_Icc_self ht))
  obtain ⟨κ, hκ, δ, hδ, H⟩ := helio_param_odd_divided a c γ v hT hη one_pos hγ hRγ hvc hdv
    antiAngle isOpen_antiDomain (fun z hz => contDiffAt_antiAngle hz)
    (fun z hz => antiAngle_reflect hz)
    (fun t ht => simGamma_antiDomain (h.2.2 t (hIcc t ht)).1)
  -- bound of the limit function
  have hG : ContinuousOn (fun t => (1 + a / c) * simW r t / r t) (Icc 0 T) := by
    intro t ht
    have ht' := hIcc t ht
    have c1 : ContinuousAt r t := (h.2.2 t ht').2.1.continuousAt
    have c3 : ContinuousAt (simW r) t := (simW_hasDerivAt h hT hη ht').1.continuousAt
    exact ((continuousAt_const.mul c3).div c1 (h.2.2 t ht').1.ne').continuousWithinAt
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  refine ⟨|Mb| + 1, min δ κ, lt_min hδ hκ, ?_⟩
  intro ε hε x hx hRx p hp hk ζ hζ hζ0 t ht
  have hεδ : |ε| < δ := lt_of_lt_of_le hε (min_le_left _ _)
  have key := H ε hεδ x (Metric.mem_ball.2 (lt_of_lt_of_le hx (min_le_left _ _)))
    (Metric.mem_ball.2 (lt_of_lt_of_le hRx (min_le_left _ _))) p hp.ne'
    (hk.trans (min_le_right _ _)) ζ hζ hζ0 t ht
  rw [simVar_fderiv_antiAngle (a / c) (h.2.2 t (hIcc t ht)).1] at key
  have h1 := (abs_lt.1 key).2
  have h2 := hMb t ht
  rw [Real.norm_eq_abs] at h2
  have h3 : (1 + a / c) * simW r t / r t ≤ |Mb| := (le_abs_self _).trans (h2.trans (le_abs_self _))
  have h4 : antiAngle (ζ t) / p < |Mb| + 1 := by linarith
  rw [div_lt_iff₀ hp] at h4
  linarith

/-- The reference initial state `(-1/2, A, 1/2, -A)`. -/
def simG0 (A : ℝ) : HState :=
  (((-(1 / 2 : ℝ) : ℝ) : ℂ), (A : ℂ), (((1 / 2 : ℝ) : ℝ) : ℂ), ((-A : ℝ) : ℂ))

theorem simGamma_zero {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) :
    simGamma r rv 0 = simG0 A := by
  simp [simGamma, simG0, h.1, h.2.1]

theorem simG0_reflect (A : ℝ) : helioReflect (simG0 A) = simG0 A := by
  simp only [helioReflect_apply, simG0, Complex.conj_ofReal]

theorem dist_reflect_fixed {γ : HState} (hγ : helioReflect γ = γ) (x : HState) :
    dist (helioReflect x) γ = dist x γ := by
  rw [dist_eq_norm, dist_eq_norm]
  conv_lhs => rw [← hγ]
  rw [← map_sub, helioReflect_norm]

theorem dist_fst_le (x y : HState) : dist x.1 y.1 ≤ dist x y := by
  rw [Prod.dist_eq]; exact le_max_left _ _
theorem dist_snd1_le (x y : HState) : dist x.2.1 y.2.1 ≤ dist x y := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)
theorem dist_snd2_le (x y : HState) : dist x.2.2.1 y.2.2.1 ≤ dist x y := by
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem abs_rr_sub_le (x y : HState) : |rr x - rr y| ≤ dist x y := by
  unfold rr
  have h1 : |‖x.1‖ - ‖y.1‖| ≤ dist x y := by
    rw [← Real.dist_eq]; exact (dist_norm_norm_le _ _).trans (by
      rw [← dist_eq_norm]; exact dist_fst_le x y)
  have h2 : |‖x.2.2.1‖ - ‖y.2.2.1‖| ≤ dist x y := by
    rw [← Real.dist_eq]; exact (dist_norm_norm_le _ _).trans (by
      rw [← dist_eq_norm]; exact dist_snd2_le x y)
  rw [show (‖x.1‖ + ‖x.2.2.1‖) / 2 - (‖y.1‖ + ‖y.2.2.1‖) / 2 =
    ((‖x.1‖ - ‖y.1‖) + (‖x.2.2.1‖ - ‖y.2.2.1‖)) / 2 by ring, abs_div, abs_two]
  have := abs_add_le (‖x.1‖ - ‖y.1‖) (‖x.2.2.1‖ - ‖y.2.2.1‖)
  linarith

/-- Hypotheses on the solution coming from the orbit. -/
def SolHyp (a c ε : ℝ) (x : HState) (p S : ℝ) (Z : ℝ → HState) : Prop :=
  0 < p ∧ 0 < S ∧ Z 0 = x ∧ (∀ t ∈ Icc (0:ℝ) S, HasDerivAt Z (helioField a c ε (Z t)) t) ∧
    (∀ t ∈ Icc (0:ℝ) S, HelioFree (Z t)) ∧ (∀ t ∈ Icc (0:ℝ) S, Balance a c ε (Z t)) ∧
    (star (Z S).1 * (Z S).2.2.1).im = 0 ∧ x.1.im = 0 ∧ x.2.2.1.im = 0 ∧ x.2.1.im = p

/-- Closeness of the initial data to the reference. -/
def NearRef (a c A δ : ℝ) (x : HState) (p : ℝ) : Prop :=
  dist x (simG0 A) < δ ∧ |x.2.2.2.im / p - a / c| < δ

theorem NearRef.reflect {a c A δ : ℝ} {x : HState} {p : ℝ} (h : NearRef a c A δ x p) :
    dist (helioReflect x) (simG0 A) < δ := by
  rw [dist_reflect_fixed (simG0_reflect A)]; exact h.1

theorem NearRef.p_lt {a c A δ : ℝ} {x : HState} {p : ℝ} (h : NearRef a c A δ x p)
    (hx : x.2.1.im = p) : p < δ := by
  have h1 : dist x.2.1 (A : ℂ) ≤ dist x (simG0 A) := dist_snd1_le x (simG0 A)
  have h2 : |x.2.1.im| ≤ dist x.2.1 (A : ℂ) := by
    rw [Complex.dist_eq]
    have := Complex.abs_im_le_norm (x.2.1 - (A : ℂ))
    simpa using this
  rw [hx] at h2
  have := (le_abs_self p).trans (h2.trans h1)
  linarith [h.1]

theorem NearRef.vel {a c A δ : ℝ} {x : HState} {p : ℝ} (hp : 0 < p) (h : NearRef a c A δ x p)
    (hx1 : x.1.im = 0) (hx2 : x.2.2.1.im = 0) (hx3 : x.2.1.im = p) (V : HState)
    (hV : V = (0, Complex.I, 0, ((a / c : ℝ) : ℂ) * Complex.I)) :
    ‖(2 * p)⁻¹ • (x - helioReflect x) - V‖ ≤ δ := by
  have hp0 : p ≠ 0 := hp.ne'
  have e : (2 * p)⁻¹ • (x - helioReflect x) - V =
      (0, 0, 0, (((x.2.2.2.im / p - a / c : ℝ) : ℂ) * Complex.I)) := by
    subst hV
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply Complex.ext <;> simp [helioReflect_apply, hx1]
    · apply Complex.ext <;> simp [helioReflect_apply, hx3]
      field_simp
      ring
    · apply Complex.ext <;> simp [helioReflect_apply, hx2]
    · apply Complex.ext <;> simp [helioReflect_apply]
      field_simp
      ring
  rw [e]
  have hn : ‖(((x.2.2.2.im / p - a / c : ℝ) : ℂ) * Complex.I)‖ = |x.2.2.2.im / p - a / c| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h.2.le
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, hn]
  simp only [norm_zero]
  exact max_le hδ (max_le hδ (max_le hδ h.2.le))

theorem Jq_eq_obsJ (a c : ℝ) {s : HState} (hu : 0 < ‖s.1‖) (hr : 0 < rr s) :
    Jq a c s = obsJ a c s * (Real.sqrt ‖s.1‖ / Real.sqrt (rr s)) := by
  unfold Jq Aq Cq obsJ
  have h1 : 0 < Real.sqrt ‖s.1‖ := Real.sqrt_pos.2 hu
  have h2 : 0 < Real.sqrt (rr s) := Real.sqrt_pos.2 hr
  field_simp

theorem sqrt_ratio_ge {s : HState} (hr : 0 < rr s) (h : rr s ≤ 4 * ‖s.1‖) :
    1 / 2 ≤ Real.sqrt ‖s.1‖ / Real.sqrt (rr s) := by
  have h2 : 0 < Real.sqrt (rr s) := Real.sqrt_pos.2 hr
  rw [le_div_iff₀ h2]
  apply Real.le_sqrt_of_sq_le
  have : Real.sqrt (rr s) ^ 2 = rr s := Real.sq_sqrt hr.le
  nlinarith

theorem obsT_eq_zero {x : HState} (h1 : x.1.im = 0) (h2 : x.2.2.1.im = 0) : obsT x = 0 := by
  simp [obsT, Complex.mul_im, h1, h2]

theorem contAt_eKep1 (a : ℝ) {γ : HState} (hu : γ.1 ≠ 0) :
    ContinuousAt (fun q : ℝ × HState => eKep1 a q.1 q.2) (0, γ) := by
  show ContinuousAt (fun q : ℝ × HState => ‖q.2.2.1‖ ^ 2 / 2 - (1 + q.1 * a) / ‖q.2.1‖) (0, γ)
  have h1 : Continuous (fun q : ℝ × HState => ‖q.2.2.1‖ ^ 2 / 2) := by fun_prop
  have h2 : Continuous (fun q : ℝ × HState => 1 + q.1 * a) := by fun_prop
  have h3 : ContinuousAt (fun q : ℝ × HState => ‖q.2.1‖) (0, γ) := by fun_prop
  exact h1.continuousAt.sub (h2.continuousAt.div h3 (norm_ne_zero_iff.2 hu))

theorem contAt_eKep2 (c : ℝ) {γ : HState} (hv : γ.2.2.1 ≠ 0) :
    ContinuousAt (fun q : ℝ × HState => eKep2 c q.1 q.2) (0, γ) := by
  show ContinuousAt (fun q : ℝ × HState =>
    ‖q.2.2.2.2‖ ^ 2 / 2 - (1 + q.1 * c) / ‖q.2.2.2.1‖) (0, γ)
  have h1 : Continuous (fun q : ℝ × HState => ‖q.2.2.2.2‖ ^ 2 / 2) := by fun_prop
  have h2 : Continuous (fun q : ℝ × HState => 1 + q.1 * c) := by fun_prop
  have h3 : ContinuousAt (fun q : ℝ × HState => ‖q.2.2.2.1‖) (0, γ) := by fun_prop
  exact h1.continuousAt.sub (h2.continuousAt.div h3 (norm_ne_zero_iff.2 hv))

set_option maxHeartbeats 1600000 in
theorem sim_phase1 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {T₁ η₁ : ℝ} {r₁ rv₁ : ℝ → ℝ} (hRef : SimRef A T₁ η₁ r₁ rv₁)
    (hT₁ : 0 < T₁) (hη₁ : 0 < η₁) (hr₁ : r₁ T₁ < 1 / 4) :
    ∃ k > (0:ℝ), k ≤ k₀ ∧ ∃ δ > (0:ℝ), ∀ (ε : ℝ) (x : HState) (p S : ℝ) (Z : ℝ → HState),
      0 < ε → ε < δ → SolHyp a c ε x p S Z → NearRef a c A δ x p →
      T₁ < S ∧ GeoInt (Z T₁) ∧ k * antiAngle (Z T₁) ≤ Jq a c (Z T₁) ∧
      |rr (Z T₁) * eKep1 a ε (Z T₁)| ≤ 2 * (|A ^ 2 / 2 - 2| + 1) ∧
      |rr (Z T₁) * eKep2 c ε (Z T₁)| ≤ 2 * (|A ^ 2 / 2 - 2| + 1) ∧
      |eKep1 a ε (Z T₁)| ≤ |A ^ 2 / 2 - 2| + 1 ∧ |eKep2 c ε (Z T₁)| ≤ |A ^ 2 / 2 - 2| + 1 := by
  have hI0 : T₁ ∈ Ioo (-η₁) (T₁ + η₁) := ⟨by linarith, by linarith⟩
  have hr0 : 0 < r₁ T₁ := (hRef.2.2 T₁ hI0).1
  have hang : 0 < (1 + a / c) * simW r₁ T₁ / r₁ T₁ := simDelta_pos hRef hT₁ hη₁ ha hc hI0 hT₁
  have hJ : 0 < a / Real.sqrt (r₁ T₁) := simJ_pos hRef ha hI0
  obtain ⟨ang₀, hang₀⟩ : ∃ x, x = (1 + a / c) * simW r₁ T₁ / r₁ T₁ := ⟨_, rfl⟩
  obtain ⟨J₀, hJ₀⟩ : ∃ x, x = a / Real.sqrt (r₁ T₁) := ⟨_, rfl⟩
  rw [← hang₀] at hang
  rw [← hJ₀] at hJ
  obtain ⟨k, hk⟩ : ∃ k, k = min k₀ (J₀ / (4 * ang₀)) := ⟨_, rfl⟩
  have hkpos : 0 < k := by rw [hk]; exact lt_min hk₀ (by positivity)
  have hkk₀ : k ≤ k₀ := by rw [hk]; exact min_le_left _ _
  have hkang : k * ang₀ ≤ J₀ / 4 := by
    have : k ≤ J₀ / (4 * ang₀) := by rw [hk]; exact min_le_right _ _
    calc k * ang₀ ≤ J₀ / (4 * ang₀) * ang₀ := by gcongr
      _ = J₀ / 4 := by field_simp
  obtain ⟨E, hEdef⟩ : ∃ E, E = A ^ 2 / 2 - 2 := ⟨_, rfl⟩
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ, γ = simGamma r₁ rv₁ T₁ := ⟨_, rfl⟩
  have hfree : HelioFree γ₁ := by rw [hγ₁]; exact simGamma_free hr0
  obtain ⟨ρM, hρM, hOM⟩ : ∃ ρM > (0:ℝ), Metric.ball γ₁ ρM ⊆ OM :=
    Metric.isOpen_iff.1 isOpen_OM γ₁ (by rw [hγ₁]; exact simGamma_OM hRef hA hT₁ hη₁ ⟨hT₁, le_rfl⟩ hr₁)
  have hcE1 := contAt_eKep1 a hfree.1
  have hcE2 := contAt_eKep2 c hfree.2.1
  have hv1 : eKep1 a 0 γ₁ = E := by rw [hγ₁, hEdef]; exact eKep1_simGamma hRef hI0 a
  have hv2 : eKep2 c 0 γ₁ = E := by rw [hγ₁, hEdef]; exact eKep2_simGamma hRef hI0 c
  have hev : ∀ᶠ q in 𝓝 ((0:ℝ), γ₁), |eKep1 a q.1 q.2 - E| < 1 ∧ |eKep2 c q.1 q.2 - E| < 1 := by
    have e1 := Metric.tendsto_nhds.1 hcE1.tendsto 1 one_pos
    have e2 := Metric.tendsto_nhds.1 hcE2.tendsto 1 one_pos
    filter_upwards [e1, e2] with q h1 h2
    rw [Real.dist_eq] at h1 h2
    simp only [hv1, hv2] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δe, hδe, hδeH⟩ := Metric.eventually_nhds_iff.1 hev
  have hrr0 : rr γ₁ = r₁ T₁ := by rw [hγ₁]; exact rr_simGamma hr0
  obtain ⟨ρs, hρs⟩ : ∃ ρs, ρs = min (J₀ / (8 * (k + 1))) (min (ang₀ / 2) (min 1 (min ρM δe))) :=
    ⟨_, rfl⟩
  have hρspos : 0 < ρs := by
    rw [hρs]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min one_pos (lt_min hρM hδe)))
  have hρs1 : ρs ≤ J₀ / (8 * (k + 1)) := by rw [hρs]; exact min_le_left _ _
  have hρs2 : ρs ≤ ang₀ / 2 := by rw [hρs]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρs3 : ρs ≤ 1 := by
    rw [hρs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρs4 : ρs ≤ ρM := by
    rw [hρs]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hρs5 : ρs ≤ δe := by
    rw [hρs]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hρJ : k * ρs ≤ J₀ / 8 := by
    have : ρs * (8 * (k + 1)) ≤ J₀ := by rwa [le_div_iff₀ (by positivity)] at hρs1
    nlinarith
  have hρJ2 : ρs ≤ J₀ / 8 := by
    have : ρs * (8 * (k + 1)) ≤ J₀ := by rwa [le_div_iff₀ (by positivity)] at hρs1
    nlinarith
  obtain ⟨δ₀, hδ₀, H⟩ := sim_initial_segment ha hc hRef hT₁ hη₁ (t₀ := T₁) hT₁ le_rfl hρspos
  refine ⟨k, hkpos, hkk₀, min δ₀ (min δe (1 / (10 * (ang₀ + 1)))),
    lt_min hδ₀ (lt_min hδe (by positivity)), ?_⟩
  intro ε x p S Z hε0 hεδ hsol hnear
  obtain ⟨hp, hS, hZ0, hZd, hZf, hZb, hZsyz, hx1, hx2, hx3⟩ := hsol
  have hδ1 : min δ₀ (min δe (1 / (10 * (ang₀ + 1)))) ≤ δ₀ := min_le_left _ _
  have hδ2 : min δ₀ (min δe (1 / (10 * (ang₀ + 1)))) ≤ δe :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : min δ₀ (min δe (1 / (10 * (ang₀ + 1)))) ≤ 1 / (10 * (ang₀ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hxγ : dist x (simGamma r₁ rv₁ 0) < δ₀ := by
    rw [simGamma_zero hRef]; exact lt_of_lt_of_le hnear.1 hδ1
  have hRxγ : dist (helioReflect x) (simGamma r₁ rv₁ 0) < δ₀ := by
    rw [simGamma_zero hRef]; exact lt_of_lt_of_le hnear.reflect hδ1
  have hvel : ‖(2 * p)⁻¹ • (x - helioReflect x) - simVar r₁ rv₁ (a / c) 0‖ ≤ δ₀ :=
    (hnear.vel hp hx1 hx2 hx3 _ (simVar_zero hRef (a / c))).trans hδ1
  have hε₀ : |ε| < δ₀ := by rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ hδ1
  obtain ⟨hex, H2⟩ := H ε hε₀ x hxγ hRxγ
  have hobs0 : obsT x = 0 := obsT_eq_zero hx1 hx2
  have hTS : T₁ < S := by
    by_contra hnot
    rw [not_lt] at hnot
    obtain ⟨ζ', hζ'0, hζ'd, hζ'f⟩ := hex
    have h' := (H2 p hp.ne' hvel ζ' hζ'd hζ'0 hobs0).1 S ⟨hS, hnot⟩
    have heq := helio_unique a c ε hS ζ' Z
      (fun t ht => hζ'd t ⟨ht.1, ht.2.trans hnot⟩) (fun t ht => hZd t ht)
      (fun t ht => hζ'f t ⟨ht.1, ht.2.trans hnot⟩) (by rw [hζ'0, hZ0]) ⟨hS.le, le_rfl⟩
    rw [heq] at h'
    have : obsT (Z S) = 0 := hZsyz
    rw [this] at h'
    simp at h'
  obtain ⟨-, h3, h4, h5⟩ := H2 p hp.ne' hvel Z (fun t ht => hZd t ⟨ht.1, ht.2.trans hTS.le⟩) hZ0
    hobs0
  have h5' : dist (Z T₁) γ₁ < ρs := by rw [hγ₁]; exact h5
  have hOMZ : Z T₁ ∈ OM := hOM (Metric.mem_ball.2 (lt_of_lt_of_le h5' hρs4))
  obtain ⟨hu0, hv0, f1, f2, f5, f6⟩ := hOMZ
  have hpδ : p < min δ₀ (min δe (1 / (10 * (ang₀ + 1)))) := hnear.p_lt hx3
  have hp1 : p < 1 / (10 * (ang₀ + 1)) := lt_of_lt_of_le hpδ hδ3
  have h3a := (abs_lt.1 h3).1
  have h3b := (abs_lt.1 h3).2
  have h4a := (abs_lt.1 h4).1
  have hpos : 0 < antiAngle (Z T₁) := by
    have : (ang₀ - ρs) < antiAngle (Z T₁) / p := by linarith
    have h2 : 0 < antiAngle (Z T₁) / p := by linarith
    exact (div_pos_iff_of_pos_right hp).1 h2
  have hub : antiAngle (Z T₁) < p * (ang₀ + ρs) := by
    have : antiAngle (Z T₁) / p < ang₀ + ρs := by linarith
    rwa [div_lt_iff₀ hp, mul_comm] at this
  have hlt : antiAngle (Z T₁) < 1 / 10 := by
    have h1 : p * (ang₀ + ρs) < 1 / 10 := by
      calc p * (ang₀ + ρs) ≤ p * (ang₀ + 1) := by gcongr
        _ < 1 / (10 * (ang₀ + 1)) * (ang₀ + 1) := by gcongr
        _ = 1 / 10 := by field_simp
    linarith
  -- the cone condition
  have hobsJ : p * (J₀ - ρs) < obsJ a c (Z T₁) := by
    have : J₀ - ρs < obsJ a c (Z T₁) / p := by linarith
    rwa [lt_div_iff₀ hp, mul_comm] at this
  have hνu : 0 < ‖(Z T₁).1‖ := norm_pos_iff.2 hu0
  have hνv : 0 < ‖(Z T₁).2.2.1‖ := norm_pos_iff.2 hv0
  have hrrpos : 0 < rr (Z T₁) := by unfold rr; positivity
  have hrr4 : rr (Z T₁) ≤ 4 * ‖(Z T₁).1‖ := by
    unfold rr
    have := (lt_div_iff₀ hνv).1 f1
    linarith
  have hq := sqrt_ratio_ge hrrpos hrr4
  have hJq := Jq_eq_obsJ a c hνu hrrpos
  have hobspos : 0 < obsJ a c (Z T₁) := by
    have : 0 < p * (J₀ - ρs) := mul_pos hp (by linarith)
    linarith
  have hcone : k * antiAngle (Z T₁) ≤ Jq a c (Z T₁) := by
    rw [hJq]
    have h1 : obsJ a c (Z T₁) / 2 ≤ obsJ a c (Z T₁) * (Real.sqrt ‖(Z T₁).1‖ / Real.sqrt (rr (Z T₁))) := by
      nlinarith
    have h2 : k * antiAngle (Z T₁) ≤ k * (p * (ang₀ + ρs)) := by gcongr
    have h3' : k * (ang₀ + ρs) ≤ (J₀ - ρs) / 2 := by nlinarith
    have h4' : k * (p * (ang₀ + ρs)) ≤ p * ((J₀ - ρs) / 2) := by
      calc k * (p * (ang₀ + ρs)) = p * (k * (ang₀ + ρs)) := by ring
        _ ≤ p * ((J₀ - ρs) / 2) := by gcongr
    nlinarith
  -- energies
  have hdistq : dist (ε, Z T₁) ((0:ℝ), γ₁) < δe := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp only [Real.dist_eq, sub_zero]
      rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ hδ2
    · simp only
      exact lt_of_lt_of_le h5' hρs5
  obtain ⟨e1, e2⟩ := hδeH hdistq
  simp only at e1 e2
  have hE1 : |eKep1 a ε (Z T₁)| ≤ |E| + 1 := by
    have := abs_sub_abs_le_abs_sub (eKep1 a ε (Z T₁)) E
    linarith
  have hE2 : |eKep2 c ε (Z T₁)| ≤ |E| + 1 := by
    have := abs_sub_abs_le_abs_sub (eKep2 c ε (Z T₁)) E
    linarith
  have hrrle : rr (Z T₁) ≤ 2 := by
    have := abs_rr_sub_le (Z T₁) γ₁
    have h7 := (abs_le.1 this).2
    linarith
  refine ⟨hTS, ⟨f1, f2, hpos, hlt, f5, f6⟩, hcone, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hrrpos]
    calc rr (Z T₁) * |eKep1 a ε (Z T₁)| ≤ 2 * (|E| + 1) := by gcongr
      _ = _ := by rw [hEdef]
  · rw [abs_mul, abs_of_pos hrrpos]
    calc rr (Z T₁) * |eKep2 c ε (Z T₁)| ≤ 2 * (|E| + 1) := by gcongr
      _ = _ := by rw [hEdef]
  · rw [← hEdef]; exact hE1
  · rw [← hEdef]; exact hE2

theorem NearRef.mono {a c A δ δ' : ℝ} {x : HState} {p : ℝ} (h : NearRef a c A δ x p)
    (hδ : δ ≤ δ') : NearRef a c A δ' x p :=
  ⟨lt_of_lt_of_le h.1 hδ, lt_of_lt_of_le h.2 hδ⟩

set_option maxHeartbeats 1600000 in
theorem sim_late (a c : ℝ) (ha : 0 < a) (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A)
    (hE : A ^ 2 / 2 - 2 ≤ 0) (hE0 : A ^ 2 / 2 - 2 = 0 → 0 < A)
    {T₁ η₁ : ℝ} {r₁ rv₁ : ℝ → ℝ} (hRef : SimRef A T₁ η₁ r₁ rv₁)
    (hT₁ : 0 < T₁) (hη₁ : 0 < η₁) (hr₁ : r₁ T₁ < 1 / 4) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∀ (ε : ℝ) (x : HState) (p S : ℝ) (Z : ℝ → HState),
      0 < ε → ε < δ → SolHyp a c ε x p S Z → NearRef a c A δ x p → T₁ < S →
      ∀ t_e : ℝ, T₁ < t_e → t_e < S →
      (‖(Z t_e).1‖ / ‖(Z t_e).2.2.1‖ = 1 / 2 ∨ ‖(Z t_e).1‖ / ‖(Z t_e).2.2.1‖ = 2 ∨
        antiAngle (Z t_e) = 1 / 10 ∨ nu1 (Z t_e) = 1 / 2 ∨ nu2 (Z t_e) = 1 / 2) →
      StrictAntiOn (fun t => rr (Z t)) (Icc T₁ t_e) → rr (Z t_e) < ρ := by
  have hI0 : T₁ ∈ Ioo (-η₁) (T₁ + η₁) := ⟨by linarith, by linarith⟩
  have hr0 : 0 < r₁ T₁ := (hRef.2.2 T₁ hI0).1
  obtain ⟨T, hT, η, hη, r, rv, hR, hrT⟩ := simRef_small hE hE0 (ρ := min (ρ / 2) (r₁ T₁))
    (lt_min (by linarith) hr0)
  have hrT1 : r T < ρ / 2 := lt_of_lt_of_le hrT (min_le_left _ _)
  have hrT2 : r T < r₁ T₁ := lt_of_lt_of_le hrT (min_le_right _ _)
  have hTgt : T₁ < T := by
    by_contra hnot
    rw [not_lt] at hnot
    have heq := simRef_eq hR hRef hT hT₁ hη hη₁ T ⟨hT.le, le_min le_rfl hnot⟩
    have hanti := (simRef_anti hRef hA hT₁ hη₁).antitoneOn
    have := hanti ⟨hT.le, hnot⟩ ⟨hT₁.le, le_rfl⟩ hnot
    rw [← heq.1] at this
    linarith
  have hrT₁ : r T₁ = r₁ T₁ :=
    (simRef_eq hR hRef hT hT₁ hη hη₁ T₁ ⟨hT₁.le, le_min hTgt.le le_rfl⟩).1.symm.symm
  have hantiR := (simRef_anti hR hA hT hη).antitoneOn
  have hrsmall : ∀ t ∈ Icc T₁ T, r t < 1 / 4 := fun t ht => by
    have := hantiR ⟨hT₁.le, hTgt.le⟩ ⟨hT₁.le.trans ht.1, ht.2⟩ ht.1
    linarith
  have hIoo : ∀ t ∈ Icc (0:ℝ) T, t ∈ Ioo (-η) (T + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn (simGamma r rv) (Icc T₁ T) := fun t ht =>
    (simGamma_continuous hR a c (hIoo t ⟨hT₁.le.trans ht.1, ht.2⟩)).continuousWithinAt
  obtain ⟨ρ₁, hρ₁, hmarg⟩ := margin_near hcont (fun t ht =>
    simGamma_OM hR hA hT hη ⟨lt_of_lt_of_le hT₁ ht.1, ht.2⟩ (hrsmall t ht))
  have hγ : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt (simGamma r rv) (helioField a c 0 (simGamma r rv t)) t ∧
        HelioFree (simGamma r rv t) := fun t ht =>
    ⟨simGamma_hasDerivAt a c hR ht, simGamma_free (hR.2.2 t ht).1⟩
  obtain ⟨δ₆, hδ₆, hcomp⟩ := helio_comparison a c hT hη (simGamma r rv) hγ
    (ρ := min ρ₁ (ρ / 2)) (lt_min hρ₁ (by linarith))
  obtain ⟨M, δa, hδa, hantiB⟩ := sim_anti_bound a c hR hT hη
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min δ₆ (min δa (1 / (10 * (|M| + 1)))) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδdef]; exact lt_min hδ₆ (lt_min hδa (by positivity))
  have hδ1 : δ ≤ δ₆ := by rw [hδdef]; exact min_le_left _ _
  have hδ2 : δ ≤ δa := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 / (10 * (|M| + 1)) := by
    rw [hδdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδpos, ?_⟩
  intro ε x p S Z hε0 hεδ hsol hnear hTS t_e ht1 hte hface hanti
  obtain ⟨hp, hS, hZ0, hZd, hZf, hZb, hZsyz, hx1, hx2, hx3⟩ := hsol
  have hγ0 : simGamma r rv 0 = simG0 A := simGamma_zero hR
  have hxγ : dist x (simGamma r rv 0) < δ₆ := by
    rw [hγ0]; exact lt_of_lt_of_le hnear.1 hδ1
  have hRxγ : dist (helioReflect x) (simGamma r rv 0) < δa := by
    rw [hγ0]; exact lt_of_lt_of_le hnear.reflect hδ2
  have hxγa : dist x (simGamma r rv 0) < δa := by
    rw [hγ0]; exact lt_of_lt_of_le hnear.1 hδ2
  have hvel : ‖(2 * p)⁻¹ • (x - helioReflect x) - simVar r rv (a / c) 0‖ ≤ δa :=
    (hnear.vel hp hx1 hx2 hx3 _ (simVar_zero hR (a / c))).trans hδ2
  have hε₆ : |ε| < δ₆ := by rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ hδ1
  have hεa : |ε| < δa := by rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ hδ2
  obtain ⟨ζ', hζ'0, hζ'd, hζ'f, hζ'p, huniq⟩ := hcomp ε hε₆ x hxγ
  have hAng := hantiB ε hεa x hxγa hRxγ p hp hvel ζ' hζ'd hζ'0
  have hpδ : p < δ := hnear.p_lt hx3
  have hpM : ∀ t ∈ Icc (0:ℝ) T, antiAngle (ζ' t) < 1 / 10 := by
    intro t ht
    have h1 := hAng t ht
    have h2 : M * p ≤ |M| * p := by gcongr; exact le_abs_self M
    have h3 : |M| * p < |M| * (1 / (10 * (|M| + 1))) + p := by nlinarith [abs_nonneg M]
    have h4 : |M| * p ≤ |M| * (1 / (10 * (|M| + 1))) := by
      gcongr
      exact (hpδ.le.trans hδ3)
    have h5 : |M| * (1 / (10 * (|M| + 1))) < 1 / 10 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg M]
    linarith
  by_cases hcase : t_e ≤ T
  · exfalso
    have hteT : t_e ∈ Icc T₁ T := ⟨ht1.le, hcase⟩
    have hEq := huniq t_e (lt_trans hT₁ ht1) hcase Z hZ0
      (fun t ht => hZd t ⟨ht.1, ht.2.trans hte.le⟩)
      (fun t ht => hZf t ⟨ht.1, ht.2.trans hte.le⟩) ⟨(lt_trans hT₁ ht1).le, le_rfl⟩
    have hmem : Z t_e ∈ OM := by
      rw [hEq]
      exact hmarg t_e hteT _ (lt_of_lt_of_le (hζ'p t_e ⟨(lt_trans hT₁ ht1).le, hcase⟩)
        (min_le_left _ _))
    obtain ⟨-, -, g1, g2, g5, g6⟩ := hmem
    have gA : antiAngle (Z t_e) < 1 / 10 := by
      rw [hEq]; exact hpM t_e ⟨(lt_trans hT₁ ht1).le, hcase⟩
    rcases hface with h | h | h | h | h
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [not_le] at hcase
    have hEq := huniq T hT le_rfl Z hZ0
      (fun t ht => hZd t ⟨ht.1, ht.2.trans (hcase.le.trans hte.le)⟩)
      (fun t ht => hZf t ⟨ht.1, ht.2.trans (hcase.le.trans hte.le)⟩) ⟨hT.le, le_rfl⟩
    have h1 : rr (Z T) < ρ := by
      rw [hEq]
      have := abs_rr_sub_le (ζ' T) (simGamma r rv T)
      have hd := hζ'p T ⟨hT.le, le_rfl⟩
      have hrr := rr_simGamma (r := r) (rv := rv) (t := T) (hR.2.2 T (hIoo T ⟨hT.le, le_rfl⟩)).1
      have := (abs_le.1 this).2
      have := lt_of_lt_of_le hd (min_le_right _ _)
      linarith [(abs_le.1 (abs_rr_sub_le (ζ' T) (simGamma r rv T))).2]
    have := hanti ⟨hTgt.le, hcase.le⟩ ⟨ht1.le, le_rfl⟩ hcase
    simp only at this
    linarith

theorem energy_final {rre e eT Em D ε ρ ρ' : ℝ} (hrr : 0 < rre) (hrr' : rre < ρ') (hD : 0 < D)
    (hEm : 0 ≤ Em) (heT : |eT| ≤ Em) (hdiff : |e - eT| ≤ D * ε / rre) (hε : 0 ≤ ε)
    (hε1 : ε ≤ ρ / (2 * D)) (hρ' : ρ' * Em ≤ ρ / 2) : |rre * e| ≤ ρ := by
  have h1 : |e| ≤ |eT| + D * ε / rre := by
    have := abs_sub_abs_le_abs_sub e eT
    linarith
  have h2 : |rre * e| ≤ rre * |eT| + D * ε := by
    rw [abs_mul, abs_of_pos hrr]
    calc rre * |e| ≤ rre * (|eT| + D * ε / rre) := by gcongr
      _ = rre * |eT| + D * ε := by field_simp
  have h3 : rre * |eT| ≤ ρ' * Em := by
    have : rre * |eT| ≤ ρ' * |eT| := by gcongr
    calc rre * |eT| ≤ ρ' * |eT| := this
      _ ≤ ρ' * Em := by gcongr; exact (hrr.trans hrr').le
  have h4 : D * ε ≤ ρ / 2 := by
    have : D * ε ≤ D * (ρ / (2 * D)) := by gcongr
    calc D * ε ≤ D * (ρ / (2 * D)) := this
      _ = ρ / 2 := by field_simp
  linarith

set_option maxHeartbeats 1600000 in
theorem sim_exit_abstract (a c : ℝ) (ha : 0 < a) (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A)
    (hE : A ^ 2 / 2 - 2 ≤ 0) (hE0 : A ^ 2 / 2 - 2 = 0 → 0 < A) :
    ∃ k > (0:ℝ), ∃ B > (0:ℝ), ∀ ρ > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ (ε : ℝ) (x : HState) (p S : ℝ) (Z : ℝ → HState),
      0 < ε → ε < δ → SolHyp a c ε x p S Z → NearRef a c A δ x p →
      ∃ t_e : ℝ, 0 < t_e ∧ t_e < S ∧ Geo (Z t_e) ∧
        (‖(Z t_e).1‖ / ‖(Z t_e).2.2.1‖ = 1 / 2 ∨ ‖(Z t_e).1‖ / ‖(Z t_e).2.2.1‖ = 2 ∨
          antiAngle (Z t_e) = 1 / 10 ∨ nu1 (Z t_e) = 1 / 2 ∨ nu2 (Z t_e) = 1 / 2) ∧
        0 < antiAngle (Z t_e) ∧ k * antiAngle (Z t_e) ≤ Jq a c (Z t_e) ∧
        nu1 (Z t_e) ≤ B ∧ nu2 (Z t_e) ≤ B ∧ |Aq (Z t_e)| ≤ B ∧ |Cq (Z t_e)| ≤ B ∧
        |rr (Z t_e) * eKep1 a ε (Z t_e)| ≤ ρ ∧ |rr (Z t_e) * eKep2 c ε (Z t_e)| ≤ ρ := by
  obtain ⟨k₀, hk₀, hFE⟩ := first_exit a c ha hc
  obtain ⟨T₁, hT₁, η₁, hη₁, r₁, rv₁, hRef, hr₁⟩ := simRef_small hE hE0 (ρ := 1 / 4) (by norm_num)
  obtain ⟨k, hk, hkk₀, δ₁, hδ₁, H1⟩ := sim_phase1 a c ha hc hA hk₀ hRef hT₁ hη₁ hr₁
  obtain ⟨Em, hEm⟩ : ∃ Em, Em = |A ^ 2 / 2 - 2| + 1 := ⟨_, rfl⟩
  have hEm0 : 1 ≤ Em := by rw [hEm]; linarith [abs_nonneg (A ^ 2 / 2 - 2)]
  have hEb : 0 < 4 * Em := by linarith
  obtain ⟨ε₃, hε₃, hε₃1, D, hD, hFE'⟩ := hFE k (4 * Em) hk hkk₀ hEb
  have hB : 0 < Bbd a c (4 * Em) := by unfold Bbd; linarith
  refine ⟨k, hk, Bbd a c (4 * Em), hB, fun ρ hρ => ?_⟩
  obtain ⟨δ₂, hδ₂, H2⟩ := sim_late a c ha hc hA hE hE0 hRef hT₁ hη₁ hr₁
    (ρ := ρ / (2 * Em)) (by positivity)
  refine ⟨min δ₁ (min δ₂ (min ε₃ (ρ / (2 * D)))), lt_min hδ₁ (lt_min hδ₂ (lt_min hε₃
    (by positivity))), ?_⟩
  intro ε x p S Z hε0 hεδ hsol hnear
  have hd1 : min δ₁ (min δ₂ (min ε₃ (ρ / (2 * D)))) ≤ δ₁ := min_le_left _ _
  have hd2 : min δ₁ (min δ₂ (min ε₃ (ρ / (2 * D)))) ≤ δ₂ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : min δ₁ (min δ₂ (min ε₃ (ρ / (2 * D)))) ≤ ε₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 : min δ₁ (min δ₂ (min ε₃ (ρ / (2 * D)))) ≤ ρ / (2 * D) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hTS, hGI, hcone, he1, he2, hE1, hE2⟩ :=
    H1 ε x p S Z hε0 (lt_of_lt_of_le hεδ hd1) hsol (hnear.mono hd1)
  obtain ⟨hp, hS, hZ0, hZd, hZf, hZb, hZsyz, -, -, -⟩ := id hsol
  have hsub : ∀ t ∈ Icc T₁ S, t ∈ Icc (0:ℝ) S := fun t ht => ⟨hT₁.le.trans ht.1, ht.2⟩
  obtain ⟨t_e, ⟨hte1, hte2⟩, hGeo, hface, hPC⟩ := hFE' ε Z T₁ S hε0.le
    (lt_of_lt_of_le hεδ hd3).le hTS (fun t ht => hZd t (hsub t ht)) (fun t ht => hZf t (hsub t ht))
    (fun t ht => hZb t (hsub t ht)) hZsyz hGI hcone (by rw [← hEm] at he1; linarith)
    (by rw [← hEm] at he2; linarith)
  have hrr := H2 ε x p S Z hε0 (lt_of_lt_of_le hεδ hd2) hsol (hnear.mono hd2) hTS t_e hte1 hte2
    hface hPC.2.2.1
  have hG := hGeo t_e ⟨hte1.le, le_rfl⟩
  have hrpos : 0 < rr (Z t_e) := hG.rr_pos
  have hmono := hPC.2.1 ⟨le_rfl, hte1.le⟩ ⟨hte1.le, le_rfl⟩ hte1
  have hen := hPC.2.2.2.1 t_e ⟨hte1.le, le_rfl⟩
  have hbd := hPC.2.2.2.2.2 t_e ⟨hte1.le, le_rfl⟩
  have hρ' : ρ / (2 * Em) * (|A ^ 2 / 2 - 2| + 1) ≤ ρ / 2 := by
    rw [← hEm]; exact le_of_eq (by field_simp)
  have hεD : ε ≤ ρ / (2 * D) := (lt_of_lt_of_le hεδ hd4).le
  refine ⟨t_e, lt_trans hT₁ hte1, hte2, hG, hface, ?_, hPC.1 t_e ⟨hte1.le, le_rfl⟩, hbd.2.1,
    hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2, ?_, ?_⟩
  · linarith [hGI.2.2.1]
  · exact energy_final hrpos hrr hD (by linarith) hE1 hen.1 hε0.le hεD hρ'
  · exact energy_final hrpos hrr hD (by linarith) hE2 hen.2 hε0.le hεD hρ'

theorem cState_eq_relScaled {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    cState o t₀ x y = relScaled o t₀ (bmLam x y) := by
  unfold cState relScaled relState
  simp only [bmq_zero, bmv_zero, bmKapLam, Pi.smul_apply, smul_sub]

/-- The rescaled orbit solution of the heliocentric field. -/
def orbZ {m : Mass} (o : Orbit m) (t₀ x y : ℝ) (τ : ℝ) : HState :=
  relScaled o (t₀ + τ / simKappa (bmLam x y)) (bmLam x y)

theorem orbZ_zero {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    orbZ o t₀ x y 0 = cState o t₀ x y := by
  unfold orbZ; rw [cState_eq_relScaled]; simp

theorem solHyp_of_orbit (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hw : o.BWing t₀ t₂) (hp : 0 < (cState o t₀ x y).2.1.im) :
    SolHyp a c ε (cState o t₀ x y) (cState o t₀ x y).2.1.im
      ((t₂ - t₀) * simKappa (bmLam x y)) (orbZ o t₀ x y) := by
  have hl := bmLam_pos hx hy
  have hk := simKappa_pos hl
  obtain ⟨hlt, hsub, -, -, -, -, ha2, -⟩ := hw
  have hmem : ∀ τ ∈ Icc (0:ℝ) ((t₂ - t₀) * simKappa (bmLam x y)),
      t₀ + τ / simKappa (bmLam x y) ∈ o.domain := by
    intro τ hτ
    apply hsub
    constructor
    · have := div_nonneg hτ.1 hk.le
      linarith
    · have h := div_le_div_of_nonneg_right hτ.2 hk.le
      rw [mul_div_assoc, div_self hk.ne', mul_one] at h
      linarith
  have hnorm := cState_normal o hx hy h0 h2
  refine ⟨hp, mul_pos (by linarith) hk, orbZ_zero o t₀ x y, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro τ hτ
    exact relScaled_hasDerivAt o hl t₀ (hmem τ hτ)
  · intro τ hτ
    exact relScaled_free o hl (hmem τ hτ)
  · intro τ hτ
    have hb := orbit_ell_balance' hε.ne' o (hmem τ hτ)
    unfold orbZ
    rw [relScaled_eq_rsc o _ _ hl]
    exact (balance_rsc a c ε (Real.sqrt_pos.2 hl) (by simp)).2 hb
  · have e : t₀ + ((t₂ - t₀) * simKappa (bmLam x y)) / simKappa (bmLam x y) = t₂ := by
      field_simp; ring
    show ccW (orbZ o t₀ x y ((t₂ - t₀) * simKappa (bmLam x y))) = 0
    unfold orbZ
    rw [ccW_relScaled, e, ha2]; simp
  · rw [hnorm]; simp
  · rw [hnorm]; simp

theorem im_ratio_eq_Sf (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hw : o.BWing t₀ t₂) (hd : (o.v t₀ 0 - o.v t₀ 1).im ≠ 0)
    (hp : 0 < (cState o t₀ x y).2.1.im) :
    (cState o t₀ x y).2.2.2.im / (cState o t₀ x y).2.1.im = Sf a c ε (bmSigma x y) := by
  obtain ⟨f1, -⟩ := orbit_facts a c ε ha hc hε o hx hy h0 h2 hw hd
  rw [cState_normal o hx hy h0 h2]
  simp only
  rw [f1]
  rw [cState_normal o hx hy h0 h2] at hp
  simp only at hp
  field_simp

/-- The boundary faces of the geometric strip. -/
def Face (z : HState) : Prop :=
  ‖z.1‖ / ‖z.2.2.1‖ = 1 / 2 ∨ ‖z.1‖ / ‖z.2.2.1‖ = 2 ∨ antiAngle z = 1 / 10 ∨
    nu1 z = 1 / 2 ∨ nu2 z = 1 / 2

theorem face_rsc {s : ℝ} {ω : ℂ} {z : HState} (hs : 0 < s) (hω : ‖ω‖ = 1) (h : Face z) :
    Face (rsc s ω z) := by
  unfold Face at *
  rw [ratio_rsc hs hω, antiAngle_rsc hs hω, nu1_rsc hs hω, nu2_rsc hs hω]
  exact h

/-- The core data at one orbit (all but the energy smallness). -/
def CoreProp (a c k B ε : ℝ) (o : Orbit (dominantMass a c ε)) (s t₂ Λ : ℝ) (ω : ℂ) : Prop :=
  0 < Λ ∧ ‖ω‖ = 1 ∧ s < t₂ ∧ Icc s t₂ ⊆ o.domain ∧ (∀ t ∈ Ioo s t₂, area (o.q t) ≠ 0) ∧
    area (o.q t₂) = 0 ∧ Middle (o.q t₂) 1 ∧
    Geo (relRS o s Λ ω) ∧ 0 < (relRS o s Λ ω).2.2.1.re ∧ (relRS o s Λ ω).2.2.1.im = 0 ∧
    rr (relRS o s Λ ω) = 1 ∧ Face (relRS o s Λ ω) ∧ 0 < antiAngle (relRS o s Λ ω) ∧
    k * antiAngle (relRS o s Λ ω) ≤ Jq a c (relRS o s Λ ω) ∧ Balance a c ε (relRS o s Λ ω) ∧
    nu1 (relRS o s Λ ω) ≤ B ∧ nu2 (relRS o s Λ ω) ≤ B ∧ |Aq (relRS o s Λ ω)| ≤ B ∧
    |Cq (relRS o s Λ ω)| ≤ B

theorem unit_rot (v : ℂ) (hv : v ≠ 0) :
    ‖(((‖v‖ : ℝ) : ℂ))⁻¹ * star v‖ = 1 ∧ (((‖v‖ : ℝ) : ℂ))⁻¹ * star v * v = ((‖v‖ : ℝ) : ℂ) := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn' : (((‖v‖ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, norm_star]
    field_simp
  · have : star v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    rw [mul_assoc, this]
    push_cast
    field_simp

theorem core_of_exit (a c ε : ℝ) (hε : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw : o.BWing t₀ t₂) {k B ρ te : ℝ} (hte0 : 0 < te)
    (hte : te < (t₂ - t₀) * simKappa (bmLam x y))
    (hbal : Balance a c ε (orbZ o t₀ x y te))
    (hG : Geo (orbZ o t₀ x y te)) (hF : Face (orbZ o t₀ x y te))
    (hanti : 0 < antiAngle (orbZ o t₀ x y te))
    (hcone : k * antiAngle (orbZ o t₀ x y te) ≤ Jq a c (orbZ o t₀ x y te))
    (hn1 : nu1 (orbZ o t₀ x y te) ≤ B) (hn2 : nu2 (orbZ o t₀ x y te) ≤ B)
    (hA : |Aq (orbZ o t₀ x y te)| ≤ B) (hC : |Cq (orbZ o t₀ x y te)| ≤ B)
    (he1 : |rr (orbZ o t₀ x y te) * eKep1 a ε (orbZ o t₀ x y te)| ≤ ρ)
    (he2 : |rr (orbZ o t₀ x y te) * eKep2 c ε (orbZ o t₀ x y te)| ≤ ρ) :
    ∃ (s Λ : ℝ) (ω : ℂ), CoreProp a c k B ε o s t₂ Λ ω ∧
      |eKep1 a ε (relRS o s Λ ω)| ≤ ρ ∧ |eKep2 c ε (relRS o s Λ ω)| ≤ ρ := by
  have hl := bmLam_pos hx hy
  have hk := simKappa_pos hl
  obtain ⟨hlt, hsub, -, -, -, hnz, ha2, hm2⟩ := hw
  obtain ⟨sq, hsq⟩ : ∃ sq, sq = Real.sqrt (bmLam x y) := ⟨_, rfl⟩
  have hsq0 : 0 < sq := by rw [hsq]; exact Real.sqrt_pos.2 hl
  set s_e := t₀ + te / simKappa (bmLam x y) with hse
  have hte' : te / simKappa (bmLam x y) < t₂ - t₀ := by
    rw [div_lt_iff₀ hk]; exact hte
  have hse0 : t₀ < s_e := by
    have := div_pos hte0 hk; linarith
  have hse2 : s_e < t₂ := by linarith
  set ζ := orbZ o t₀ x y te with hζdef
  have hζ : ζ = rsc sq 1 (relState o s_e) := by
    rw [hζdef]; unfold orbZ; rw [relScaled_eq_rsc o _ _ hl, hsq]
  have hrr := hG.rr_pos
  obtain ⟨s', hs'⟩ : ∃ s', s' = (Real.sqrt (rr ζ))⁻¹ := ⟨_, rfl⟩
  have hsr : 0 < Real.sqrt (rr ζ) := Real.sqrt_pos.2 hrr
  have hs'0 : 0 < s' := by rw [hs']; positivity
  have hs'rr : s' ^ 2 * rr ζ = 1 := by
    rw [hs', inv_pow, Real.sq_sqrt hrr.le]; field_simp
  have hv : ζ.2.2.1 ≠ 0 := hG.2.1
  obtain ⟨hω1, hωv⟩ := unit_rot ζ.2.2.1 hv
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (((‖ζ.2.2.1‖ : ℝ) : ℂ))⁻¹ * star ζ.2.2.1 := ⟨_, rfl⟩
  rw [← hω] at hω1 hωv
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (s' * sq) ^ 2 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hCeq : relRS o s_e Λ ω = rsc s' ω ζ := by
    rw [relRS_eq_rsc o s_e Λ ω hΛ0, hζ, rsc_rsc, mul_one, hΛ, Real.sqrt_sq (by positivity)]
  refine ⟨s_e, Λ, ω, ⟨hΛ0, hω1, hse2, fun t ht => hsub ⟨hse0.le.trans ht.1, ht.2⟩,
    fun t ht => hnz t ⟨lt_of_lt_of_le hse0 ht.1.le, ht.2⟩, ha2, hm2, ?_⟩, ?_, ?_⟩
  · have hve : (rsc s' ω ζ).2.2.1 = ((s' ^ 2 * ‖ζ.2.2.1‖ : ℝ) : ℂ) := by
      unfold rsc
      simp only
      rw [Complex.real_smul, hωv]
      push_cast
      ring
    have hvn : 0 < ‖ζ.2.2.1‖ := norm_pos_iff.2 hv
    rw [hCeq]
    refine ⟨geo_rsc hs'0 hω1 hG, ?_, ?_, ?_, face_rsc hs'0 hω1 hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hve, Complex.ofReal_re]; positivity
    · rw [hve, Complex.ofReal_im]
    · rw [rr_rsc hs'0 hω1, hs'rr]
    · rw [antiAngle_rsc hs'0 hω1]; exact hanti
    · rw [antiAngle_rsc hs'0 hω1, Jq_rsc a c hs'0 hω1]; exact hcone
    · exact (balance_rsc a c ε hs'0 hω1).2 hbal
    · rw [nu1_rsc hs'0 hω1]; exact hn1
    · rw [nu2_rsc hs'0 hω1]; exact hn2
    · rw [Aq_rsc hs'0 hω1]; exact hA
    · rw [Cq_rsc hs'0 hω1]; exact hC
  · rw [hCeq]
    have := rr_eKep1_rsc a ε (z := ζ) hs'0 hω1 (ω := ω)
    rw [rr_rsc hs'0 hω1, hs'rr, one_mul] at this
    rw [this]; exact he1
  · rw [hCeq]
    have := rr_eKep2_rsc c ε (z := ζ) hs'0 hω1 (ω := ω)
    rw [rr_rsc hs'0 hω1, hs'rr, one_mul] at this
    rw [this]; exact he2

theorem sf_small (a c : ℝ) (hc : 0 < c) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ' > (0:ℝ), ∀ ε σ : ℝ, |ε| < δ' → |σ - 1 / 2| < δ' → |Sf a c ε σ - a / c| < δ₀ := by
  have hcont := Sf_cont a c (1 / 2) hc.ne' (by norm_num)
  obtain ⟨δ', hδ', h⟩ := Metric.continuousAt_iff.1 hcont δ₀ hδ₀
  refine ⟨δ', hδ', fun ε σ hε hσ => ?_⟩
  have hd : dist ((ε, σ) : ℝ × ℝ) (0, 1 / 2) < δ' := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hε, by simpa [Real.dist_eq] using hσ⟩
  have := h hd
  rw [Real.dist_eq, Sf_zero] at this
  have e : a * (1 / 2) / (c * (1 - 1 / 2)) = a / c := by field_simp; norm_num
  rw [e] at this
  exact this

theorem sigma_close {a c ε A δ : ℝ} (o : Orbit (dominantMass a c ε)) {t₀ x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hdist : dist (cState o t₀ x y) (simG0 A) < δ) : |bmSigma x y - 1 / 2| < δ := by
  have e1 := dist_fst_le (cState o t₀ x y) (simG0 A)
  rw [cState_normal o hx hy h0 h2] at e1 hdist
  simp only [simG0] at e1
  rw [Complex.dist_eq] at e1
  have e : -(bmSigma x y : ℂ) - (((-(1 / 2 : ℝ) : ℝ)) : ℂ) = ((1 / 2 - bmSigma x y : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at e1
  exact lt_of_le_of_lt e1 hdist

set_option maxHeartbeats 800000 in
theorem sim_orbit_step (a c : ℝ) (ha : 0 < a) (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A)
    (hE : A ^ 2 / 2 - 2 ≤ 0) (hE0 : A ^ 2 / 2 - 2 = 0 → 0 < A) :
    ∃ k > (0:ℝ), ∃ B > (0:ℝ), ∀ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) → o.BWing t₀ t₂ →
      (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 → 0 < (cState o t₀ x y).2.1.im →
      dist (cState o t₀ x y) (simG0 A) < δ →
      ∃ (s Λ : ℝ) (ω : ℂ), CoreProp a c k B ε o s t₂ Λ ω ∧
        |eKep1 a ε (relRS o s Λ ω)| ≤ ρ ∧ |eKep2 c ε (relRS o s Λ ω)| ≤ ρ := by
  obtain ⟨k, hk, B, hB, H⟩ := sim_exit_abstract a c ha hc hA hE hE0
  refine ⟨k, hk, B, hB, fun ρ hρ => ?_⟩
  obtain ⟨δ₀, hδ₀, H0⟩ := H ρ hρ
  obtain ⟨δ', hδ', hSf⟩ := sf_small a c hc hδ₀
  refine ⟨min δ₀ δ', lt_min hδ₀ hδ', ?_⟩
  intro ε hε hεδ o t₀ t₂ x y hx hy h0 h2 hw hd hp hdist
  have hsol := solHyp_of_orbit a c ε ha hc hε o hx hy h0 h2 hw hp
  have hδ1 : min δ₀ δ' ≤ δ₀ := min_le_left _ _
  have hδ2 : min δ₀ δ' ≤ δ' := min_le_right _ _
  have hnear : NearRef a c A δ₀ (cState o t₀ x y) (cState o t₀ x y).2.1.im := by
    refine ⟨lt_of_lt_of_le hdist hδ1, ?_⟩
    rw [im_ratio_eq_Sf a c ε ha hc hε o hx hy h0 h2 hw hd hp]
    apply hSf ε (bmSigma x y)
    · rw [abs_of_pos hε]; exact lt_of_lt_of_le hεδ hδ2
    · exact lt_of_lt_of_le (sigma_close o hx hy h0 h2 hdist) hδ2
  obtain ⟨te, hte0, hteS, hG, hF, hanti, hcone, hn1, hn2, hA', hC', he1, he2⟩ :=
    H0 ε (cState o t₀ x y) _ _ (orbZ o t₀ x y) hε (lt_of_lt_of_le hεδ hδ1) hsol hnear
  exact core_of_exit a c ε hε o hx hy hw hte0 hteS (hsol.2.2.2.2.2.1 te ⟨hte0.le, hteS.le⟩)
    hG hF hanti hcone hn1 hn2 hA' hC' he1 he2

/-- The body of `SimultaneousRadialExclusion` for fixed `a c A`. -/
def SimBody (a c A : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-((1/2 : ℝ) : ℂ), (A : ℂ), ((1/2 : ℝ) : ℂ), ((-A : ℝ) : ℂ)) < δ → False

theorem simBody_iff (a c A : ℝ) :
    SimBody a c A ↔ ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-((1/2 : ℝ) : ℂ), (A : ℂ), ((1/2 : ℝ) : ℂ), ((-A : ℝ) : ℂ)) < δ → False := Iff.rfl

theorem simG0_eq (A : ℝ) :
    simG0 A = (-((1/2 : ℝ) : ℂ), (A : ℂ), ((1/2 : ℝ) : ℂ), ((-A : ℝ) : ℂ)) := by
  simp [simG0]

theorem negVel_simG0 (A : ℝ) : negVel (simG0 A) = simG0 (-A) := by
  simp [negVel, simG0]

/-- Seed orbits: forward wing, conjugation-normalized, near `simG0 |A|`. -/
theorem sim_seed (a c : ℝ) (A : ℝ) (hcounter : ¬ SimBody a c A) :
    ∀ δ > (0:ℝ), ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∃ (o : Orbit (dominantMass a c ε)) (t₀ t₂ x y : ℝ),
      0 < x ∧ 0 < y ∧ o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) ∧ o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) ∧
      o.BWing t₀ t₂ ∧ (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 ∧ 0 < (cState o t₀ x y).2.1.im ∧
      dist (cState o t₀ x y) (simG0 |A|) < δ := by
  intro δ hδ
  by_contra hno
  apply hcounter
  rw [simBody_iff]
  refine ⟨δ, hδ, fun ε hε hεδ o t₀ t₂ tb x y hx hy h0 h2 hw hr hd hdist => ?_⟩
  apply hno
  refine ⟨ε, hε, hεδ, ?_⟩
  -- the orientation
  have key : ∀ (o' : Orbit (dominantMass a c ε)) (t₀' t₂' : ℝ),
      o'.q t₀' 0 - o'.q t₀' 1 = -(x : ℂ) → o'.q t₀' 2 - o'.q t₀' 1 = (y : ℂ) →
      o'.BWing t₀' t₂' → (o'.v t₀' 0 - o'.v t₀' 1).im ≠ 0 →
      dist (cState o' t₀' x y) (simG0 |A|) < δ →
      ∃ (o : Orbit (dominantMass a c ε)) (t₀ t₂ x y : ℝ),
        0 < x ∧ 0 < y ∧ o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) ∧ o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) ∧
        o.BWing t₀ t₂ ∧ (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 ∧ 0 < (cState o t₀ x y).2.1.im ∧
        dist (cState o t₀ x y) (simG0 |A|) < δ := by
    intro o' t₀' t₂' h0' h2' hw' hd' hdist'
    have hp : (cState o' t₀' x y).2.1.im ≠ 0 := by
      rw [cState_normal o' hx hy h0' h2']
      simp only
      rw [bmdu_eq, Complex.real_smul, Complex.im_ofReal_mul]
      exact mul_ne_zero (div_pos (bmLam_pos hx hy) (bmKapLam_pos hx hy)).ne' hd'
    rcases hp.lt_or_gt with hneg | hpos
    · refine ⟨o'.conj, t₀', t₂', x, y, hx, hy, (o'.conj_q_diff_real h0' h2').1,
        (o'.conj_q_diff_real h0' h2').2, hw'.conj, ?_, ?_, ?_⟩
      · rw [Orbit.conj_v_diff_im]; exact neg_ne_zero.2 hd'
      · rw [cState_conj]
        simp only [Complex.star_def, Complex.conj_im]
        linarith
      · rw [cState_conj]
        have e : ((star (cState o' t₀' x y).1, star (cState o' t₀' x y).2.1,
            star (cState o' t₀' x y).2.2.1, star (cState o' t₀' x y).2.2.2) : HState) =
            helioReflect (cState o' t₀' x y) := by
          simp [helioReflect_apply]
        rw [e, dist_reflect_fixed (simG0_reflect _)]
        exact hdist'
    · exact ⟨o', t₀', t₂', x, y, hx, hy, h0', h2', hw', hd', hpos, hdist'⟩
  have hdist0 : dist (cState o t₀ x y) (simG0 A) < δ := by
    rw [simG0_eq]; exact hdist
  rcases le_or_gt 0 A with hA | hA
  · exact key o t₀ t₂ h0 h2 hw hd (by rw [abs_of_nonneg hA]; exact hdist0)
  · refine key o.reverse (-t₀) (-tb) (o.reverse_q_diff_real h0 h2).1
      (o.reverse_q_diff_real h0 h2).2 hr
      (by rw [Orbit.reverse_v_diff_im]; exact neg_ne_zero.2 hd) ?_
    rw [abs_of_neg hA, ← negVel_simG0, cState_reverse]
    have : (((cState o t₀ x y).1, -(cState o t₀ x y).2.1, (cState o t₀ x y).2.2.1,
      -(cState o t₀ x y).2.2.2) : HState) = negVel (cState o t₀ x y) := rfl
    rw [this, dist_negVel]
    exact hdist0

theorem CoreProp.Λ_pos {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : 0 < Λ := h.1

theorem CoreProp.ω_norm {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : ‖ω‖ = 1 := h.2.1

theorem CoreProp.s_lt {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : s < t₂ := h.2.2.1

theorem CoreProp.domain_sub {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : Icc s t₂ ⊆ o.domain := h.2.2.2.1

theorem CoreProp.area_ne {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : ∀ t ∈ Ioo s t₂, area (o.q t) ≠ 0 := h.2.2.2.2.1

theorem CoreProp.area_end {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : area (o.q t₂) = 0 := h.2.2.2.2.2.1

theorem CoreProp.middle_end {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : Middle (o.q t₂) 1 := h.2.2.2.2.2.2.1

theorem CoreProp.geo {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : Geo (relRS o s Λ ω) := h.2.2.2.2.2.2.2.1

theorem CoreProp.v_re_pos {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : 0 < (relRS o s Λ ω).2.2.1.re := h.2.2.2.2.2.2.2.2.1

theorem CoreProp.v_im {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : (relRS o s Λ ω).2.2.1.im = 0 := h.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.rr_one {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : rr (relRS o s Λ ω) = 1 := h.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.face {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : Face (relRS o s Λ ω) := h.2.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.anti_pos {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : 0 < antiAngle (relRS o s Λ ω) := h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.cone {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : k * antiAngle (relRS o s Λ ω) ≤ Jq a c (relRS o s Λ ω) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.balance {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : Balance a c ε (relRS o s Λ ω) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.nu1_le {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : nu1 (relRS o s Λ ω) ≤ B := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.nu2_le {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : nu2 (relRS o s Λ ω) ≤ B := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.Aq_le {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : |Aq (relRS o s Λ ω)| ≤ B := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem CoreProp.Cq_le {a c k B ε : ℝ} {o : Orbit (dominantMass a c ε)} {s t₂ Λ : ℝ} {ω : ℂ}
    (h : CoreProp a c k B ε o s t₂ Λ ω) : |Cq (relRS o s Λ ω)| ≤ B := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Core exit data along a sequence of orbits `o j` with `ε j → 0`, each exiting the geometric strip
of `relRS (o j) (s j) (Λ j) (ω j)`, before the next syzygy `t₂ j` (body 1 in the middle). -/
structure SimCoreSeq (a c k B : ℝ) where
  ε : ℕ → ℝ
  o : ∀ j, Orbit (dominantMass a c (ε j))
  s : ℕ → ℝ
  t₂ : ℕ → ℝ
  ω : ℕ → ℂ
  Λ : ℕ → ℝ
  ε_pos : ∀ j, 0 < ε j
  ε_tendsto : Tendsto ε atTop (𝓝 0)
  Λ_pos : ∀ j, 0 < Λ j
  ω_norm : ∀ j, ‖ω j‖ = 1
  s_lt : ∀ j, s j < t₂ j
  domain_sub : ∀ j, Icc (s j) (t₂ j) ⊆ (o j).domain
  area_ne : ∀ j, ∀ t ∈ Ioo (s j) (t₂ j), area ((o j).q t) ≠ 0
  area_end : ∀ j, area ((o j).q (t₂ j)) = 0
  middle_end : ∀ j, Middle ((o j).q (t₂ j)) 1
  geo : ∀ j, Geo (relRS (o j) (s j) (Λ j) (ω j))
  v_re_pos : ∀ j, 0 < (relRS (o j) (s j) (Λ j) (ω j)).2.2.1.re
  v_im : ∀ j, (relRS (o j) (s j) (Λ j) (ω j)).2.2.1.im = 0
  rr_one : ∀ j, rr (relRS (o j) (s j) (Λ j) (ω j)) = 1
  face : ∀ j, Face (relRS (o j) (s j) (Λ j) (ω j))
  anti_pos : ∀ j, 0 < antiAngle (relRS (o j) (s j) (Λ j) (ω j))
  cone : ∀ j, k * antiAngle (relRS (o j) (s j) (Λ j) (ω j)) ≤ Jq a c (relRS (o j) (s j) (Λ j) (ω j))
  balance : ∀ j, Balance a c (ε j) (relRS (o j) (s j) (Λ j) (ω j))
  nu1_le : ∀ j, nu1 (relRS (o j) (s j) (Λ j) (ω j)) ≤ B
  nu2_le : ∀ j, nu2 (relRS (o j) (s j) (Λ j) (ω j)) ≤ B
  Aq_le : ∀ j, |Aq (relRS (o j) (s j) (Λ j) (ω j))| ≤ B
  Cq_le : ∀ j, |Cq (relRS (o j) (s j) (Λ j) (ω j))| ≤ B
  eKep1_tendsto : Tendsto (fun j => eKep1 a (ε j) (relRS (o j) (s j) (Λ j) (ω j))) atTop (𝓝 0)
  eKep2_tendsto : Tendsto (fun j => eKep2 c (ε j) (relRS (o j) (s j) (Λ j) (ω j))) atTop (𝓝 0)

set_option maxHeartbeats 800000 in
theorem simCoreSeq_of_counterexample (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (A : ℝ)
    (hE : A ^ 2 / 2 - 2 ≤ 0)
    (hcounter : ¬ ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-((1/2 : ℝ) : ℂ), (A : ℂ), ((1/2 : ℝ) : ℂ), ((-A : ℝ) : ℂ)) < δ → False) :
    ∃ k B : ℝ, 0 < k ∧ 0 < B ∧ Nonempty (SimCoreSeq a c k B) := by
  have hcn : ¬ SimBody a c A := hcounter
  have hA₁ : 0 ≤ |A| := abs_nonneg A
  have hE₁ : |A| ^ 2 / 2 - 2 ≤ 0 := by rw [sq_abs]; exact hE
  have hE0₁ : |A| ^ 2 / 2 - 2 = 0 → 0 < |A| := by
    intro h
    by_contra hneg
    have : |A| = 0 := le_antisymm (not_lt.1 hneg) hA₁
    rw [this] at h
    norm_num at h
  obtain ⟨k, hk, B, hB, H⟩ := sim_orbit_step a c ha hc hA₁ hE₁ hE0₁
  refine ⟨k, B, hk, hB, ?_⟩
  have hper : ∀ n : ℕ, ∃ (ε : ℝ) (_ : 0 < ε) (o : Orbit (dominantMass a c ε)) (s t₂ Λ : ℝ) (ω : ℂ),
      ε < 1 / ((n : ℝ) + 1) ∧ CoreProp a c k B ε o s t₂ Λ ω ∧
      |eKep1 a ε (relRS o s Λ ω)| ≤ 1 / ((n : ℝ) + 1) ∧
      |eKep2 c ε (relRS o s Λ ω)| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hρ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, Hδ⟩ := H _ hρ
    obtain ⟨ε, hε, hεδ, o, t₀, t₂, x, y, hx, hy, h0, h2, hw, hd, hp, hdist⟩ :=
      sim_seed a c A hcn (min δ (1 / ((n : ℝ) + 1))) (lt_min hδ hρ)
    obtain ⟨s, Λ, ω, hcore, he1, he2⟩ := Hδ ε hε (lt_of_lt_of_le hεδ (min_le_left _ _)) o t₀ t₂ x y
      hx hy h0 h2 hw hd hp (lt_of_lt_of_le hdist (min_le_left _ _))
    exact ⟨ε, hε, o, s, t₂, Λ, ω, lt_of_lt_of_le hεδ (min_le_right _ _), hcore, he1, he2⟩
  choose ε hε o s t₂ Λ ω hεlt hcore he1 he2 using hper
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨⟨ε, o, s, t₂, ω, Λ, hε, ?_, fun j => (hcore j).Λ_pos, fun j => (hcore j).ω_norm,
    fun j => (hcore j).s_lt, fun j => (hcore j).domain_sub, fun j => (hcore j).area_ne,
    fun j => (hcore j).area_end, fun j => (hcore j).middle_end, fun j => (hcore j).geo,
    fun j => (hcore j).v_re_pos, fun j => (hcore j).v_im, fun j => (hcore j).rr_one,
    fun j => (hcore j).face, fun j => (hcore j).anti_pos, fun j => (hcore j).cone,
    fun j => (hcore j).balance, fun j => (hcore j).nu1_le, fun j => (hcore j).nu2_le,
    fun j => (hcore j).Aq_le, fun j => (hcore j).Cq_le, ?_, ?_⟩⟩
  · exact squeeze_zero (fun n => (hε n).le) (fun n => (hεlt n).le) hlim0
  · exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using he1 n) hlim0
  · exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using he2 n) hlim0

end ACS4
