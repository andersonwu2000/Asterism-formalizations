import ACS4.KeplerReference

noncomputable section
namespace ACS4
open Filter Topology Set

/-- Abstract data of a radial Levi-Civita solution `ζ'' = k ζ` with `ζ' = v`
and the first integral `v² - k ζ² = μ/2`. -/
def RadialLC (μ k : ℝ) (ζ v : ℝ → ℝ) : Prop :=
  0 < μ ∧ (∀ s, HasDerivAt ζ (v s) s) ∧ (∀ s, HasDerivAt v (k * ζ s) s) ∧
    ∀ s, v s ^ 2 - k * ζ s ^ 2 = μ / 2

theorem RadialLC.reverse {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) :
    RadialLC μ k (fun s => ζ (-s)) (fun s => -v (-s)) := by
  obtain ⟨hμ, hζ, hv, hI⟩ := h
  refine ⟨hμ, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · have := (hζ (-s)).comp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using this
  · have h : HasDerivAt (fun s => -(v (-s))) (-(k * ζ (-s) * -1)) s :=
      ((hv (-s)).comp s (hasDerivAt_neg s)).neg
    simpa using h
  · show (-v (-s)) ^ 2 - k * ζ (-s) ^ 2 = μ / 2
    rw [neg_sq]
    exact hI (-s)

/-- Pre-collision existence in physical time for an abstract radial LC solution. -/
theorem radialLC_window {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) {l : ℝ} (hl : 0 < l)
    (hne : ∀ s ∈ Icc 0 l, ζ s ≠ 0) :
    ∃ η > 0, ∃ R Rv : ℝ → ℝ, R 0 = ζ 0 ^ 2 ∧ Rv 0 = 2 * v 0 / ζ 0 ∧
      ∀ t ∈ Ioo (-η) ((∫ r in (0:ℝ)..l, ζ r ^ 2) + η),
        0 < R t ∧ HasDerivAt R (Rv t) t ∧ HasDerivAt Rv (-μ / R t ^ 2) t ∧
        Rv t ^ 2 / 2 - μ / R t = 2 * k := by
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
    by simp [hτ0], by simp [hτ0], ?_⟩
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

/-! ### The concrete Levi-Civita solution -/

/-- Half the energy `E = V₀²/2 - μ/R₀`; the curvature of `ζ'' = k ζ`. -/
def radialK (μ R₀ V₀ : ℝ) : ℝ := (V₀ ^ 2 / 2 - μ / R₀) / 2

def radialC (k : ℝ) : ℝ → ℝ := Classical.choose (kepler_cs_exists k)

def radialS (k : ℝ) : ℝ → ℝ := Classical.choose (Classical.choose_spec (kepler_cs_exists k))

theorem radialCS_spec (k : ℝ) : radialC k 0 = 1 ∧ radialS k 0 = 0 ∧
    ∀ s, HasDerivAt (radialC k) (k * radialS k s) s ∧ HasDerivAt (radialS k) (radialC k s) s :=
  Classical.choose_spec (Classical.choose_spec (kepler_cs_exists k))

theorem radialCS_invariant (k s : ℝ) : radialC k s ^ 2 - k * radialS k s ^ 2 = 1 := by
  obtain ⟨hC0, hS0, hCS⟩ := radialCS_spec k
  have hd : ∀ s, HasDerivAt (fun s => radialC k s ^ 2 - k * radialS k s ^ 2) 0 s := by
    intro s
    have := ((hCS s).1.pow 2).sub (((hCS s).2.pow 2).const_mul k)
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) s 0
  simp only [hC0, hS0] at this
  linarith

/-- The Levi-Civita radial coordinate `ζ`, `R = ζ²`, `dt = ζ² dλ`,
`ζ'' = (E/2) ζ`, `ζ 0 = √R₀`, `ζ' 0 = V₀ √R₀ / 2`. -/
def radialZeta (μ R₀ V₀ : ℝ) (s : ℝ) : ℝ :=
  radialC (radialK μ R₀ V₀) s * Real.sqrt R₀ + radialS (radialK μ R₀ V₀) s * (V₀ * Real.sqrt R₀ / 2)

/-- The derivative `ζ'`. -/
def radialZetaV (μ R₀ V₀ : ℝ) (s : ℝ) : ℝ :=
  radialK μ R₀ V₀ * radialS (radialK μ R₀ V₀) s * Real.sqrt R₀ +
    radialC (radialK μ R₀ V₀) s * (V₀ * Real.sqrt R₀ / 2)

/-- The physical clock `∫₀^λ ζ²`. -/
def radialClock (μ R₀ V₀ : ℝ) (l : ℝ) : ℝ := ∫ r in (0:ℝ)..l, radialZeta μ R₀ V₀ r ^ 2

/-- Positive zeros of `ζ`: the regularized forward collision parameters. -/
def radialZeroSet (μ R₀ V₀ : ℝ) : Set ℝ := {s | 0 < s ∧ radialZeta μ R₀ V₀ s = 0}

/-- The forward collision clock time `∫₀^{λ⁺} ζ²`, where `λ⁺` is the least positive zero of `ζ`.
(When there is no forward zero, `sInf ∅ = 0` and the value is the junk value `0`.) -/
def radialCollisionTime (μ R₀ V₀ : ℝ) : ℝ :=
  radialClock μ R₀ V₀ (sInf (radialZeroSet μ R₀ V₀))

theorem radialZeta_zero (μ R₀ V₀ : ℝ) : radialZeta μ R₀ V₀ 0 = Real.sqrt R₀ := by
  obtain ⟨hC0, hS0, -⟩ := radialCS_spec (radialK μ R₀ V₀)
  simp [radialZeta, hC0, hS0]

theorem radialZetaV_zero (μ R₀ V₀ : ℝ) : radialZetaV μ R₀ V₀ 0 = V₀ * Real.sqrt R₀ / 2 := by
  obtain ⟨hC0, hS0, -⟩ := radialCS_spec (radialK μ R₀ V₀)
  simp [radialZetaV, hC0, hS0]

theorem radialZeta_lc (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) :
    RadialLC μ (radialK μ R₀ V₀) (radialZeta μ R₀ V₀) (radialZetaV μ R₀ V₀) := by
  obtain ⟨hC0, hS0, hCS⟩ := radialCS_spec (radialK μ R₀ V₀)
  refine ⟨hμ, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact ((hCS s).1.mul_const _).add ((hCS s).2.mul_const _)
  · have h : HasDerivAt (radialZetaV μ R₀ V₀)
        (radialK μ R₀ V₀ * radialC (radialK μ R₀ V₀) s * Real.sqrt R₀ +
          radialK μ R₀ V₀ * radialS (radialK μ R₀ V₀) s * (V₀ * Real.sqrt R₀ / 2)) s :=
      (((hCS s).2.const_mul (radialK μ R₀ V₀)).mul_const (Real.sqrt R₀)).add
        ((hCS s).1.mul_const (V₀ * Real.sqrt R₀ / 2))
    convert h using 1
    simp only [radialZeta]
    ring
  · have hρ : Real.sqrt R₀ ^ 2 = R₀ := Real.sq_sqrt hR₀.le
    have hI := radialCS_invariant (radialK μ R₀ V₀) s
    have key : radialZetaV μ R₀ V₀ s ^ 2 - radialK μ R₀ V₀ * radialZeta μ R₀ V₀ s ^ 2 =
        ((V₀ * Real.sqrt R₀ / 2) ^ 2 - radialK μ R₀ V₀ * Real.sqrt R₀ ^ 2) *
          (radialC (radialK μ R₀ V₀) s ^ 2 - radialK μ R₀ V₀ * radialS (radialK μ R₀ V₀) s ^ 2) := by
      simp only [radialZeta, radialZetaV]; ring
    rw [key, hI, mul_one]
    have : (V₀ * Real.sqrt R₀ / 2) ^ 2 - radialK μ R₀ V₀ * Real.sqrt R₀ ^ 2
        = μ / (2 * R₀) * Real.sqrt R₀ ^ 2 := by
      simp only [radialK]; ring
    rw [this, hρ]
    field_simp

/-- **Item 1.** Pre-collision existence of radial Kepler motion in physical time. -/
theorem radial_kepler_exists (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) {l : ℝ} (hl : 0 < l)
    (hne : ∀ s ∈ Icc 0 l, radialZeta μ R₀ V₀ s ≠ 0) :
    ∃ η > 0, ∃ R Rv : ℝ → ℝ, R 0 = R₀ ∧ Rv 0 = V₀ ∧
      ∀ t ∈ Ioo (-η) (radialClock μ R₀ V₀ l + η),
        0 < R t ∧ HasDerivAt R (Rv t) t ∧ HasDerivAt Rv (-μ / (R t) ^ 2) t ∧
        Rv t ^ 2 / 2 - μ / R t = V₀ ^ 2 / 2 - μ / R₀ := by
  obtain ⟨η, hη, R, Rv, hR0, hRv0, hR⟩ :=
    radialLC_window (radialZeta_lc μ R₀ V₀ hμ hR₀) hl hne
  have hρ : Real.sqrt R₀ ≠ 0 := (Real.sqrt_pos.mpr hR₀).ne'
  refine ⟨η, hη, R, Rv, ?_, ?_, ?_⟩
  · rw [hR0, radialZeta_zero]; exact Real.sq_sqrt hR₀.le
  · rw [hRv0, radialZetaV_zero, radialZeta_zero]; field_simp
  · intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hR t ht
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4]; simp only [radialK]; ring

/-! ### Abstract collision analysis -/

theorem RadialLC.continuous_zeta {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) :
    Continuous ζ := continuous_iff_continuousAt.mpr fun s => (h.2.1 s).continuousAt

theorem RadialLC.continuous_v {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) :
    Continuous v := continuous_iff_continuousAt.mpr fun s => (h.2.2.1 s).continuousAt

/-- For `k ≥ 0` the velocity never vanishes and stays at least `√(μ/2)` in absolute value. -/
theorem radialLC_speed {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hk : 0 ≤ k) :
    (0 < v 0 → ∀ s, Real.sqrt (μ / 2) ≤ v s) ∧ (v 0 < 0 → ∀ s, v s ≤ -Real.sqrt (μ / 2)) := by
  have hvc := h.continuous_v
  obtain ⟨hμ, -, -, hI⟩ := h
  have hv2 : ∀ s, μ / 2 ≤ v s ^ 2 := fun s => by
    nlinarith [mul_nonneg hk (sq_nonneg (ζ s)), hI s]
  have hv0 : ∀ s, v s ≠ 0 := fun s hs => by
    have := hv2 s; rw [hs] at this; nlinarith
  have hpos : 0 < μ / 2 := by positivity
  have hc2 : Real.sqrt (μ / 2) ^ 2 = μ / 2 := Real.sq_sqrt hpos.le
  have hcpos : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr hpos
  have sign : ∀ s, (0 < v 0 → 0 < v s) ∧ (v 0 < 0 → v s < 0) := by
    intro s
    constructor
    · intro h0
      by_contra hn
      have hn' : v s < 0 := lt_of_le_of_ne (not_lt.mp hn) (hv0 s)
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := s) hvc.continuousOn
        (show (0:ℝ) ∈ uIcc (v 0) (v s) from mem_uIcc.mpr (Or.inr ⟨hn'.le, h0.le⟩))
      exact hv0 x hx
    · intro h0
      by_contra hn
      have hn' : 0 < v s := lt_of_le_of_ne (not_lt.mp hn) (fun e => hv0 s e.symm)
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := s) hvc.continuousOn
        (show (0:ℝ) ∈ uIcc (v 0) (v s) from mem_uIcc.mpr (Or.inl ⟨h0.le, hn'.le⟩))
      exact hv0 x hx
  constructor
  · intro h0 s
    have := (sign s).1 h0
    exact Real.sqrt_le_iff.mpr ⟨this.le, by have := hv2 s; nlinarith⟩
  · intro h0 s
    have := (sign s).2 h0
    have h3 : Real.sqrt (μ / 2) ≤ -v s :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by have := hv2 s; nlinarith⟩
    linarith

theorem radialLC_pos_growth {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hk : 0 ≤ k)
    (h0 : 0 < v 0) {s : ℝ} (hs : 0 ≤ s) : ζ 0 + Real.sqrt (μ / 2) * s ≤ ζ s := by
  have hsp := (radialLC_speed h hk).1 h0
  obtain ⟨hμ, hζ, -, -⟩ := h
  have hd : ∀ x, HasDerivAt (fun x => ζ x - Real.sqrt (μ / 2) * x) (v x - Real.sqrt (μ / 2)) x := by
    intro x
    have h2 : HasDerivAt (fun x => ζ x - Real.sqrt (μ / 2) * x) (v x - Real.sqrt (μ / 2) * 1) x :=
      (hζ x).sub ((hasDerivAt_id' x).const_mul (Real.sqrt (μ / 2)))
    rwa [mul_one] at h2
  have hm : Monotone (fun x => ζ x - Real.sqrt (μ / 2) * x) :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; linarith [hsp x])
  have := hm hs
  simp only at this
  linarith

theorem radialLC_neg_growth {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hk : 0 ≤ k)
    (h0 : v 0 < 0) {s : ℝ} (hs : 0 ≤ s) : ζ s ≤ ζ 0 - Real.sqrt (μ / 2) * s := by
  have hsp := (radialLC_speed h hk).2 h0
  obtain ⟨hμ, hζ, -, -⟩ := h
  have hd : ∀ x, HasDerivAt (fun x => ζ x + Real.sqrt (μ / 2) * x) (v x + Real.sqrt (μ / 2)) x := by
    intro x
    have h2 : HasDerivAt (fun x => ζ x + Real.sqrt (μ / 2) * x) (v x + Real.sqrt (μ / 2) * 1) x :=
      (hζ x).add ((hasDerivAt_id' x).const_mul (Real.sqrt (μ / 2)))
    rwa [mul_one] at h2
  have hm : Antitone (fun x => ζ x + Real.sqrt (μ / 2) * x) :=
    antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; linarith [hsp x])
  have := hm hs
  simp only at this
  linarith

/-- Nonnegative energy, nonnegative velocity: `ζ` stays positive forever (indeed grows linearly). -/
theorem radialLC_no_collision {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hk : 0 ≤ k)
    (hρ : 0 < ζ 0) (hv : 0 ≤ v 0) {s : ℝ} (hs : 0 ≤ s) : ζ 0 ≤ ζ s ∧ 0 < ζ s := by
  have hv0 : 0 < v 0 := by
    rcases hv.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := h.2.2.2 0
      rw [← h1] at this
      nlinarith [h.1, mul_nonneg hk (sq_nonneg (ζ 0))]
  have := radialLC_pos_growth h hk hv0 hs
  have hc : 0 ≤ Real.sqrt (μ / 2) * s := mul_nonneg (Real.sqrt_nonneg _) hs
  exact ⟨by linarith, by linarith⟩

/-- Nonnegative energy, negative velocity: `ζ` has a forward zero. -/
theorem radialLC_collision_nonneg {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hk : 0 ≤ k)
    (hρ : 0 < ζ 0) (hv : v 0 < 0) : ∃ s, 0 < s ∧ ζ s = 0 := by
  have hμ := h.1
  have hpos : 0 < μ / 2 := by positivity
  have hcpos : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr hpos
  set c := Real.sqrt (μ / 2) with hc
  have hs1 : 0 < ζ 0 / c + 1 := by positivity
  have hb := radialLC_neg_growth h hk hv hs1.le
  have hneg : ζ (ζ 0 / c + 1) ≤ 0 := by
    have : c * (ζ 0 / c + 1) = ζ 0 + c := by field_simp
    rw [this] at hb
    linarith
  obtain ⟨x, hx, hzx⟩ := intermediate_value_Icc' hs1.le h.continuous_zeta.continuousOn
    (show (0:ℝ) ∈ Icc (ζ (ζ 0 / c + 1)) (ζ 0) from ⟨hneg, hρ.le⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 (fun e => ?_), hzx⟩
  rw [← e] at hzx
  linarith

/-- Negative energy: `ζ` has a forward zero. -/
theorem radialLC_collision_neg {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hk : k < 0)
    (hρ : 0 < ζ 0) : ∃ s, 0 < s ∧ ζ s = 0 := by
  obtain ⟨hμ, hζ, hv, hI⟩ := h
  have hω : 0 < Real.sqrt (-k) := Real.sqrt_pos.mpr (by linarith)
  have hω2 : Real.sqrt (-k) * Real.sqrt (-k) = -k := Real.mul_self_sqrt (by linarith)
  set ω := Real.sqrt (-k) with hωdef
  set ze : ℝ → ℝ := fun s => ζ 0 * Real.cos (ω * s) + v 0 / ω * Real.sin (ω * s) with hze
  set ve : ℝ → ℝ := fun s => -(ω * ζ 0) * Real.sin (ω * s) + v 0 * Real.cos (ω * s) with hve
  have hlin : ∀ s, HasDerivAt (fun s : ℝ => ω * s) ω s := fun s => by
    simpa using (hasDerivAt_id s).const_mul ω
  have hzed : ∀ s, HasDerivAt ze (ve s) s := by
    intro s
    have := (((hlin s).cos).const_mul (ζ 0)).add (((hlin s).sin).const_mul (v 0 / ω))
    convert this using 1
    simp only [hve]
    field_simp
  have hved : ∀ s, HasDerivAt ve (k * ze s) s := by
    intro s
    have := ((((hlin s).sin).const_mul (-(ω * ζ 0)))).add (((hlin s).cos).const_mul (v 0))
    convert this using 1
    simp only [hze]
    field_simp
    rw [show k = -(ω * ω) by linarith]
    ring
  have hF : ∀ s, HasDerivAt (fun s => (v s - ve s) ^ 2 - k * (ζ s - ze s) ^ 2) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => (v s - ve s) ^ 2 - k * (ζ s - ze s) ^ 2) _ s :=
      (((hv s).sub (hved s)).pow 2).sub ((((hζ s).sub (hzed s)).pow 2).const_mul k)
    convert h1 using 1
    norm_num
    ring
  have hF0 : (v 0 - ve 0) ^ 2 - k * (ζ 0 - ze 0) ^ 2 = 0 := by
    simp [hve, hze]
  have hFc : ∀ s, (v s - ve s) ^ 2 - k * (ζ s - ze s) ^ 2 = 0 := by
    intro s
    have := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
      (fun s => (hF s).deriv) s 0
    rw [this]; exact hF0
  have hzz : ∀ s, ζ s = ze s := by
    intro s
    have h1 := hFc s
    have hq : (ζ s - ze s) ^ 2 = 0 := by
      by_contra hne
      have hp : 0 < (ζ s - ze s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_pos (neg_pos.mpr hk) hp, sq_nonneg (v s - ve s)]
    have := pow_eq_zero_iff (two_ne_zero) |>.mp hq
    linarith
  have hcont : Continuous ζ := continuous_iff_continuousAt.mpr fun s => (hζ s).continuousAt
  have hend : ζ (Real.pi / ω) = -ζ 0 := by
    rw [hzz, hze]
    have : ω * (Real.pi / ω) = Real.pi := by field_simp
    simp only [this, Real.cos_pi, Real.sin_pi]
    ring
  have hle : 0 ≤ Real.pi / ω := by positivity
  obtain ⟨x, hx, hzx⟩ := intermediate_value_Icc' hle hcont.continuousOn
    (show (0:ℝ) ∈ Icc (ζ (Real.pi / ω)) (ζ 0) from ⟨by rw [hend]; linarith, hρ.le⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 (fun e => ?_), hzx⟩
  rw [← e] at hzx
  linarith

/-- The first positive zero of `ζ`: a transverse crossing with negative velocity. -/
theorem radialLC_first_zero {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hρ : 0 < ζ 0)
    (hz : ∃ s, 0 < s ∧ ζ s = 0) :
    ∃ l, 0 < l ∧ ζ l = 0 ∧ v l < 0 ∧ (∀ s ∈ Ico 0 l, 0 < ζ s) ∧
      IsLeast {s | 0 < s ∧ ζ s = 0} l := by
  have hζc := h.continuous_zeta
  have hvc := h.continuous_v
  obtain ⟨hμ, hζ, hv, hI⟩ := h
  set Zp : Set ℝ := {s | 0 ≤ s ∧ ζ s = 0} with hZp
  have hP : {s | 0 < s ∧ ζ s = 0} = Zp := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.le, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨lt_of_le_of_ne h1 (fun e => ?_), h2⟩
      rw [← e] at h2; linarith
  have hcl : IsClosed Zp :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_eq hζc continuous_const)
  obtain ⟨s0, hs0, hs0z⟩ := hz
  have hne : Zp.Nonempty := ⟨s0, hs0.le, hs0z⟩
  have hbdd : BddBelow Zp := ⟨0, fun s hs => hs.1⟩
  have hmem : sInf Zp ∈ Zp := hcl.csInf_mem hne hbdd
  set l := sInf Zp with hl
  have hl0 : ζ l = 0 := hmem.2
  have hlpos : 0 < l := lt_of_le_of_ne hmem.1 (fun e => by rw [← e] at hl0; linarith)
  have hbefore : ∀ s ∈ Ico 0 l, 0 < ζ s := by
    intro s hs
    by_contra hneg
    have hle : ζ s ≤ 0 := not_lt.mp hneg
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hs.1 hζc.continuousOn
      (show (0:ℝ) ∈ Icc (ζ s) (ζ 0) from ⟨hle, hρ.le⟩)
    have : l ≤ c := csInf_le hbdd ⟨hc.1, hcz⟩
    linarith [hc.2, hs.2]
  refine ⟨l, hlpos, hl0, ?_, hbefore, ?_⟩
  · have hvl2 : v l ^ 2 = μ / 2 := by have := hI l; rw [hl0] at this; linarith
    have hvl : v l ≠ 0 := fun e => by rw [e] at hvl2; nlinarith
    by_contra hnn
    have hvpos : 0 < v l := lt_of_le_of_ne (not_lt.mp hnn) (Ne.symm hvl)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
      (hvc.continuousAt.eventually (lt_mem_nhds hvpos))
    have hm0 : 0 < min δ l := lt_min hδ hlpos
    have hmin := min_le_left δ l
    have hmin' := min_le_right δ l
    have hyl : l - min δ l / 2 < l := by linarith
    have hy0 : 0 ≤ l - min δ l / 2 := by linarith
    have hmono : StrictMonoOn ζ (Icc (l - min δ l / 2) l) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hζc.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(hζ x).deriv]
      apply hb
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h1 := hmono ⟨le_rfl, hyl.le⟩ ⟨hyl.le, le_rfl⟩ hyl
    have h2 := hbefore _ ⟨hy0, hyl⟩
    linarith
  · rw [hP]; exact ⟨hmem, fun s hs => csInf_le hbdd hs⟩

/-- The last negative zero of `ζ`, by time reversal. -/
theorem radialLC_last_zero {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) (hρ : 0 < ζ 0)
    (hz : ∃ s, s < 0 ∧ ζ s = 0) :
    ∃ l, l < 0 ∧ ζ l = 0 ∧ 0 < v l ∧ (∀ s ∈ Ioc l 0, 0 < ζ s) ∧
      IsGreatest {s | s < 0 ∧ ζ s = 0} l := by
  obtain ⟨s1, hs1, hs1z⟩ := hz
  obtain ⟨l', hl', hl'0, hvl', hbef, hleast⟩ := radialLC_first_zero h.reverse
    (by simpa using hρ) ⟨-s1, by linarith, by simpa using hs1z⟩
  refine ⟨-l', by linarith, hl'0, by simpa using hvl', ?_, ?_, ?_⟩
  · intro s hs
    have := hbef (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa using this
  · exact ⟨by linarith, hl'0⟩
  · intro s hs
    have := hleast.2 (show -s ∈ {s | 0 < s ∧ (fun s => ζ (-s)) s = 0} from
      ⟨by linarith [hs.1], by simpa using hs.2⟩)
    linarith

/-! ### Public statements for the concrete solution -/

theorem radialZeta_zero_pos (μ R₀ V₀ : ℝ) (hR₀ : 0 < R₀) : 0 < radialZeta μ R₀ V₀ 0 := by
  rw [radialZeta_zero]; exact Real.sqrt_pos.mpr hR₀

theorem radialZeta_continuous (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) :
    Continuous (radialZeta μ R₀ V₀) := (radialZeta_lc μ R₀ V₀ hμ hR₀).continuous_zeta

theorem radialClock_zero (μ R₀ V₀ : ℝ) : radialClock μ R₀ V₀ 0 = 0 := by
  simp [radialClock]

theorem radialClock_continuous (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) :
    Continuous (radialClock μ R₀ V₀) := by
  have hc : Continuous (fun r => radialZeta μ R₀ V₀ r ^ 2) :=
    (radialZeta_continuous μ R₀ V₀ hμ hR₀).pow 2
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

/-- A forward collision at regularized time `l`: `l` is the least positive zero of `ζ`,
`ζ > 0` before it, `ζ' < 0` at it (inward crossing), and the collision clock time is
`∫₀^l ζ²`. -/
def RadialForwardCollision (μ R₀ V₀ l : ℝ) : Prop :=
  IsLeast (radialZeroSet μ R₀ V₀) l ∧ 0 < l ∧ radialZeta μ R₀ V₀ l = 0 ∧
    radialZetaV μ R₀ V₀ l < 0 ∧ (∀ s ∈ Ico 0 l, 0 < radialZeta μ R₀ V₀ s) ∧
    radialCollisionTime μ R₀ V₀ = radialClock μ R₀ V₀ l

/-- A backward collision at regularized time `l < 0`: the last negative zero of `ζ`, with
`ζ > 0` after it up to `0` and `ζ' > 0` at it. -/
def RadialBackwardCollision (μ R₀ V₀ l : ℝ) : Prop :=
  IsGreatest {s | s < 0 ∧ radialZeta μ R₀ V₀ s = 0} l ∧ l < 0 ∧ radialZeta μ R₀ V₀ l = 0 ∧
    0 < radialZetaV μ R₀ V₀ l ∧ (∀ s ∈ Ioc l 0, 0 < radialZeta μ R₀ V₀ s)

theorem radial_forward_collision_of_zero (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hz : ∃ s, 0 < s ∧ radialZeta μ R₀ V₀ s = 0) :
    ∃ l, RadialForwardCollision μ R₀ V₀ l := by
  obtain ⟨l, hl, hl0, hv, hb, hleast⟩ := radialLC_first_zero (radialZeta_lc μ R₀ V₀ hμ hR₀)
    (radialZeta_zero_pos μ R₀ V₀ hR₀) hz
  refine ⟨l, hleast, hl, hl0, hv, hb, ?_⟩
  have hI : IsLeast (radialZeroSet μ R₀ V₀) l := hleast
  unfold radialCollisionTime
  rw [hI.csInf_eq]

theorem radial_backward_collision_of_zero (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hz : ∃ s, s < 0 ∧ radialZeta μ R₀ V₀ s = 0) :
    ∃ l, RadialBackwardCollision μ R₀ V₀ l := by
  obtain ⟨l, hl, hl0, hv, hb, hgreat⟩ := radialLC_last_zero (radialZeta_lc μ R₀ V₀ hμ hR₀)
    (radialZeta_zero_pos μ R₀ V₀ hR₀) hz
  exact ⟨l, hgreat, hl, hl0, hv, hb⟩

/-- **2(a)/(c).** Forward collision exists for negative energy, and for nonnegative energy
with inward velocity. -/
theorem radial_forward_zero_exists (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (h : V₀ ^ 2 / 2 - μ / R₀ < 0 ∨ (0 ≤ V₀ ^ 2 / 2 - μ / R₀ ∧ V₀ < 0)) :
    ∃ s, 0 < s ∧ radialZeta μ R₀ V₀ s = 0 := by
  have hlc := radialZeta_lc μ R₀ V₀ hμ hR₀
  have hρ := radialZeta_zero_pos μ R₀ V₀ hR₀
  rcases h with h | ⟨h1, h2⟩
  · exact radialLC_collision_neg hlc (by unfold radialK; linarith) hρ
  · refine radialLC_collision_nonneg hlc (by unfold radialK; linarith) hρ ?_
    rw [radialZetaV_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h2 (Real.sqrt_pos.mpr hR₀)) two_pos

theorem radial_backward_zero_exists (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (h : V₀ ^ 2 / 2 - μ / R₀ < 0 ∨ (0 ≤ V₀ ^ 2 / 2 - μ / R₀ ∧ 0 < V₀)) :
    ∃ s, s < 0 ∧ radialZeta μ R₀ V₀ s = 0 := by
  have hlc := (radialZeta_lc μ R₀ V₀ hμ hR₀).reverse
  have hρ : 0 < (fun s => radialZeta μ R₀ V₀ (-s)) 0 := by
    simpa using radialZeta_zero_pos μ R₀ V₀ hR₀
  have key : ∃ s, 0 < s ∧ radialZeta μ R₀ V₀ (-s) = 0 := by
    rcases h with h | ⟨h1, h2⟩
    · exact radialLC_collision_neg hlc (by unfold radialK; linarith) hρ
    · refine radialLC_collision_nonneg hlc (by unfold radialK; linarith) hρ ?_
      show -radialZetaV μ R₀ V₀ (-0) < 0
      rw [neg_zero, radialZetaV_zero]
      have := div_pos (mul_pos h2 (Real.sqrt_pos.mpr hR₀)) two_pos
      linarith
  obtain ⟨s, hs, hz⟩ := key
  exact ⟨-s, by linarith, hz⟩

theorem radial_forward_collision_neg_energy (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hE : V₀ ^ 2 / 2 - μ / R₀ < 0) : ∃ l, RadialForwardCollision μ R₀ V₀ l :=
  radial_forward_collision_of_zero μ R₀ V₀ hμ hR₀
    (radial_forward_zero_exists μ R₀ V₀ hμ hR₀ (Or.inl hE))

theorem radial_forward_collision_inbound (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hE : 0 ≤ V₀ ^ 2 / 2 - μ / R₀) (hV : V₀ < 0) : ∃ l, RadialForwardCollision μ R₀ V₀ l :=
  radial_forward_collision_of_zero μ R₀ V₀ hμ hR₀
    (radial_forward_zero_exists μ R₀ V₀ hμ hR₀ (Or.inr ⟨hE, hV⟩))

theorem radial_backward_collision_neg_energy (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hE : V₀ ^ 2 / 2 - μ / R₀ < 0) : ∃ l, RadialBackwardCollision μ R₀ V₀ l :=
  radial_backward_collision_of_zero μ R₀ V₀ hμ hR₀
    (radial_backward_zero_exists μ R₀ V₀ hμ hR₀ (Or.inl hE))

theorem radial_backward_collision_outbound (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hE : 0 ≤ V₀ ^ 2 / 2 - μ / R₀) (hV : 0 < V₀) : ∃ l, RadialBackwardCollision μ R₀ V₀ l :=
  radial_backward_collision_of_zero μ R₀ V₀ hμ hR₀
    (radial_backward_zero_exists μ R₀ V₀ hμ hR₀ (Or.inr ⟨hE, hV⟩))

theorem radial_clock_ge (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) {l : ℝ} (hl : 0 ≤ l)
    (hge : ∀ s ∈ Icc 0 l, R₀ ≤ radialZeta μ R₀ V₀ s ^ 2) :
    R₀ * l ≤ radialClock μ R₀ V₀ l := by
  have hc : Continuous (fun r => radialZeta μ R₀ V₀ r ^ 2) :=
    (radialZeta_continuous μ R₀ V₀ hμ hR₀).pow 2
  have := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := R₀))
    (hc.intervalIntegrable _ _) hge
  simpa [radialClock, mul_comm] using this

theorem radial_clock_le_neg (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) {l : ℝ} (hl : l ≤ 0)
    (hge : ∀ s ∈ Icc l 0, R₀ ≤ radialZeta μ R₀ V₀ s ^ 2) :
    radialClock μ R₀ V₀ l ≤ R₀ * l := by
  have hc : Continuous (fun r => radialZeta μ R₀ V₀ r ^ 2) :=
    (radialZeta_continuous μ R₀ V₀ hμ hR₀).pow 2
  have h := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := R₀))
    (hc.intervalIntegrable _ _) hge
  have h2 : radialClock μ R₀ V₀ l = -∫ x in l..0, radialZeta μ R₀ V₀ x ^ 2 := by
    unfold radialClock
    rw [intervalIntegral.integral_symm]
  rw [h2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h
  linarith

/-- **2(b).** Nonnegative energy and nonnegative velocity: no forward collision, and
the clock tends to `+∞`. -/
theorem radial_no_forward_collision (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hE : 0 ≤ V₀ ^ 2 / 2 - μ / R₀) (hV : 0 ≤ V₀) :
    (∀ s, 0 ≤ s → Real.sqrt R₀ ≤ radialZeta μ R₀ V₀ s ∧ 0 < radialZeta μ R₀ V₀ s) ∧
    radialZeroSet μ R₀ V₀ = ∅ ∧
    ∀ T : ℝ, ∃ l, 0 < l ∧ T < radialClock μ R₀ V₀ l ∧
      ∀ s ∈ Icc 0 l, radialZeta μ R₀ V₀ s ≠ 0 := by
  have hlc := radialZeta_lc μ R₀ V₀ hμ hR₀
  have hρ := radialZeta_zero_pos μ R₀ V₀ hR₀
  have hv0 : 0 ≤ radialZetaV μ R₀ V₀ 0 := by
    rw [radialZetaV_zero]; positivity
  have hmain : ∀ s, 0 ≤ s → Real.sqrt R₀ ≤ radialZeta μ R₀ V₀ s ∧ 0 < radialZeta μ R₀ V₀ s := by
    intro s hs
    have := radialLC_no_collision hlc (by unfold radialK; linarith) hρ hv0 hs
    rw [radialZeta_zero] at this
    exact this
  refine ⟨hmain, ?_, ?_⟩
  · ext s
    simp only [radialZeroSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hs hz
    have := (hmain s hs.le).2
    linarith
  · intro T
    set l := max T 0 / R₀ + 1 with hl
    have hlpos : 0 < l := by positivity
    have hge : ∀ s ∈ Icc 0 l, R₀ ≤ radialZeta μ R₀ V₀ s ^ 2 := by
      intro s hs
      have h1 := (hmain s hs.1).1
      have h2 : Real.sqrt R₀ ^ 2 = R₀ := Real.sq_sqrt hR₀.le
      nlinarith [Real.sqrt_nonneg R₀]
    have hcl := radial_clock_ge μ R₀ V₀ hμ hR₀ hlpos.le hge
    refine ⟨l, hlpos, ?_, fun s hs => (hmain s hs.1).2.ne'⟩
    have : R₀ * l = max T 0 + R₀ := by rw [hl]; field_simp
    have := le_max_left T 0
    linarith

/-- **2(d)** Backward no-collision: nonnegative energy and nonpositive velocity. -/
theorem radial_no_backward_collision (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hE : 0 ≤ V₀ ^ 2 / 2 - μ / R₀) (hV : V₀ ≤ 0) :
    (∀ s, s ≤ 0 → Real.sqrt R₀ ≤ radialZeta μ R₀ V₀ s ∧ 0 < radialZeta μ R₀ V₀ s) ∧
    {s | s < 0 ∧ radialZeta μ R₀ V₀ s = 0} = ∅ ∧
    ∀ T : ℝ, ∃ l, l < 0 ∧ radialClock μ R₀ V₀ l < -T ∧
      ∀ s ∈ Icc l 0, radialZeta μ R₀ V₀ s ≠ 0 := by
  have hlc := (radialZeta_lc μ R₀ V₀ hμ hR₀).reverse
  have hρ : 0 < (fun s => radialZeta μ R₀ V₀ (-s)) 0 := by
    simpa using radialZeta_zero_pos μ R₀ V₀ hR₀
  have hv0 : 0 ≤ (fun s => -radialZetaV μ R₀ V₀ (-s)) 0 := by
    show 0 ≤ -radialZetaV μ R₀ V₀ (-0)
    rw [neg_zero, radialZetaV_zero]
    have : V₀ * Real.sqrt R₀ / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hV (Real.sqrt_nonneg _))
        two_pos.le
    linarith
  have hmain : ∀ s, s ≤ 0 → Real.sqrt R₀ ≤ radialZeta μ R₀ V₀ s ∧ 0 < radialZeta μ R₀ V₀ s := by
    intro s hs
    have := radialLC_no_collision hlc (by unfold radialK; linarith) hρ hv0 (neg_nonneg.mpr hs)
    simp only [neg_zero, neg_neg, radialZeta_zero] at this
    exact this
  refine ⟨hmain, ?_, ?_⟩
  · ext s
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hs hz
    have := (hmain s hs.le).2
    linarith
  · intro T
    set l := -(max T 0 / R₀ + 1) with hl
    have hlneg : l < 0 := by
      have : 0 < max T 0 / R₀ + 1 := by positivity
      rw [hl]; linarith
    have hge : ∀ s ∈ Icc l 0, R₀ ≤ radialZeta μ R₀ V₀ s ^ 2 := by
      intro s hs
      have h1 := (hmain s hs.2).1
      have h2 : Real.sqrt R₀ ^ 2 = R₀ := Real.sq_sqrt hR₀.le
      nlinarith [Real.sqrt_nonneg R₀]
    have hcl := radial_clock_le_neg μ R₀ V₀ hμ hR₀ hlneg.le hge
    refine ⟨l, hlneg, ?_, fun s hs => (hmain s hs.2).2.ne'⟩
    have : R₀ * l = -(max T 0 + R₀) := by rw [hl]; field_simp
    have := le_max_left T 0
    linarith

theorem radial_exists_param_of_clock (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) {T l₂ : ℝ}
    (hT : 0 < T) (hl₂ : 0 < l₂) (hne : ∀ s ∈ Ico 0 l₂, radialZeta μ R₀ V₀ s ≠ 0)
    (hT2 : T < radialClock μ R₀ V₀ l₂) :
    ∃ l₁, 0 < l₁ ∧ radialClock μ R₀ V₀ l₁ = T ∧ ∀ s ∈ Icc 0 l₁, radialZeta μ R₀ V₀ s ≠ 0 := by
  have hc := radialClock_continuous μ R₀ V₀ hμ hR₀
  obtain ⟨l₁, hl₁, he⟩ := intermediate_value_Icc hl₂.le hc.continuousOn
    (show T ∈ Icc (radialClock μ R₀ V₀ 0) (radialClock μ R₀ V₀ l₂) from
      ⟨by rw [radialClock_zero]; exact hT.le, hT2.le⟩)
  have h1 : l₁ ≠ 0 := fun e => by rw [e, radialClock_zero] at he; linarith
  have h2 : l₁ ≠ l₂ := fun e => by rw [e] at he; linarith
  exact ⟨l₁, lt_of_le_of_ne hl₁.1 (Ne.symm h1), he,
    fun s hs => hne s ⟨hs.1, lt_of_le_of_lt hs.2 (lt_of_le_of_ne hl₁.2 h2)⟩⟩

/-- **Item 2 (collision time).** For every `T > 0` below the forward collision time (or every
`T > 0` if there is no forward zero), item 1 applies on the whole window `[0, T]`. -/
theorem radial_kepler_exists_before_collision (μ R₀ V₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    {T : ℝ} (hT : 0 < T)
    (hbefore : (∃ s, 0 < s ∧ radialZeta μ R₀ V₀ s = 0) → T < radialCollisionTime μ R₀ V₀) :
    ∃ η > 0, ∃ R Rv : ℝ → ℝ, R 0 = R₀ ∧ Rv 0 = V₀ ∧
      ∀ t ∈ Ioo (-η) (T + η),
        0 < R t ∧ HasDerivAt R (Rv t) t ∧ HasDerivAt Rv (-μ / (R t) ^ 2) t ∧
        Rv t ^ 2 / 2 - μ / R t = V₀ ^ 2 / 2 - μ / R₀ := by
  obtain ⟨l₁, hl₁, hcl, hne⟩ : ∃ l₁, 0 < l₁ ∧ radialClock μ R₀ V₀ l₁ = T ∧
      ∀ s ∈ Icc 0 l₁, radialZeta μ R₀ V₀ s ≠ 0 := by
    by_cases hz : ∃ s, 0 < s ∧ radialZeta μ R₀ V₀ s = 0
    · obtain ⟨l, hcol⟩ := radial_forward_collision_of_zero μ R₀ V₀ hμ hR₀ hz
      obtain ⟨-, hl, -, -, hb, hct⟩ := hcol
      exact radial_exists_param_of_clock μ R₀ V₀ hμ hR₀ hT hl (fun s hs => (hb s hs).ne')
        (by rw [← hct]; exact hbefore hz)
    · have h0 := fun hh => hz (radial_forward_zero_exists μ R₀ V₀ hμ hR₀ hh)
      have hE : 0 ≤ V₀ ^ 2 / 2 - μ / R₀ := by
        by_contra hn; exact h0 (Or.inl (not_le.mp hn))
      have hV : 0 ≤ V₀ := by
        by_contra hn; exact h0 (Or.inr ⟨hE, not_le.mp hn⟩)
      obtain ⟨-, -, hcl⟩ := radial_no_forward_collision μ R₀ V₀ hμ hR₀ hE hV
      obtain ⟨l₂, hl₂, hT2, hne⟩ := hcl T
      exact radial_exists_param_of_clock μ R₀ V₀ hμ hR₀ hT hl₂
        (fun s hs => hne s ⟨hs.1, hs.2.le⟩) hT2
  obtain ⟨η, hη, R, Rv, h0, h1, h2⟩ := radial_kepler_exists μ R₀ V₀ hμ hR₀ hl₁ hne
  rw [hcl] at h2
  exact ⟨η, hη, R, Rv, h0, h1, h2⟩

/-! ### Parabolic scaling -/

theorem radialCS_zero (s : ℝ) : radialC 0 s = 1 ∧ radialS 0 s = s := by
  obtain ⟨hC0, hS0, hCS⟩ := radialCS_spec 0
  have hC1 : ∀ s, radialC 0 s = 1 := fun s => by
    have := is_const_of_deriv_eq_zero (f := radialC 0) (fun s => (hCS s).1.differentiableAt)
      (fun s => by rw [(hCS s).1.deriv]; simp) s 0
    simpa [hC0] using this
  refine ⟨hC1 s, ?_⟩
  have hd : ∀ s, HasDerivAt (fun s => radialS 0 s - s) 0 s := fun s => by
    have h2 : HasDerivAt (fun s => radialS 0 s - s) (radialC 0 s - 1) s :=
      (hCS s).2.sub (hasDerivAt_id' s)
    rw [hC1, sub_self] at h2
    exact h2
  have := is_const_of_deriv_eq_zero (f := fun s => radialS 0 s - s)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  simp only [hS0] at this
  linarith

/-- **Item 3.** Parabolic inbound launch (`E = 0`, `V₀ = -√(2μ/R₀)`): the unique forward
zero of `ζ` is `2√R₀/√(2μ)` and the collision time is `(√2/3) R₀^{3/2}/√μ`. -/
theorem radial_parabolic_collision_time (μ R₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) :
    radialZeroSet μ R₀ (-Real.sqrt (2 * μ / R₀)) =
        {2 * Real.sqrt R₀ / Real.sqrt (2 * μ)} ∧
      radialCollisionTime μ R₀ (-Real.sqrt (2 * μ / R₀)) =
        Real.sqrt 2 / 3 * (R₀ * Real.sqrt R₀) / Real.sqrt μ := by
  set V₀ := -Real.sqrt (2 * μ / R₀) with hV₀
  have hρ : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr hR₀
  have hρ2 : Real.sqrt R₀ ^ 2 = R₀ := Real.sq_sqrt hR₀.le
  have hm : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
  have hV2 : V₀ ^ 2 = 2 * μ / R₀ := by
    rw [hV₀, neg_sq]; exact Real.sq_sqrt (by positivity)
  have hk : radialK μ R₀ V₀ = 0 := by
    unfold radialK; rw [hV2]; field_simp; ring
  have ha : V₀ * Real.sqrt R₀ / 2 = -(Real.sqrt (2 * μ) / 2) := by
    have : Real.sqrt (2 * μ / R₀) * Real.sqrt R₀ = Real.sqrt (2 * μ) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [hV₀]; linarith
  have hζ : ∀ s, radialZeta μ R₀ V₀ s = Real.sqrt R₀ - Real.sqrt (2 * μ) / 2 * s := by
    intro s
    simp only [radialZeta, hk, (radialCS_zero s).1, (radialCS_zero s).2, ha]
    ring
  set m := Real.sqrt (2 * μ) with hmdef
  set ρ := Real.sqrt R₀ with hρdef
  have hset : radialZeroSet μ R₀ V₀ = {2 * ρ / m} := by
    ext s
    simp only [radialZeroSet, mem_ofPred_eq, mem_singleton_iff, hζ]
    constructor
    · rintro ⟨-, h⟩
      field_simp
      linarith
    · rintro rfl
      refine ⟨by positivity, ?_⟩
      field_simp
      ring
  refine ⟨hset, ?_⟩
  unfold radialCollisionTime
  rw [hset, csInf_singleton]
  unfold radialClock
  simp only [hζ]
  have hF : ∀ x, HasDerivAt (fun x => -(2 / (3 * m)) * (ρ - m / 2 * x) ^ 3)
      ((ρ - m / 2 * x) ^ 2) x := by
    intro x
    have h1 := ((((hasDerivAt_id' x).const_mul (m / 2)).const_sub ρ).pow 3).const_mul
      (-(2 / (3 * m)))
    convert h1 using 1
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((by fun_prop : Continuous fun x : ℝ => (ρ - m / 2 * x) ^ 2).intervalIntegrable _ _)]
  have h0 : ρ - m / 2 * (2 * ρ / m) = 0 := by field_simp; ring
  simp only [h0]
  have hm2 : m = Real.sqrt 2 * Real.sqrt μ := Real.sqrt_mul (by norm_num) μ
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [← hρ2, hm2]
  field_simp
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-4 * ρ ^ 3) * hs

/-- The parabolic collision time in `rpow` form `(√2/3) R₀^{3/2} / √μ`. -/
theorem radial_parabolic_collision_time_rpow (μ R₀ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) :
    radialCollisionTime μ R₀ (-Real.sqrt (2 * μ / R₀)) =
      Real.sqrt 2 / 3 * R₀ ^ ((3 : ℝ) / 2) / Real.sqrt μ := by
  rw [(radial_parabolic_collision_time μ R₀ hμ hR₀).2]
  have : R₀ ^ ((3 : ℝ) / 2) = R₀ * Real.sqrt R₀ := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hR₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [this]

end ACS4
