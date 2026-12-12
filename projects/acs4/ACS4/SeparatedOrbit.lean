import ACS4.SeparatedFirstEvent
import ACS4.RadialCases
import ACS4.ComparableSequence

/-!
# The separated radial wing for orbits (body A collides first)

Assembly of the separated first event (`SeparatedFirstEvent.lean`) with the rescaled orbit
data of `BMarkData.lean`.  For a radial reference `(-x₀, A, y₀, B)` (relative state of the
rescaled orbit at the B mark) in which body A collides strictly first (`RadialSepAFwd'`),
no B-wing orbit of the dominant-mass problem starts near it when `ε` is small.
-/

noncomputable section
namespace ACS4
open Filter Topology

/-! ## The first-event conclusion as a predicate -/

/-- The conclusion of `separated_first_event'`. -/
def SepFE (σ₀ A Y₀ B k₀ : ℝ) : Prop :=
  ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ₀) A Y₀ B k₀ 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ₀) A Y₀ B k₀ 0) δ →
      |k'-k₀| ≤ κ → P ≠ 0 →
      (∃ ζ : ℝ → LCParameterState, ζ 0 = lcAugmentedLaunch p A' Y' B' k' P ∧
        ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) ∧
      ∀ ζ : ℝ → LCParameterState,
        (∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
        ζ 0 = lcAugmentedLaunch p A' Y' B' k' P → LCFirstEvent ζ l r P

/-! ## Uniqueness for the linear oscillator equation -/

theorem sep_lin_ode_unique (k : ℝ) {ζ v ζ₂ v₂ : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt ζ (v s) s) (h2 : ∀ s, HasDerivAt v (k * ζ s) s)
    (h1' : ∀ s, HasDerivAt ζ₂ (v₂ s) s) (h2' : ∀ s, HasDerivAt v₂ (k * ζ₂ s) s)
    (h0 : ζ 0 = ζ₂ 0) (h0' : v 0 = v₂ 0) (s : ℝ) : ζ s = ζ₂ s := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, k * p.1)
  have hFd : ContDiff ℝ 1 F := by
    unfold F
    fun_prop
  have hs : s ∈ Set.Ioo (-(|s|+1)) (|s|+1) :=
    ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have h00 : (0 : ℝ) ∈ Set.Ioo (-(|s|+1)) (|s|+1) :=
    ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
  have := ode_unique_interior F (fun u => (ζ u, v u)) (fun u => (ζ₂ u, v₂ u)) h00
    (fun t _ => hFd.contDiffAt)
    (fun t _ => (h1 t).prodMk (h2 t)) (fun t _ => (h1' t).prodMk (h2' t))
    (by simp [h0, h0']) hs
  exact congrArg Prod.fst this

/-! ## The inner Levi-Civita reference as a `SepInner` -/

theorem sepInnerZeta_inner (Al : ℝ) (hE : Al^2/2 ≤ 1) :
    ∃ ζ' : ℝ → ℝ, SepInner (Al^2/2-1) (sepInnerZeta Al) ζ' ∧ ζ' 0 = -Al/2 ∧
      sepInnerZeta Al 0 = 1 := by
  by_cases hlt : Al^2/2 < 1
  · have hd : 0 < (1-Al^2/2)/2 := by linarith
    obtain ⟨k,hkdef⟩ : ∃ k, k = Real.sqrt ((1-Al^2/2)/2) := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hkdef]; exact Real.sqrt_pos.2 hd
    have hk2 : k^2 = (1-Al^2/2)/2 := by rw [hkdef]; exact Real.sq_sqrt hd.le
    have hfun : sepInnerZeta Al = radialOscillator Al k := by
      funext t; simp [sepInnerZeta, hlt, hkdef]
    have hh : Al^2/2-1 = -(2*k^2) := by rw [hk2]; ring
    refine ⟨radialOscillatorVelocity Al k, ?_, ?_, ?_⟩
    · rw [hfun, hh]; exact sepInner_oscillator Al k hk0.ne'
    · simp [radialOscillatorVelocity]; ring
    · rw [hfun]; simp [radialOscillator]
  · have hfun : sepInnerZeta Al = radialParabolic Al := by
      funext t; simp [sepInnerZeta, hlt]
    have hh : Al^2/2-1 = 0 := by linarith [not_lt.1 hlt]
    refine ⟨fun _ => -Al/2, ?_, rfl, ?_⟩
    · rw [hfun, hh]; exact sepInner_parabolic Al
    · rw [hfun]; simp [radialParabolic]

/-! ## Clock identities between the physical radial reference and the chart -/

section scaling
variable {x₀ A : ℝ}

/-- The physical Levi-Civita coordinate of body A is the rescaled chart oscillator. -/
theorem sep_radialZeta_eq (hx₀ : 0 < x₀) {ζ ζ' : ℝ → ℝ}
    (hin : SepInner ((Real.sqrt x₀ * A)^2/2-1) ζ ζ') (hζ0 : ζ 0 = 1)
    (hζ'0 : ζ' 0 = -(Real.sqrt x₀ * A)/2) (s : ℝ) :
    radialZeta 1 x₀ (-A) s = Real.sqrt x₀ * ζ (s / Real.sqrt x₀) := by
  have hr : 0 < Real.sqrt x₀ := Real.sqrt_pos.2 hx₀
  have hrr : Real.sqrt x₀ * Real.sqrt x₀ = x₀ := Real.mul_self_sqrt hx₀.le
  have hlc := radialZeta_lc 1 x₀ (-A) one_pos hx₀
  have hz : ∀ s, HasDerivAt (fun s => Real.sqrt x₀ * ζ (s / Real.sqrt x₀))
      (ζ' (s / Real.sqrt x₀)) s := by
    intro s
    have h := ((hin.d1 (s / Real.sqrt x₀)).comp s
      ((hasDerivAt_id s).div_const (Real.sqrt x₀))).const_mul (Real.sqrt x₀)
    convert h using 1
    simp
    field_simp
  have hv : ∀ s, HasDerivAt (fun s => ζ' (s / Real.sqrt x₀))
      (radialK 1 x₀ (-A) * (Real.sqrt x₀ * ζ (s / Real.sqrt x₀))) s := by
    intro s
    have h := (hin.d2 (s / Real.sqrt x₀)).comp s
      ((hasDerivAt_id s).div_const (Real.sqrt x₀))
    refine HasDerivAt.congr_deriv (f := fun s => ζ' (s / Real.sqrt x₀)) h ?_
    simp only [radialK]
    field_simp
    rw [Real.sq_sqrt hx₀.le]
    ring
  exact sep_lin_ode_unique (radialK 1 x₀ (-A)) hlc.2.1 hlc.2.2.1 hz hv
    (by rw [radialZeta_zero]; simp [hζ0]) (by rw [radialZetaV_zero]; simp [hζ'0]; ring) s

theorem sep_radialClock_eq (hx₀ : 0 < x₀) {ζ ζ' : ℝ → ℝ}
    (hin : SepInner ((Real.sqrt x₀ * A)^2/2-1) ζ ζ') (hζ0 : ζ 0 = 1)
    (hζ'0 : ζ' 0 = -(Real.sqrt x₀ * A)/2) (l : ℝ) :
    radialClock 1 x₀ (-A) l = x₀ * Real.sqrt x₀ * sepClock ζ (l / Real.sqrt x₀) := by
  have hr : 0 < Real.sqrt x₀ := Real.sqrt_pos.2 hx₀
  have hsq : Real.sqrt x₀ ^ 2 = x₀ := Real.sq_sqrt hx₀.le
  have h1 : ∀ r, radialZeta 1 x₀ (-A) r ^ 2 = x₀ * ζ (r / Real.sqrt x₀) ^ 2 := by
    intro r
    rw [sep_radialZeta_eq hx₀ hin hζ0 hζ'0 r, mul_pow, hsq]
  unfold radialClock sepClock
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x => ζ x ^ 2) hr.ne']
  simp only [zero_div, smul_eq_mul]
  nlinarith [hsq]

end scaling

/-- The exterior radial solution of body C, rescaled to the chart clock. -/
theorem sep_exterior_scaled {T η x₀ : ℝ} (hx₀ : 0 < x₀) {R Rv : ℝ → ℝ}
    (hR : ∀ t ∈ Set.Ioo (-η) (T + η),
      0 < R t ∧ HasDerivAt R (Rv t) t ∧ HasDerivAt Rv (-1 / (R t) ^ 2) t) :
    SepExterior x₀ (fun s => R (x₀ * Real.sqrt x₀ * s))
      (fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s))
      (-η / (x₀ * Real.sqrt x₀)) ((T + η) / (x₀ * Real.sqrt x₀)) := by
  have hr : 0 < Real.sqrt x₀ := Real.sqrt_pos.2 hx₀
  have hκ : 0 < x₀ * Real.sqrt x₀ := mul_pos hx₀ hr
  have hκ2 : (x₀ * Real.sqrt x₀) ^ 2 = x₀ ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hx₀.le]; ring
  have hmem : ∀ s ∈ Set.Ioo (-η / (x₀ * Real.sqrt x₀)) ((T + η) / (x₀ * Real.sqrt x₀)),
      x₀ * Real.sqrt x₀ * s ∈ Set.Ioo (-η) (T + η) := by
    intro s hs
    constructor
    · have := (div_lt_iff₀ hκ).1 (by simpa using hs.1 : -η / (x₀ * Real.sqrt x₀) < s)
      linarith
    · have := (lt_div_iff₀ hκ).1 hs.2
      linarith
  have hlin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x₀ * Real.sqrt x₀ * s) (x₀ * Real.sqrt x₀) s := by
    intro s
    simpa using (hasDerivAt_id s).const_mul (x₀ * Real.sqrt x₀)
  refine ⟨fun s hs => (hR _ (hmem s hs)).1, fun s hs => ?_, fun s hs => ?_⟩
  · have h := (hR _ (hmem s hs)).2.1.comp s (hlin s)
    refine HasDerivAt.congr_deriv (f := fun s => R (x₀ * Real.sqrt x₀ * s)) h ?_
    ring
  · have h := ((hR _ (hmem s hs)).2.2.comp s (hlin s)).const_mul (x₀ * Real.sqrt x₀)
    refine HasDerivAt.congr_deriv (f := fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s)) h ?_
    rw [← hκ2]
    ring

/-- **Reference data.** If body A collides strictly first (`RadialSepAFwd'`), the separated
first event applies to the reference with chart scale `x₀`, inner launch `√x₀ A`, outer launch
`(y₀, x₀√x₀ B)`. -/
theorem sepFE_of_radial (x₀ y₀ A B k₀ : ℝ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hk : 0 ≤ k₀)
    (hsep : RadialSepAFwd' x₀ y₀ A B) :
    SepFE x₀ (Real.sqrt x₀ * A) y₀ (x₀ * Real.sqrt x₀ * B) k₀ := by
  obtain ⟨⟨hfwd, hout⟩, hE⟩ := hsep
  have hr : 0 < Real.sqrt x₀ := Real.sqrt_pos.2 hx₀
  have hsq : Real.sqrt x₀ ^ 2 = x₀ := Real.sq_sqrt hx₀.le
  have hκ : 0 < x₀ * Real.sqrt x₀ := mul_pos hx₀ hr
  set Al := Real.sqrt x₀ * A with hAl
  have hAl2 : Al ^ 2 / 2 = x₀ * (A ^ 2 / 2) := by rw [hAl, mul_pow, hsq]; ring
  have hE' : Al ^ 2 / 2 ≤ 1 := by
    rw [hAl2]
    have : x₀ * (A ^ 2 / 2 - 1 / x₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx₀.le hE
    have h2 : x₀ * (A ^ 2 / 2 - 1 / x₀) = x₀ * (A ^ 2 / 2) - 1 := by field_simp
    linarith
  have hAE : Al ^ 2 / 2 < 1 ∨ (Al ^ 2 / 2 = 1 ∧ 0 < Al) := by
    rcases hE'.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have hA : 0 < A := by
        by_contra hneg
        have hE0 : 0 ≤ (-A) ^ 2 / 2 - 1 / x₀ := by
          rw [neg_sq]
          have : x₀ * (A ^ 2 / 2 - 1 / x₀) = 0 := by
            have h2 : x₀ * (A ^ 2 / 2 - 1 / x₀) = x₀ * (A ^ 2 / 2) - 1 := by field_simp
            linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · exact absurd h0 hx₀.ne'
          · exact h0.ge
        exact not_radialFwd_of_outbound x₀ (-A) hx₀ hE0 (by linarith [not_lt.1 hneg]) hfwd
      rw [hAl]; positivity
  obtain ⟨ζ', hin, hζ'0, hζ0⟩ := sepInnerZeta_inner Al hE'
  -- the first collision of body A
  obtain ⟨s₁, hs₁, hz₁⟩ := hfwd
  obtain ⟨l, hlleast, hl0, hlz, -, hlpos, hlcol⟩ :=
    radial_forward_collision_of_zero 1 x₀ (-A) one_pos hx₀ ⟨s₁, hs₁, hz₁⟩
  set TA := radialClock 1 x₀ (-A) l with hTA
  have hTApos : 0 < TA := by
    have hcont : Continuous fun r => radialZeta 1 x₀ (-A) r ^ 2 :=
      (radialZeta_continuous 1 x₀ (-A) one_pos hx₀).pow 2
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 l) (fun x hx => ?_) hl0
    exact pow_pos (hlpos x ⟨hx.1.le, hx.2⟩) 2
  have hbefore : (∃ s, 0 < s ∧ radialZeta 1 y₀ B s = 0) → TA < radialCollisionTime 1 y₀ B := by
    intro hz
    rcases hout with hn | hlt
    · exact absurd hz hn
    · have : radialTc x₀ (-A) = TA := hlcol
      rw [← this]
      exact hlt
  obtain ⟨η, hη, R, Rv, hR0, hRv0, hR⟩ :=
    radial_kepler_exists_before_collision 1 y₀ B one_pos hy₀ hTApos hbefore
  have hex := sep_exterior_scaled (T := TA) (η := η) hx₀
    (R := R) (Rv := Rv) (fun t ht => by
      obtain ⟨h1, h2, h3, -⟩ := hR t ht
      exact ⟨h1, h2, h3⟩)
  have hsa : -η / (x₀ * Real.sqrt x₀) < 0 := div_neg_of_neg_of_pos (by linarith) hκ
  refine separated_first_event' x₀ Al y₀ (x₀ * Real.sqrt x₀ * B) k₀ hx₀ hAE hy₀ hk
    (fun s => R (x₀ * Real.sqrt x₀ * s))
    (fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s)) hsa hex
    (by simpa using hR0) (by simp [hRv0]) ?_
  intro T hT hzT hfirst
  have hrz : ∀ s, radialZeta 1 x₀ (-A) s = Real.sqrt x₀ * sepInnerZeta Al (s / Real.sqrt x₀) :=
    sep_radialZeta_eq hx₀ hin hζ0 hζ'0
  -- the zero `√x₀ T` is the first zero of the physical coordinate
  have hzs : radialZeta 1 x₀ (-A) (Real.sqrt x₀ * T) = 0 := by
    rw [hrz, mul_div_cancel_left₀ _ hr.ne', hzT, mul_zero]
  have hleast : l = Real.sqrt x₀ * T := by
    apply le_antisymm
    · exact hlleast.2 ⟨mul_pos hr hT, hzs⟩
    · by_contra hlt
      have hlt' : l / Real.sqrt x₀ < T := by
        rw [div_lt_iff₀ hr]; linarith [not_le.1 hlt]
      have hz' : sepInnerZeta Al (l / Real.sqrt x₀) = 0 := by
        have := hrz l
        rw [hlz] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hr.ne'
      exact hfirst _ ⟨div_pos hl0 hr, hlt'⟩ hz'
  have hcl := sep_radialClock_eq hx₀ hin hζ0 hζ'0 l
  have hlT : l / Real.sqrt x₀ = T := by rw [hleast]; field_simp
  rw [hlT] at hcl
  have : sepClock (sepInnerZeta Al) T = TA / (x₀ * Real.sqrt x₀) := by
    rw [eq_div_iff hκ.ne', hTA, hcl]; ring
  rw [this]
  exact div_lt_div_of_pos_right (by linarith) hκ

set_option maxHeartbeats 1600000 in
/-- **Separated radial wing.** From a first event near a separated reference, the next syzygy
after the launch of any Newtonian trajectory with the same physical data is not a body-1-middle
syzygy. -/
theorem separated_radial_wing {σ₀ A Y₀ B k₀ : ℝ} (hFE : SepFE σ₀ A Y₀ B k₀) :
    ∃ κ₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ a' b' c' σ A' Y' B' k' P : ℝ, 0 < σ → 0 ≤ a'/(a'+b') → a'+b' ≠ 0 →
      a'+b'+c' ≠ 0 → P ≠ 0 → |k'-k₀| ≤ κ₀ →
      lcAugmentedLaunch (a',b',c',σ) A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ₀) A Y₀ B k₀ 0) δ →
      lcAugmentedLaunch (a',b',c',σ) A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ₀) A Y₀ B k₀ 0) δ →
      ∀ (q v : ℝ → State) (t₀ t₂ : ℝ), t₀ < t₂ →
      (∀ t ∈ Set.Icc t₀ t₂, ∀ i : Body,
        HasDerivAt (fun s => q s i) (v t i) t ∧
        HasDerivAt (fun s => v s i) (force (![a',b',c'] : Mass) (q t) i) t) →
      (∀ t ∈ Set.Icc t₀ t₂, CollisionFree (q t)) →
      q t₀ = jacobiPositions a' b' c' (-σ : ℂ) (Y' : ℂ) →
      v t₀ = jacobiPositions a' b' c'
        ((σ/(σ*Real.sqrt σ)) • ((A' : ℂ)+(P : ℂ)*Complex.I))
        ((σ*Real.sqrt σ)⁻¹ • ((B' : ℂ)+(k'*P : ℝ)*Complex.I)) →
      (∀ t ∈ Set.Ioo t₀ t₂, area (q t) ≠ 0) → area (q t₂) = 0 →
      ¬ Middle (q t₂) 1 := by
  obtain ⟨l,r,κ₀,δ,hl,hlr,hκ₀,hδ,hfirst⟩ := hFE
  have hr : 0 < r := hl.trans hlr
  refine ⟨κ₀,hκ₀,δ,hδ,?_⟩
  intro a' b' c' σ A' Y' B' k' P hσ hα hab hM hP hk hp hn q v t₀ t₂ ht₀₂ hnewton hcf
    hq0 hv0 harea hzero
  set κ : ℝ := σ*Real.sqrt σ with hκdef
  have hκ : 0 < κ := mul_pos hσ (Real.sqrt_pos.mpr hσ)
  have hscale : κ^2 = σ^3 := by
    rw [hκdef,mul_pow,Real.sq_sqrt hσ.le]
    ring
  obtain ⟨⟨ζ,hζ0,hζ⟩,hfe⟩ := hfirst (a',b',c',σ) A' Y' B' k' P hp hn hk hP
  have hFE := hfe ζ hζ hζ0
  have hadm := hFE.1
  obtain ⟨hne,te,hte,hzeroI,-,-,-,-,hbefore⟩ :=
    hFE.collinearity hl.le (by rw [hζ0]; rfl)
  have hpar : ∀ t ∈ Set.Icc 0 r, (ζ t).1 = (a',b',c',σ) := fun t ht => by
    rw [lc_augmented_parameters_constant ζ hζ t ht,hζ0]
    rfl
  -- the regularized clock and its inverse
  set T := lcClock (fun t => (ζ t).2.1) 0 with hTdef
  have hneIoo : ∀ t ∈ Set.Ioo 0 r, (ζ t).2.1 ≠ 0 := fun t ht =>
    hne t (Set.Ioo_subset_Icc_self ht)
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Set.Icc 0 r) := lc_integral_clock_continuousOn _ hr.le hcZ
  have hTm : StrictMonoOn T (Set.Icc 0 r) := lc_actual_integral_clock_strictMono ζ hr.le hζ hneIoo
  have hT0 : T 0 = 0 := by simp [hTdef,lcClock]
  have hinv := lc_window_inverse T hr.le hTc hTm
  set τ := lcWindowInverse T 0 r with hτdef
  have hr0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl,hr.le⟩
  have hrr : r ∈ Set.Icc 0 r := ⟨hr.le,le_rfl⟩
  have hTr : 0 < T r := by
    have h := hTm hr0 hrr hr
    rwa [hT0] at h
  set W : ℝ := κ*T r with hWdef
  have hW : 0 < W := mul_pos hκ hTr
  -- physical reconstruction on (0, W)
  have hphys : ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r), ∀ i : Body,
      HasDerivAt (fun u => lcPhysicalPositions ζ a' b' c' σ κ τ u i)
        (lcPhysicalVelocities ζ a' b' c' σ κ τ t i) t ∧
      HasDerivAt (fun u => lcPhysicalVelocities ζ a' b' c' σ κ τ u i)
        (force (![a',b',c'] : Mass) (lcPhysicalPositions ζ a' b' c' σ κ τ t) i) t :=
    lc_actual_launch_physical_interval ζ a' b' c' σ κ A' Y' B' k' P hab hM hσ hκ hscale
      hr.le hζ hζ0 hneIoo
  have hcoll : ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r),
      CollisionFree (lcPhysicalPositions ζ a' b' c' σ κ τ t) :=
    lc_actual_physical_collisionFree ζ a' b' c' σ κ A' Y' B' k' P hr.le hσ.ne' hκ hζ hζ0
      hneIoo (fun t ht => (hadm t (Set.Ioo_subset_Icc_self ht)).1)
  have hend : Tendsto (lcPhysicalPositions ζ a' b' c' σ κ τ)
        (𝓝[Set.Ioo (κ*T 0) (κ*T r)] (κ*T 0)) (𝓝 (jacobiPositions a' b' c' (-σ : ℂ) (Y' : ℂ))) ∧
      Tendsto (lcPhysicalVelocities ζ a' b' c' σ κ τ) (𝓝[Set.Ioo (κ*T 0) (κ*T r)] (κ*T 0))
        (𝓝 (jacobiPositions a' b' c' ((σ/κ) • ((A' : ℂ)+(P : ℂ)*Complex.I))
          (κ⁻¹ • ((B' : ℂ)+(k'*P : ℝ)*Complex.I)))) :=
    lc_actual_launch_endpoint ζ a' b' c' σ κ A' Y' B' k' P hr hκ hζ hζ0 hneIoo
  rw [hT0,mul_zero] at hphys hcoll hend
  -- shifted trajectory
  let Q : ℝ → State := fun t => lcPhysicalPositions ζ a' b' c' σ κ τ (t-t₀)
  let V : ℝ → State := fun t => lcPhysicalVelocities ζ a' b' c' σ κ τ (t-t₀)
  have hshift : ∀ t ∈ Set.Ioo t₀ (t₀+W), t-t₀ ∈ Set.Ioo 0 W := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hQ : ∀ t ∈ Set.Ioo t₀ (t₀+W), ∀ i : Body,
      HasDerivAt (fun u => Q u i) (V t i) t ∧
      HasDerivAt (fun u => V u i) (force (![a',b',c'] : Mass) (Q t) i) t := by
    intro t ht i
    have h := hphys (t-t₀) (hshift t ht) i
    exact ⟨h.1.comp_sub_const t t₀,h.2.comp_sub_const t t₀⟩
  have hlimit : Tendsto (fun t => t-t₀) (𝓝[>] t₀) (𝓝[Set.Ioo 0 W] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hc : ContinuousAt (fun t : ℝ => t-t₀) t₀ := by fun_prop
      have h0 : t₀-t₀ = 0 := sub_self t₀
      have hc' := hc.tendsto
      rw [h0] at hc'
      exact hc'.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀+W by linarith)] with t ht
      exact hshift t ht
  have hQlim : Tendsto Q (𝓝[>] t₀) (𝓝 (q t₀)) := by
    rw [hq0]
    exact hend.1.comp hlimit
  have hVlim : Tendsto V (𝓝[>] t₀) (𝓝 (v t₀)) := by
    rw [hv0]
    exact hend.2.comp hlimit
  -- uniqueness on (t₀, min t₂ (t₀+W))
  set bnd := min t₂ (t₀+W) with hbnd
  have hbnd0 : t₀ < bnd := lt_min ht₀₂ (by linarith)
  have hqq : ∀ t ∈ Set.Ioo t₀ bnd, Q t = q t ∧ V t = v t := by
    have ht₀ : t₀ ∈ Set.Icc t₀ t₂ := ⟨le_rfl,ht₀₂.le⟩
    have hc0 := continuousAt_of_newton (hnewton t₀ ht₀)
    apply newton_unique_of_right_limit (![a',b',c'] : Mass) q v Q V (q t₀) (v t₀) hbnd0
    · intro t ht
      exact hnewton t ⟨ht.1.le,ht.2.le.trans (min_le_left _ _)⟩
    · intro t ht
      exact hQ t ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
    · intro t ht
      exact hcf t ⟨ht.1.le,ht.2.le.trans (min_le_left _ _)⟩
    · intro t ht
      exact hcoll (t-t₀) (hshift t ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩)
    · exact hc0.1.tendsto.mono_left nhdsWithin_le_nhds
    · exact hc0.2.tendsto.mono_left nhdsWithin_le_nhds
    · exact hQlim
    · exact hVlim
    · exact hcf t₀ ht₀
  -- reconstructed positions in chart form
  have hchart : ∀ u ∈ Set.Ioo 0 W,
      τ (u/κ) ∈ Set.Ioo 0 r ∧ T (τ (u/κ)) = u/κ ∧
      lcPhysicalPositions ζ a' b' c' σ κ τ u = lcPositions (ζ (τ (u/κ))) := by
    intro u hu
    have huκ : u/κ ∈ Set.Ioo (T 0) (T r) := by
      rw [hT0]
      constructor
      · exact div_pos hu.1 hκ
      · rw [div_lt_iff₀ hκ]
        have := hu.2
        rw [hWdef] at this
        linarith
    obtain ⟨hmem,hTτ⟩ := hinv.2 (u/κ) huκ
    refine ⟨hmem,hTτ,?_⟩
    exact lcPhysicalPositions_eq_chart ζ a' b' c' σ κ τ u (hpar _ (Set.Ioo_subset_Icc_self hmem))
  -- the event time and the open interval before it
  have hte0 : te ∈ Set.Ioo 0 r := ⟨hl.trans hte.1,hte.2⟩
  have hteI : te ∈ Set.Icc 0 r := Set.Ioo_subset_Icc_self hte0
  have hTte : 0 < T te ∧ T te < T r := by
    have h1 := hTm hr0 hteI hte0.1
    have h2 := hTm hteI hrr hte0.2
    rw [hT0] at h1
    exact ⟨h1,h2⟩
  set tₑ := t₀+κ*T te with htedef
  have hte_mem : tₑ-t₀ ∈ Set.Ioo 0 W := by
    constructor
    · simp only [htedef,add_sub_cancel_left]
      exact mul_pos hκ hTte.1
    · simp only [htedef,add_sub_cancel_left,hWdef]
      exact mul_lt_mul_of_pos_left hTte.2 hκ
  have hte_lt : tₑ < t₀+W := by linarith [hte_mem.2]
  have hte_gt : t₀ < tₑ := by linarith [hte_mem.1]
  have hQe : Q tₑ = lcPositions (ζ te) := by
    have h := hchart (tₑ-t₀) hte_mem
    have hτe : τ ((tₑ-t₀)/κ) = te := by
      have : (tₑ-t₀)/κ = T te := by
        simp only [htedef,add_sub_cancel_left]
        field_simp
      rw [this]
      exact hinv.1 te hte0
    change lcPhysicalPositions ζ a' b' c' σ κ τ (tₑ-t₀) = _
    rw [h.2.2,hτe]
  have hevent : area (Q tₑ) = 0 ∧ ¬ Middle (Q tₑ) 1 := by
    rw [hQe]
    have hpe := hpar te hteI
    apply lcPositions_aligned_event (ζ te) (hadm te hteI).1
    · rw [hpe]; exact hσ
    · rw [hpe]; exact hα
    · exact hne te hteI
    · exact (hadm te hteI).2
    · exact hzeroI
  have hbeforeArea : ∀ t ∈ Set.Ioo t₀ tₑ, area (Q t) ≠ 0 := by
    intro t ht
    have hu : t-t₀ ∈ Set.Ioo 0 W := ⟨by linarith [ht.1],by linarith [ht.2,hte_lt]⟩
    obtain ⟨hmem,hTτ,heq⟩ := hchart (t-t₀) hu
    change area (lcPhysicalPositions ζ a' b' c' σ κ τ (t-t₀)) ≠ 0
    rw [heq,lcPositions_area,hpar _ (Set.Ioo_subset_Icc_self hmem)]
    have hlt : τ ((t-t₀)/κ) < te := by
      by_contra hcon
      have hge := hTm.monotoneOn hteI (Set.Ioo_subset_Icc_self hmem) (le_of_not_gt hcon)
      rw [hTτ] at hge
      have : (t-t₀)/κ < T te := by
        rw [div_lt_iff₀ hκ]
        have := ht.2
        rw [htedef] at this
        linarith
      linarith
    exact mul_ne_zero hσ.ne' (hbefore _ ⟨hmem.1,hlt⟩)
  have hQcont : ∀ t ∈ Set.Ioo t₀ (t₀+W), ContinuousAt Q t := fun t ht =>
    (continuousAt_of_newton (hQ t ht)).1
  have ht₂I : t₂ ∈ Set.Icc t₀ t₂ := ⟨ht₀₂.le,le_rfl⟩
  have hqcont : ContinuousAt q t₂ := (continuousAt_of_newton (hnewton t₂ ht₂I)).1
  rcases lt_trichotomy tₑ t₂ with hlt | heq | hgt
  · exfalso
    have hin : tₑ ∈ Set.Ioo t₀ bnd := ⟨hte_gt,lt_min hlt hte_lt⟩
    have h := (hqq tₑ hin).1
    apply harea tₑ ⟨hte_gt,hlt⟩
    rw [← h]
    exact hevent.1
  · have hb : bnd = t₂ := min_eq_left (heq ▸ hte_lt.le)
    have hQq : Q t₂ = q t₂ := eq_at_right_endpoint ht₀₂
      (hQcont t₂ ⟨ht₀₂,heq ▸ hte_lt⟩) hqcont
      (fun t ht => (hqq t (hb ▸ ht)).1)
    rw [← hQq,← heq]
    exact hevent.2
  · exfalso
    have ht₂W : t₂ < t₀+W := hgt.trans hte_lt
    have hb : bnd = t₂ := min_eq_left ht₂W.le
    have hQq : Q t₂ = q t₂ := eq_at_right_endpoint ht₀₂
      (hQcont t₂ ⟨ht₀₂,ht₂W⟩) hqcont
      (fun t ht => (hqq t (hb ▸ ht)).1)
    apply hbeforeArea t₂ ⟨ht₀₂,hgt⟩
    rw [hQq]
    exact hzero


/-- **Separated radial wing for orbits in B-mark normal form.** -/
theorem separated_radial_orbit {σ₀ A Y₀ B k₀ : ℝ} (hFE : SepFE σ₀ A Y₀ B k₀) :
    ∃ κ₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : Mass), PositiveMass m →
      ∀ (o : Orbit m) (t₀ t₂ x y : ℝ), 0 < x → 0 < y → t₀ < t₂ →
      o.q t₀ 0-o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2-o.q t₀ 1 = (y : ℂ) →
      Set.Icc t₀ t₂ ⊆ o.domain → (∀ t ∈ Set.Ioo t₀ t₂, area (o.q t) ≠ 0) →
      area (o.q t₂) = 0 → bmP o t₀ x y ≠ 0 → |bmk o t₀ x y - k₀| ≤ κ₀ →
      lcAugmentedLaunch (m 0,m 1,m 2,bmSigma x y) (bmA o t₀ x y) (bmY m x y)
          (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ₀) A Y₀ B k₀ 0) δ →
      lcAugmentedLaunch (m 0,m 1,m 2,bmSigma x y) (bmA o t₀ x y) (bmY m x y)
          (bmB o t₀ x y) (bmk o t₀ x y) (-bmP o t₀ x y) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ₀) A Y₀ B k₀ 0) δ →
      ¬ Middle (o.q t₂) 1 := by
  obtain ⟨κ₀,hκ₀,δ,hδ,hwing⟩ := separated_radial_wing hFE
  refine ⟨κ₀,hκ₀,δ,hδ,?_⟩
  intro m hm o t₀ t₂ x y hx hy ht h0 h2 hdom harea hzero hP hk hp hn
  have ht₀ : t₀ ∈ o.domain := hdom ⟨le_rfl,ht.le⟩
  have hσ := bmSigma_pos hx hy
  have hα : 0 ≤ m 0/(m 0+m 1) := div_nonneg (hm 0).le (add_pos (hm 0) (hm 1)).le
  have hab : m 0+m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have hM : m 0+m 1+m 2 ≠ 0 := (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
  obtain ⟨hs₂,hnewton,hcf,harea',hzero'⟩ := bm_wing_hypotheses o hx hy ht hdom harea hzero
  have hmid := hwing (m 0) (m 1) (m 2) (bmSigma x y) (bmA o t₀ x y) (bmY m x y)
    (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) hσ hα hab hM hP hk hp hn
    (bmq o t₀ x y) (bmv o t₀ x y) 0 ((t₂-t₀)*bmKapLam x y) hs₂ hnewton hcf
    (bm_position_data hm o ht₀ hx hy h0 h2)
    (by simpa only [bmKappa] using bm_velocity_data hm o ht₀ hx hy hP)
    harea' hzero'
  rw [bm_middle_iff o t₀ x y hx hy,bm_time_inv hx hy] at hmid
  exact hmid

/-! ## The launch parameters as functions of the rescaled relative state -/

/-- The chart scale `σ = -Re u` of the rescaled relative state. -/
def sepσ (S : HState) : ℝ := -S.1.re

def sepAlpha (a ε : ℝ) : ℝ := ε * a / (ε * a + 1)

def sepA (S : HState) : ℝ := Real.sqrt (sepσ S) * S.2.1.re

def sepP (S : HState) : ℝ := Real.sqrt (sepσ S) * S.2.1.im

def sepY (a ε : ℝ) (S : HState) : ℝ := (1 - sepσ S) + sepAlpha a ε * sepσ S

def sepB (a ε : ℝ) (S : HState) : ℝ :=
  sepσ S * Real.sqrt (sepσ S) * (S.2.2.2.re - sepAlpha a ε * S.2.1.re)

def sepK (a c ε : ℝ) (S : HState) : ℝ :=
  a * (1 + ε * a + ε * c) * sepσ S ^ 2 / (c * (1 + ε * a) ^ 2 * sepY a ε S)

def sepLaunch (a c ε : ℝ) (S : HState) (P : ℝ) : LCParameterState :=
  lcAugmentedLaunch (ε * a, 1, ε * c, sepσ S) (sepA S) (sepY a ε S) (sepB a ε S)
    (sepK a c ε S) P

theorem sepAlpha_continuousAt (a : ℝ) : ContinuousAt (sepAlpha a) 0 := by
  unfold sepAlpha
  exact (continuousAt_id.mul continuousAt_const).div
    (continuousAt_id.mul continuousAt_const |>.add continuousAt_const)
    (show (0 : ℝ) * a + 1 ≠ 0 by simp)

theorem lcAugmentedLaunch_continuousAt {X : Type*} [TopologicalSpace X] {x : X}
    {p₁ p₂ p₃ p₄ A Y B k P : X → ℝ}
    (h1 : ContinuousAt p₁ x) (h2 : ContinuousAt p₂ x) (h3 : ContinuousAt p₃ x)
    (h4 : ContinuousAt p₄ x) (hA : ContinuousAt A x) (hY : ContinuousAt Y x)
    (hB : ContinuousAt B x) (hk : ContinuousAt k x) (hP : ContinuousAt P x) :
    ContinuousAt (fun z => lcAugmentedLaunch (p₁ z, p₂ z, p₃ z, p₄ z) (A z) (Y z) (B z)
      (k z) (P z)) x := by
  unfold lcAugmentedLaunch lcLaunchState
  fun_prop

/-- The reference relative state `(-x₀, A, y₀, B)`. -/
def sepRefS (x₀ y₀ A B : ℝ) : HState := (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ))

theorem sepσ_ref (x₀ y₀ A B : ℝ) : sepσ (sepRefS x₀ y₀ A B) = x₀ := by
  simp [sepσ, sepRefS]

theorem sepY_ref (a x₀ y₀ A B : ℝ) (hsum : x₀ + y₀ = 1) :
    sepY a 0 (sepRefS x₀ y₀ A B) = y₀ := by
  simp [sepY, sepAlpha, sepσ_ref]
  linarith

theorem sepK_continuousAt (a c x₀ y₀ A B : ℝ) (hc : 0 < c) (hy₀ : 0 < y₀)
    (hsum : x₀ + y₀ = 1) :
    ContinuousAt (fun p : ℝ × HState => sepK a c p.1 p.2) (0, sepRefS x₀ y₀ A B) := by
  have hσ : Continuous fun p : ℝ × HState => sepσ p.2 := by unfold sepσ; fun_prop
  have hα : ContinuousAt (fun p : ℝ × HState => sepAlpha a p.1) (0, sepRefS x₀ y₀ A B) :=
    (sepAlpha_continuousAt a).comp (f := Prod.fst) (x := (0, sepRefS x₀ y₀ A B))
      continuousAt_fst
  have hY : ContinuousAt (fun p : ℝ × HState => sepY a p.1 p.2) (0, sepRefS x₀ y₀ A B) := by
    unfold sepY
    exact (continuousAt_const.sub hσ.continuousAt).add (hα.mul hσ.continuousAt)
  unfold sepK
  refine ContinuousAt.div ?_ ?_ ?_
  · exact (by unfold sepσ; fun_prop : Continuous fun p : ℝ × HState =>
      a * (1 + p.1 * a + p.1 * c) * sepσ p.2 ^ 2).continuousAt
  · exact (Continuous.continuousAt (by fun_prop : Continuous fun p : ℝ × HState =>
      c * (1 + p.1 * a) ^ 2)).mul hY
  · show c * (1 + 0 * a) ^ 2 * sepY a 0 (sepRefS x₀ y₀ A B) ≠ 0
    rw [sepY_ref a x₀ y₀ A B hsum]
    simp only [zero_mul, add_zero, one_pow, mul_one]
    positivity

theorem sep_launch_continuousAt (a c x₀ y₀ A B : ℝ) (hc : 0 < c) (hy₀ : 0 < y₀)
    (hsum : x₀ + y₀ = 1) (P : HState → ℝ) (hP : Continuous P) :
    ContinuousAt (fun p : ℝ × HState => sepLaunch a c p.1 p.2 (P p.2))
      (0, sepRefS x₀ y₀ A B) := by
  have hσ : Continuous fun p : ℝ × HState => sepσ p.2 := by unfold sepσ; fun_prop
  have hsq : Continuous fun p : ℝ × HState => Real.sqrt (sepσ p.2) := hσ.sqrt
  have hα : ContinuousAt (fun p : ℝ × HState => sepAlpha a p.1) (0, sepRefS x₀ y₀ A B) :=
    (sepAlpha_continuousAt a).comp (f := Prod.fst) (x := (0, sepRefS x₀ y₀ A B))
      continuousAt_fst
  have hA : Continuous fun p : ℝ × HState => sepA p.2 := by unfold sepA; fun_prop
  have hP' : Continuous fun p : ℝ × HState => P p.2 := hP.comp continuous_snd
  have hY : ContinuousAt (fun p : ℝ × HState => sepY a p.1 p.2) (0, sepRefS x₀ y₀ A B) := by
    unfold sepY
    exact (continuousAt_const.sub hσ.continuousAt).add (hα.mul hσ.continuousAt)
  have hB : ContinuousAt (fun p : ℝ × HState => sepB a p.1 p.2) (0, sepRefS x₀ y₀ A B) := by
    unfold sepB
    refine (hσ.mul hsq).continuousAt.mul (ContinuousAt.sub ?_ (hα.mul ?_))
    · exact (by fun_prop : Continuous fun p : ℝ × HState => p.2.2.2.2.re).continuousAt
    · exact (by fun_prop : Continuous fun p : ℝ × HState => p.2.2.1.re).continuousAt
  have hK : ContinuousAt (fun p : ℝ × HState => sepK a c p.1 p.2) (0, sepRefS x₀ y₀ A B) := by
    unfold sepK
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (by unfold sepσ; fun_prop : Continuous fun p : ℝ × HState =>
        a * (1 + p.1 * a + p.1 * c) * sepσ p.2 ^ 2).continuousAt
    · exact (Continuous.continuousAt (by fun_prop : Continuous fun p : ℝ × HState =>
        c * (1 + p.1 * a) ^ 2)).mul hY
    · show c * (1 + 0 * a) ^ 2 * sepY a 0 (sepRefS x₀ y₀ A B) ≠ 0
      rw [sepY_ref a x₀ y₀ A B hsum]
      simp only [zero_mul, add_zero, one_pow, mul_one]
      positivity
  exact lcAugmentedLaunch_continuousAt (x := (0, sepRefS x₀ y₀ A B))
    (p₁ := fun p : ℝ × HState => p.1 * a) (p₂ := fun _ => 1) (p₃ := fun p => p.1 * c)
    (p₄ := fun p : ℝ × HState => sepσ p.2) (by fun_prop) continuousAt_const (by fun_prop)
    hσ.continuousAt hA.continuousAt hY hB hK hP'.continuousAt

theorem sepP_continuous : Continuous sepP := by unfold sepP sepσ; fun_prop

theorem sepK_ref (a c x₀ y₀ A B : ℝ) (hsum : x₀ + y₀ = 1) :
    sepK a c 0 (sepRefS x₀ y₀ A B) = a * x₀ ^ 2 / (c * y₀) := by
  unfold sepK
  rw [sepY_ref a x₀ y₀ A B hsum, sepσ_ref]
  simp

theorem sepLaunch_ref (a c x₀ y₀ A B : ℝ) (hsum : x₀ + y₀ = 1) :
    sepLaunch a c 0 (sepRefS x₀ y₀ A B) 0 =
      lcAugmentedLaunch (0, 1, 0, x₀) (Real.sqrt x₀ * A) y₀ (x₀ * Real.sqrt x₀ * B)
        (a * x₀ ^ 2 / (c * y₀)) 0 := by
  unfold sepLaunch sepA sepB
  rw [sepY_ref a x₀ y₀ A B hsum, sepK_ref a c x₀ y₀ A B hsum, sepσ_ref]
  simp [sepRefS, sepAlpha]

theorem sepP_ref (x₀ y₀ A B : ℝ) : sepP (sepRefS x₀ y₀ A B) = 0 := by
  simp [sepP, sepRefS]

/-- Continuity of the launch map at the reference. -/
theorem sep_launch_near (a c x₀ y₀ A B : ℝ) (hc : 0 < c) (hy₀ : 0 < y₀) (hsum : x₀ + y₀ = 1)
    {δ' κ : ℝ} (hδ' : 0 < δ') (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, |ε| < δ → ∀ S : HState, dist S (sepRefS x₀ y₀ A B) < δ →
      sepLaunch a c ε S (sepP S) ∈ Metric.ball (lcAugmentedLaunch (0, 1, 0, x₀)
        (Real.sqrt x₀ * A) y₀ (x₀ * Real.sqrt x₀ * B) (a * x₀ ^ 2 / (c * y₀)) 0) δ' ∧
      sepLaunch a c ε S (-sepP S) ∈ Metric.ball (lcAugmentedLaunch (0, 1, 0, x₀)
        (Real.sqrt x₀ * A) y₀ (x₀ * Real.sqrt x₀ * B) (a * x₀ ^ 2 / (c * y₀)) 0) δ' ∧
      |sepK a c ε S - a * x₀ ^ 2 / (c * y₀)| ≤ κ := by
  have c1 := sep_launch_continuousAt a c x₀ y₀ A B hc hy₀ hsum sepP sepP_continuous
  have c2 := sep_launch_continuousAt a c x₀ y₀ A B hc hy₀ hsum (fun S => -sepP S)
    sepP_continuous.neg
  have c3 := sepK_continuousAt a c x₀ y₀ A B hc hy₀ hsum
  obtain ⟨d1, hd1, h1⟩ := Metric.continuousAt_iff.1 c1 δ' hδ'
  obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 c2 δ' hδ'
  obtain ⟨d3, hd3, h3⟩ := Metric.continuousAt_iff.1 c3 κ hκ
  refine ⟨min d1 (min d2 d3), lt_min hd1 (lt_min hd2 hd3), ?_⟩
  intro ε hε S hS
  have hp : ∀ d, min d1 (min d2 d3) ≤ d → dist (ε, S) (0, sepRefS x₀ y₀ A B) < d := by
    intro d hd
    rw [Prod.dist_eq, max_lt_iff]
    have hS' : dist S (sepRefS x₀ y₀ A B) < d := lt_of_lt_of_le hS hd
    refine ⟨?_, hS'⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hε hd
  have e1 := h1 (hp d1 (min_le_left _ _))
  have e2 := h2 (hp d2 ((min_le_right _ _).trans (min_le_left _ _)))
  have e3 := h3 (hp d3 ((min_le_right _ _).trans (min_le_right _ _)))
  simp only [sepP_ref, neg_zero, sepLaunch_ref a c x₀ y₀ A B hsum, Real.dist_eq] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_ball]; exact e1
  · rw [Metric.mem_ball]; exact e2
  · rw [sepK_ref a c x₀ y₀ A B hsum] at e3
    exact e3.le

/-! ## The launch data of an orbit are the launch map of its rescaled relative state -/

theorem bmKappa_div_sigma {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bmKappa x y / bmSigma x y = Real.sqrt (bmSigma x y) := by
  have := (bmSigma_pos hx hy).ne'
  unfold bmKappa
  field_simp

theorem sep_orbit_launch_eq (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ x y : ℝ} (ht : t₀ ∈ o.domain) (hx : 0 < x)
    (hy : 0 < y) (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hP : bmP o t₀ x y ≠ 0) :
    lcAugmentedLaunch (dominantMass a c ε 0, dominantMass a c ε 1, dominantMass a c ε 2,
        bmSigma x y) (bmA o t₀ x y) (bmY (dominantMass a c ε) x y) (bmB o t₀ x y)
        (bmk o t₀ x y) (bmP o t₀ x y) =
      sepLaunch a c ε (cState o t₀ x y) (sepP (cState o t₀ x y)) ∧
    lcAugmentedLaunch (dominantMass a c ε 0, dominantMass a c ε 1, dominantMass a c ε 2,
        bmSigma x y) (bmA o t₀ x y) (bmY (dominantMass a c ε) x y) (bmB o t₀ x y)
        (bmk o t₀ x y) (-bmP o t₀ x y) =
      sepLaunch a c ε (cState o t₀ x y) (-sepP (cState o t₀ x y)) ∧
    bmk o t₀ x y = sepK a c ε (cState o t₀ x y) := by
  have hm := positiveMass_dominant ha hc hε
  have hS := cState_normal o hx hy h0 h2
  have hσ : sepσ (cState o t₀ x y) = bmSigma x y := by
    simp only [sepσ, hS]; simp
  have hα : bmAlpha (dominantMass a c ε) = sepAlpha a ε := by
    simp [bmAlpha, sepAlpha, dominantMass]
  have hk := bmKappa_div_sigma hx hy
  have hA : sepA (cState o t₀ x y) = bmA o t₀ x y := by
    have : bmA o t₀ x y = Real.sqrt (bmSigma x y) * (bmdu o t₀ x y).re := by
      unfold bmA; rw [hk]
    rw [this]; unfold sepA; rw [hσ, hS]
  have hP' : sepP (cState o t₀ x y) = bmP o t₀ x y := by
    have : bmP o t₀ x y = Real.sqrt (bmSigma x y) * (bmdu o t₀ x y).im := by
      unfold bmP; rw [hk]
    rw [this]; unfold sepP; rw [hσ, hS]
  have hY : sepY a ε (cState o t₀ x y) = bmY (dominantMass a c ε) x y := by
    have hxy : x + y ≠ 0 := by positivity
    unfold sepY bmY
    rw [hσ, hα]
    unfold bmSigma
    field_simp
    ring
  have hB : sepB a ε (cState o t₀ x y) = bmB o t₀ x y := by
    unfold sepB bmB bmdY bmKappa
    rw [hσ, hα]
    simp only [hS, cdv]
    simp
  have hK : bmk o t₀ x y = sepK a c ε (cState o t₀ x y) := by
    rw [bm_slope hm o ht hx hy h0 h2 hP]
    have e0 : dominantMass a c ε 0 = ε * a := rfl
    have e1 : dominantMass a c ε 1 = 1 := rfl
    have e2 : dominantMass a c ε 2 = ε * c := rfl
    rw [e0, e1, e2, slope_alg a c ε _ _ ha.ne' hc.ne' hε.ne' (bmY_pos hm hx hy).ne'
      (by positivity)]
    unfold sepK
    rw [hσ, hY]
  refine ⟨?_, ?_, hK⟩
  · unfold sepLaunch
    rw [hσ, hA, hY, hB, ← hK, hP']
    rfl
  · unfold sepLaunch
    rw [hσ, hA, hY, hB, ← hK, hP']
    rfl

/-- **Separated radial exclusion (body A collides first).** -/
theorem separated_orbit_A (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (x₀ y₀ A B : ℝ)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hsum : x₀ + y₀ = 1) (hsep : RadialSepAFwd' x₀ y₀ A B) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ)) < δ → False := by
  have hk₀ : 0 ≤ a * x₀ ^ 2 / (c * y₀) := by positivity
  have hFE := sepFE_of_radial x₀ y₀ A B (a * x₀ ^ 2 / (c * y₀)) hx₀ hy₀ hk₀ hsep
  obtain ⟨κ₀, hκ₀, δ₁, hδ₁, hwing⟩ := separated_radial_orbit hFE
  obtain ⟨δ, hδ, hnear⟩ := sep_launch_near a c x₀ y₀ A B hc hy₀ hsum hδ₁ hκ₀
  refine ⟨δ, hδ, ?_⟩
  intro ε hε0 hεδ o t₀ t₂ x y hx hy h0 h2 hw hP hdist
  obtain ⟨ht, hdom, -, -, -, hnz, hz, hmid⟩ := hw
  have hm := positiveMass_dominant ha hc hε0
  have hdomt : t₀ ∈ o.domain := hdom ⟨le_rfl, ht.le⟩
  have hPne : bmP o t₀ x y ≠ 0 := fun h => hP ((bmP_eq_zero_iff o t₀ hx hy).1 h)
  obtain ⟨hl1, hl2, hl3⟩ := hnear ε (by rwa [abs_of_pos hε0]) (cState o t₀ x y) hdist
  obtain ⟨e1, e2, e3⟩ := sep_orbit_launch_eq a c ε ha hc hε0 o hdomt hx hy h0 h2 hPne
  exact hwing (dominantMass a c ε) hm o t₀ t₂ x y hx hy ht h0 h2 hdom hnz hz hPne
    (by rw [e3]; exact hl3) (by rw [e1]; exact hl1) (by rw [e2]; exact hl2) hmid

end ACS4
