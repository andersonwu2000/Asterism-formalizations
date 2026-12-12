import ACS4.RadialReference

noncomputable section
namespace ACS4
open Filter Topology

/-- Zero-scale Kepler state with real and imaginary parts given separately. -/
def nonradialState (x vx y vy : ℝ → ℝ) (h Y : ℝ) (t : ℝ) : LCState :=
  ((x t : ℂ)+(y t : ℂ)*Complex.I,(vx t : ℂ)+(vy t : ℂ)*Complex.I,h,(Y : ℂ),0)

def nonradialRef (a b c : ℝ) (x vx y vy : ℝ → ℝ) (h Y : ℝ) (t : ℝ) : LCParameterState :=
  ((a,b,c,0),nonradialState x vx y vy h Y t)

theorem nonradialState_hasDerivAt (x vx y vy : ℝ → ℝ) (h Y a b c t : ℝ)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx (h/2*x t) t) (hvy : HasDerivAt vy (h/2*y t) t) :
    HasDerivAt (nonradialState x vx y vy h Y)
      (lcThreeBodyField a b c 0 (nonradialState x vx y vy h Y t)) t := by
  have hZ := hx.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)
  have hW := hvx.ofReal_comp.add (hvy.ofReal_comp.mul_const Complex.I)
  have hwval : ((h/2*x t : ℝ) : ℂ)+((h/2*y t : ℝ) : ℂ)*Complex.I =
      (h/2) • ((x t : ℂ)+(y t : ℂ)*Complex.I) := by
    simp [Complex.real_smul]
    ring
  rw [hwval] at hW
  rw [lc_zero_scale_field]
  convert hZ.prodMk (hW.prodMk ((hasDerivAt_const t h).prodMk
      ((hasDerivAt_const t (Y : ℂ)).prodMk (hasDerivAt_const t (0 : ℂ))))) using 1
  · rfl
  · simp [nonradialState]

theorem nonradialRef_hasDerivAt (x vx y vy : ℝ → ℝ) (h Y a b c : ℝ)
    (hx : ∀ t, HasDerivAt x (vx t) t) (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (h/2*x t) t) (hvy : ∀ t, HasDerivAt vy (h/2*y t) t) (t : ℝ) :
    HasDerivAt (nonradialRef a b c x vx y vy h Y) (lcAugmentedField (nonradialRef a b c x vx y vy h Y t)) t :=
  (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
    (nonradialState_hasDerivAt x vx y vy h Y a b c t (hx t) (hy t) (hvx t) (hvy t))

theorem nonradialRef_admissible (x vx y vy : ℝ → ℝ) (h Y a b c : ℝ)
    (hμ : a+b ≠ 0) (hY : Y ≠ 0) (t : ℝ) :
    LCAdmissible (nonradialRef a b c x vx y vy h Y t) := by
  simpa [LCAdmissible,nonradialRef,nonradialState] using And.intro hμ hY

theorem nonradialState_initial (x vx y vy : ℝ → ℝ) (h Y μ A P : ℝ)
    (hx : x 0 = 0) (hy : y 0 = 1) (hvx : vx 0 = P/2) (hvy : vy 0 = -A/2)
    (hh : h = (A^2+P^2)/2-μ) :
    nonradialState x vx y vy h Y 0 = lcLaunchState μ A Y 0 0 P := by
  simp only [nonradialState,lcLaunchState,hx,hy,hvx,hvy,hh]
  ext <;> simp
  ring

theorem nonradialRef_initial (x vx y vy : ℝ → ℝ) (h Y a b c A P : ℝ)
    (hx : x 0 = 0) (hy : y 0 = 1) (hvx : vx 0 = P/2) (hvy : vy 0 = -A/2)
    (hh : h = (A^2+P^2)/2-(a+b)) :
    nonradialRef a b c x vx y vy h Y 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 P := by
  simp only [nonradialRef,lcAugmentedLaunch]
  rw [nonradialState_initial x vx y vy h Y (a+b) A P hx hy hvx hvy hh]

@[simp] theorem nonradial_aligned_real (a b c : ℝ) (x vx y vy : ℝ → ℝ) (h Y t : ℝ) :
    lcAlignedReal (nonradialRef a b c x vx y vy h Y t).2.1 (nonradialRef a b c x vx y vy h Y t).2.2.2.2.1 = x t := by
  simp [lcAlignedReal,nonradialRef,nonradialState]

@[simp] theorem nonradial_aligned_imag (a b c : ℝ) (x vx y vy : ℝ → ℝ) (h Y t : ℝ) :
    lcAlignedImag (nonradialRef a b c x vx y vy h Y t).2.1 (nonradialRef a b c x vx y vy h Y t).2.2.2.2.1 = y t := by
  simp [lcAlignedImag,nonradialRef,nonradialState]

/-! ### Explicit references -/

/-- Negative-energy transverse reference: real part `P sin(ωt)/(2ω)`, imaginary
part `cos(ωt) - A sin(ωt)/(2ω)`. -/
def nonradialOscillatorRef (a b c A ω Y P : ℝ) : ℝ → LCParameterState :=
  nonradialRef a b c (fun t => P*radialTransverse ω t) (fun t => P*radialTransverseVelocity ω t)
    (radialOscillator A ω) (radialOscillatorVelocity A ω) (-(2*ω^2)) Y

/-- Parabolic transverse reference `Z = I + (P/2 - (A/2) I) t`. -/
def nonradialParabolicRef (a b c A Y P : ℝ) : ℝ → LCParameterState :=
  nonradialRef a b c (fun t => P*t/2) (fun _ => P/2)
    (radialParabolic A) (fun _ => -A/2) 0 Y

theorem nonradialOscillator_derivs (A ω P : ℝ) (hω : 0 < ω) :
    (∀ t, HasDerivAt (fun t => P*radialTransverse ω t) (P*radialTransverseVelocity ω t) t) ∧
    (∀ t, HasDerivAt (fun t => P*radialTransverseVelocity ω t)
      (-(2*ω^2)/2*(P*radialTransverse ω t)) t) ∧
    (∀ t, HasDerivAt (radialOscillator A ω) (radialOscillatorVelocity A ω t) t) ∧
    (∀ t, HasDerivAt (radialOscillatorVelocity A ω)
      (-(2*ω^2)/2*radialOscillator A ω t) t) := by
  refine ⟨fun t => ((radialTransverse_equations ω t hω.ne').1.const_mul P),fun t => ?_,
    fun t => radialOscillator_hasDerivAt A ω t hω.ne',fun t => ?_⟩
  · convert ((radialTransverse_equations ω t hω.ne').2.const_mul P) using 1
    ring
  · convert radialOscillatorVelocity_hasDerivAt A ω t hω.ne' using 1
    ring

theorem nonradialParabolic_derivs (A P : ℝ) :
    (∀ t, HasDerivAt (fun t => P*t/2) ((fun _ => P/2) t) t) ∧
    (∀ t, HasDerivAt (fun _ => P/2) (0/2*(P*t/2)) t) ∧
    (∀ t, HasDerivAt (radialParabolic A) ((fun _ => -A/2) t) t) ∧
    (∀ t, HasDerivAt (fun _ : ℝ => -A/2) (0/2*radialParabolic A t) t) := by
  refine ⟨fun t => ?_,fun t => by simpa using hasDerivAt_const t (P/2),
    fun t => radialParabolic_hasDerivAt A t,fun t => by simpa using hasDerivAt_const t (-A/2)⟩
  exact (((hasDerivAt_id t).const_mul P).div_const 2).congr_deriv (by simp)

theorem nonradialOscillator_reference (a b c A ω Y P : ℝ) (hω : 0 < ω) (hμ : a+b ≠ 0)
    (hY : Y ≠ 0) (hE : (A^2+P^2)/2-(a+b) = -(2*ω^2)) :
    nonradialOscillatorRef a b c A ω Y P 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 P ∧
    (∀ t, HasDerivAt (nonradialOscillatorRef a b c A ω Y P)
      (lcAugmentedField (nonradialOscillatorRef a b c A ω Y P t)) t) ∧
    (∀ t, LCAdmissible (nonradialOscillatorRef a b c A ω Y P t)) ∧
    (∀ t, (nonradialOscillatorRef a b c A ω Y P t).2.1 =
      Complex.I*Real.cos (ω*t)+((P : ℂ)/2-((A/2 : ℝ) : ℂ)*Complex.I)*(Real.sin (ω*t)/ω : ℝ)) := by
  obtain ⟨h1,h2,h3,h4⟩ := nonradialOscillator_derivs A ω P hω
  refine ⟨?_,fun t => nonradialRef_hasDerivAt _ _ _ _ _ _ _ _ _ h1 h3 h2 h4 t,
    fun t => nonradialRef_admissible _ _ _ _ _ _ _ _ _ hμ hY t,fun t => ?_⟩
  · apply nonradialRef_initial (hh := hE.symm)
    all_goals simp [radialTransverse,radialTransverseVelocity,radialOscillator,
      radialOscillatorVelocity]
    · ring
    · ring
  · simp only [nonradialOscillatorRef,nonradialRef,nonradialState,radialTransverse,
      radialOscillator]
    push_cast
    field_simp
    ring

theorem nonradialParabolic_reference (a b c A Y P : ℝ) (hμ : a+b ≠ 0)
    (hY : Y ≠ 0) (hE : (A^2+P^2)/2-(a+b) = 0) :
    nonradialParabolicRef a b c A Y P 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 P ∧
    (∀ t, HasDerivAt (nonradialParabolicRef a b c A Y P)
      (lcAugmentedField (nonradialParabolicRef a b c A Y P t)) t) ∧
    (∀ t, LCAdmissible (nonradialParabolicRef a b c A Y P t)) ∧
    (∀ t, (nonradialParabolicRef a b c A Y P t).2.1 =
      Complex.I+((P : ℂ)/2-((A/2 : ℝ) : ℂ)*Complex.I)*(t : ℂ)) := by
  obtain ⟨h1,h2,h3,h4⟩ := nonradialParabolic_derivs A P
  refine ⟨?_,fun t => nonradialRef_hasDerivAt _ _ _ _ _ _ _ _ _ h1 h3 h2 h4 t,
    fun t => nonradialRef_admissible _ _ _ _ _ _ _ _ _ hμ hY t,fun t => ?_⟩
  · apply nonradialRef_initial (hh := hE.symm)
    all_goals simp [radialParabolic]
  · simp only [nonradialParabolicRef,nonradialRef,nonradialState,radialParabolic]
    push_cast
    ring

/-! ### Aligned real coordinate and its rate -/

def lcAlignedRealCoordinate (z : LCParameterState) : ℝ :=
  lcAlignedReal z.2.1 z.2.2.2.2.1

def lcAlignedRealRate (z : LCParameterState) : ℝ :=
  (fderiv ℝ lcAlignedRealCoordinate z) (lcAugmentedField z)

def lcInnerAngular (z : LCParameterState) : ℝ :=
  z.2.1.re*z.2.2.1.im-z.2.1.im*z.2.2.1.re

open scoped ContDiff in
theorem lc_aligned_real_contDiffAt {z : LCParameterState}
    (hz : 0 < z.2.2.2.2.1.re) : ContDiffAt ℝ ∞ lcAlignedRealCoordinate z := by
  have hY : z.2.2.2.2.1 ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hn : ContDiffAt ℝ ∞ (fun z : LCParameterState => ‖z.2.2.2.2.1‖) z :=
    (show ContDiffAt ℝ ∞ (fun z : LCParameterState => z.2.2.2.2.1) z by fun_prop).norm ℂ hY
  have hd : ‖z.2.2.2.2.1‖+z.2.2.2.2.1.re ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hz)
  have hZ : ContDiffAt ℝ ∞ (fun z : LCParameterState => z.2.1) z := by fun_prop
  have hE : ContDiffAt ℝ ∞ (fun z : LCParameterState => z.2.2.2.2.1) z := by fun_prop
  exact (Complex.reCLM.contDiff.contDiffAt.comp z hZ).add
    (((Complex.imCLM.contDiff.contDiffAt.comp z hZ).mul
      (Complex.imCLM.contDiff.contDiffAt.comp z hE)).div
      (hn.add (Complex.reCLM.contDiff.contDiffAt.comp z hE)) hd)

theorem lc_aligned_real_rate_continuousAt {z : LCParameterState}
    (ha : LCAdmissible z) (hz : 0 < z.2.2.2.2.1.re) : ContinuousAt lcAlignedRealRate z := by
  exact ((lc_aligned_real_contDiffAt hz).continuousAt_fderiv (by simp)).clm_apply
    (contDiffAt_lcAugmentedField ha).continuousAt

theorem lc_aligned_real_trajectory_derivative (ζ : ℝ → LCParameterState) (t : ℝ)
    (hz : 0 < (ζ t).2.2.2.2.1.re)
    (hζ : HasDerivAt ζ (lcAugmentedField (ζ t)) t) :
    HasDerivAt (fun s => lcAlignedRealCoordinate (ζ s)) (lcAlignedRealRate (ζ t)) t :=
  ((lc_aligned_real_contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hζ

theorem isOpen_nr_base :
    IsOpen {z : LCParameterState | LCAdmissible z ∧ 0 < z.2.2.2.2.1.re ∧
      0 < lcAlignedImagCoordinate z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ha : ∀ᶠ w in 𝓝 z, LCAdmissible w := isOpen_lcAdmissible.mem_nhds hz.1
  have hYc : ContinuousAt (fun w : LCParameterState => w.2.2.2.2.1.re) z := by fun_prop
  have hY : ∀ᶠ w in 𝓝 z, 0 < w.2.2.2.2.1.re := hYc (lt_mem_nhds hz.2.1)
  have hI : ∀ᶠ w in 𝓝 z, 0 < lcAlignedImagCoordinate w :=
    ((lc_aligned_imag_contDiffAt hz.2.1).continuousAt) (lt_mem_nhds hz.2.2)
  exact ha.and (hY.and hI)

theorem isOpen_nr_rate :
    IsOpen {z : LCParameterState | LCAdmissible z ∧ 0 < z.2.2.2.2.1.re ∧
      0 < lcAlignedRealRate z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ha : ∀ᶠ w in 𝓝 z, LCAdmissible w := isOpen_lcAdmissible.mem_nhds hz.1
  have hYc : ContinuousAt (fun w : LCParameterState => w.2.2.2.2.1.re) z := by fun_prop
  have hY : ∀ᶠ w in 𝓝 z, 0 < w.2.2.2.2.1.re := hYc (lt_mem_nhds hz.2.1)
  have hR : ∀ᶠ w in 𝓝 z, 0 < lcAlignedRealRate w :=
    (lc_aligned_real_rate_continuousAt hz.1 hz.2.1) (lt_mem_nhds hz.2.2)
  exact ha.and (hY.and hR)

theorem isOpen_nr_real :
    IsOpen {z : LCParameterState | 0 < z.2.2.2.2.1.re ∧ 0 < lcAlignedRealCoordinate z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hYc : ContinuousAt (fun w : LCParameterState => w.2.2.2.2.1.re) z := by fun_prop
  have hY : ∀ᶠ w in 𝓝 z, 0 < w.2.2.2.2.1.re := hYc (lt_mem_nhds hz.1)
  have hR : ∀ᶠ w in 𝓝 z, 0 < lcAlignedRealCoordinate w :=
    ((lc_aligned_real_contDiffAt hz.1).continuousAt) (lt_mem_nhds hz.2)
  exact hY.and hR

theorem isOpen_nr_hit (θ : ℝ) :
    IsOpen {z : LCParameterState | 0 < z.2.2.2.2.1.re ∧
      0 < Real.tan θ*lcAlignedRealCoordinate z-lcAlignedImagCoordinate z ∧
      0 < -lcInnerAngular z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hYc : ContinuousAt (fun w : LCParameterState => w.2.2.2.2.1.re) z := by fun_prop
  have hY : ∀ᶠ w in 𝓝 z, 0 < w.2.2.2.2.1.re := hYc (lt_mem_nhds hz.1)
  have hc : ContinuousAt (fun w => Real.tan θ*lcAlignedRealCoordinate w-
      lcAlignedImagCoordinate w) z :=
    (continuousAt_const.mul (lc_aligned_real_contDiffAt hz.1).continuousAt).sub
      (lc_aligned_imag_contDiffAt hz.1).continuousAt
  have hH : ∀ᶠ w in 𝓝 z, 0 < Real.tan θ*lcAlignedRealCoordinate w-
      lcAlignedImagCoordinate w := hc (lt_mem_nhds hz.2.1)
  have hL : ContinuousAt (fun w : LCParameterState => -lcInnerAngular w) z := by
    unfold lcInnerAngular
    fun_prop
  have hA : ∀ᶠ w in 𝓝 z, 0 < -lcInnerAngular w := hL (lt_mem_nhds hz.2.2)
  exact hY.and (hH.and hA)

/-! ### Persistence for an abstract zero-scale reference -/

theorem nonradialRef_coords (a b c : ℝ) (x vx y vy : ℝ → ℝ) (h Y t : ℝ) :
    lcAlignedRealCoordinate (nonradialRef a b c x vx y vy h Y t) = x t ∧
    lcAlignedImagCoordinate (nonradialRef a b c x vx y vy h Y t) = y t ∧
    (nonradialRef a b c x vx y vy h Y t).2.2.2.2.1.re = Y ∧
    lcInnerAngular (nonradialRef a b c x vx y vy h Y t) = x t*vy t-y t*vx t := by
  refine ⟨nonradial_aligned_real a b c x vx y vy h Y t,
    nonradial_aligned_imag a b c x vx y vy h Y t,?_,?_⟩
  · simp [nonradialRef,nonradialState]
  · simp [lcInnerAngular,nonradialRef,nonradialState]

theorem nonradial_core_persistence (a b c Y T θ h : ℝ) (x vx y vy : ℝ → ℝ)
    (hμ : a+b ≠ 0) (hY : 0 < Y)
    (hx : ∀ t, HasDerivAt x (vx t) t) (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (h/2*x t) t) (hvy : ∀ t, HasDerivAt vy (h/2*y t) t)
    (hT : 0 < T) (hvx0 : 0 < vx 0)
    (hxpos : ∀ t ∈ Set.Ioc 0 T, 0 < x t) (hypos : ∀ t ∈ Set.Icc 0 T, 0 < y t)
    (hhit : y T < Real.tan θ*x T) (hL : x T*vy T-y T*vx T < 0) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (nonradialRef a b c x vx y vy h Y 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      (ζ 0).2.1 = Complex.I → (ζ 0).2.2.2.2.1.im = 0 →
      (∀ t ∈ Set.Icc 0 T, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re ∧ (ζ t).2.1 ≠ 0) ∧
      (∀ t ∈ Set.Ioc 0 T, 0 < lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1 ∧
        0 < lcAlignedImag (ζ t).2.1 (ζ t).2.2.2.2.1) ∧
      lcAlignedImag (ζ T).2.1 (ζ T).2.2.2.2.1 <
        Real.tan θ*lcAlignedReal (ζ T).2.1 (ζ T).2.2.2.2.1 ∧
      ((star (ζ T).2.1)*(ζ T).2.2.1).im < 0 := by
  have hγ := nonradialRef_hasDerivAt x vx y vy h Y a b c hx hy hvx hvy
  have ha := nonradialRef_admissible x vx y vy h Y a b c hμ hY.ne'
  have hco := nonradialRef_coords a b c x vx y vy h Y
  have hrate : ∀ t, lcAlignedRealRate (nonradialRef a b c x vx y vy h Y t) = vx t := by
    intro t
    have hd := lc_aligned_real_trajectory_derivative (nonradialRef a b c x vx y vy h Y) t
      (by rw [(hco t).2.2.1]; exact hY) (hγ t)
    have hfun : (fun s => lcAlignedRealCoordinate (nonradialRef a b c x vx y vy h Y s)) = x :=
      funext fun s => (hco s).1
    rw [hfun] at hd
    exact hd.unique (hx t)
  -- a collar on which the reference rate is positive
  obtain ⟨ε,hε,hεv⟩ := Metric.eventually_nhds_iff.mp
    ((hvx 0).continuousAt (lt_mem_nhds hvx0))
  let η : ℝ := min (ε/2) T
  have hη : 0 < η := lt_min (half_pos hε) hT
  have hηT : η ≤ T := min_le_right _ _
  have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hγ' : ∀ t, HasDerivAt (nonradialRef a b c x vx y vy h Y)
      (lcAugmentedField (nonradialRef a b c x vx y vy h Y t)) t := hγ
  -- three open-condition applications
  obtain ⟨δ1,hδ1,h1⟩ := lc_reference_all_solution_open_condition
    (nonradialRef a b c x vx y vy h Y) hT ha hγ' isCompact_Icc (J := Set.Icc 0 T)
    (fun _ ht => ht) isOpen_nr_base
    (fun t ht => ⟨ha t,by rw [(hco t).2.2.1]; exact hY,by rw [(hco t).2.1]; exact hypos t ht⟩)
  obtain ⟨δ2,hδ2,h2⟩ := lc_reference_all_solution_open_condition
    (nonradialRef a b c x vx y vy h Y) hT ha hγ' isCompact_Icc (J := Set.Icc 0 η)
    (fun t ht => ⟨ht.1,ht.2.trans hηT⟩) isOpen_nr_rate
    (fun t ht => ⟨ha t,by rw [(hco t).2.2.1]; exact hY,by
      rw [hrate t]
      have hd : dist t 0 < ε := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
        linarith [ht.2]
      exact hεv hd⟩)
  obtain ⟨δ3,hδ3,h3⟩ := lc_reference_all_solution_open_condition
    (nonradialRef a b c x vx y vy h Y) hT ha hγ' isCompact_Icc (J := Set.Icc η T)
    (fun t ht => ⟨hη.le.trans ht.1,ht.2⟩) isOpen_nr_real
    (fun t ht => ⟨by rw [(hco t).2.2.1]; exact hY,by
      rw [(hco t).1]; exact hxpos t ⟨hη.trans_le ht.1,ht.2⟩⟩)
  obtain ⟨δ4,hδ4,h4⟩ := lc_reference_all_solution_open_condition
    (nonradialRef a b c x vx y vy h Y) hT ha hγ' isCompact_singleton (J := {T})
    (fun t ht => by rw [Set.mem_singleton_iff.mp ht]; exact ⟨hT.le,le_rfl⟩) (isOpen_nr_hit θ)
    (fun t ht => by
      rw [Set.mem_singleton_iff.mp ht]
      refine ⟨by rw [(hco T).2.2.1]; exact hY,?_,?_⟩
      · rw [(hco T).1,(hco T).2.1]; linarith
      · rw [(hco T).2.2.2]; linarith)
  refine ⟨min δ1 (min δ2 (min δ3 δ4)),lt_min hδ1 (lt_min hδ2 (lt_min hδ3 hδ4)),?_⟩
  intro ζ hz hζ hZ0 hY0
  have hz1 : ζ 0 ∈ Metric.ball _ δ1 := Metric.ball_subset_ball (min_le_left _ _) hz
  have hz2 : ζ 0 ∈ Metric.ball _ δ2 :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
  have hz3 : ζ 0 ∈ Metric.ball _ δ3 :=
    Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans
      (min_le_left _ _)) hz
  have hz4 : ζ 0 ∈ Metric.ball _ δ4 :=
    Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans
      (min_le_right _ _)) hz
  have o1 := h1 ζ hz1 hζ
  have o2 := h2 ζ hz2 hζ
  have o3 := h3 ζ hz3 hζ
  have o4 := h4 ζ hz4 hζ
  -- the real coordinate vanishes at 0 and increases on [0,η]
  have hr0 : lcAlignedRealCoordinate (ζ 0) = 0 := by
    simp [lcAlignedRealCoordinate,lcAlignedReal,hZ0,hY0]
  have hmono : StrictMonoOn (fun s => lcAlignedRealCoordinate (ζ s)) (Set.Icc 0 η) := by
    have hd : ∀ t ∈ Set.Icc 0 η, HasDerivAt (fun s => lcAlignedRealCoordinate (ζ s))
        (lcAlignedRealRate (ζ t)) t := fun t ht =>
      lc_aligned_real_trajectory_derivative ζ t (o2 t ht).2.1 (hζ t ⟨ht.1,ht.2.trans hηT⟩)
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htm : t ∈ Set.Icc 0 η := ⟨ht.1.le,ht.2.le⟩
      rw [(hd t htm).deriv]
      exact (o2 t htm).2.2
  have hreal : ∀ t ∈ Set.Ioc 0 T, 0 < lcAlignedRealCoordinate (ζ t) := by
    intro t ht
    by_cases htη : t ≤ η
    · have := hmono ⟨le_rfl,hη.le⟩ ⟨ht.1.le,htη⟩ ht.1
      simpa only [hr0] using this
    · exact (o3 t ⟨(not_le.mp htη).le,ht.2⟩).2
  have hTmem : T ∈ Set.Icc 0 T := ⟨hT.le,le_rfl⟩
  have oT := o4 T rfl
  refine ⟨fun t ht => ⟨(o1 t ht).1,(o1 t ht).2.1,?_⟩,fun t ht => ⟨hreal t ht,(o1 t ⟨ht.1.le,ht.2⟩).2.2⟩,?_,?_⟩
  · by_cases ht0 : t = 0
    · rw [ht0,hZ0]; exact Complex.I_ne_zero
    · intro hZ
      have := hreal t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩
      simp [lcAlignedRealCoordinate,lcAlignedReal,hZ] at this
  · have := oT.2.1
    simp only [lcAlignedRealCoordinate,lcAlignedImagCoordinate] at this
    linarith
  · have := oT.2.2
    simp only [lcInnerAngular] at this
    have e : ((star (ζ T).2.1)*(ζ T).2.2.1).im =
        (ζ T).2.1.re*(ζ T).2.2.1.im-(ζ T).2.1.im*(ζ T).2.2.1.re := by
      simp [Complex.mul_im]
      ring
    rw [e]
    linarith

/-! ### Hitting the cone on the explicit references -/

theorem nonradialOscillator_hit_data (A ω P θ : ℝ) (hA : 0 ≤ A) (hω : 0 < ω) (hP : 0 < P)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi/2) :
    ∃ T > (0 : ℝ), (∀ t ∈ Set.Ioc 0 T, 0 < P*radialTransverse ω t) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < radialOscillator A ω t) ∧
      radialOscillator A ω T < Real.tan θ*(P*radialTransverse ω T) ∧
      P*radialTransverse ω T*radialOscillatorVelocity A ω T-
        radialOscillator A ω T*(P*radialTransverseVelocity ω T) = -P/2 := by
  obtain ⟨t₁,ht₁,ht₁b,hz,-⟩ := radialOscillator_collision hA hω
  have hc : Continuous (radialOscillator A ω) := by unfold radialOscillator; fun_prop
  have ha : StrictAntiOn (radialOscillator A ω) (Set.Icc 0 (Real.pi/(2*ω))) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro s hs
    rw [interior_Icc] at hs
    rw [(radialOscillator_hasDerivAt A ω s hω.ne').deriv]
    exact radialOscillator_velocity_neg hA hω hs.1 hs.2.le
  have hypos : ∀ s ∈ Set.Ico 0 t₁, 0 < radialOscillator A ω s := by
    intro s hs
    have := ha ⟨hs.1,hs.2.le.trans ht₁b⟩ ⟨ht₁.le,ht₁b⟩ hs.2
    simpa only [hz] using this
  have hhalf : Real.pi/(2*ω) < Real.pi/ω := by
    have hp : 0 < Real.pi/ω := div_pos Real.pi_pos hω
    have heq : Real.pi/(2*ω) = (Real.pi/ω)/2 := by ring
    rw [heq]
    linarith
  have hxpos : ∀ t ∈ Set.Ioc 0 t₁, 0 < P*radialTransverse ω t := fun t ht =>
    mul_pos hP (radialTransverse_pos hω ht.1 (lt_of_le_of_lt (ht.2.trans ht₁b) hhalf))
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have hfc : ContinuousAt (fun t => Real.tan θ*(P*radialTransverse ω t)-radialOscillator A ω t) t₁ := by
    unfold radialTransverse radialOscillator
    fun_prop
  have hfpos : 0 < Real.tan θ*(P*radialTransverse ω t₁)-radialOscillator A ω t₁ := by
    rw [hz,sub_zero]
    exact mul_pos htan (hxpos t₁ ⟨ht₁,le_rfl⟩)
  have hev : ∀ᶠ t in 𝓝 t₁, 0 < Real.tan θ*(P*radialTransverse ω t)-radialOscillator A ω t :=
    hfc (lt_mem_nhds hfpos)
  have hev' : ∀ᶠ t in 𝓝[<] t₁,
      0 < Real.tan θ*(P*radialTransverse ω t)-radialOscillator A ω t :=
    hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨T,hTf,hTI⟩ := (hev'.and (Ioo_mem_nhdsLT ht₁)).exists
  refine ⟨T,hTI.1,fun t ht => hxpos t ⟨ht.1,ht.2.trans hTI.2.le⟩,
    fun t ht => hypos t ⟨ht.1,lt_of_le_of_lt ht.2 hTI.2⟩,by linarith,?_⟩
  have hS := Real.sin_sq_add_cos_sq (ω*T)
  have : P*radialTransverse ω T*radialOscillatorVelocity A ω T-
        radialOscillator A ω T*(P*radialTransverseVelocity ω T) =
      -(P/2)*(Real.sin (ω*T)^2+Real.cos (ω*T)^2) := by
    unfold radialTransverse radialOscillator radialOscillatorVelocity radialTransverseVelocity
    field_simp
    ring
  rw [this,hS]
  ring

theorem nonradialParabolic_hit_data (A P θ : ℝ) (hA : 0 ≤ A) (hP : 0 < P)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi/2) :
    ∃ T > (0 : ℝ), (∀ t ∈ Set.Ioc 0 T, 0 < P*t/2) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < radialParabolic A t) ∧
      radialParabolic A T < Real.tan θ*(P*T/2) ∧
      P*T/2*(-A/2)-radialParabolic A T*(P/2) = -P/2 := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  set q := Real.tan θ*P with hq
  have hqpos : 0 < q := mul_pos htan hP
  have hs : 0 < A+q/2 := by linarith
  set T := 2/(A+q/2) with hT
  have hTpos : 0 < T := by positivity
  have hTs : T*(A+q/2) = 2 := by rw [hT]; field_simp
  have hyT : radialParabolic A T = q*T/4 := by
    unfold radialParabolic
    nlinarith
  refine ⟨T,hTpos,fun t ht => by nlinarith [ht.1],?_,?_,?_⟩
  · intro t ht
    unfold radialParabolic
    have : A*t ≤ A*T := mul_le_mul_of_nonneg_left ht.2 hA
    unfold radialParabolic at hyT
    have : 0 < q*T/4 := by positivity
    nlinarith
  · rw [hyT]
    have : 0 < q*T := by positivity
    nlinarith
  · unfold radialParabolic
    ring

def NonradialReferenceHit (a b c A Y P θ : ℝ) : Prop :=
  ∃ γ : ℝ → LCParameterState, γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 P ∧
    (∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t) ∧ (∀ t, LCAdmissible (γ t)) ∧
    (∀ t, (γ t).2.2.2.2.1 = (Y : ℂ)) ∧
    ∃ T > (0 : ℝ), (∀ t ∈ Set.Ioc 0 T, 0 < (γ t).2.1.re ∧ 0 < (γ t).2.1.im) ∧
      (γ T).2.1.im < Real.tan θ*(γ T).2.1.re ∧
      ((star (γ T).2.1)*(γ T).2.2.1).im = -P/2

def NonradialActualHit (a b c A Y P θ : ℝ) : Prop :=
  ∃ T > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
    ζ 0 ∈ Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 P) δ →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
    (∃ (p : LCParameters) (A' Y' B' k' P' : ℝ), ζ 0 = lcAugmentedLaunch p A' Y' B' k' P') →
    (∀ t ∈ Set.Icc 0 T, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re ∧ (ζ t).2.1 ≠ 0) ∧
    (∀ t ∈ Set.Ioc 0 T, 0 < lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1 ∧
      0 < lcAlignedImag (ζ t).2.1 (ζ t).2.2.2.2.1) ∧
    lcAlignedImag (ζ T).2.1 (ζ T).2.2.2.2.1 <
      Real.tan θ*lcAlignedReal (ζ T).2.1 (ζ T).2.2.2.2.1 ∧
    ((star (ζ T).2.1)*(ζ T).2.2.1).im < 0

theorem nonradial_hits_of_data (a b c A Y P θ h : ℝ) (x vx y vy : ℝ → ℝ)
    (hμ : a+b ≠ 0) (hY : 0 < Y) (hP : 0 < P)
    (hx : ∀ t, HasDerivAt x (vx t) t) (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (h/2*x t) t) (hvy : ∀ t, HasDerivAt vy (h/2*y t) t)
    (hx0 : x 0 = 0) (hy0 : y 0 = 1) (hvx0 : vx 0 = P/2) (hvy0 : vy 0 = -A/2)
    (hh : h = (A^2+P^2)/2-(a+b))
    {T : ℝ} (hT : 0 < T) (hxpos : ∀ t ∈ Set.Ioc 0 T, 0 < x t)
    (hypos : ∀ t ∈ Set.Icc 0 T, 0 < y t) (hhit : y T < Real.tan θ*x T)
    (hL : x T*vy T-y T*vx T = -P/2) :
    NonradialReferenceHit a b c A Y P θ ∧ NonradialActualHit a b c A Y P θ := by
  have hco := nonradialRef_coords a b c x vx y vy h Y
  have hin := nonradialRef_initial x vx y vy h Y a b c A P hx0 hy0 hvx0 hvy0 hh
  have hre : ∀ t, (nonradialRef a b c x vx y vy h Y t).2.1.re = x t ∧
      (nonradialRef a b c x vx y vy h Y t).2.1.im = y t := fun t => by
    simp [nonradialRef,nonradialState]
  refine ⟨⟨nonradialRef a b c x vx y vy h Y,hin,
    nonradialRef_hasDerivAt x vx y vy h Y a b c hx hy hvx hvy,
    nonradialRef_admissible x vx y vy h Y a b c hμ hY.ne',fun t => by
    simp [nonradialRef,nonradialState],T,hT,fun t ht => ?_,?_,?_⟩,?_⟩
  · rw [(hre t).1,(hre t).2]
    exact ⟨hxpos t ht,hypos t ⟨ht.1.le,ht.2⟩⟩
  · rw [(hre T).1,(hre T).2]
    exact hhit
  · have e : ((star (nonradialRef a b c x vx y vy h Y T).2.1)*
        (nonradialRef a b c x vx y vy h Y T).2.2.1).im =
        lcInnerAngular (nonradialRef a b c x vx y vy h Y T) := by
      simp [lcInnerAngular,Complex.mul_im]
      ring
    rw [e,(hco T).2.2.2]
    exact hL
  · obtain ⟨δ,hδ,hcore⟩ := nonradial_core_persistence a b c Y T θ h x vx y vy hμ hY hx hy hvx hvy
      hT (by rw [hvx0]; positivity) hxpos hypos hhit (by rw [hL]; linarith)
    refine ⟨T,hT,δ,hδ,?_⟩
    intro ζ hz hζ hlaunch
    obtain ⟨p,A',Y',B',k',P',hl⟩ := hlaunch
    rw [← hin] at hz
    exact hcore ζ hz hζ (by simp [hl,lcAugmentedLaunch,lcLaunchState])
      (by simp [hl,lcAugmentedLaunch,lcLaunchState])

theorem nonradialOscillator_hits (a b c A Y P θ : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hP : 0 < P)
    (hμ : 0 < a+b) (hE : (A^2+P^2)/2 < a+b) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi/2) :
    NonradialReferenceHit a b c A Y P θ ∧ NonradialActualHit a b c A Y P θ := by
  have hd : 0 < (a+b-(A^2+P^2)/2)/2 := by linarith
  set ω := Real.sqrt ((a+b-(A^2+P^2)/2)/2) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.mpr hd
  have hω2 : ω^2 = (a+b-(A^2+P^2)/2)/2 := Real.sq_sqrt hd.le
  have hEn : -(2*ω^2) = (A^2+P^2)/2-(a+b) := by rw [hω2]; ring
  obtain ⟨T,hT,hx,hy,hhit,hL⟩ := nonradialOscillator_hit_data A ω P θ hA hω0 hP hθ0 hθ1
  obtain ⟨h1,h2,h3,h4⟩ := nonradialOscillator_derivs A ω P hω0
  exact nonradial_hits_of_data a b c A Y P θ (-(2*ω^2)) _ _ _ _ hμ.ne' hY hP h1 h3 h2 h4
    (by simp [radialTransverse]) (by simp [radialOscillator])
    (by simp [radialTransverseVelocity]; ring) (by simp [radialOscillatorVelocity]; ring)
    hEn hT hx hy hhit hL

theorem nonradialParabolic_hits (a b c A Y P θ : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hP : 0 < P)
    (hμ : 0 < a+b) (hE : (A^2+P^2)/2 = a+b) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi/2) :
    NonradialReferenceHit a b c A Y P θ ∧ NonradialActualHit a b c A Y P θ := by
  obtain ⟨T,hT,hx,hy,hhit,hL⟩ := nonradialParabolic_hit_data A P θ hA hP hθ0 hθ1
  obtain ⟨h1,h2,h3,h4⟩ := nonradialParabolic_derivs A P
  exact nonradial_hits_of_data a b c A Y P θ 0 _ _ _ _ hμ.ne' hY hP h1 h3 h2 h4
    (by simp) (by simp [radialParabolic]) (by simp) (by simp)
    (by linarith) hT hx hy hhit hL

/-- The nonradial reference: the explicit zero-scale solution launched with
transverse parameter `P > 0` and nonpositive energy enters the open cone
`0 < arg Z < θ` at a time `T` while staying strictly in the first quadrant
on `(0,T]`; the inner angular momentum is `-P/2`. -/
theorem nonradial_reference_hit (a b c A Y P θ : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hP : 0 < P)
    (hμ : 0 < a+b) (hE : (A^2+P^2)/2 ≤ a+b) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi/2) :
    ∃ γ : ℝ → LCParameterState, γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 P ∧
      (∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t) ∧ (∀ t, LCAdmissible (γ t)) ∧
      (∀ t, (γ t).2.2.2.2.1 = (Y : ℂ)) ∧
      ∃ T > (0 : ℝ), (∀ t ∈ Set.Ioc 0 T, 0 < (γ t).2.1.re ∧ 0 < (γ t).2.1.im) ∧
        (γ T).2.1.im < Real.tan θ*(γ T).2.1.re ∧
        ((star (γ T).2.1)*(γ T).2.2.1).im = -P/2 := by
  rcases lt_or_eq_of_le hE with h | h
  · exact (nonradialOscillator_hits a b c A Y P θ hA hY hP hμ h hθ0 hθ1).1
  · exact (nonradialParabolic_hits a b c A Y P θ hA hY hP hμ h hθ0 hθ1).1

theorem nonradial_actual_hit (a b c A Y P θ : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hP : 0 < P)
    (hμ : 0 < a+b) (hE : (A^2+P^2)/2 ≤ a+b) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi/2) :
    ∃ T > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 P) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      (∃ (p : LCParameters) (A' Y' B' k' P' : ℝ), ζ 0 = lcAugmentedLaunch p A' Y' B' k' P') →
      (∀ t ∈ Set.Icc 0 T, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re ∧ (ζ t).2.1 ≠ 0) ∧
      (∀ t ∈ Set.Ioc 0 T, 0 < lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1 ∧
        0 < lcAlignedImag (ζ t).2.1 (ζ t).2.2.2.2.1) ∧
      lcAlignedImag (ζ T).2.1 (ζ T).2.2.2.2.1 <
        Real.tan θ*lcAlignedReal (ζ T).2.1 (ζ T).2.2.2.2.1 ∧
      ((star (ζ T).2.1)*(ζ T).2.2.1).im < 0 := by
  rcases lt_or_eq_of_le hE with h | h
  · exact (nonradialOscillator_hits a b c A Y P θ hA hY hP hμ h hθ0 hθ1).2
  · exact (nonradialParabolic_hits a b c A Y P θ hA hY hP hμ h hθ0 hθ1).2

/-! ### Physical quantities at the hitting time -/
theorem nr_alg_identities (p q r s N : ℝ) (hN0 : 0 < N) (hr : 0 < N + r) (hN : N^2 = r^2+s^2) :
    r*(p^2-q^2)+s*(2*p*q) = ((N+r)/2)*((p+q*s/(N+r))^2-(q-p*s/(N+r))^2) ∧
    (p^2+q^2)*(2*N) = ((p+q*s/(N+r))^2+(q-p*s/(N+r))^2)*(N+r) := by
  have hD : N+r ≠ 0 := hr.ne'
  constructor
  · field_simp
    linear_combination (-(p^2-q^2)) * hN
  · field_simp
    linear_combination (p^2+q^2) * hN

theorem nr_components (σ α : ℝ) (Z Y : ℂ) :
    (σ • Z^2).re = σ*(Z.re^2-Z.im^2) ∧ (σ • Z^2).im = σ*(2*Z.re*Z.im) ∧
    (Y+α•(σ • Z^2)).re = Y.re+α*(σ*(Z.re^2-Z.im^2)) ∧
    (Y+α•(σ • Z^2)).im = Y.im+α*(σ*(2*Z.re*Z.im)) ∧
    (star Y*Z^2).re = Y.re*(Z.re^2-Z.im^2)+Y.im*(2*Z.re*Z.im) ∧
    (star Y*Z^2).im = Y.re*(2*Z.re*Z.im)-Y.im*(Z.re^2-Z.im^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
  · simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      pow_two,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
    try ring

theorem nr_tan_facts : 0 < Real.tan (Real.pi/24) ∧ Real.tan (Real.pi/24)^2 < 1/3 ∧
    Real.tan (Real.pi/12) = 2*Real.tan (Real.pi/24)/(1-Real.tan (Real.pi/24)^2) := by
  have hp := Real.pi_pos
  have h0 : 0 < Real.tan (Real.pi/24) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith)
  refine ⟨h0,?_,?_⟩
  · have h6 : Real.tan (Real.pi/24) < Real.tan (Real.pi/6) :=
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.tan_pi_div_six] at h6
    have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : Real.tan (Real.pi/24) * Real.sqrt 3 < 1 := by
      have := (lt_div_iff₀ h3).mp h6
      simpa using this
    nlinarith [mul_pos h0 h3]
  · rw [← Real.tan_two_mul]
    congr 1
    ring

theorem nr_physical_algebra (σ α : ℝ) (Z Y : ℂ) (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1/4)
    (hY : 0 < Y.re) (hR : 0 < lcAlignedReal Z Y) (hI : 0 < lcAlignedImag Z Y)
    (hτ : lcAlignedImag Z Y < Real.tan (Real.pi/24)*lcAlignedReal Z Y) :
    cross (components (σ • Z^2)) (components (Y+α•(σ • Z^2))) < 0 ∧
    separationAngle (σ • Z^2) (Y+α•(σ • Z^2)) < Real.pi/3 ∧
    jacobiMagnitude α (σ • Z^2) (Y+α•(σ • Z^2)) ≤ angleEnvelope α (Real.pi/12) := by
  obtain ⟨hur,hui,hvr,hvi,hEr,hEi⟩ := nr_components σ α Z Y
  obtain ⟨hτ0,hτ2,hκ⟩ := nr_tan_facts
  have hN0 : 0 < ‖Y‖ := norm_pos_iff.mpr (by intro h; rw [h] at hY; simp at hY)
  have hD : 0 < ‖Y‖+Y.re := by linarith
  have hN : ‖Y‖^2 = Y.re^2+Y.im^2 := by nlinarith [Complex.sq_norm_sub_sq_re Y]
  obtain ⟨h1,h2⟩ := nr_alg_identities Z.re Z.im Y.re Y.im ‖Y‖ hN0 hD hN
  have hRd : lcAlignedReal Z Y = Z.re+Z.im*Y.im/(‖Y‖+Y.re) := rfl
  have hId : lcAlignedImag Z Y = Z.im-Z.re*Y.im/(‖Y‖+Y.re) := rfl
  set aR := lcAlignedReal Z Y with haR
  set aI := lcAlignedImag Z Y with haI
  set D := ‖Y‖+Y.re with hDdef
  have hEre : (star Y*Z^2).re = (D/2)*(aR^2-aI^2) := by
    rw [hEr,hRd,hId]; exact h1
  have hEim : (star Y*Z^2).im = D*aR*aI := lc_aligned_collinearity_factorization Z Y hY
  have hZn : (Z.re^2+Z.im^2)*(2*‖Y‖) = (aR^2+aI^2)*D := by
    rw [hRd,hId]; exact h2
  have hZ2 : ‖Z‖^2 = Z.re^2+Z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hU : ‖σ • Z^2‖ = σ*(Z.re^2+Z.im^2) := by
    rw [norm_smul,norm_pow,Real.norm_of_nonneg hσ.le,hZ2]
  have hU2 : ‖σ • Z^2‖^2 = (σ*(Z.re^2-Z.im^2))^2+(σ*(2*Z.re*Z.im))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hur,hui]; ring
  have hcross : cross (components (σ • Z^2)) (components (Y+α•(σ • Z^2))) =
      -(σ*(D*aR*aI)) := by
    rw [← hEim]
    simp only [cross,components]
    rw [hur,hui,hvr,hvi,hEi]
    ring
  have hdot : dot (components (σ • Z^2)) (components (Y+α•(σ • Z^2))) =
      σ*((D/2)*(aR^2-aI^2))+α*‖σ • Z^2‖^2 := by
    rw [← hEre,hU2]
    simp only [dot,components]
    rw [hur,hui,hvr,hvi,hEr]
    ring
  have hdiff : dot (components (σ • Z^2)) (components (Y+α•(σ • Z^2)))-α*‖σ • Z^2‖^2 =
      σ*((D/2)*(aR^2-aI^2)) := by rw [hdot]; ring
  have hsq : aI^2 < (Real.tan (Real.pi/24)*aR)^2 := by
    exact pow_lt_pow_left₀ hτ hI.le (by norm_num)
  have hsq3 : 3*aI^2 < aR^2 := by
    have : (Real.tan (Real.pi/24)*aR)^2 ≤ aR^2/3 := by
      rw [mul_pow]; nlinarith [sq_nonneg aR]
    linarith
  have hσD : 0 < σ*D := mul_pos hσ hD
  refine ⟨?_,?_,?_⟩
  · rw [hcross]
    have : 0 < σ*(D*aR*aI) := by positivity
    linarith
  · set u := σ • Z^2 with hu
    set v := Y+α•u with hv
    have hVle : ‖v‖ ≤ ‖Y‖+α*‖u‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hα0]
    have hUN : ‖u‖*‖Y‖ = σ*(aR^2+aI^2)*D/2 := by
      rw [hU]; linear_combination (σ/2)*hZn
    have hE2 : 2*(σ*((D/2)*(aR^2-aI^2))) = σ*D*(aR^2-aI^2) := by ring
    have hkey : ‖u‖*‖Y‖ < 2*(σ*((D/2)*(aR^2-aI^2))) := by
      rw [hUN,hE2]
      have : 0 < σ*D*(aR^2-3*aI^2) := mul_pos hσD (by linarith)
      linarith
    have hUV : ‖u‖*‖v‖ ≤ ‖u‖*‖Y‖+α*‖u‖^2 := by
      calc ‖u‖*‖v‖ ≤ ‖u‖*(‖Y‖+α*‖u‖) := mul_le_mul_of_nonneg_left hVle (norm_nonneg _)
        _ = _ := by ring
    have hnn : 0 ≤ α*‖u‖^2 := by positivity
    have hlt : ‖u‖*‖v‖ < 2*dot (components u) (components v) := by
      rw [hdot]; linarith
    have hb := dot_norm_bounds u v
    have hpos : 0 < ‖u‖*‖v‖ := by
      have hd : 0 < dot (components u) (components v) := by
        rw [hdot]
        have : 0 < σ*((D/2)*(aR^2-aI^2)) := by
          have : 0 < aR^2-aI^2 := by linarith [sq_nonneg aI]
          exact mul_pos hσ (mul_pos (half_pos hD) this)
        linarith
      linarith [hb.2]
    unfold separationAngle
    have hr : (1/2:ℝ) < dot (components u) (components v)/(‖u‖*‖v‖) :=
      (lt_div_iff₀ hpos).mpr (by linarith)
    have hr1 : dot (components u) (components v)/(‖u‖*‖v‖) ≤ 1 :=
      (div_le_one hpos).mpr hb.2
    have h12 : Real.arccos (1/2) = Real.pi/3 := by
      rw [← Real.cos_pi_div_three]
      exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
    rw [← h12]
    exact Real.arccos_lt_arccos (by norm_num) hr hr1
  · unfold jacobiMagnitude angleEnvelope
    rw [hcross,hdiff]
    apply Real.arctan_strictMono.monotone
    have hpi := Real.pi_pos
    have hc : 0 < Real.cos (Real.pi/12)-α :=
      envelope_denominator_pos hα1 ⟨by positivity,by linarith⟩
    have hcpos : 0 < Real.cos (Real.pi/12) := by linarith
    have hsin : 0 ≤ Real.sin (Real.pi/12) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hkd : 0 < aR^2-aI^2 := by linarith [sq_nonneg aI]
    set τ := Real.tan (Real.pi/24) with hτdef
    set κ := Real.tan (Real.pi/12) with hκdef
    have h1τ : 0 < 1-τ^2 := by linarith
    have hκ0 : 0 < κ := by rw [hκ]; positivity
    have hκ' : κ*(1-τ^2) = 2*τ := by rw [hκ]; field_simp
    have hsq' : aI^2 ≤ τ^2*aR^2 := by rw [← mul_pow]; exact hsq.le
    have s1 : κ*aI^2 ≤ κ*(τ^2*aR^2) := mul_le_mul_of_nonneg_left hsq' hκ0.le
    have s2 : κ*(1-τ^2)*aR^2 = 2*τ*aR^2 := by rw [hκ']
    have s3 : 2*aR*aI ≤ 2*τ*aR^2 := by
      have := mul_le_mul_of_nonneg_left hτ.le hR.le
      linarith
    have hmain : 2*aR*aI ≤ κ*(aR^2-aI^2) := by linarith
    calc -(-(σ*(D*aR*aI)))/(σ*(D/2*(aR^2-aI^2))) = 2*aR*aI/(aR^2-aI^2) := by
          field_simp
      _ ≤ κ := by rw [div_le_iff₀ hkd]; linarith
      _ = Real.sin (Real.pi/12)/Real.cos (Real.pi/12) := Real.tan_eq_sin_div_cos _
      _ ≤ Real.sin (Real.pi/12)/(Real.cos (Real.pi/12)-α) :=
          div_le_div_of_nonneg_left hsin hc (by linarith)

def lcPhysU (z : LCParameterState) : ℂ := z.1.2.2.2 • z.2.1^2

def lcPhysAlpha (z : LCParameterState) : ℝ := z.1.1/(z.1.1+z.1.2.1)

def lcPhysV (z : LCParameterState) : ℂ := z.2.2.2.2.1+lcPhysAlpha z • lcPhysU z

theorem isOpen_nr_nearest :
    IsOpen {z : LCParameterState | LCAdmissible z ∧ ‖lcPhysU z‖ < ‖lcPhysV z‖} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ha : ∀ᶠ w in 𝓝 z, LCAdmissible w := isOpen_lcAdmissible.mem_nhds hz.1
  have hab : z.1.1+z.1.2.1 ≠ 0 := hz.1.1
  have hα : ContinuousAt lcPhysAlpha z := by
    unfold lcPhysAlpha
    fun_prop (disch := exact hab)
  have hU : ContinuousAt lcPhysU z := by unfold lcPhysU; fun_prop
  have hV : ContinuousAt lcPhysV z := by
    unfold lcPhysV
    exact (show ContinuousAt (fun w : LCParameterState => w.2.2.2.2.1) z by fun_prop).add
      ((hα.smul hU))
  have hlt : ∀ᶠ w in 𝓝 z, ‖lcPhysU w‖ < ‖lcPhysV w‖ :=
    hU.norm.eventually_lt hV.norm hz.2
  exact ha.and hlt

theorem nonradial_data_exists (a b c A Y P : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hP : 0 < P)
    (hμ : 0 < a+b) (hE : (A^2+P^2)/2 ≤ a+b) :
    ∃ (h : ℝ) (x vx y vy : ℝ → ℝ) (T : ℝ),
      (∀ t, HasDerivAt x (vx t) t) ∧ (∀ t, HasDerivAt y (vy t) t) ∧
      (∀ t, HasDerivAt vx (h/2*x t) t) ∧ (∀ t, HasDerivAt vy (h/2*y t) t) ∧
      x 0 = 0 ∧ y 0 = 1 ∧ vx 0 = P/2 ∧ vy 0 = -A/2 ∧ h = (A^2+P^2)/2-(a+b) ∧
      0 < T ∧ (∀ t ∈ Set.Ioc 0 T, 0 < x t) ∧ (∀ t ∈ Set.Icc 0 T, 0 < y t) ∧
      y T < Real.tan (Real.pi/24)*x T ∧ x T*vy T-y T*vx T = -P/2 := by
  have hpi := Real.pi_pos
  have hθ0 : 0 < Real.pi/24 := by positivity
  have hθ1 : Real.pi/24 < Real.pi/2 := by linarith
  rcases lt_or_eq_of_le hE with hlt | heq
  · have hd : 0 < (a+b-(A^2+P^2)/2)/2 := by linarith
    set ω := Real.sqrt ((a+b-(A^2+P^2)/2)/2) with hω
    have hω0 : 0 < ω := Real.sqrt_pos.mpr hd
    have hω2 : ω^2 = (a+b-(A^2+P^2)/2)/2 := Real.sq_sqrt hd.le
    have hEn : -(2*ω^2) = (A^2+P^2)/2-(a+b) := by rw [hω2]; ring
    obtain ⟨T,hT,hx,hy,hhit,hL⟩ := nonradialOscillator_hit_data A ω P _ hA hω0 hP hθ0 hθ1
    obtain ⟨h1,h2,h3,h4⟩ := nonradialOscillator_derivs A ω P hω0
    exact ⟨-(2*ω^2),_,_,_,_,T,h1,h3,h2,h4,by simp [radialTransverse],
      by simp [radialOscillator],by simp [radialTransverseVelocity]; ring,
      by simp [radialOscillatorVelocity]; ring,hEn,hT,hx,hy,hhit,hL⟩
  · obtain ⟨T,hT,hx,hy,hhit,hL⟩ := nonradialParabolic_hit_data A P _ hA hP hθ0 hθ1
    obtain ⟨h1,h2,h3,h4⟩ := nonradialParabolic_derivs A P
    exact ⟨0,_,_,_,_,T,h1,h3,h2,h4,by simp,by simp [radialParabolic],by simp,by simp,
      by linarith,hT,hx,hy,hhit,hL⟩

/-- Physical form of the persistence theorem at the cone time (angle `π/24`). -/
theorem nonradial_actual_physical (a b c A Y P : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hP : 0 < P)
    (hμ : 0 < a+b) (hE : (A^2+P^2)/2 ≤ a+b) :
    ∃ T > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 P) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      (∃ (p : LCParameters) (A' Y' B' k' P' : ℝ), ζ 0 = lcAugmentedLaunch p A' Y' B' k' P') →
      0 ≤ (ζ 0).1.1/((ζ 0).1.1+(ζ 0).1.2.1) →
      (ζ 0).1.1/((ζ 0).1.1+(ζ 0).1.2.1) ≤ 1/4 →
      0 < (ζ 0).1.2.2.2 →
      (∀ t ∈ Set.Icc 0 T, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re ∧ (ζ t).2.1 ≠ 0) ∧
      (∀ t ∈ Set.Ioc 0 T, 0 < lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1 ∧
        0 < lcAlignedImag (ζ t).2.1 (ζ t).2.2.2.2.1) ∧
      lcAlignedImag (ζ T).2.1 (ζ T).2.2.2.2.1 <
        Real.tan (Real.pi/24)*lcAlignedReal (ζ T).2.1 (ζ T).2.2.2.2.1 ∧
      ‖lcPhysU (ζ T)‖ < ‖lcPhysV (ζ T)‖ ∧
      cross (components (lcPhysU (ζ T))) (components (lcPhysV (ζ T))) < 0 ∧
      separationAngle (lcPhysU (ζ T)) (lcPhysV (ζ T)) < Real.pi/3 ∧
      jacobiMagnitude (lcPhysAlpha (ζ T)) (lcPhysU (ζ T)) (lcPhysV (ζ T)) ≤
        angleEnvelope (lcPhysAlpha (ζ T)) (Real.pi/12) ∧
      ((star (ζ T).2.1)*(ζ T).2.2.1).im < 0 := by
  obtain ⟨h,x,vx,y,vy,T,hx,hy,hvx,hvy,hx0,hy0,hvx0,hvy0,hh,hT,hxpos,hypos,hhit,hL⟩ :=
    nonradial_data_exists a b c A Y P hA hY hP hμ hE
  obtain ⟨δ,hδ,hcore⟩ := nonradial_core_persistence a b c Y T (Real.pi/24) h x vx y vy hμ.ne' hY
    hx hy hvx hvy hT (by rw [hvx0]; positivity) hxpos hypos hhit (by rw [hL]; linarith)
  have hin := nonradialRef_initial x vx y vy h Y a b c A P hx0 hy0 hvx0 hvy0 hh
  have hγ := nonradialRef_hasDerivAt x vx y vy h Y a b c hx hy hvx hvy
  have ha := nonradialRef_admissible x vx y vy h Y a b c hμ.ne' hY.ne'
  obtain ⟨δ',hδ',hnear⟩ := lc_reference_all_solution_open_condition
    (nonradialRef a b c x vx y vy h Y) hT ha hγ isCompact_singleton (J := {T})
    (fun t ht => by rw [Set.mem_singleton_iff.mp ht]; exact ⟨hT.le,le_rfl⟩)
    isOpen_nr_nearest (fun t ht => ⟨ha t,by
      simp [lcPhysU,lcPhysV,lcPhysAlpha,nonradialRef,nonradialState,abs_of_pos hY]
      exact hY⟩)
  refine ⟨T,hT,min δ δ',lt_min hδ hδ',?_⟩
  intro ζ hz hζ hlaunch hα0 hα1 hσ
  have hz1 : ζ 0 ∈ Metric.ball (nonradialRef a b c x vx y vy h Y 0) δ := by
    rw [hin]; exact Metric.ball_subset_ball (min_le_left _ _) hz
  have hz2 : ζ 0 ∈ Metric.ball (nonradialRef a b c x vx y vy h Y 0) δ' := by
    rw [hin]; exact Metric.ball_subset_ball (min_le_right _ _) hz
  obtain ⟨p,A',Y',B',k',P',hl⟩ := hlaunch
  obtain ⟨c1,c2,c3,c4⟩ := hcore ζ hz1 hζ (by simp [hl,lcAugmentedLaunch,lcLaunchState])
    (by simp [hl,lcAugmentedLaunch,lcLaunchState])
  have hnear' := (hnear ζ hz2 hζ T rfl).2
  have hTmem : T ∈ Set.Icc 0 T := ⟨hT.le,le_rfl⟩
  have hpar := lc_augmented_parameters_constant ζ hζ T hTmem
  have hαT : lcPhysAlpha (ζ T) = (ζ 0).1.1/((ζ 0).1.1+(ζ 0).1.2.1) := by
    simp [lcPhysAlpha,hpar]
  have hσT : (ζ T).1.2.2.2 = (ζ 0).1.2.2.2 := by rw [hpar]
  have hI := c2 T ⟨hT,le_rfl⟩
  have halg := nr_physical_algebra (ζ T).1.2.2.2 (lcPhysAlpha (ζ T)) (ζ T).2.1
    (ζ T).2.2.2.2.1 (by rw [hσT]; exact hσ) (by rw [hαT]; exact hα0)
    (by rw [hαT]; exact hα1) (c1 T hTmem).2.1 hI.1 hI.2 c3
  exact ⟨c1,c2,c3,hnear',halg.1,halg.2.1,halg.2.2,c4⟩

end ACS4
