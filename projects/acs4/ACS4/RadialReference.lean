import ACS4.LCLaunch
import ACS4.Events
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace ACS4

def radialOscillator (A k t : ℝ) : ℝ :=
  Real.cos (k*t)-A/(2*k)*Real.sin (k*t)

def radialOscillatorVelocity (A k t : ℝ) : ℝ :=
  -k*Real.sin (k*t)-A/2*Real.cos (k*t)

theorem radialOscillator_hasDerivAt (A k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (radialOscillator A k) (radialOscillatorVelocity A k t) t := by
  have hd : HasDerivAt (fun s : ℝ => k*s) k t := by simpa using (hasDerivAt_id t).const_mul k
  have h := hd.cos.sub (hd.sin.const_mul (A/(2*k)))
  convert h using 1
  · rfl
  · dsimp [radialOscillatorVelocity]
    field_simp

theorem radialOscillatorVelocity_hasDerivAt (A k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (radialOscillatorVelocity A k) (-(k^2)*radialOscillator A k t) t := by
  have hd : HasDerivAt (fun s : ℝ => k*s) k t := by simpa using (hasDerivAt_id t).const_mul k
  have h := (hd.sin.const_mul (-k)).sub (hd.cos.const_mul (A/2))
  convert h using 1
  · rfl
  · dsimp [radialOscillator]
    field_simp
    ring

theorem radialOscillator_velocity_neg {A k t : ℝ} (hA : 0 ≤ A) (hk : 0 < k)
    (ht : 0 < t) (hT : t ≤ Real.pi/(2*k)) : radialOscillatorVelocity A k t < 0 := by
  have harg : k*t ≤ Real.pi/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*k)).mp hT
    nlinarith
  have harg0 : 0 < k*t := mul_pos hk ht
  have hs := Real.sin_pos_of_pos_of_lt_pi harg0 (lt_of_le_of_lt harg (by linarith [Real.pi_pos]))
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) harg
  dsimp [radialOscillatorVelocity]
  have hprod : 0 < k*Real.sin (k*t) := mul_pos hk hs
  have hprod' : 0 ≤ A/2*Real.cos (k*t) := mul_nonneg (by positivity) hc
  linarith

/-- The inward radial negative-energy reference reaches a regularized
collision at finite positive time with strictly negative crossing velocity. -/
theorem radialOscillator_collision {A k : ℝ} (hA : 0 ≤ A) (hk : 0 < k) :
    ∃ t, 0 < t ∧ t ≤ Real.pi/(2*k) ∧ radialOscillator A k t = 0 ∧
      radialOscillatorVelocity A k t < 0 := by
  have hT : 0 < Real.pi/(2*k) := div_pos Real.pi_pos (by positivity)
  have hc : Continuous (radialOscillator A k) := by unfold radialOscillator; fun_prop
  have hzero : radialOscillator A k 0 = 1 := by simp [radialOscillator]
  have hend : radialOscillator A k (Real.pi/(2*k)) = -A/(2*k) := by
    have heq : k*(Real.pi/(2*k)) = Real.pi/2 := by field_simp
    simp [radialOscillator,heq]
    ring
  have hbounds : (0 : ℝ) ∈ Set.Icc (radialOscillator A k (Real.pi/(2*k)))
      (radialOscillator A k 0) := by
    rw [hzero,hend]
    constructor
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (by positivity)
    · norm_num
  obtain ⟨t,ht,hval⟩ := intermediate_value_Icc' hT.le hc.continuousOn hbounds
  have htpos : 0 < t := by
    have hne : t ≠ 0 := by intro he; subst t; rw [hzero] at hval; norm_num at hval
    exact lt_of_le_of_ne ht.1 (Ne.symm hne)
  exact ⟨t,htpos,ht.2,hval,radialOscillator_velocity_neg hA hk htpos ht.2⟩

def radialKeplerState (ζ v : ℝ → ℝ) (h Y t : ℝ) : LCState :=
  ((ζ t : ℂ)*Complex.I,(v t : ℂ)*Complex.I,h,(Y : ℂ),0)

theorem radialKeplerState_hasDerivAt (ζ v : ℝ → ℝ) (h Y a b c t : ℝ)
    (hζ : HasDerivAt ζ (v t) t) (hv : HasDerivAt v (h/2*ζ t) t) :
    HasDerivAt (radialKeplerState ζ v h Y)
      (lcThreeBodyField a b c 0 (radialKeplerState ζ v h Y t)) t := by
  have hZ := hζ.ofReal_comp.mul_const Complex.I
  have hW := hv.ofReal_comp.mul_const Complex.I
  have hwval : ((h/2*ζ t : ℝ) : ℂ)*Complex.I =
      (h/2) • ((ζ t : ℂ)*Complex.I) := by
    simp [Complex.real_smul]
    ring
  rw [hwval] at hW
  rw [lc_zero_scale_field]
  convert hZ.prodMk (hW.prodMk ((hasDerivAt_const t h).prodMk
      ((hasDerivAt_const t (Y : ℂ)).prodMk (hasDerivAt_const t (0 : ℂ))))) using 1
  · rfl
  · simp [radialKeplerState]

theorem radialOscillator_reference_ode (A k Y a b c t : ℝ) (hk : 0 < k) :
    HasDerivAt (radialKeplerState (radialOscillator A k) (radialOscillatorVelocity A k) (-(2*k^2)) Y)
      (lcThreeBodyField a b c 0
        (radialKeplerState (radialOscillator A k) (radialOscillatorVelocity A k) (-(2*k^2)) Y t)) t := by
  apply radialKeplerState_hasDerivAt
  · exact radialOscillator_hasDerivAt A k t hk.ne'
  · convert radialOscillatorVelocity_hasDerivAt A k t hk.ne' using 1; ring

theorem radialOscillator_reference_initial (A k Y μ : ℝ) (hμ : μ = A^2/2+2*k^2) :
    radialKeplerState (radialOscillator A k) (radialOscillatorVelocity A k) (-(2*k^2)) Y 0 =
      lcLaunchState μ A Y 0 0 0 := by
  simp [radialKeplerState,radialOscillator,radialOscillatorVelocity,lcLaunchState,hμ]

def radialParabolic (A t : ℝ) : ℝ := 1-A/2*t

theorem radialParabolic_hasDerivAt (A t : ℝ) :
    HasDerivAt (radialParabolic A) (-A/2) t := by
  convert ((hasDerivAt_id t).const_mul (A/2)).const_sub 1 using 1
  · rfl
  · ring

theorem radialParabolic_reference_ode (A Y a b c t : ℝ) :
    HasDerivAt (radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y)
      (lcThreeBodyField a b c 0
        (radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t)) t := by
  apply radialKeplerState_hasDerivAt
  · exact radialParabolic_hasDerivAt A t
  · simpa using hasDerivAt_const t (-A/2)

theorem radialParabolic_collision {A : ℝ} (hA : 0 < A) :
    0 < 2/A ∧ radialParabolic A (2/A) = 0 ∧ -A/2 < 0 := by
  refine ⟨by positivity,?_,by linarith⟩
  unfold radialParabolic
  field_simp
  ring

theorem radialParabolic_reference_initial (A Y μ : ℝ) (hμ : μ = A^2/2) :
    radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y 0 =
      lcLaunchState μ A Y 0 0 0 := by
  simp [radialKeplerState,radialParabolic,lcLaunchState,hμ]
  ring

theorem radial_reference_admissible (ζ v : ℝ → ℝ) (h Y a b c t : ℝ)
    (hμ : a+b ≠ 0) (hY : Y ≠ 0) :
    LCAdmissible ((a,b,c,0),radialKeplerState ζ v h Y t) := by
  simpa [LCAdmissible,radialKeplerState] using And.intro hμ hY

theorem radialOscillator_first_collision {A k : ℝ} (hA : 0 ≤ A) (hk : 0 < k) :
    ∃ T > (0 : ℝ), radialOscillator A k T = 0 ∧
      radialOscillatorVelocity A k T < 0 ∧
      ∀ s ∈ Set.Ico 0 T, 0 < radialOscillator A k s := by
  obtain ⟨T,hT,hTb,hzero,hvel⟩ := radialOscillator_collision hA hk
  have hc : Continuous (radialOscillator A k) := by unfold radialOscillator; fun_prop
  have ha : StrictAntiOn (radialOscillator A k) (Set.Icc 0 (Real.pi/(2*k))) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro s hs
    rw [interior_Icc] at hs
    rw [(radialOscillator_hasDerivAt A k s hk.ne').deriv]
    exact radialOscillator_velocity_neg hA hk hs.1 hs.2.le
  refine ⟨T,hT,hzero,hvel,?_⟩
  intro s hs
  have hh := ha ⟨hs.1,hs.2.le.trans hTb⟩ ⟨hT.le,hTb⟩ hs.2
  simpa only [hzero] using hh

/-- All inward nonpositive-energy radial launches have a first regularized
binary collision at finite time, with strictly negative crossing velocity. -/
theorem radial_reference_first_collision {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A)
    (henergy : A^2/2 ≤ μ) :
    ∃ ζ v : ℝ → ℝ, ζ 0 = 1 ∧ v 0 = -A/2 ∧
      (∀ t, HasDerivAt ζ (v t) t ∧ HasDerivAt v (((A^2/2-μ)/2)*ζ t) t) ∧
      ∃ T > (0 : ℝ), ζ T = 0 ∧ v T < 0 ∧ ∀ s ∈ Set.Ico 0 T, 0 < ζ s := by
  by_cases he : μ = A^2/2
  · have hAp : 0 < A := by nlinarith [sq_nonneg A]
    refine ⟨radialParabolic A,fun _ => -A/2,by simp [radialParabolic],rfl,?_,?_⟩
    · intro t
      refine ⟨radialParabolic_hasDerivAt A t,?_⟩
      simpa only [he,sub_self,zero_div,zero_mul] using hasDerivAt_const t (-A/2)
    · obtain ⟨hT,hzero,hvel⟩ := radialParabolic_collision hAp
      refine ⟨2/A,hT,hzero,hvel,?_⟩
      intro s hs
      have hh := (lt_div_iff₀ hAp).mp hs.2
      dsimp [radialParabolic]
      nlinarith
  · have hepos : 0 < (μ-A^2/2)/2 := by
      have hh : A^2/2 < μ := lt_of_le_of_ne henergy (Ne.symm he)
      linarith
    let k := Real.sqrt ((μ-A^2/2)/2)
    have hk : 0 < k := Real.sqrt_pos.2 hepos
    have hksq : k^2 = (μ-A^2/2)/2 := Real.sq_sqrt hepos.le
    have hcoeff : (A^2/2-μ)/2 = -(k^2) := by nlinarith
    refine ⟨radialOscillator A k,radialOscillatorVelocity A k,
      by simp [radialOscillator],?_,?_,radialOscillator_first_collision hA hk⟩
    · simp [radialOscillatorVelocity]
      ring
    · intro t
      refine ⟨radialOscillator_hasDerivAt A k t hk.ne',?_⟩
      rw [hcoeff]
      exact radialOscillatorVelocity_hasDerivAt A k t hk.ne'

/-- A complete admissible zero-scale LC reference for every inward radial
launch of nonpositive energy, with its first binary collision identified. -/
theorem lc_radial_reference_first_collision (a b c A Y : ℝ)
    (hμ : 0 < a+b) (hA : 0 ≤ A) (henergy : A^2/2 ≤ a+b) (hY : Y ≠ 0) :
    ∃ s : ℝ → LCState, ∃ T > (0 : ℝ),
      s 0 = lcLaunchState (a+b) A Y 0 0 0 ∧
      (∀ t, HasDerivAt s (lcThreeBodyField a b c 0 (s t)) t ∧
        LCAdmissible ((a,b,c,0),s t)) ∧
      (s T).1 = 0 ∧ (s T).2.1.im < 0 ∧
      (∀ t, (s t).1.re = 0 ∧ (s t).2.1.re = 0) ∧ ∀ t ∈ Set.Ico 0 T, 0 < (s t).1.im := by
  obtain ⟨ζ,v,hζ₀,hv₀,hode,T,hT,hζT,hvT,hbefore⟩ :=
    radial_reference_first_collision hμ hA henergy
  refine ⟨radialKeplerState ζ v (A^2/2-(a+b)) Y,T,hT,?_,?_,?_,?_,?_,?_⟩
  · simp [radialKeplerState,lcLaunchState,hζ₀,hv₀]
    ring
  · intro t
    exact ⟨radialKeplerState_hasDerivAt ζ v _ Y a b c t (hode t).1 (hode t).2,
      radial_reference_admissible ζ v _ Y a b c t hμ.ne' hY⟩
  · simp [radialKeplerState,hζT]
  · simpa [radialKeplerState] using hvT
  · intro t
    simp [radialKeplerState]
  · intro t ht
    simpa [radialKeplerState] using hbefore t ht

def radialTransverse (k t : ℝ) : ℝ := Real.sin (k*t)/(2*k)
def radialTransverseVelocity (k t : ℝ) : ℝ := Real.cos (k*t)/2

theorem radialTransverse_equations (k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (radialTransverse k) (radialTransverseVelocity k t) t ∧
    HasDerivAt (radialTransverseVelocity k) (-(k^2)*radialTransverse k t) t := by
  have hd : HasDerivAt (fun s : ℝ => k*s) k t := by simpa using (hasDerivAt_id t).const_mul k
  constructor
  · convert hd.sin.div_const (2*k) using 1
    · rfl
    · dsimp [radialTransverseVelocity]
      field_simp
  · convert hd.cos.div_const 2 using 1
    · rfl
    · dsimp [radialTransverse]
      field_simp

theorem radialTransverse_initial (k : ℝ) :
    radialTransverse k 0 = 0 ∧ radialTransverseVelocity k 0 = 1/2 := by
  simp [radialTransverse,radialTransverseVelocity]

theorem radialTransverse_pos {k t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hupper : t < Real.pi/k) : 0 < radialTransverse k t := by
  apply div_pos _ (by positivity)
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hk ht)
  have hh := (lt_div_iff₀ hk).mp hupper
  simpa only [mul_comm] using hh

/-- Positivity persists beyond every reference collision in the first
quarter-period, so it holds on a full regularized collision collar. -/
theorem radialTransverse_positive_collar {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hbound : T ≤ Real.pi/(2*k)) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioc 0 (T+δ), 0 < radialTransverse k t := by
  have hhalf : Real.pi/(2*k) < Real.pi/k := by
    have hp : 0 < Real.pi/k := div_pos Real.pi_pos hk
    have heq : Real.pi/(2*k) = (Real.pi/k)/2 := by ring
    rw [heq]
    linarith
  let δ := (Real.pi/k-T)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ,hδ,?_⟩
  intro t ht
  apply radialTransverse_pos hk ht.1
  dsimp [δ] at ht
  linarith [ht.2]

def lcInnerVariation (d e : ℂ) : LCParameterState := (0,(d,e,0,0,0))

/-- The full augmented field acts on a pure inner variation by the Kepler
linear equation at zero scale and zero exterior momentum. -/
theorem lc_zero_scale_inner_variation (a b c h : ℝ) (Z W Y d e : ℂ)
    (hμ : a+b ≠ 0) (hY : Y ≠ 0) :
    (fderiv ℝ lcAugmentedField ((a,b,c,0),(Z,W,h,Y,0))) (lcInnerVariation d e) =
      lcInnerVariation e ((h/2) • d) := by
  let q : ℝ → LCParameterState := fun P => ((a,b,c,0),(Z+P • d,W+P • e,h,Y,0))
  have hZ : HasDerivAt (fun P : ℝ => Z+P • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add Z
  have hW : HasDerivAt (fun P : ℝ => W+P • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add W
  have hq : HasDerivAt q (lcInnerVariation d e) 0 :=
    (hasDerivAt_const (0 : ℝ) (a,b,c,(0 : ℝ))).prodMk
      (hZ.prodMk (hW.prodMk ((hasDerivAt_const (0 : ℝ) h).prodMk
        ((hasDerivAt_const (0 : ℝ) Y).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))))))
  have hadm : LCAdmissible (q 0) := by simp [q,LCAdmissible,hμ,hY]
  have hf := ((contDiffAt_lcAugmentedField hadm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hexp : HasDerivAt (fun P => lcAugmentedField (q P))
      (lcInnerVariation e ((h/2) • d)) 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) (0 : LCParameters)).prodMk
      (hW.prodMk ((hZ.const_smul (h/2)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))))))
    convert hh using 1
    · funext P
      simp [q,lcAugmentedField,lcParameterizedField,lc_zero_scale_field]
    · rfl
  simpa only [q,zero_smul,add_zero] using hf.unique hexp

theorem lc_inner_variation_equation (a b c h t : ℝ) (Z W d e : ℝ → ℂ) (Y : ℂ)
    (hμ : a+b ≠ 0) (hY : Y ≠ 0)
    (hd : HasDerivAt d (e t) t) (he : HasDerivAt e ((h/2) • d t) t) :
    HasDerivAt (fun s => lcInnerVariation (d s) (e s))
      ((fderiv ℝ lcAugmentedField ((a,b,c,0),(Z t,W t,h,Y,0)))
        (lcInnerVariation (d t) (e t))) t := by
  rw [lc_zero_scale_inner_variation a b c h (Z t) (W t) Y (d t) (e t) hμ hY]
  exact (hasDerivAt_const t (0 : LCParameters)).prodMk
    (hd.prodMk (he.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hasDerivAt_const t (0 : ℂ)).prodMk (hasDerivAt_const t (0 : ℂ))))))

theorem radialTransverse_full_variation (a b c A k Y t : ℝ)
    (hμ : a+b ≠ 0) (hk : 0 < k) (hY : Y ≠ 0) :
    HasDerivAt (fun s => lcInnerVariation (radialTransverse k s) (radialTransverseVelocity k s))
      ((fderiv ℝ lcAugmentedField
        ((a,b,c,0),radialKeplerState (radialOscillator A k) (radialOscillatorVelocity A k)
          (-(2*k^2)) Y t))
        (lcInnerVariation (radialTransverse k t) (radialTransverseVelocity k t))) t := by
  have hd := radialTransverse_equations k t hk.ne'
  have he : HasDerivAt (fun s => (radialTransverseVelocity k s : ℂ))
      ((-(2*k^2)/2 : ℝ) • (radialTransverse k t : ℂ)) t := by
    convert hd.2.ofReal_comp using 1
    simp [Complex.real_smul]
    ring
  exact lc_inner_variation_equation a b c (-(2*k^2)) t
    (fun s => (radialOscillator A k s : ℂ)*Complex.I)
    (fun s => (radialOscillatorVelocity A k s : ℂ)*Complex.I) _ _ (Y : ℂ)
    hμ (by exact_mod_cast hY) hd.1.ofReal_comp he

theorem radialParabolic_full_variation (a b c A Y t : ℝ)
    (hμ : a+b ≠ 0) (hY : Y ≠ 0) :
    HasDerivAt (fun s : ℝ => lcInnerVariation (s/2 : ℝ) (1/2))
      ((fderiv ℝ lcAugmentedField
        ((a,b,c,0),radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t))
        (lcInnerVariation (t/2 : ℝ) (1/2))) t := by
  have hd : HasDerivAt (fun s : ℝ => ((s/2 : ℝ) : ℂ)) (1/2 : ℂ) t := by
    simpa using ((hasDerivAt_id t).div_const 2).ofReal_comp
  have he : HasDerivAt (fun _ : ℝ => (1/2 : ℂ)) ((0/2 : ℝ) • ((t/2 : ℝ) : ℂ)) t := by
    simpa using hasDerivAt_const t (1/2 : ℂ)
  exact lc_inner_variation_equation a b c 0 t
    (fun s => (radialParabolic A s : ℂ)*Complex.I)
    (fun _ => ((-A/2 : ℝ) : ℂ)*Complex.I) _ _ (Y : ℂ)
    hμ (by exact_mod_cast hY) hd he

theorem radialTransverse_variation_initial (k : ℝ) :
    lcInnerVariation (radialTransverse k 0) (radialTransverseVelocity k 0) =
      (0,lcLaunchDerivative 0 0) := by
  simp [radialTransverse,radialTransverseVelocity,lcInnerVariation,lcLaunchDerivative]

theorem radialTransverse_response_unique (a b c A k Y : ℝ)
    (hμ : a+b ≠ 0) (hk : 0 < k) (hY : Y ≠ 0)
    (V : ℝ → LCParameterState) {T : ℝ} (hV : ContinuousOn V (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt V
      ((fderiv ℝ lcAugmentedField
        ((a,b,c,0),radialKeplerState (radialOscillator A k) (radialOscillatorVelocity A k)
          (-(2*k^2)) Y t)) (V t)) t)
    (hinit : V 0 = (0,lcLaunchDerivative 0 0)) :
    Set.EqOn V (fun t => lcInnerVariation (radialTransverse k t) (radialTransverseVelocity k t))
      (Set.Icc 0 T) := by
  apply lc_variational_unique
    (fun t => ((a,b,c,0),radialKeplerState (radialOscillator A k)
      (radialOscillatorVelocity A k) (-(2*k^2)) Y t)) V _
  · intro t ht
    exact ((hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialOscillator_reference_ode A k Y a b c t hk)).continuousAt.continuousWithinAt
  · intro t ht
    exact radial_reference_admissible _ _ _ Y a b c t hμ hY
  · exact hV
  · intro t ht
    exact (radialTransverse_full_variation a b c A k Y t hμ hk hY).continuousAt.continuousWithinAt
  · exact hd
  · intro t ht
    exact radialTransverse_full_variation a b c A k Y t hμ hk hY
  · rw [hinit,radialTransverse_variation_initial]

theorem radialParabolic_response_unique (a b c A Y : ℝ)
    (hμ : a+b ≠ 0) (hY : Y ≠ 0)
    (V : ℝ → LCParameterState) {T : ℝ} (hV : ContinuousOn V (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt V
      ((fderiv ℝ lcAugmentedField
        ((a,b,c,0),radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t)) (V t)) t)
    (hinit : V 0 = (0,lcLaunchDerivative 0 0)) :
    Set.EqOn V (fun t => lcInnerVariation (t/2 : ℝ) (1/2)) (Set.Icc 0 T) := by
  apply lc_variational_unique
    (fun t => ((a,b,c,0),radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t)) V _
  · intro t ht
    exact ((hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialParabolic_reference_ode A Y a b c t)).continuousAt.continuousWithinAt
  · intro t ht
    exact radial_reference_admissible _ _ _ Y a b c t hμ hY
  · exact hV
  · intro t ht
    exact (radialParabolic_full_variation a b c A Y t hμ hY).continuousAt.continuousWithinAt
  · exact hd
  · intro t ht
    exact radialParabolic_full_variation a b c A Y t hμ hY
  · simp [hinit,lcInnerVariation,lcLaunchDerivative]

/-- A compact admissible reference curve has one closed tube on which both
the vector field and its derivative are bounded. The radius is uniform in
time and includes variations of masses and regularization scale. -/
theorem lc_compact_reference_tube (γ : ℝ → LCParameterState) {a b : ℝ}
    (hc : ContinuousOn γ (Set.Icc a b))
    (ha : ∀ t ∈ Set.Icc a b, LCAdmissible (γ t)) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc a b, ∀ z ∈ Metric.closedBall (γ t) r,
        LCAdmissible z ∧ ‖lcAugmentedField z‖ ≤ B ∧
          ‖fderiv ℝ lcAugmentedField z‖ ≤ L := by
  have hcompact : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨r,hr,htube⟩ := hcompact.exists_cthickening_subset_open isOpen_lcAdmissible
    (by rintro z ⟨t,ht,rfl⟩; exact ha t ht)
  have hct := hcompact.cthickening (r := r)
  have hF : ContinuousOn lcAugmentedField (Metric.cthickening r (γ '' Set.Icc a b)) := by
    intro z hz
    exact (contDiffAt_lcAugmentedField (htube hz)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fderiv ℝ lcAugmentedField)
      (Metric.cthickening r (γ '' Set.Icc a b)) := by
    intro z hz
    exact ((contDiffAt_lcAugmentedField (htube hz)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B,hB⟩ := hct.exists_bound_of_continuousOn hF
  obtain ⟨L,hL⟩ := hct.exists_bound_of_continuousOn hD
  refine ⟨r,hr,max B 0,le_max_right _ _,max L 0,le_max_right _ _,?_⟩
  intro t ht z hz
  have hz' := Metric.closedBall_subset_cthickening (Set.mem_image_of_mem γ ht) r hz
  exact ⟨htube hz',(hB z hz').trans (le_max_left _ _),(hL z hz').trans (le_max_left _ _)⟩

open scoped NNReal in
/-- The local existence bounds can be chosen uniformly along a compact
admissible reference curve, including at a regularized binary collision. -/
theorem lc_compact_reference_picard (γ : ℝ → LCParameterState) {a b : ℝ}
    (hc : ContinuousOn γ (Set.Icc a b))
    (ha : ∀ t ∈ Set.Icc a b, LCAdmissible (γ t)) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ R r B L : ℝ≥0, 0 < r ∧
      ∀ t ∈ Set.Icc a b, IsPicardLindelof (fun _ => lcAugmentedField)
        (⟨0, by constructor <;> linarith⟩ : Set.Icc (-ε) ε) (γ t) R r B L := by
  obtain ⟨R,hR,B,hB,L,hL,hbounds⟩ := lc_compact_reference_tube γ hc ha
  let ε := R / (2*(B+1))
  have hε : 0 < ε := div_pos hR (by positivity)
  refine ⟨ε,hε,⟨R,hR.le⟩,⟨R/2,by positivity⟩,⟨B,hB⟩,⟨L,hL⟩,?_,?_⟩
  · exact_mod_cast (half_pos hR)
  intro t ht
  constructor
  · intro s hs
    apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    · intro z hz
      exact (contDiffAt_lcAugmentedField (hbounds t ht z hz).1).differentiableAt (by simp)
    · intro z hz
      exact_mod_cast (hbounds t ht z hz).2.2
    · exact convex_closedBall (γ t) R
  · intro z hz
    exact continuousOn_const
  · intro s hs z hz
    exact (hbounds t ht z hz).2.1
  · change B * max (ε-0) (0-(-ε)) ≤ R-R/2
    simp only [sub_zero,sub_neg_eq_add,zero_add,max_self]
    have hmul : (B+1)*ε = R/2 := by dsimp [ε]; field_simp
    nlinarith

open scoped NNReal in
/-- Actual local flows with common positive time and data radii at every
point of a compact admissible reference curve. The derivative is an ordinary
derivative even at the endpoints of the smaller closed time interval. -/
theorem lc_compact_reference_flows (γ : ℝ → LCParameterState) {a b : ℝ}
    (hc : ContinuousOn γ (Set.Icc a b))
    (ha : ∀ t ∈ Set.Icc a b, LCAdmissible (γ t)) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t ∈ Set.Icc a b,
      ∃ Φ : LCParameterState → ℝ → LCParameterState, ∃ L : ℝ≥0,
        (∀ z ∈ Metric.closedBall (γ t) r, Φ z 0 = z ∧
          ∀ s ∈ Set.Icc (-ε) ε, HasDerivAt (Φ z) (lcAugmentedField (Φ z s)) s) ∧
        (∀ s ∈ Set.Icc (-ε) ε,
          LipschitzOnWith L (fun z => Φ z s) (Metric.closedBall (γ t) r)) ∧
        ContinuousOn (Function.uncurry Φ) (Metric.closedBall (γ t) r ×ˢ Set.Icc (-ε) ε) := by
  obtain ⟨ε,hε,R,r,B,K,hr,hpl⟩ := lc_compact_reference_picard γ hc ha
  refine ⟨r,by exact_mod_cast hr,ε/2,by positivity,?_⟩
  intro t ht
  obtain ⟨Φ,hΦ,L,hLip⟩ := (hpl t ht).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hsub : Set.Icc (-(ε/2)) (ε/2) ⊆ Set.Icc (-ε) ε := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2]
  have hcont : ContinuousOn (Function.uncurry Φ)
      (Metric.closedBall (γ t) (r : ℝ) ×ˢ Set.Icc (-ε) ε) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L _ hLip
    exact fun z hz => HasDerivWithinAt.continuousOn (hΦ z hz).2
  refine ⟨Φ,L,?_,fun s hs => hLip s (hsub hs),hcont.mono (Set.prod_mono (Set.Subset.refl _) hsub)⟩
  intro z hz
  refine ⟨(hΦ z hz).1,?_⟩
  intro s hs
  exact ((hΦ z hz).2 s (hsub hs)).hasDerivAt
    (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))

/-- Successive endpoint maps of local flow segments. -/
def lcEndpointIterate (f : ℕ → LCParameterState → LCParameterState) :
    ℕ → LCParameterState → LCParameterState
  | 0 => id
  | k+1 => fun z => f k (lcEndpointIterate f k z)

/-- A finite chain of continuous local endpoint maps admits one neighborhood
of the original datum that stays in every prescribed intermediate ball.
The neighborhood may shrink with the number of segments. -/
theorem lc_endpoint_chain_control_radii (f : ℕ → LCParameterState → LCParameterState)
    (c : ℕ → LCParameterState) (n : ℕ) (r : ℕ → ℝ) (hr : ∀ k ≤ n, 0 < r k)
    (hf : ∀ k < n, ContinuousAt (f k) (c k))
    (hmap : ∀ k < n, f k (c k) = c (k+1)) :
    ∀ᶠ z in nhds (c 0), ∀ k : Fin (n+1),
      lcEndpointIterate f k z ∈ Metric.ball (c k) (r k) := by
  have hchain : ∀ k ≤ n, ContinuousAt (lcEndpointIterate f k) (c 0) ∧
      lcEndpointIterate f k (c 0) = c k := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨continuousAt_id,rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hcont,heq⟩ := ih (by omega)
      constructor
      · exact (heq ▸ hf k (by omega)).comp hcont
      · change f k (lcEndpointIterate f k (c 0)) = c (k+1)
        rw [heq,hmap k (by omega)]
  apply Filter.eventually_all.mpr
  intro k
  obtain ⟨hcont,heq⟩ := hchain k (by omega)
  apply hcont
  rw [heq]
  exact Metric.ball_mem_nhds _ (hr k (by omega))

theorem lc_endpoint_chain_control (f : ℕ → LCParameterState → LCParameterState)
    (c : ℕ → LCParameterState) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ k < n, ContinuousAt (f k) (c k))
    (hmap : ∀ k < n, f k (c k) = c (k+1)) :
    ∀ᶠ z in nhds (c 0), ∀ k : Fin (n+1),
      lcEndpointIterate f k z ∈ Metric.ball (c k) r :=
  lc_endpoint_chain_control_radii f c n (fun _ => r) (fun _ _ => hr) hf hmap

/-- Uniqueness identifies a restarted solution with the time translate of
the reference solution throughout its local interval. -/
theorem lc_local_flow_tracks_reference (γ η : ℝ → LCParameterState) (t₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt η (lcAugmentedField (η s)) s)
    (hinit : η 0 = γ t₀) :
    Set.EqOn η (fun s => γ (t₀+s)) (Set.Ioo (-ε) ε) := by
  have hshift : ∀ s, HasDerivAt (fun s => γ (t₀+s))
      (lcAugmentedField (γ (t₀+s))) s := by
    intro s
    have hd : HasDerivAt (fun u : ℝ => t₀+u) 1 s :=
      (hasDerivAt_id s).const_add t₀
    convert (hγ (t₀+s)).scomp s hd using 1
    all_goals simp only [Function.comp_def,one_smul]
  have heq := lc_augmented_solution_unique_on_interval (fun s => γ (t₀+s)) η
    (t₀ := 0) ⟨by linarith,hε⟩ (fun s _ => ha (t₀+s))
    (fun s _ => hshift s) hη (by simpa using hinit.symm)
  exact heq.symm

open scoped NNReal in
/-- Endpoint control for actual local LC flows along a prescribed finite
time subdivision. Matching with the reference at the next time follows
from the ODE, not from an additional endpoint assumption. -/
theorem lc_reference_endpoint_chain (γ : ℝ → LCParameterState)
    (τ : ℕ → ℝ) (Φ : ℕ → LCParameterState → ℝ → LCParameterState)
    (L : ℕ → ℝ≥0) (n : ℕ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hstep : ∀ k < n, τ (k+1)-τ k ∈ Set.Ioo (-ε) ε)
    (hflow : ∀ k < n, ∀ z ∈ Metric.closedBall (γ (τ k)) r,
      Φ k z 0 = z ∧ ∀ s ∈ Set.Ioo (-ε) ε,
        HasDerivAt (Φ k z) (lcAugmentedField (Φ k z s)) s)
    (hLip : ∀ k < n, LipschitzOnWith (L k)
      (fun z => Φ k z (τ (k+1)-τ k)) (Metric.closedBall (γ (τ k)) r)) :
    ∀ᶠ z in nhds (γ (τ 0)), ∀ k : Fin (n+1),
      lcEndpointIterate (fun j z => Φ j z (τ (j+1)-τ j)) k z ∈
        Metric.ball (γ (τ k)) r := by
  apply lc_endpoint_chain_control _ (fun k => γ (τ k)) n hr
  · intro k hk
    exact (hLip k hk).continuousOn.continuousAt (Metric.closedBall_mem_nhds _ hr)
  · intro k hk
    have hstart := hflow k hk (γ (τ k)) (Metric.mem_closedBall_self hr.le)
    have htrack := lc_local_flow_tracks_reference γ (Φ k (γ (τ k))) (τ k)
      hε ha hγ hstart.2 hstart.1 (hstep k hk)
    simpa using htrack

open scoped NNReal in
/-- Nearby local solutions stay uniformly close to the reference throughout
the time interval, rather than only at the endpoint. -/
theorem lc_reference_segment_control (γ : ℝ → LCParameterState)
    (Φ : LCParameterState → ℝ → LCParameterState) (t₀ : ℝ)
    {r ε ρ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hρ : 0 < ρ) (L : ℝ≥0)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hflow : ∀ z ∈ Metric.closedBall (γ t₀) r, Φ z 0 = z ∧
      ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt (Φ z) (lcAugmentedField (Φ z s)) s)
    (hLip : ∀ s ∈ Set.Ioo (-ε) ε, LipschitzOnWith L (fun z => Φ z s)
      (Metric.closedBall (γ t₀) r)) :
    ∃ δ > (0 : ℝ), δ ≤ r ∧ ∀ z ∈ Metric.ball (γ t₀) δ,
      ∀ s ∈ Set.Ioo (-ε) ε, dist (Φ z s) (γ (t₀+s)) < ρ := by
  let δ := min r (ρ/((L : ℝ)+1))
  have hδ : 0 < δ := lt_min hr (div_pos hρ (by positivity))
  have hδr : δ ≤ r := min_le_left _ _
  have hδρ : ((L : ℝ)+1)*δ ≤ ρ := by
    have h := min_le_right r (ρ/((L : ℝ)+1))
    simpa only [δ,mul_comm] using
      (le_div_iff₀ (by positivity : 0 < (L : ℝ)+1)).mp h
  have hstart := hflow (γ t₀) (Metric.mem_closedBall_self hr.le)
  have htrack := lc_local_flow_tracks_reference γ (Φ (γ t₀)) t₀ hε ha hγ hstart.2 hstart.1
  refine ⟨δ,hδ,hδr,?_⟩
  intro z hz s hs
  have hzball : z ∈ Metric.closedBall (γ t₀) r :=
    (Metric.mem_ball.mp hz).le.trans hδr
  have hb := (hLip s hs).dist_le_mul z hzball (γ t₀) (Metric.mem_closedBall_self hr.le)
  rw [htrack hs] at hb
  have hnonneg : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hdist : dist z (γ t₀) < δ := hz
  have hbound : (L : ℝ)*dist z (γ t₀) ≤ (L : ℝ)*δ :=
    mul_le_mul_of_nonneg_left hdist.le hnonneg
  exact (hb.trans hbound).trans_lt (by nlinarith)

/-- A finite ordered chain of overlapping regularized solution intervals
gives one admissible solution on the full interval, agreeing with every
piece. Adjacent pieces need only meet at one point of their overlap. -/
theorem lc_finite_solution_chain (η : ℕ → ℝ → LCParameterState)
    (l r s : ℕ → ℝ) (hl : Monotone l) (hr : Monotone r) (n : ℕ)
    (hadm : ∀ k ≤ n, ∀ t ∈ Set.Ioo (l k) (r k), LCAdmissible (η k t))
    (hode : ∀ k ≤ n, ∀ t ∈ Set.Ioo (l k) (r k),
      HasDerivAt (η k) (lcAugmentedField (η k t)) t)
    (hover : ∀ k < n, s k ∈ Set.Ioo (l k) (r k) ∩ Set.Ioo (l (k+1)) (r (k+1)))
    (hmatch : ∀ k < n, η k (s k) = η (k+1) (s k)) :
    ∃ ξ : ℝ → LCParameterState,
      (∀ k ≤ n, Set.EqOn ξ (η k) (Set.Ioo (l k) (r k))) ∧
      ∀ t ∈ Set.Ioo (l 0) (r n), LCAdmissible (ξ t) ∧
        HasDerivAt ξ (lcAugmentedField (ξ t)) t := by
  induction n with
  | zero =>
    refine ⟨η 0,?_,fun t ht => ⟨hadm 0 le_rfl t ht,hode 0 le_rfl t ht⟩⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    intro t ht
    rfl
  | succ n ih =>
    obtain ⟨ξ,heq,hξ⟩ := ih (fun k hk => hadm k (by omega))
      (fun k hk => hode k (by omega)) (fun k hk => hover k (by omega))
      (fun k hk => hmatch k (by omega))
    have ho := hover n (by omega)
    have hs : s n ∈ Set.Ioo (l 0) (r n) ∩ Set.Ioo (l (n+1)) (r (n+1)) :=
      ⟨⟨(hl (Nat.zero_le n)).trans_lt ho.1.1,ho.1.2⟩,ho.2⟩
    obtain ⟨ψ,hleft,hright,hψ⟩ := lc_augmented_solution_patch ξ (η (n+1)) hs
      (fun t ht => (hξ t ht).1) (fun t ht => (hξ t ht).2)
      (hode (n+1) le_rfl) ((heq n le_rfl ho.1).trans (hmatch n (by omega)))
    have hcover : Set.Ioo (l 0) (r (n+1)) ⊆
        Set.Ioo (l 0) (r n) ∪ Set.Ioo (l (n+1)) (r (n+1)) := by
      intro t ht
      by_cases h : t < r n
      · exact Or.inl ⟨ht.1,h⟩
      · exact Or.inr ⟨by linarith [ho.1.2,ho.2.1],ht.2⟩
    refine ⟨ψ,?_,?_⟩
    · intro k hk t ht
      by_cases hkn : k ≤ n
      · have hti : t ∈ Set.Ioo (l 0) (r n) :=
          ⟨(hl (Nat.zero_le k)).trans_lt ht.1,ht.2.trans_le (hr hkn)⟩
        exact (hleft hti).trans (heq k hkn ht)
      · have : k = n+1 := by omega
        subst k
        exact hright ht
    · intro t ht
      refine ⟨?_,hψ t (hcover ht)⟩
      rcases hcover ht with h | h
      · rw [hleft h]
        exact (hξ t h).1
      · rw [hright h]
        exact hadm (n+1) le_rfl t h

/-- Joint continuity survives gluing because a fixed local piece represents
the glued family on a neighborhood of each parameter-time point. -/
theorem lc_glued_family_continuous {ι : Type*}
    (Ξ : LCParameterState → ℝ → LCParameterState)
    (Φ : ι → LCParameterState → ℝ → LCParameterState)
    (U : Set LCParameterState) (I : Set ℝ) (J : ι → Set ℝ)
    (hU : IsOpen U) (hJ : ∀ i, IsOpen (J i))
    (hcover : ∀ t ∈ I, ∃ i, t ∈ J i)
    (hcont : ∀ i, ContinuousOn (Function.uncurry (Φ i)) (U ×ˢ J i))
    (heq : ∀ i, ∀ z ∈ U, ∀ t ∈ J i, Ξ z t = Φ i z t) :
    ContinuousOn (Function.uncurry Ξ) (U ×ˢ I) := by
  intro zt hzt
  obtain ⟨i,hi⟩ := hcover zt.2 hzt.2
  have hn : U ×ˢ J i ∈ nhds zt := (hU.prod (hJ i)).mem_nhds ⟨hzt.1,hi⟩
  have hc := (hcont i).continuousAt hn
  have he : Function.uncurry Ξ =ᶠ[nhds zt] Function.uncurry (Φ i) := by
    filter_upwards [hn] with w hw
    exact heq i w.1 hw.1 w.2 hw.2
  exact (hc.congr_of_eventuallyEq he).continuousWithinAt

theorem ordered_interval_chain_cover (l r s : ℕ → ℝ) (n : ℕ)
    (hover : ∀ k < n, s k ∈ Set.Ioo (l k) (r k) ∩ Set.Ioo (l (k+1)) (r (k+1))) :
    ∀ t ∈ Set.Ioo (l 0) (r n), ∃ k : Fin (n+1), t ∈ Set.Ioo (l k) (r k) := by
  induction n with
  | zero =>
    intro t ht
    exact ⟨⟨0,by omega⟩,ht⟩
  | succ n ih =>
    intro t ht
    by_cases h : t < r n
    · obtain ⟨k,hk⟩ := ih (fun k hk => hover k (by omega)) t ⟨ht.1,h⟩
      exact ⟨⟨k,by omega⟩,hk⟩
    · have ho := hover n (by omega)
      exact ⟨⟨n+1,by omega⟩,⟨by linarith [ho.1.2,ho.2.1],ht.2⟩⟩

/-- Finite gluing for whole solution families, retaining joint continuity
on the entire target time interval. -/
theorem lc_finite_solution_family (Φ : ℕ → LCParameterState → ℝ → LCParameterState)
    (U : Set LCParameterState) (hU : IsOpen U) (l r s : ℕ → ℝ)
    (hl : Monotone l) (hr : Monotone r) (n : ℕ)
    (hover : ∀ k < n, s k ∈ Set.Ioo (l k) (r k) ∩ Set.Ioo (l (k+1)) (r (k+1)))
    (hcont : ∀ k ≤ n, ContinuousOn (Function.uncurry (Φ k)) (U ×ˢ Set.Ioo (l k) (r k)))
    (hadm : ∀ z ∈ U, ∀ k ≤ n, ∀ t ∈ Set.Ioo (l k) (r k), LCAdmissible (Φ k z t))
    (hode : ∀ z ∈ U, ∀ k ≤ n, ∀ t ∈ Set.Ioo (l k) (r k),
      HasDerivAt (Φ k z) (lcAugmentedField (Φ k z t)) t)
    (hmatch : ∀ z ∈ U, ∀ k < n, Φ k z (s k) = Φ (k+1) z (s k)) :
    ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ U, ∀ k ≤ n, Set.EqOn (Ξ z) (Φ k z) (Set.Ioo (l k) (r k))) ∧
      (∀ z ∈ U, ∀ t ∈ Set.Ioo (l 0) (r n), LCAdmissible (Ξ z t) ∧
        HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
      ContinuousOn (Function.uncurry Ξ) (U ×ˢ Set.Ioo (l 0) (r n)) := by
  classical
  have hex : ∀ z : U, ∃ ξ : ℝ → LCParameterState,
      (∀ k ≤ n, Set.EqOn ξ (Φ k z) (Set.Ioo (l k) (r k))) ∧
      ∀ t ∈ Set.Ioo (l 0) (r n), LCAdmissible (ξ t) ∧
        HasDerivAt ξ (lcAugmentedField (ξ t)) t := by
    intro z
    exact lc_finite_solution_chain (fun k => Φ k z) l r s hl hr n
      (hadm z z.property) (hode z z.property) hover (hmatch z z.property)
  choose ξ hξ using hex
  let Ξ : LCParameterState → ℝ → LCParameterState :=
    fun z => if hz : z ∈ U then ξ ⟨z,hz⟩ else fun _ => 0
  have heq : ∀ z ∈ U, ∀ k ≤ n, Set.EqOn (Ξ z) (Φ k z) (Set.Ioo (l k) (r k)) := by
    intro z hz k hk
    simpa only [Ξ,dite_eq_left hz] using (hξ ⟨z,hz⟩).1 k hk
  refine ⟨Ξ,heq,?_,?_⟩
  · intro z hz t ht
    simpa only [Ξ,dite_eq_left hz] using (hξ ⟨z,hz⟩).2 t ht
  · apply lc_glued_family_continuous Ξ (fun k : Fin (n+1) => Φ k) U _
      (fun k => Set.Ioo (l k) (r k)) hU (fun _ => isOpen_Ioo)
    · intro t ht
      exact ordered_interval_chain_cover l r s n hover t ht
    · intro k
      exact hcont k (by omega)
    · intro k z hz t ht
      exact heq z hz k (by omega) ht

/-- A jointly continuous directional response on the local pieces gives a
jointly continuous response of the glued family. The derivative is taken
in the original initial datum, not in a newly chosen datum for each piece. -/
theorem lc_glued_family_directional_response {ι : Type*}
    (Ξ : LCParameterState → ℝ → LCParameterState)
    (Φ D : ι → LCParameterState → ℝ → LCParameterState)
    (v : LCParameterState) (U : Set LCParameterState) (I : Set ℝ) (J : ι → Set ℝ)
    (hU : IsOpen U) (hJ : ∀ i, IsOpen (J i))
    (hcover : ∀ t ∈ I, ∃ i, t ∈ J i)
    (hcont : ∀ i, ContinuousOn (Function.uncurry (D i)) (U ×ˢ J i))
    (heq : ∀ i, ∀ z ∈ U, ∀ t ∈ J i, Ξ z t = Φ i z t)
    (hd : ∀ i, ∀ z ∈ U, ∀ t ∈ J i,
      HasDerivAt (fun h : ℝ => Φ i (z+h • v) t) (D i z t) 0) :
    ∃ V : LCParameterState → ℝ → LCParameterState,
      ContinuousOn (Function.uncurry V) (U ×ˢ I) ∧
      ∀ z ∈ U, ∀ t ∈ I, HasDerivAt (fun h : ℝ => Ξ (z+h • v) t) (V z t) 0 := by
  let V := fun z t => deriv (fun h : ℝ => Ξ (z+h • v) t) 0
  have hlocal : ∀ i, ∀ z ∈ U, ∀ t ∈ J i,
      HasDerivAt (fun h : ℝ => Ξ (z+h • v) t) (D i z t) 0 := by
    intro i z hz t ht
    have hc : ContinuousAt (fun h : ℝ => z+h • v) 0 := by fun_prop
    have hn : ∀ᶠ h : ℝ in nhds 0, z+h • v ∈ U :=
      hc (by simpa only [zero_smul,add_zero] using hU.mem_nhds hz)
    apply (hd i z hz t ht).congr_of_eventuallyEq
    filter_upwards [hn] with h hh
    exact heq i (z+h • v) hh t ht
  have hV : ∀ i, ∀ z ∈ U, ∀ t ∈ J i, V z t = D i z t := by
    intro i z hz t ht
    exact (hlocal i z hz t ht).deriv
  refine ⟨V,lc_glued_family_continuous V D U I J hU hJ hcover hcont hV,?_⟩
  intro z hz t ht
  obtain ⟨i,hi⟩ := hcover t ht
  rw [hV i z hz t hi]
  exact hlocal i z hz t hi

open scoped NNReal in
/-- The directional response of a finite endpoint chain is obtained by
propagating the initial response through each local endpoint map. Local
Lipschitz control transfers derivatives from straight lines to the curved
initial-data paths created by the preceding segments. -/
theorem lc_endpoint_chain_derivative
    (f A : ℕ → LCParameterState → LCParameterState)
    (c : ℕ → LCParameterState) (v₀ : LCParameterState) (n : ℕ)
    (U : ℕ → Set LCParameterState) (L : ℕ → ℝ≥0)
    (hU : ∀ k < n, IsOpen (U k)) (hc : ∀ k < n, c k ∈ U k)
    (hLip : ∀ k < n, LipschitzOnWith (L k) (f k) (U k))
    (hmap : ∀ k < n, f k (c k) = c (k+1))
    (hd : ∀ k < n, HasDerivAt
      (fun h : ℝ => f k (c k+h • lcEndpointIterate A k v₀))
      (A k (lcEndpointIterate A k v₀)) 0) :
    HasDerivAt (fun h : ℝ => lcEndpointIterate f n (c 0+h • v₀))
      (lcEndpointIterate A n v₀) 0 := by
  have hchain : ∀ k ≤ n,
      lcEndpointIterate f k (c 0) = c k ∧
      HasDerivAt (fun h : ℝ => lcEndpointIterate f k (c 0+h • v₀))
        (lcEndpointIterate A k v₀) 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨rfl,?_⟩
      simpa only [lcEndpointIterate,id_eq,one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add (c 0)
    | succ k ih =>
      intro hk
      obtain ⟨heq,hder⟩ := ih (by omega)
      refine ⟨?_,?_⟩
      · change f k (lcEndpointIterate f k (c 0)) = c (k+1)
        rw [heq,hmap k (by omega)]
      · apply lipschitz_transfer_initial_derivative (f k)
          (fun h : ℝ => lcEndpointIterate f k (c 0+h • v₀))
          (hU k (by omega))
          (by simpa only [zero_smul,add_zero,heq] using hc k (by omega))
          (hLip k (by omega)) hder
        simpa only [zero_smul,add_zero,heq,lcEndpointIterate] using
          hd k (by omega)
  exact (hchain n le_rfl).2

open scoped NNReal in
/-- A single initial neighborhood controls every point of every segment
of a finite chain of actual local flows inside the admissible tube. -/
theorem lc_reference_chain_admissible (γ : ℝ → LCParameterState)
    (τ : ℕ → ℝ) (Φ : ℕ → LCParameterState → ℝ → LCParameterState)
    (L : ℕ → ℝ≥0) (n : ℕ) {r ε ρ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hρ : 0 < ρ)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hstep : ∀ k < n, τ (k+1)-τ k ∈ Set.Ioo (-ε) ε)
    (hflow : ∀ k ≤ n, ∀ z ∈ Metric.closedBall (γ (τ k)) r,
      Φ k z 0 = z ∧ ∀ s ∈ Set.Ioo (-ε) ε,
        HasDerivAt (Φ k z) (lcAugmentedField (Φ k z s)) s)
    (hLip : ∀ k ≤ n, ∀ s ∈ Set.Ioo (-ε) ε,
      LipschitzOnWith (L k) (fun z => Φ k z s) (Metric.closedBall (γ (τ k)) r))
    (htube : ∀ k ≤ n, ∀ s ∈ Set.Ioo (-ε) ε,
      ∀ w ∈ Metric.ball (γ (τ k+s)) ρ, LCAdmissible w) :
    ∀ᶠ z in nhds (γ (τ 0)), ∀ k : Fin (n+1),
      ∀ s ∈ Set.Ioo (-ε) ε,
        LCAdmissible (Φ k (lcEndpointIterate (fun j z => Φ j z (τ (j+1)-τ j)) k z) s) := by
  classical
  have hex : ∀ k : ℕ, ∃ δ > (0 : ℝ), δ ≤ r ∧ (k ≤ n →
      ∀ z ∈ Metric.ball (γ (τ k)) δ, ∀ s ∈ Set.Ioo (-ε) ε,
        dist (Φ k z s) (γ (τ k+s)) < ρ) := by
    intro k
    by_cases hk : k ≤ n
    · obtain ⟨δ,hδ,hδr,hbound⟩ := lc_reference_segment_control γ (Φ k) (τ k)
        hr hε hρ (L k) ha hγ (hflow k hk) (hLip k hk)
      exact ⟨δ,hδ,hδr,fun _ => hbound⟩
    · exact ⟨r,hr,le_rfl,fun h => False.elim (hk h)⟩
  choose δ hδ hδrest using hex
  have hcontrol := lc_endpoint_chain_control_radii
    (fun j z => Φ j z (τ (j+1)-τ j)) (fun k => γ (τ k)) n δ
    (fun k _ => hδ k)
    (fun k hk => (hLip k (by omega) _ (hstep k hk)).continuousOn.continuousAt
      (Metric.closedBall_mem_nhds _ hr))
    (fun k hk => by
      have hi := hflow k (by omega) (γ (τ k)) (Metric.mem_closedBall_self hr.le)
      have hh := lc_local_flow_tracks_reference γ (Φ k (γ (τ k))) (τ k)
        hε ha hγ hi.2 hi.1 (hstep k hk)
      simpa using hh)
  filter_upwards [hcontrol] with z hz
  intro k s hs
  exact htube k (by omega) s hs _ ((hδrest k).2 (by omega) _ (hz k) s hs)

/-- A finite uniform subdivision whose step is strictly smaller than a
prescribed positive local existence time. -/
theorem exists_reference_time_grid {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ h : ℝ, 0 < h ∧ h < ε ∧ (n : ℝ)*h = T ∧
      ∀ k ≤ n, (k : ℝ)*h ∈ Set.Icc 0 T := by
  obtain ⟨n,hn⟩ := exists_nat_gt (T/ε)
  have hnpos : (0 : ℝ) < n := (div_pos hT hε).trans hn
  have hnNat : 0 < n := by exact_mod_cast hnpos
  have hstep : T/(n : ℝ) < ε := by
    apply (div_lt_iff₀ hnpos).mpr
    have hh := (div_lt_iff₀ hε).mp hn
    nlinarith
  have heq : (n : ℝ)*(T/(n : ℝ)) = T := by field_simp
  refine ⟨n,hnNat,T/(n : ℝ),div_pos hT hnpos,hstep,heq,?_⟩
  intro k hk
  constructor
  · positivity
  · calc
      (k : ℝ)*(T/(n : ℝ)) ≤ (n : ℝ)*(T/(n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (div_pos hT hnpos).le
      _ = T := heq

open scoped NNReal in
/-- A compact reference interval supplies an actual local flow at every
point of one finite uniform subdivision, with common time and data radii. -/
theorem lc_reference_grid_flows (γ : ℝ → LCParameterState) {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn γ (Set.Icc 0 T))
    (ha : ∀ t ∈ Set.Icc 0 T, LCAdmissible (γ t)) :
    ∃ n : ℕ, 0 < n ∧ ∃ h > (0 : ℝ), ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
      h < ε ∧ (n : ℝ)*h = T ∧
      ∃ Φ : ℕ → LCParameterState → ℝ → LCParameterState, ∃ L : ℕ → ℝ≥0,
        ∀ k ≤ n,
          (∀ z ∈ Metric.closedBall (γ ((k : ℝ)*h)) r, Φ k z 0 = z ∧
            ∀ s ∈ Set.Icc (-ε) ε, HasDerivAt (Φ k z) (lcAugmentedField (Φ k z s)) s) ∧
          (∀ s ∈ Set.Icc (-ε) ε, LipschitzOnWith (L k) (fun z => Φ k z s)
            (Metric.closedBall (γ ((k : ℝ)*h)) r)) ∧
          ContinuousOn (Function.uncurry (Φ k))
            (Metric.closedBall (γ ((k : ℝ)*h)) r ×ˢ Set.Icc (-ε) ε) := by
  classical
  obtain ⟨r,hr,ε,hε,hlocal⟩ := lc_compact_reference_flows γ hc ha
  obtain ⟨n,hn,h,hh,hhe,heq,hgrid⟩ := exists_reference_time_grid hT hε
  have hex : ∀ k : Fin (n+1), ∃ Φ : LCParameterState → ℝ → LCParameterState,
      ∃ L : ℝ≥0,
        (∀ z ∈ Metric.closedBall (γ ((k : ℝ)*h)) r, Φ z 0 = z ∧
          ∀ s ∈ Set.Icc (-ε) ε, HasDerivAt (Φ z) (lcAugmentedField (Φ z s)) s) ∧
        (∀ s ∈ Set.Icc (-ε) ε, LipschitzOnWith L (fun z => Φ z s)
          (Metric.closedBall (γ ((k : ℝ)*h)) r)) ∧
        ContinuousOn (Function.uncurry Φ)
          (Metric.closedBall (γ ((k : ℝ)*h)) r ×ˢ Set.Icc (-ε) ε) := by
    intro k
    exact hlocal ((k : ℝ)*h) (hgrid k (by omega))
  choose Φ L hΦ using hex
  let Ψ : ℕ → LCParameterState → ℝ → LCParameterState :=
    fun k => if hk : k < n+1 then Φ ⟨k,hk⟩ else fun _ _ => 0
  let K : ℕ → ℝ≥0 := fun k => if hk : k < n+1 then L ⟨k,hk⟩ else 0
  refine ⟨n,hn,h,hh,r,hr,ε,hε,hhe,heq,Ψ,K,?_⟩
  intro k hk
  have hk' : k < n+1 := by omega
  simpa only [Ψ,K,dite_eq_left hk'] using hΦ ⟨k,hk'⟩

/-- Continuity of endpoint compositions on a common set of original data. -/
theorem lc_endpoint_chain_continuous (f : ℕ → LCParameterState → LCParameterState)
    (U : Set LCParameterState) (S : ℕ → Set LCParameterState) (n : ℕ)
    (hf : ∀ k < n, ContinuousOn (f k) (S k))
    (hmem : ∀ k < n, Set.MapsTo (lcEndpointIterate f k) U (S k)) :
    ∀ k ≤ n, ContinuousOn (lcEndpointIterate f k) U := by
  intro k
  induction k with
  | zero => intro hk; exact continuousOn_id
  | succ k ih =>
    intro hk
    exact (hf k (by omega)).comp (ih (by omega)) (hmem k (by omega))

/-- Replacing a local initial datum by its continuous endpoint map and
shifting the clock preserves joint continuity and the actual LC equation. -/
theorem lc_shifted_segment_family (Φ : LCParameterState → ℝ → LCParameterState)
    (E : LCParameterState → LCParameterState) (U S : Set LCParameterState)
    (τ ε : ℝ) (hE : ContinuousOn E U) (hmem : Set.MapsTo E U S)
    (hcont : ContinuousOn (Function.uncurry Φ) (S ×ˢ Set.Icc (-ε) ε))
    (hode : ∀ z ∈ S, ∀ s ∈ Set.Icc (-ε) ε,
      HasDerivAt (Φ z) (lcAugmentedField (Φ z s)) s) :
    ContinuousOn (fun zt : LCParameterState × ℝ => Φ (E zt.1) (zt.2-τ))
      (U ×ˢ Set.Ioo (τ-ε) (τ+ε)) ∧
    ∀ z ∈ U, ∀ t ∈ Set.Ioo (τ-ε) (τ+ε),
      HasDerivAt (fun t => Φ (E z) (t-τ)) (lcAugmentedField (Φ (E z) (t-τ))) t := by
  have htime : ∀ t ∈ Set.Ioo (τ-ε) (τ+ε), t-τ ∈ Set.Icc (-ε) ε := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  constructor
  · have hfirst : ContinuousOn (fun zt : LCParameterState × ℝ => E zt.1)
        (U ×ˢ Set.Ioo (τ-ε) (τ+ε)) :=
      hE.comp continuous_fst.continuousOn (fun zt hzt => hzt.1)
    have hsecond : ContinuousOn (fun zt : LCParameterState × ℝ => zt.2-τ)
        (U ×ˢ Set.Ioo (τ-ε) (τ+ε)) := by fun_prop
    exact hcont.comp (hfirst.prodMk hsecond)
      (fun zt hzt => ⟨hmem hzt.1,htime _ hzt.2⟩)
  · intro z hz t ht
    have hd : HasDerivAt (fun s : ℝ => s-τ) 1 t := (hasDerivAt_id t).sub_const τ
    convert (hode (E z) (hmem hz) (t-τ) (htime t ht)).scomp t hd using 1
    all_goals simp only [Function.comp_def,one_smul]

/-- Adjacent shifted pieces meet at the next restart time by the recursive
definition of the endpoint map and the next local flow's initial value. -/
theorem lc_shifted_segments_match (Φ : ℕ → LCParameterState → ℝ → LCParameterState)
    (τ : ℕ → ℝ) (z : LCParameterState) (k : ℕ)
    (hinit : Φ (k+1)
      (lcEndpointIterate (fun j z => Φ j z (τ (j+1)-τ j)) (k+1) z) 0 =
      lcEndpointIterate (fun j z => Φ j z (τ (j+1)-τ j)) (k+1) z) :
    Φ k (lcEndpointIterate (fun j z => Φ j z (τ (j+1)-τ j)) k z) (τ (k+1)-τ k) =
      Φ (k+1) (lcEndpointIterate (fun j z => Φ j z (τ (j+1)-τ j)) (k+1) z)
        (τ (k+1)-τ (k+1)) := by
  rw [sub_self,hinit]
  rfl

open scoped NNReal in
/-- Assemble local flows along a uniform grid into one common solution
family. The endpoint and segment bounds are the previously established
neighborhood controls; no global solution is assumed. -/
theorem lc_grid_family_assembly (Φ : ℕ → LCParameterState → ℝ → LCParameterState)
    (c : ℕ → LCParameterState) (L : ℕ → ℝ≥0) (n : ℕ)
    (U : Set LCParameterState) (hU : IsOpen U) {r h ε : ℝ}
    (hh : 0 < h) (hhe : h < ε)
    (hflow : ∀ k ≤ n, ∀ z ∈ Metric.closedBall (c k) r, Φ k z 0 = z ∧
      ∀ s ∈ Set.Icc (-ε) ε, HasDerivAt (Φ k z) (lcAugmentedField (Φ k z s)) s)
    (hLip : ∀ k ≤ n, LipschitzOnWith (L k) (fun z => Φ k z h) (Metric.closedBall (c k) r))
    (hcont : ∀ k ≤ n, ContinuousOn (Function.uncurry (Φ k))
      (Metric.closedBall (c k) r ×ˢ Set.Icc (-ε) ε))
    (hend : ∀ z ∈ U, ∀ k ≤ n,
      lcEndpointIterate (fun j z => Φ j z h) k z ∈ Metric.closedBall (c k) r)
    (hadm : ∀ z ∈ U, ∀ k ≤ n, ∀ s ∈ Set.Ioo (-ε) ε,
      LCAdmissible (Φ k (lcEndpointIterate (fun j z => Φ j z h) k z) s)) :
    ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      ContinuousOn (Function.uncurry Ξ) (U ×ˢ Set.Ioo (-ε) ((n : ℝ)*h+ε)) ∧
      ∀ z ∈ U, Ξ z 0 = z ∧ ∀ t ∈ Set.Ioo (-ε) ((n : ℝ)*h+ε),
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t := by
  let E := lcEndpointIterate (fun j z => Φ j z h)
  let Ψ := fun k z t => Φ k (E k z) (t-(k : ℝ)*h)
  let l := fun k : ℕ => (k : ℝ)*h-ε
  let q := fun k : ℕ => (k : ℝ)*h+ε
  have hε : 0 < ε := hh.trans hhe
  have hE : ∀ k ≤ n, ContinuousOn (E k) U :=
    lc_endpoint_chain_continuous _ U (fun k => Metric.closedBall (c k) r) n
      (fun k hk => (hLip k (by omega)).continuousOn)
      (fun k hk z hz => hend z hz k (by omega))
  have hl : Monotone l := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp [l]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hij' hh.le) ε
  have hq : Monotone q := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp [q]
    exact add_le_add (mul_le_mul_of_nonneg_right hij' hh.le) (le_refl ε)
  have hover : ∀ k < n, ((k+1 : ℕ) : ℝ)*h ∈
      Set.Ioo (l k) (q k) ∩ Set.Ioo (l (k+1)) (q (k+1)) := by
    intro k hk
    dsimp [l,q]
    simp only [Nat.cast_add,Nat.cast_one]
    constructor <;> constructor <;> nlinarith
  have hlocal : ∀ k ≤ n,
      ContinuousOn (Function.uncurry (Ψ k)) (U ×ˢ Set.Ioo (l k) (q k)) ∧
      ∀ z ∈ U, ∀ t ∈ Set.Ioo (l k) (q k),
        HasDerivAt (Ψ k z) (lcAugmentedField (Ψ k z t)) t := by
    intro k hk
    exact lc_shifted_segment_family (Φ k) (E k) U (Metric.closedBall (c k) r)
      ((k : ℝ)*h) ε (hE k hk) (fun z hz => hend z hz k hk) (hcont k hk)
      (fun z hz => (hflow k hk z hz).2)
  obtain ⟨Ξ,heq,hode,hcontinuous⟩ := lc_finite_solution_family Ψ U hU l q
    (fun k => ((k+1 : ℕ) : ℝ)*h) hl hq n hover (fun k hk => (hlocal k hk).1)
    (fun z hz k hk t ht => hadm z hz k hk (t-(k : ℝ)*h)
      ⟨by dsimp [l] at ht; linarith [ht.1],by dsimp [q] at ht; linarith [ht.2]⟩)
    (fun z hz k hk => (hlocal k hk).2 z hz)
    (fun z hz k hk => by
      have hi := (hflow (k+1) (by omega) (E (k+1) z) (hend z hz (k+1) (by omega))).1
      change Φ k (E k z) (((k+1 : ℕ) : ℝ)*h-(k : ℝ)*h) =
        Φ (k+1) (E (k+1) z) (((k+1 : ℕ) : ℝ)*h-((k+1 : ℕ) : ℝ)*h)
      have hdiff : (((k+1 : ℕ) : ℝ)*h-(k : ℝ)*h) = h := by push_cast; ring
      rw [hdiff,sub_self,hi]
      rfl)
  refine ⟨Ξ,?_,?_⟩
  · simpa only [l,q,Nat.cast_zero,zero_mul,zero_sub] using hcontinuous
  · intro z hz
    refine ⟨?_,?_⟩
    · have ht : 0 ∈ Set.Ioo (l 0) (q 0) := by
        simpa only [l,q,Nat.cast_zero,zero_mul,zero_sub,zero_add,Set.mem_Ioo] using
          (show -ε < 0 ∧ 0 < ε by constructor <;> linarith)
      rw [heq z hz 0 (Nat.zero_le n) ht]
      simpa only [Ψ,E,lcEndpointIterate,id_eq,Nat.cast_zero,zero_mul,sub_zero] using
        (hflow 0 (Nat.zero_le n) z (by simpa only [lcEndpointIterate,id_eq] using hend z hz 0 (Nat.zero_le n))).1
    · simpa only [l,q,Nat.cast_zero,zero_mul,zero_sub] using hode z hz

/-- Nearby initial data have a common continuous LC solution family over
any prescribed finite portion of a global admissible reference solution.
All local existence, tube, and gluing hypotheses are discharged here. -/
theorem lc_reference_finite_continuation (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      ContinuousOn (Function.uncurry Ξ) (Metric.ball (γ 0) δ ×ˢ Set.Ioo (-ε) (T+ε)) ∧
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Ioo (-ε) (T+ε),
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
      Set.EqOn (Ξ (γ 0)) γ (Set.Ioo (-ε) (T+ε)) := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hγ t).continuousAt)
  obtain ⟨n,hn,h,hh,r,hr,ε,hε,hhe,hgrid,Φ,L,hlocal⟩ :=
    lc_reference_grid_flows γ hT hc.continuousOn (fun t _ => ha t)
  let τ := fun k : ℕ => (k : ℝ)*h
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hdiff : ∀ k, τ (k+1)-τ k = h := by intro k; dsimp [τ]; push_cast; ring
  have hstep : ∀ k < n, τ (k+1)-τ k ∈ Set.Ioo (-ε) ε := by
    intro k hk
    rw [hdiff]
    exact ⟨by linarith,hhe⟩
  have hf : (fun j z => Φ j z (τ (j+1)-τ j)) = (fun j z => Φ j z h) := by
    funext j z; rw [hdiff]
  have hend := lc_reference_endpoint_chain γ τ Φ L n hr hε ha hγ hstep
    (fun k hk z hz => ⟨((hlocal k (by omega)).1 z hz).1,
      fun s hs => ((hlocal k (by omega)).1 z hz).2 s (Set.Ioo_subset_Icc_self hs)⟩)
    (fun k hk => (hlocal k (by omega)).2.1 _ (Set.Ioo_subset_Icc_self (hstep k hk)))
  obtain ⟨ρ,hρ,B,hB,K,hK,htube⟩ := lc_compact_reference_tube γ
    (a := -ε) (b := T+ε) hc.continuousOn (fun t _ => ha t)
  have htubedom : ∀ k ≤ n, ∀ s ∈ Set.Ioo (-ε) ε,
      ∀ w ∈ Metric.ball (γ (τ k+s)) ρ, LCAdmissible w := by
    intro k hk s hs w hw
    have hlow : 0 ≤ τ k := by dsimp [τ]; positivity
    have hupp : τ k ≤ T := by
      calc
        τ k ≤ (n : ℝ)*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
        _ = T := hgrid
    exact (htube (τ k+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
      w (Metric.ball_subset_closedBall hw)).1
  have hadm := lc_reference_chain_admissible γ τ Φ L n hr hε hρ ha hγ hstep
    (fun k hk z hz => ⟨((hlocal k hk).1 z hz).1,
      fun s hs => ((hlocal k hk).1 z hz).2 s (Set.Ioo_subset_Icc_self hs)⟩)
    (fun k hk s hs => (hlocal k hk).2.1 s (Set.Ioo_subset_Icc_self hs)) htubedom
  rw [hf,hτ0] at hend hadm
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hend.and hadm)
  obtain ⟨Ξ,hcont,hΞ⟩ := lc_grid_family_assembly Φ (fun k => γ (τ k)) L n
    (Metric.ball (γ 0) δ) Metric.isOpen_ball hh hhe
    (fun k hk => (hlocal k hk).1)
    (fun k hk => (hlocal k hk).2.1 h ⟨by linarith,hhe.le⟩)
    (fun k hk => (hlocal k hk).2.2)
    (fun z hz k hk => Metric.ball_subset_closedBall ((hball hz).1 ⟨k,by omega⟩))
    (fun z hz k hk s hs => (hball hz).2 ⟨k,by omega⟩ s hs)
  rw [hgrid] at hcont hΞ
  refine ⟨δ,hδ,ε,hε,Ξ,hcont,hΞ,?_⟩
  have hzero := hΞ (γ 0) (Metric.mem_ball_self hδ)
  exact lc_augmented_solution_unique_on_interval (Ξ (γ 0)) γ (t₀ := 0)
    ⟨by linarith,by linarith⟩ (fun t ht => (hzero.2 t ht).1)
    (fun t ht => (hzero.2 t ht).2) (fun t _ => hγ t) hzero.1

open Filter Topology

/-- Joint continuity of the actual continued flow gives one initial-data
neighborhood controlling the entire compact time interval. -/
theorem lc_continued_flow_uniform_proximity
    (Ξ : LCParameterState → ℝ → LCParameterState) (γ : ℝ → LCParameterState)
    {U : Set LCParameterState} {J K : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hz : γ 0 ∈ U)
    (hK : IsCompact K) (hKJ : K ⊆ J)
    (hcont : ContinuousOn (Function.uncurry Ξ) (U ×ˢ J))
    (hγ : Continuous γ) (heq : Set.EqOn (Ξ (γ 0)) γ J)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ z in 𝓝 (γ 0), z ∈ U ∧ ∀ t ∈ K, dist (Ξ z t) (γ t) < ρ := by
  have hnear : ∀ᶠ z in 𝓝 (γ 0), ∀ t ∈ K, dist (Ξ z t) (γ t) < ρ := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    have hc : ContinuousAt (Function.uncurry Ξ) (γ 0,t) :=
      hcont.continuousAt ((hU.prod hJ).mem_nhds ⟨hz,hKJ ht⟩)
    have hd : ContinuousAt (fun z : LCParameterState × ℝ => dist (Ξ z.1 z.2) (γ z.2))
        (γ 0,t) := hc.dist (hγ.continuousAt.comp continuousAt_snd)
    have hlt : dist (Ξ (γ 0) t) (γ t) < ρ := by rw [heq (hKJ ht),dist_self]; exact hρ
    exact hd (gt_mem_nhds hlt)
  have hu : ∀ᶠ z in 𝓝 (γ 0), z ∈ U := hU.mem_nhds hz
  exact hu.and hnear

/-- Uniform proximity to a radial reference can be required in the finite
continuation theorem, including across its regularized collision. -/
theorem lc_reference_finite_continuation_in_tube (γ : ℝ → LCParameterState) {T ρ : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      ∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t ∧
        dist (Ξ z t) (γ t) < ρ := by
  obtain ⟨r,hr,ε,hε,Ξ,hcont,hode,heq⟩ := lc_reference_finite_continuation γ hT ha hγ
  have hsub : Set.Icc 0 T ⊆ Set.Ioo (-ε) (T+ε) := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  have hc : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hγ t).continuousAt)
  have hnear := lc_continued_flow_uniform_proximity Ξ γ Metric.isOpen_ball isOpen_Ioo
    (Metric.mem_ball_self hr) isCompact_Icc hsub hcont hc heq hρ
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,Ξ,?_⟩
  intro z hz
  have h := hball hz
  refine ⟨(hode z h.1).1,?_⟩
  intro t ht
  exact ⟨((hode z h.1).2 t (hsub ht)).1,((hode z h.1).2 t (hsub ht)).2,h.2 t ht⟩

open scoped ContDiff NNReal in
/-- A single Lipschitz constant for the field derivative works in every
ball of a fixed tube around a compact admissible reference curve. -/
theorem lc_compact_reference_derivative_lipschitz (γ : ℝ → LCParameterState) {a b : ℝ}
    (hc : ContinuousOn γ (Set.Icc a b))
    (ha : ∀ t ∈ Set.Icc a b, LCAdmissible (γ t)) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∃ K ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc a b,
        (∀ z ∈ Metric.closedBall (γ t) r, LCAdmissible z ∧
          ‖fderiv ℝ lcAugmentedField z‖ ≤ K) ∧
        LipschitzOnWith L (fderiv ℝ lcAugmentedField) (Metric.closedBall (γ t) r) := by
  have hcompact : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨r,hr,htube⟩ := hcompact.exists_cthickening_subset_open isOpen_lcAdmissible
    (by rintro z ⟨t,ht,rfl⟩; exact ha t ht)
  have hct := hcompact.cthickening (r := r)
  have hd : ∀ z ∈ Metric.cthickening r (γ '' Set.Icc a b),
      ContDiffAt ℝ ∞ (fderiv ℝ lcAugmentedField) z := by
    intro z hz
    exact (contDiffAt_lcAugmentedField (htube hz)).fderiv_right (by simp)
  have hD : ContinuousOn (fderiv ℝ lcAugmentedField)
      (Metric.cthickening r (γ '' Set.Icc a b)) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hDD : ContinuousOn (fderiv ℝ (fderiv ℝ lcAugmentedField))
      (Metric.cthickening r (γ '' Set.Icc a b)) := by
    intro z hz
    exact ((hd z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨K,hK⟩ := hct.exists_bound_of_continuousOn hD
  obtain ⟨L,hL⟩ := hct.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ lcAugmentedField)) hDD
  refine ⟨r,hr,⟨max L 0,le_max_right _ _⟩,max K 0,le_max_right _ _,?_⟩
  intro t ht
  have hball : Metric.closedBall (γ t) r ⊆ Metric.cthickening r (γ '' Set.Icc a b) :=
    Metric.closedBall_subset_cthickening (Set.mem_image_of_mem γ ht) r
  constructor
  · intro z hz
    exact ⟨htube (hball hz),(hK z (hball hz)).trans (le_max_left _ _)⟩
  · apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    · intro z hz
      exact (hd z (hball hz)).differentiableAt (by simp)
    · intro z hz
      exact_mod_cast (hL z (hball hz)).trans (le_max_left L 0)
    · exact convex_closedBall (γ t) r

open scoped ContDiff NNReal in
/-- The secant estimate applied to actual LC solutions along an entire
admissible reference interval. The common field bounds and the nearby
solutions are constructed here, rather than assumed. -/
theorem lc_reference_secant_estimate (γ v : ℝ → LCParameterState) {T B : ℝ}
    (hT : 0 < T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hB : ∀ t ∈ Set.Ico 0 T, ‖v t‖ ≤ B) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∃ K > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
        (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
          LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
        ∀ x ∈ Metric.ball (γ 0) δ, ∀ y ∈ Metric.ball (γ 0) δ, ∀ c e : ℝ,
          ‖c • (y-x)-v 0‖ ≤ e → ∀ t ∈ Set.Icc 0 T,
          ‖c • (Ξ y t-Ξ x t)-v t‖ ≤ gronwallBound e (K+L*ρ) (L*ρ*B) t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hγ t).continuousAt)
  obtain ⟨r,hr,L,K,hK,hbounds⟩ := lc_compact_reference_derivative_lipschitz γ
    (a := 0) (b := T) hc.continuousOn (fun t _ => ha t)
  refine ⟨r,hr,L,K+1,by linarith,?_⟩
  intro ρ hρ hρr
  obtain ⟨δ,hδ,Ξ,hΞ⟩ := lc_reference_finite_continuation_in_tube γ hT hρ ha hγ
  refine ⟨δ,hδ,Ξ,?_,?_⟩
  · intro z hz
    exact ⟨(hΞ z hz).1,fun t ht => ⟨((hΞ z hz).2 t ht).1,((hΞ z hz).2 t ht).2.1⟩⟩
  · intro x hx y hy c e hinit
    have hxc : ContinuousOn (Ξ x) (Set.Icc 0 T) :=
      fun t ht => ((hΞ x hx).2 t ht).2.1.continuousAt.continuousWithinAt
    have hyc : ContinuousOn (Ξ y) (Set.Icc 0 T) :=
      fun t ht => ((hΞ y hy).2 t ht).2.1.continuousAt.continuousWithinAt
    have h := exact_trajectory_secant_bound lcAugmentedField
      (fun t => Metric.closedBall (γ t) r) γ (Ξ x) (Ξ y) v c hρ.le
      (fun t _ => convex_closedBall (γ t) r)
      (fun t ht z hz => (contDiffAt_lcAugmentedField
        ((hbounds t (Set.Ico_subset_Icc_self ht)).1 z hz).1).differentiableAt (by simp))
      (fun t ht => (hbounds t (Set.Ico_subset_Icc_self ht)).2)
      hxc hyc hv
      (fun t ht => ((hΞ x hx).2 t (Set.Ico_subset_Icc_self ht)).2.1)
      (fun t ht => ((hΞ y hy).2 t (Set.Ico_subset_Icc_self ht)).2.1) dv
      (fun t ht => (((hbounds t (Set.Ico_subset_Icc_self ht)).1 (γ t)
        (Metric.mem_closedBall_self hr.le)).2).trans (by linarith : K ≤ K+1)) hB
      (by
        intro t ht
        have hxt := ((hΞ x hx).2 t (Set.Ico_subset_Icc_self ht)).2.2
        have hyt := ((hΞ y hy).2 t (Set.Ico_subset_Icc_self ht)).2.2
        exact ⟨hxt.le.trans hρr,hyt.le.trans hρr,Metric.mem_closedBall_self hr.le,hxt.le,hyt.le⟩)
      (by simpa only [(hΞ x hx).1,(hΞ y hy).1] using hinit)
    simpa only [sub_zero] using h

/-- The Gronwall bound tends uniformly to zero on a compact time set as
both the initial error and the relative residual scale tend to zero. -/
theorem gronwall_small_uniform {K L B ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (J : Set ℝ) (hJ : IsCompact J) :
    ∃ σ > (0 : ℝ), ∀ ρ ∈ Metric.ball (0 : ℝ) σ, ∀ t ∈ J,
      gronwallBound ρ (K+L*ρ) (L*ρ*B) t < ε := by
  let G : ℝ × ℝ → ℝ := fun z => z.1 * Real.exp ((K+L*z.1)*z.2) +
    (L*z.1*B)/(K+L*z.1)*(Real.exp ((K+L*z.1)*z.2)-1)
  have hsmall : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ t ∈ J, G (ρ,t) < ε := by
    apply hJ.eventually_forall_of_forall_eventually
    intro t ht
    have hc : ContinuousAt G (0,t) := by
      dsimp [G]
      fun_prop (disch := simpa using ne_of_gt hK)
    have hzero : G (0,t) = 0 := by simp [G]
    have hlt : G (0,t) < ε := by rw [hzero]; exact hε
    exact hc (gt_mem_nhds hlt)
  have hnonzero : ∀ᶠ ρ in 𝓝 (0 : ℝ), K+L*ρ ≠ 0 := by
    have hc : ContinuousAt (fun ρ : ℝ => K+L*ρ) 0 := by fun_prop
    have hn : {x : ℝ | x ≠ 0} ∈ 𝓝 (K+L*0) := by
      simpa using (isOpen_ne.mem_nhds (ne_of_gt hK))
    exact hc hn
  obtain ⟨σ,hσ,hball⟩ := Metric.mem_nhds_iff.mp (hsmall.and hnonzero)
  refine ⟨σ,hσ,?_⟩
  intro ρ hρ t ht
  rw [gronwallBound_of_K_ne_0 (hball hρ).2]
  exact (hball hρ).1 t ht

/-- Scaled differences of actual nearby LC trajectories approximate a
reference variation uniformly, with independent control of the data
neighborhood and the initial secant error. -/
theorem lc_reference_secant_uniform_approximation (γ v : ℝ → LCParameterState) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t) :
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
      ∀ x ∈ Metric.ball (γ 0) δ, ∀ y ∈ Metric.ball (γ 0) δ, ∀ c : ℝ,
        ‖c • (y-x)-v 0‖ ≤ η → ∀ t ∈ Set.Icc 0 T,
        ‖c • (Ξ y t-Ξ x t)-v t‖ < ε := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨r,hr,L,K,hK,hest⟩ := lc_reference_secant_estimate γ v hT ha hγ hv dv
    (fun t ht => hB t (Set.Ico_subset_Icc_self ht))
  obtain ⟨σ,hσ,hsmall⟩ := gronwall_small_uniform (L := (L : ℝ)) (B := B)
    hK hε (Set.Icc 0 T) isCompact_Icc
  let ρ := min r (σ/2)
  have hρ : 0 < ρ := lt_min hr (half_pos hσ)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρσ : ρ < σ := (min_le_right r (σ/2)).trans_lt (half_lt_self hσ)
  obtain ⟨δ,hδ,Ξ,hflow,hbound⟩ := hest ρ hρ hρr
  refine ⟨ρ,hρ,δ,hδ,Ξ,hflow,?_⟩
  intro x hx y hy c hi t ht
  exact (hbound x hx y hy c ρ hi t ht).trans_lt
    (hsmall ρ (by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hρ] using hρσ) t ht)

/-- A positive reference response persists for scaled differences of
nearby actual trajectories on the specified time set. -/
theorem lc_reference_secant_positive (γ v : ℝ → LCParameterState)
    (ℓ : LCParameterState →L[ℝ] ℝ) {T m : ℝ} {J : Set ℝ}
    (hT : 0 < T) (hm : 0 < m) (hJ : J ⊆ Set.Icc 0 T)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hpos : ∀ t ∈ J, m ≤ ℓ (v t)) :
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
      ∀ x ∈ Metric.ball (γ 0) δ, ∀ y ∈ Metric.ball (γ 0) δ, ∀ c : ℝ,
        ‖c • (y-x)-v 0‖ ≤ η → ∀ t ∈ J,
        0 < ℓ (c • (Ξ y t-Ξ x t)) := by
  have hden : 0 < ‖ℓ‖+1 := by positivity
  obtain ⟨η,hη,δ,hδ,Ξ,hflow,hclose⟩ := lc_reference_secant_uniform_approximation γ v hT
    (div_pos hm hden) ha hγ hv dv
  refine ⟨η,hη,δ,hδ,Ξ,hflow,?_⟩
  intro x hx y hy c hi t ht
  have he := hclose x hx y hy c hi t (hJ ht)
  have hb : ‖ℓ (c • (Ξ y t-Ξ x t)-v t)‖ < m := by
    calc
      _ ≤ ‖ℓ‖*‖c • (Ξ y t-Ξ x t)-v t‖ := ℓ.le_opNorm _
      _ ≤ (‖ℓ‖+1)*‖c • (Ξ y t-Ξ x t)-v t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖ℓ‖+1)*(m/(‖ℓ‖+1)) := mul_lt_mul_of_pos_left he hden
      _ = m := mul_div_cancel₀ m (ne_of_gt hden)
  rw [map_sub,Real.norm_eq_abs] at hb
  have h := (abs_lt.mp hb).1
  linarith [hpos t ht]

/-- The real part of the regularized inner position. -/
def lcRealInnerPosition : LCParameterState →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ (ℂ × ℝ × ℂ × ℂ)).comp
    (ContinuousLinearMap.snd ℝ LCParameters LCState))

@[simp] theorem lcRealInnerPosition_apply (z : LCParameterState) :
    lcRealInnerPosition z = z.2.1.re := rfl

/-- The explicit negative-energy radial response is positive on every
compact collar contained strictly between time zero and its first sine zero.
This positivity transfers to actual nearby LC trajectories. -/
theorem radialOscillator_secant_positive (a b c A k Y T : ℝ)
    (hμ : a+b ≠ 0) (hk : 0 < k) (hY : Y ≠ 0) (hT : 0 < T)
    (J : Set ℝ) (hJ : IsCompact J) (hne : J.Nonempty)
    (hJT : J ⊆ Set.Icc 0 T) (hJpos : J ⊆ Set.Ioo 0 (Real.pi/k)) :
    let γ := fun t => ((a,b,c,0),radialKeplerState (radialOscillator A k)
      (radialOscillatorVelocity A k) (-(2*k^2)) Y t)
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
      ∀ x ∈ Metric.ball (γ 0) δ, ∀ y ∈ Metric.ball (γ 0) δ, ∀ s : ℝ,
        ‖s • (y-x)-(0,lcLaunchDerivative 0 0)‖ ≤ η → ∀ t ∈ J,
        0 < lcRealInnerPosition (s • (Ξ y t-Ξ x t)) := by
  dsimp only
  let γ : ℝ → LCParameterState := fun t => ((a,b,c,0),radialKeplerState
    (radialOscillator A k) (radialOscillatorVelocity A k) (-(2*k^2)) Y t)
  let v : ℝ → LCParameterState := fun t => lcInnerVariation
    (radialTransverse k t) (radialTransverseVelocity k t)
  have hd : ∀ t, HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t :=
    fun t => radialTransverse_full_variation a b c A k Y t hμ hk hY
  have hc : Continuous (radialTransverse k) := by unfold radialTransverse; fun_prop
  obtain ⟨t₀,ht₀,hmin⟩ := hJ.exists_isMinOn hne hc.continuousOn
  have hm : 0 < radialTransverse k t₀ := radialTransverse_pos hk (hJpos ht₀).1 (hJpos ht₀).2
  have h := lc_reference_secant_positive γ v lcRealInnerPosition hT hm hJT
    (fun t => radial_reference_admissible _ _ _ Y a b c t hμ hY)
    (fun t => (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialOscillator_reference_ode A k Y a b c t hk))
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (fun t ht => by simpa [v,lcInnerVariation] using hmin ht)
  simpa only [v,radialTransverse_variation_initial] using h

/-- The zero-energy radial response has the same persistence property;
its explicit reference response is t/2. -/
theorem radialParabolic_secant_positive (a b c A Y T : ℝ)
    (hμ : a+b ≠ 0) (hY : Y ≠ 0) (hT : 0 < T)
    (J : Set ℝ) (hJ : IsCompact J) (hne : J.Nonempty)
    (hJT : J ⊆ Set.Icc 0 T) (hJpos : J ⊆ Set.Ioi 0) :
    let γ := fun t => ((a,b,c,0),radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t)
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
      ∀ x ∈ Metric.ball (γ 0) δ, ∀ y ∈ Metric.ball (γ 0) δ, ∀ s : ℝ,
        ‖s • (y-x)-(0,lcLaunchDerivative 0 0)‖ ≤ η → ∀ t ∈ J,
        0 < lcRealInnerPosition (s • (Ξ y t-Ξ x t)) := by
  dsimp only
  let γ : ℝ → LCParameterState := fun t =>
    ((a,b,c,0),radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t)
  let v : ℝ → LCParameterState := fun t => lcInnerVariation (t/2 : ℝ) (1/2)
  have hd : ∀ t, HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t :=
    fun t => radialParabolic_full_variation a b c A Y t hμ hY
  have hc : Continuous (fun t : ℝ => t/2) := by fun_prop
  obtain ⟨t₀,ht₀,hmin⟩ := hJ.exists_isMinOn hne hc.continuousOn
  have hm : 0 < t₀/2 := half_pos (hJpos ht₀)
  have h := lc_reference_secant_positive γ v lcRealInnerPosition hT hm hJT
    (fun t => radial_reference_admissible _ _ _ Y a b c t hμ hY)
    (fun t => (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialParabolic_reference_ode A Y a b c t))
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (fun t ht => by simpa [v,lcInnerVariation] using hmin ht)
  have hi : v 0 = (0,lcLaunchDerivative 0 0) := by simp [v,lcInnerVariation,lcLaunchDerivative]
  simpa only [hi] using h

/-- Reflection converts the symmetric secant's real inner coordinate into
the one-sided divided response. This is an exact identity for P ≠ 0. -/
theorem lc_reflected_secant_real (p : LCParameters) (z : LCState) (P : ℝ)
    (hP : P ≠ 0) :
    lcRealInnerPosition ((2*P)⁻¹ • ((p,z)-(p,lcReflect z))) = z.1.re/P := by
  simp [lcRealInnerPosition_apply,lcReflect,Complex.real_smul,Complex.mul_re]
  field_simp
  <;> ring

/-- For actual opposite-launch solutions, the symmetric response is exactly
the one-sided divided real inner coordinate at every comparison time. -/
theorem lc_opposite_launch_divided_real (γ η : ℝ → LCParameterState)
    (p : LCParameters) (A Y B k P : ℝ) {T : ℝ} (hT : 0 < T) (hP : P ≠ 0)
    (hadm : ∀ t ∈ Set.Icc 0 T, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (lcAugmentedField (η t)) t)
    (hiγ : γ 0 = lcAugmentedLaunch p A Y B k P)
    (hiη : η 0 = lcAugmentedLaunch p A Y B k (-P)) :
    ∀ t ∈ Set.Icc 0 T,
      lcRealInnerPosition ((2*P)⁻¹ • (γ t-η t)) = (γ t).2.1.re/P := by
  intro t ht
  rw [← lc_opposite_launch_solutions_reflect γ η p A Y B k P hT hadm hγ hη hiγ hiη t ht]
  exact lc_reflected_secant_real (γ t).1 (γ t).2 P hP

/-- A positive reference inner response gives positive one-sided divided
response for actual opposite launches. The only smallness conditions are
initial-data proximity and the exterior coefficient bound; no relation
between that coefficient and the nonzero transverse parameter is required. -/
theorem lc_reference_launch_divided_positive (γ v : ℝ → LCParameterState)
    {T m : ℝ} {J : Set ℝ} (hT : 0 < T) (hm : 0 < m)
    (hJ : J ⊆ Set.Icc 0 T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0))
    (hpos : ∀ t ∈ J, m ≤ lcRealInnerPosition (v t)) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t) ∧
      ∀ p : LCParameters, ∀ A Y B k P : ℝ,
        lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
        lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
        |k| ≤ κ → P ≠ 0 → ∀ t ∈ J,
        0 < (Ξ (lcAugmentedLaunch p A Y B k P) t).2.1.re/P := by
  obtain ⟨κ,hκ,δ,hδ,Ξ,hflow,hresponse⟩ := lc_reference_secant_positive γ v
    lcRealInnerPosition hT hm hJ ha hγ hv dv hpos
  refine ⟨κ,hκ,δ,hδ,Ξ,hflow,?_⟩
  intro p A Y B k P hp hn hk hP t ht
  have herror : ‖(2*P)⁻¹ •
      (lcAugmentedLaunch p A Y B k P-lcAugmentedLaunch p A Y B k (-P))-v 0‖ ≤ κ := by
    rw [hi,lc_augmented_launch_secant_error p A Y B k P hP]
    exact hk
  have hpositive := hresponse _ hn _ hp (2*P)⁻¹ herror t ht
  have hid := lc_opposite_launch_divided_real
    (Ξ (lcAugmentedLaunch p A Y B k P)) (Ξ (lcAugmentedLaunch p A Y B k (-P)))
    p A Y B k P hT hP
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2)
    (fun u hu => ((hflow _ hn).2 u hu).2)
    (hflow _ hp).1 (hflow _ hn).1 t (hJ ht)
  rwa [hid] at hpositive

/-- The launch-response conclusion holds for every actual solution with
the given initial data, not just the solution family used in the estimates. -/
theorem lc_reference_all_launch_divided_positive (γ v : ℝ → LCParameterState)
    {T m : ℝ} {J : Set ℝ} (hT : 0 < T) (hm : 0 < m)
    (hJ : J ⊆ Set.Icc 0 T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0))
    (hpos : ∀ t ∈ J, m ≤ lcRealInnerPosition (v t)) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A Y B k P : ℝ,
      lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
      |k| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A Y B k P →
      ∀ t ∈ J, 0 < (ζ t).2.1.re/P := by
  obtain ⟨κ,hκ,δ,hδ,Ξ,hflow,hpositive⟩ := lc_reference_launch_divided_positive γ v
    hT hm hJ ha hγ hv dv hi hpos
  refine ⟨κ,hκ,δ,hδ,?_⟩
  intro p A Y B k P hp hn hk hP ζ hζ hiζ t ht
  have heq := lc_augmented_solution_unique_on_Icc (Ξ (lcAugmentedLaunch p A Y B k P)) ζ hT
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2) hζ ((hflow _ hp).1.trans hiζ.symm)
  rw [← heq (hJ ht)]
  exact hpositive p A Y B k P hp hn hk hP t ht

/-- Half-angle coordinates, scaled by a positive factor, with no choice
of argument. They are valid when the exterior coordinate is in the right
half-plane. -/
def lcAlignedReal (Z Y : ℂ) : ℝ := Z.re+Z.im*Y.im/(‖Y‖+Y.re)

def lcAlignedImag (Z Y : ℂ) : ℝ := Z.im-Z.re*Y.im/(‖Y‖+Y.re)

theorem lc_half_angle_factorization (u v a b D : ℝ) (hD : D ≠ 0)
    (hs : D^2-b^2 = 2*a*D) :
    D*(u+v*b/D)*(v-u*b/D) = 2*a*u*v-b*(u^2-v^2) := by
  field_simp
  nlinarith [congrArg (fun x : ℝ => (u*v)*x) hs]

theorem lc_aligned_collinearity_factorization (Z Y : ℂ) (hY : 0 < Y.re) :
    (star Y*Z^2).im = (‖Y‖+Y.re)*lcAlignedReal Z Y*lcAlignedImag Z Y := by
  have hD : 0 < ‖Y‖+Y.re := add_pos_of_nonneg_of_pos (norm_nonneg _) hY
  have hs : (‖Y‖+Y.re)^2-Y.im^2 = 2*Y.re*(‖Y‖+Y.re) := by
    nlinarith [Complex.sq_norm_sub_sq_re Y]
  rw [lcAlignedReal,lcAlignedImag,lc_half_angle_factorization _ _ _ _ _ (ne_of_gt hD) hs]
  simp only [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    pow_two,Complex.mul_re]
  ring

theorem lc_aligned_collinearity_iff (Z Y : ℂ) (hY : 0 < Y.re)
    (hreal : lcAlignedReal Z Y ≠ 0) :
    (star Y*Z^2).im = 0 ↔ lcAlignedImag Z Y = 0 := by
  rw [lc_aligned_collinearity_factorization Z Y hY]
  exact mul_eq_zero_iff_left (mul_ne_zero
    (ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg Y) hY)) hreal)

theorem lc_aligned_divided_real (Z Y : ℂ) (P : ℝ) :
    lcAlignedReal Z Y/P = Z.re/P+(Z.im/(‖Y‖+Y.re))*(Y.im/P) := by
  unfold lcAlignedReal
  simp only [div_eq_mul_inv]
  ring

/-- A bound on the exterior divided response controls the change from
the fixed real coordinate to the exterior-aligned coordinate. -/
theorem lc_aligned_divided_positive (Z Y : ℂ) (P : ℝ) {m C : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hreal : m ≤ Z.re/P)
    (hfactor : |Z.im/(‖Y‖+Y.re)| ≤ C)
    (hexterior : |Y.im/P| < m/(C+1)) : 0 < lcAlignedReal Z Y/P := by
  have hden : 0 < C+1 := by linarith
  have hsmall : |(Z.im/(‖Y‖+Y.re))*(Y.im/P)| < m := by
    rw [abs_mul]
    calc
      _ ≤ C*|Y.im/P| := mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
      _ ≤ (C+1)*|Y.im/P| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (C+1)*(m/(C+1)) := mul_lt_mul_of_pos_left hexterior hden
      _ = m := mul_div_cancel₀ m (ne_of_gt hden)
  rw [lc_aligned_divided_real]
  have h := (abs_lt.mp hsmall).1
  linarith

def lcImagExterior : LCParameterState →L[ℝ] ℝ where
  toFun z := z.2.2.2.2.1.im
  map_add' x y := by rfl
  map_smul' c z := by simp [Complex.smul_im]
  cont := by fun_prop

@[simp] theorem lcImagExterior_apply (z : LCParameterState) :
    lcImagExterior z = z.2.2.2.2.1.im := rfl

theorem lc_reflected_secant_exterior (z : LCParameterState) (P : ℝ) (hP : P ≠ 0) :
    lcImagExterior ((2*P)⁻¹ • (z-lcAugmentedReflect z)) = z.2.2.2.2.1.im/P := by
  simp [lcImagExterior_apply,lcAugmentedReflect,lcReflect,Complex.real_smul,Complex.mul_im]
  field_simp
  <;> ring

/-- A vanishing exterior component of the reference variation yields a
uniformly small exterior divided response of nearby opposite launches. -/
theorem lc_reference_exterior_divided_small (γ v : ℝ → LCParameterState) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0))
    (hzero : ∀ t ∈ Set.Icc 0 T, lcImagExterior (v t) = 0) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A Y B k P : ℝ,
      lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
      |k| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A Y B k P →
      ∀ t ∈ Set.Icc 0 T, |(ζ t).2.2.2.2.1.im/P| < ε := by
  have hden : 0 < ‖lcImagExterior‖+1 := by positivity
  obtain ⟨κ,hκ,δ,hδ,Ξ,hflow,hclose⟩ := lc_reference_secant_uniform_approximation γ v hT
    (div_pos hε hden) ha hγ hv dv
  refine ⟨κ,hκ,δ,hδ,?_⟩
  intro p A Y B k P hp hn hk hP ζ hζ hiζ t ht
  let xp := lcAugmentedLaunch p A Y B k P
  let xn := lcAugmentedLaunch p A Y B k (-P)
  have herr : ‖(2*P)⁻¹ • (xp-xn)-v 0‖ ≤ κ := by
    rw [hi,lc_augmented_launch_secant_error p A Y B k P hP]
    exact hk
  have he := hclose xn hn xp hp (2*P)⁻¹ herr t ht
  have hs : ‖lcImagExterior ((2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t)‖ < ε := by
    calc
      _ ≤ ‖lcImagExterior‖*‖(2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t‖ := lcImagExterior.le_opNorm _
      _ ≤ (‖lcImagExterior‖+1)*‖(2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖lcImagExterior‖+1)*(ε/(‖lcImagExterior‖+1)) := mul_lt_mul_of_pos_left he hden
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hden)
  rw [map_sub,hzero t ht,sub_zero,Real.norm_eq_abs] at hs
  have href := lc_opposite_launch_solutions_reflect (Ξ xp) (Ξ xn) p A Y B k P hT
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2)
    (fun u hu => ((hflow _ hn).2 u hu).2) (hflow _ hp).1 (hflow _ hn).1 t ht
  rw [← href,lc_reflected_secant_exterior _ P hP] at hs
  have heq := lc_augmented_solution_unique_on_Icc (Ξ xp) ζ hT
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2) hζ ((hflow _ hp).1.trans hiζ.symm)
  rwa [heq ht] at hs

/-- Uniform proximity is a property of every actual solution with nearby
initial data, by uniqueness, rather than of a chosen continuation alone. -/
theorem lc_reference_all_solution_proximity (γ : ℝ → LCParameterState) {T ρ : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ Set.Icc 0 T, dist (ζ t) (γ t) < ρ := by
  obtain ⟨δ,hδ,Ξ,hflow⟩ := lc_reference_finite_continuation_in_tube γ hT hρ ha hγ
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ
  have heq := lc_augmented_solution_unique_on_Icc (Ξ (ζ 0)) ζ hT
    (fun t ht => ((hflow _ hz).2 t ht).1)
    (fun t ht => ((hflow _ hz).2 t ht).2.1) hζ (hflow _ hz).1
  intro t ht
  rw [← heq ht]
  exact ((hflow _ hz).2 t ht).2.2

def lcAlignmentFactor (z : LCParameterState) : ℝ :=
  z.2.1.im/(‖z.2.2.2.2.1‖+z.2.2.2.2.1.re)

theorem lc_alignment_factor_continuousAt {z : LCParameterState}
    (hz : 0 < z.2.2.2.2.1.re) : ContinuousAt lcAlignmentFactor z := by
  have hd : ‖z.2.2.2.2.1‖+z.2.2.2.2.1.re ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hz)
  unfold lcAlignmentFactor
  fun_prop

/-- The alignment denominator stays positive and the correction factor
is uniformly bounded in a tube around a compact reference curve. -/
theorem lc_compact_alignment_tube (γ : ℝ → LCParameterState) {T : ℝ}
    (hc : ContinuousOn γ (Set.Icc 0 T))
    (hY : ∀ t ∈ Set.Icc 0 T, 0 < (γ t).2.2.2.2.1.re) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T,
      ∀ z ∈ Metric.closedBall (γ t) r,
        0 < z.2.2.2.2.1.re ∧ |lcAlignmentFactor z| ≤ C := by
  have hcompact : IsCompact (γ '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hc
  have hopen : IsOpen {z : LCParameterState | 0 < z.2.2.2.2.1.re} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨r,hr,htube⟩ := hcompact.exists_cthickening_subset_open hopen
    (by rintro z ⟨t,ht,rfl⟩; exact hY t ht)
  have hct := hcompact.cthickening (r := r)
  have hfactor : ContinuousOn lcAlignmentFactor (Metric.cthickening r (γ '' Set.Icc 0 T)) :=
    fun z hz => (lc_alignment_factor_continuousAt (htube hz)).continuousWithinAt
  obtain ⟨C,hC⟩ := hct.exists_bound_of_continuousOn hfactor
  refine ⟨r,hr,max C 0,le_max_right _ _,?_⟩
  intro t ht z hz
  have hz' := Metric.closedBall_subset_cthickening (Set.mem_image_of_mem γ ht) r hz
  refine ⟨htube hz',?_⟩
  have hb : |lcAlignmentFactor z| ≤ C := by simpa only [Real.norm_eq_abs] using hC z hz'
  exact hb.trans (le_max_left _ _)

theorem lc_reference_all_solution_alignment_bound (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hY : ∀ t ∈ Set.Icc 0 T, 0 < (γ t).2.2.2.2.1.re) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ Set.Icc 0 T, 0 < (ζ t).2.2.2.2.1.re ∧ |lcAlignmentFactor (ζ t)| ≤ C := by
  have hc : ContinuousOn γ (Set.Icc 0 T) := fun t _ => (hγ t).continuousAt.continuousWithinAt
  obtain ⟨r,hr,C,hC,hbound⟩ := lc_compact_alignment_tube γ hc hY
  obtain ⟨δ,hδ,hnear⟩ := lc_reference_all_solution_proximity γ hT hr ha hγ
  refine ⟨δ,hδ,C,hC,?_⟩
  intro ζ hz hζ t ht
  exact hbound t ht (ζ t) (hnear ζ hz hζ t ht).le

/-- Quantitative approximation of the one-sided inner divided response. -/
theorem lc_reference_inner_divided_approximation (γ v : ℝ → LCParameterState) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0)) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A Y B k P : ℝ,
      lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
      |k| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A Y B k P →
      ∀ t ∈ Set.Icc 0 T, |(ζ t).2.1.re/P-lcRealInnerPosition (v t)| < ε := by
  have hden : 0 < ‖lcRealInnerPosition‖+1 := by positivity
  obtain ⟨κ,hκ,δ,hδ,Ξ,hflow,hclose⟩ := lc_reference_secant_uniform_approximation γ v hT
    (div_pos hε hden) ha hγ hv dv
  refine ⟨κ,hκ,δ,hδ,?_⟩
  intro p A Y B k P hp hn hk hP ζ hζ hiζ t ht
  let xp := lcAugmentedLaunch p A Y B k P
  let xn := lcAugmentedLaunch p A Y B k (-P)
  have herr : ‖(2*P)⁻¹ • (xp-xn)-v 0‖ ≤ κ := by
    rw [hi,lc_augmented_launch_secant_error p A Y B k P hP]
    exact hk
  have he := hclose xn hn xp hp (2*P)⁻¹ herr t ht
  have hs : ‖lcRealInnerPosition ((2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t)‖ < ε := by
    calc
      _ ≤ ‖lcRealInnerPosition‖*‖(2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t‖ := lcRealInnerPosition.le_opNorm _
      _ ≤ (‖lcRealInnerPosition‖+1)*‖(2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖lcRealInnerPosition‖+1)*(ε/(‖lcRealInnerPosition‖+1)) := mul_lt_mul_of_pos_left he hden
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hden)
  rw [map_sub,Real.norm_eq_abs] at hs
  have href := lc_opposite_launch_solutions_reflect (Ξ xp) (Ξ xn) p A Y B k P hT
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2)
    (fun u hu => ((hflow _ hn).2 u hu).2) (hflow _ hp).1 (hflow _ hn).1 t ht
  rw [← href] at hs
  have hid := lc_reflected_secant_real (Ξ xp t).1 (Ξ xp t).2 P hP
  change lcRealInnerPosition ((2*P)⁻¹ • (Ξ xp t-lcAugmentedReflect (Ξ xp t))) = _ at hid
  rw [hid] at hs
  have heq := lc_augmented_solution_unique_on_Icc (Ξ xp) ζ hT
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2) hζ ((hflow _ hp).1.trans hiζ.symm)
  rwa [heq ht] at hs

/-- The exterior-aligned divided response is positive for every nearby
actual launch. Both the alignment bound and the two response estimates
are derived from the reference solution and its variation. -/
theorem lc_reference_aligned_launch_positive (γ v : ℝ → LCParameterState)
    {T m : ℝ} {J : Set ℝ} (hT : 0 < T) (hm : 0 < m)
    (hJ : J ⊆ Set.Icc 0 T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0))
    (hpos : ∀ t ∈ J, m ≤ lcRealInnerPosition (v t))
    (hzero : ∀ t ∈ Set.Icc 0 T, lcImagExterior (v t) = 0)
    (hY : ∀ t ∈ Set.Icc 0 T, 0 < (γ t).2.2.2.2.1.re) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A Y B k P : ℝ,
      lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
      |k| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A Y B k P → ∀ t ∈ J,
        0 < (ζ t).2.2.2.2.1.re ∧
        0 < lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1/P := by
  obtain ⟨δ₀,hδ₀,C,hC,hfactor⟩ := lc_reference_all_solution_alignment_bound γ hT ha hγ hY
  obtain ⟨κ₁,hκ₁,δ₁,hδ₁,hinner⟩ := lc_reference_inner_divided_approximation γ v hT
    (half_pos hm) ha hγ hv dv hi
  have heps : 0 < (m/2)/(C+1) := div_pos (half_pos hm) (by linarith)
  obtain ⟨κ₂,hκ₂,δ₂,hδ₂,houter⟩ := lc_reference_exterior_divided_small γ v hT
    heps ha hγ hv dv hi hzero
  let δ := min δ₀ (min δ₁ δ₂)
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,δ,lt_min hδ₀ (lt_min hδ₁ hδ₂),?_⟩
  intro p A Y B k P hp hn hk hP ζ hζ hiζ t ht
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hp0 := Metric.ball_subset_ball hδ0 hp
  have hp1 := Metric.ball_subset_ball hδ1 hp
  have hn1 := Metric.ball_subset_ball hδ1 hn
  have hp2 := Metric.ball_subset_ball hδ2 hp
  have hn2 := Metric.ball_subset_ball hδ2 hn
  have hf := hfactor ζ (by rw [hiζ]; exact hp0) hζ t (hJ ht)
  have hin := hinner p A Y B k P hp1 hn1 (hk.trans (min_le_left _ _)) hP ζ hζ hiζ t (hJ ht)
  have hout := houter p A Y B k P hp2 hn2 (hk.trans (min_le_right _ _)) hP ζ hζ hiζ t (hJ ht)
  refine ⟨hf.1,lc_aligned_divided_positive _ _ P (half_pos hm) hC ?_ hf.2 hout⟩
  have h := (abs_lt.mp hin).1
  linarith [hpos t ht]

def lcAlignedImagCoordinate (z : LCParameterState) : ℝ :=
  lcAlignedImag z.2.1 z.2.2.2.2.1

def lcAlignedImagRate (z : LCParameterState) : ℝ :=
  (fderiv ℝ lcAlignedImagCoordinate z) (lcAugmentedField z)

open scoped ContDiff in
theorem lc_aligned_imag_contDiffAt {z : LCParameterState}
    (hz : 0 < z.2.2.2.2.1.re) : ContDiffAt ℝ ∞ lcAlignedImagCoordinate z := by
  have hY : z.2.2.2.2.1 ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hn : ContDiffAt ℝ ∞ (fun z : LCParameterState => ‖z.2.2.2.2.1‖) z :=
    (show ContDiffAt ℝ ∞ (fun z : LCParameterState => z.2.2.2.2.1) z by fun_prop).norm ℂ hY
  have hd : ‖z.2.2.2.2.1‖+z.2.2.2.2.1.re ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hz)
  have hZ : ContDiffAt ℝ ∞ (fun z : LCParameterState => z.2.1) z := by fun_prop
  have hE : ContDiffAt ℝ ∞ (fun z : LCParameterState => z.2.2.2.2.1) z := by fun_prop
  exact (Complex.imCLM.contDiff.contDiffAt.comp z hZ).sub
    (((Complex.reCLM.contDiff.contDiffAt.comp z hZ).mul
      (Complex.imCLM.contDiff.contDiffAt.comp z hE)).div
      (hn.add (Complex.reCLM.contDiff.contDiffAt.comp z hE)) hd)

theorem lc_aligned_imag_rate_continuousAt {z : LCParameterState}
    (ha : LCAdmissible z) (hz : 0 < z.2.2.2.2.1.re) : ContinuousAt lcAlignedImagRate z := by
  exact ((lc_aligned_imag_contDiffAt hz).continuousAt_fderiv (by simp)).clm_apply
    (contDiffAt_lcAugmentedField ha).continuousAt

theorem lc_aligned_imag_trajectory_derivative (ζ : ℝ → LCParameterState) (t : ℝ)
    (hz : 0 < (ζ t).2.2.2.2.1.re)
    (hζ : HasDerivAt ζ (lcAugmentedField (ζ t)) t) :
    HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s)) (lcAlignedImagRate (ζ t)) t :=
  ((lc_aligned_imag_contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hζ

@[simp] theorem lc_radial_aligned_imag (a b c scale h Y t : ℝ) (ζ w : ℝ → ℝ) :
    lcAlignedImagCoordinate ((a,b,c,scale),radialKeplerState ζ w h Y t) = ζ t := by
  simp [lcAlignedImagCoordinate,lcAlignedImag,radialKeplerState]

theorem radialOscillator_aligned_rate (a b c A k Y t : ℝ) (hk : 0 < k) (hY : 0 < Y) :
    lcAlignedImagRate ((a,b,c,0),radialKeplerState (radialOscillator A k)
      (radialOscillatorVelocity A k) (-(2*k^2)) Y t) = radialOscillatorVelocity A k t := by
  have hd := lc_aligned_imag_trajectory_derivative
    (fun s => ((a,b,c,0),radialKeplerState (radialOscillator A k)
      (radialOscillatorVelocity A k) (-(2*k^2)) Y s)) t
    (by simpa [radialKeplerState] using hY)
    ((hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk (radialOscillator_reference_ode A k Y a b c t hk))
  simp only [lc_radial_aligned_imag] at hd
  exact hd.unique (radialOscillator_hasDerivAt A k t hk.ne')

theorem radialParabolic_aligned_rate (a b c A Y t : ℝ) (hY : 0 < Y) :
    lcAlignedImagRate ((a,b,c,0),radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t) =
      -A/2 := by
  have hd := lc_aligned_imag_trajectory_derivative
    (fun s => ((a,b,c,0),radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y s)) t
    (by simpa [radialKeplerState] using hY)
    ((hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk (radialParabolic_reference_ode A Y a b c t))
  simp only [lc_radial_aligned_imag] at hd
  have href : HasDerivAt (radialParabolic A) (-A/2) t := by
    unfold radialParabolic
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (A/2)) using 1
    · funext s; simp only [Pi.sub_apply,id_eq]
    · ring
  exact hd.unique href

/-- Any open state condition holding on a compact part of the reference
trajectory also holds for every sufficiently nearby actual solution. -/
theorem lc_reference_all_solution_open_condition (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Set.Icc 0 T)
    {O : Set LCParameterState} (hO : IsOpen O) (hmem : ∀ t ∈ J, γ t ∈ O) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ J, ζ t ∈ O := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hγ t).continuousAt)
  have hcompact := hJ.image hc
  obtain ⟨r,hr,htube⟩ := hcompact.exists_cthickening_subset_open hO
    (by rintro z ⟨t,ht,rfl⟩; exact hmem t ht)
  obtain ⟨δ,hδ,hnear⟩ := lc_reference_all_solution_proximity γ hT hr ha hγ
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ t ht
  exact htube (Metric.closedBall_subset_cthickening (Set.mem_image_of_mem γ ht) r
    (hnear ζ hz hζ t (hJT ht)).le)

theorem isOpen_lc_aligned_negative_rate :
    IsOpen {z : LCParameterState | LCAdmissible z ∧
      0 < z.2.2.2.2.1.re ∧ lcAlignedImagRate z < 0} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ha : ∀ᶠ w in 𝓝 z, LCAdmissible w := isOpen_lcAdmissible.mem_nhds hz.1
  have hYc : ContinuousAt (fun w : LCParameterState => w.2.2.2.2.1.re) z := by fun_prop
  have hY : ∀ᶠ w in 𝓝 z, 0 < w.2.2.2.2.1.re := hYc (lt_mem_nhds hz.2.1)
  have hrate : ∀ᶠ w in 𝓝 z, lcAlignedImagRate w < 0 :=
    (lc_aligned_imag_rate_continuousAt hz.1 hz.2.1) (gt_mem_nhds hz.2.2)
  exact ha.and (hY.and hrate)

theorem lc_reference_negative_rate_persists (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Set.Icc 0 T)
    (hY : ∀ t ∈ J, 0 < (γ t).2.2.2.2.1.re)
    (hrate : ∀ t ∈ J, lcAlignedImagRate (γ t) < 0) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ J, HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
        (lcAlignedImagRate (ζ t)) t ∧ lcAlignedImagRate (ζ t) < 0 := by
  obtain ⟨δ,hδ,hnear⟩ := lc_reference_all_solution_open_condition γ hT ha hγ hJ hJT
    isOpen_lc_aligned_negative_rate (fun t ht => ⟨ha t,hY t ht,hrate t ht⟩)
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ t ht
  have h := hnear ζ hz hζ t ht
  exact ⟨lc_aligned_imag_trajectory_derivative ζ t h.2.1 (hζ t (hJT ht)),h.2.2⟩

theorem negative_rate_transverse_zero (f d : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (ha : 0 < f a) (hb : f b < 0)
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (d t) t ∧ d t < 0) :
    ∃ t ∈ Set.Ioo a b, f t = 0 ∧ HasDerivAt f (d t) t ∧ d t < 0 := by
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc' hab.le hc ⟨hb.le,ha.le⟩
  have hta : t ≠ a := by intro h; subst t; linarith
  have htb : t ≠ b := by intro h; subst t; linarith
  have hti : t ∈ Set.Ioo a b := ⟨lt_of_le_of_ne ht.1 hta.symm,lt_of_le_of_ne ht.2 htb⟩
  exact ⟨t,hti,hzero,(hd t hti).1,(hd t hti).2⟩

/-- A continuous observable at one reference time is controlled for every
nearby actual solution. This supplies the endpoint signs for a crossing. -/
theorem lc_reference_observable_at_time (γ : ℝ → LCParameterState) {T t ε : ℝ}
    (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) (hε : 0 < ε)
    (ha : ∀ s, LCAdmissible (γ s))
    (hγ : ∀ s, HasDerivAt γ (lcAugmentedField (γ s)) s)
    (f : LCParameterState → ℝ) (hf : ContinuousAt f (γ t)) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ s ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ s)) s) →
      |f (ζ t)-f (γ t)| < ε := by
  have hn : f ⁻¹' Metric.ball (f (γ t)) ε ∈ 𝓝 (γ t) := hf (Metric.ball_mem_nhds _ hε)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨δ,hδ,hnear⟩ := lc_reference_all_solution_proximity γ hT hr ha hγ
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ
  have h := hball (hnear ζ hz hζ t ht)
  simpa only [Set.mem_preimage,Metric.mem_ball,Real.dist_eq] using h

/-- A strictly decreasing reference crossing persists as a transverse
zero of the aligned imaginary coordinate for every nearby actual solution. -/
theorem lc_reference_transverse_crossing (γ : ℝ → LCParameterState) {T a b : ℝ}
    (hT : 0 < T) (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Icc 0 T)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hY : ∀ t ∈ Set.Icc a b, 0 < (γ t).2.2.2.2.1.re)
    (hrate : ∀ t ∈ Set.Icc a b, lcAlignedImagRate (γ t) < 0)
    (hleft : 0 < lcAlignedImagCoordinate (γ a))
    (hright : lcAlignedImagCoordinate (γ b) < 0) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∃ t ∈ Set.Ioo a b, lcAlignedImagCoordinate (ζ t) = 0 ∧
        HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s)) (lcAlignedImagRate (ζ t)) t ∧
        lcAlignedImagRate (ζ t) < 0 := by
  have hia : a ∈ Set.Icc a b := ⟨le_rfl,hab.le⟩
  have hib : b ∈ Set.Icc a b := ⟨hab.le,le_rfl⟩
  obtain ⟨δ₀,hδ₀,hder⟩ := lc_reference_negative_rate_persists γ hT ha hγ isCompact_Icc hsub hY hrate
  obtain ⟨δ₁,hδ₁,hl⟩ := lc_reference_observable_at_time γ hT (hsub hia) (half_pos hleft) ha hγ
    lcAlignedImagCoordinate (lc_aligned_imag_contDiffAt (hY a hia)).continuousAt
  obtain ⟨δ₂,hδ₂,hr⟩ := lc_reference_observable_at_time γ hT (hsub hib)
    (half_pos (neg_pos.mpr hright)) ha hγ lcAlignedImagCoordinate
    (lc_aligned_imag_contDiffAt (hY b hib)).continuousAt
  let δ := min δ₀ (min δ₁ δ₂)
  refine ⟨δ,lt_min hδ₀ (lt_min hδ₁ hδ₂),?_⟩
  intro ζ hz hζ
  have hz0 := Metric.ball_subset_ball (min_le_left δ₀ (min δ₁ δ₂)) hz
  have hz1 := Metric.ball_subset_ball ((min_le_right δ₀ (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂)) hz
  have hz2 := Metric.ball_subset_ball ((min_le_right δ₀ (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂)) hz
  have hd := hder ζ hz0 hζ
  have hl' := (abs_lt.mp (hl ζ hz1 hζ)).1
  have hr' := (abs_lt.mp (hr ζ hz2 hζ)).2
  exact negative_rate_transverse_zero _ _ hab
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (by linarith) (by linarith)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))

/-- At the aligned imaginary zero, squaring the LC coordinate gives the
positive exterior ray, rather than the opposite collinear ray. -/
theorem lc_aligned_zero_positive_ray (Z Y : ℂ) (hY : 0 < Y.re)
    (hZ : Z ≠ 0) (hz : lcAlignedImag Z Y = 0) :
    0 < (star Y * Z^2).re := by
  have hD : 0 < ‖Y‖+Y.re := add_pos_of_nonneg_of_pos (norm_nonneg _) hY
  have hv : Z.im = Z.re*Y.im/(‖Y‖+Y.re) := sub_eq_zero.mp hz
  have hu : Z.re ≠ 0 := by
    intro he
    have him : Z.im = 0 := by simp [he] at hv; exact hv
    apply hZ
    exact Complex.ext he him
  have hn : 0 < ‖Y‖ := lt_of_lt_of_le hY (Complex.re_le_norm Y)
  have heq : (star Y * Z^2).re = 2*Z.re^2*‖Y‖^2/(‖Y‖+Y.re) := by
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
      pow_two,Complex.mul_im]
    rw [hv]
    field_simp
    nlinarith [congrArg (fun x : ℝ => (‖Y‖+Y.re)*x)
      (Complex.sq_norm_sub_sq_re Y)]
  rw [heq]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hu))
    (sq_pos_of_pos hn)) hD

/-- Positive transverse response prevents the inner binary collision at
the persistent aligned crossing. The resulting event is collinearity of
the physical inner displacement `Z²` with the exterior displacement. -/
theorem lc_reference_launch_collinear_event (γ v : ℝ → LCParameterState)
    {T a b m : ℝ} (hT : 0 < T) (hab : a < b) (hm : 0 < m)
    (hsub : Set.Icc a b ⊆ Set.Icc 0 T)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0))
    (hpos : ∀ t ∈ Set.Icc a b, m ≤ lcRealInnerPosition (v t))
    (hzero : ∀ t ∈ Set.Icc 0 T, lcImagExterior (v t) = 0)
    (hY : ∀ t ∈ Set.Icc 0 T, 0 < (γ t).2.2.2.2.1.re)
    (hrate : ∀ t ∈ Set.Icc a b, lcAlignedImagRate (γ t) < 0)
    (hleft : 0 < lcAlignedImagCoordinate (γ a))
    (hright : lcAlignedImagCoordinate (γ b) < 0) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A Y B k P : ℝ,
      lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
      |k| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A Y B k P →
      ∃ t ∈ Set.Ioo a b, (ζ t).2.1 ≠ 0 ∧
        0 < (ζ t).2.2.2.2.1.re ∧
        (star (ζ t).2.2.2.2.1 * (ζ t).2.1^2).im = 0 ∧
        0 < (star (ζ t).2.2.2.2.1 * (ζ t).2.1^2).re ∧
        HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
          (lcAlignedImagRate (ζ t)) t ∧ lcAlignedImagRate (ζ t) < 0 := by
  obtain ⟨κ,hκ,δ₁,hδ₁,hpositive⟩ := lc_reference_aligned_launch_positive γ v
    hT hm hsub ha hγ hv dv hi hpos hzero hY
  obtain ⟨δ₂,hδ₂,hcross⟩ := lc_reference_transverse_crossing γ hT hab hsub ha hγ
    (fun t ht => hY t (hsub ht)) hrate hleft hright
  refine ⟨κ,hκ,min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro p A Y B k P hp hn hk hP ζ hζ hiζ
  have hp1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hp
  have hn1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hn
  have hp2 := Metric.ball_subset_ball (min_le_right δ₁ δ₂) hp
  obtain ⟨t,ht,hz,hd,hr⟩ := hcross ζ (by simpa only [hiζ] using hp2) hζ
  have h := hpositive p A Y B k P hp1 hn1 hk hP ζ hζ hiζ t
    (Set.Ioo_subset_Icc_self ht)
  have hreal : lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1 ≠ 0 := by
    intro he
    rw [he,zero_div] at h
    exact (lt_irrefl 0) h.2
  have hZ : (ζ t).2.1 ≠ 0 := by
    intro he
    apply hreal
    simp [he,lcAlignedReal]
  refine ⟨t,ht,hZ,h.1,?_,lc_aligned_zero_positive_ray _ _ h.1 hZ hz,hd,hr⟩
  exact (lc_aligned_collinearity_iff _ _ h.1 hreal).mpr hz


/-- Undoing the positive spatial scaling and the Jacobi translation
preserves the same-ray event and excludes body 1 as the middle body. -/
theorem lc_aligned_event_not_middle (q : State) (Z Y : ℂ) {s α : ℝ}
    (hs : 0 < s) (hα : 0 ≤ α) (hq : CollisionFree q)
    (hu : q 0-q 1 = s • Z^2)
    (hv : q 2-q 1 = Y+α • (q 0-q 1))
    (hY : 0 < Y.re) (hZ : Z ≠ 0) (hz : lcAlignedImag Z Y = 0) :
    area q = 0 ∧ ¬ Middle q 1 := by
  have hreal := lc_aligned_zero_positive_ray Z Y hY hZ hz
  have him : (star Y*Z^2).im = 0 := by
    rw [lc_aligned_collinearity_factorization Z Y hY,hz,mul_zero]
  have harea : area q = (star (q 2-q 1)*(q 0-q 1)).im := by
    simp only [area,Complex.mul_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  have hcross : (star (q 2-q 1)*(q 0-q 1)).im = s*(star Y*Z^2).im := by
    rw [hv,hu]
    simp only [Complex.mul_im,Complex.mul_re,Complex.star_def,Complex.conj_re,
      Complex.conj_im,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul]
    ring
  have hdot : dot (components (q 0-q 1)) (components (q 2-q 1)) =
      s*(star Y*Z^2).re+α*‖q 0-q 1‖^2 := by
    rw [hv,← squareLength_components,hu]
    simp only [dot,components,squareLength,Complex.mul_re,Complex.star_def,
      Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  constructor
  · rw [harea,hcross,him,mul_zero]
  · intro hmid
    have hneg := middle_one_dot_neg q hq hmid
    rw [hdot] at hneg
    have hp := mul_pos hs hreal
    have hn := mul_nonneg hα (sq_nonneg ‖q 0-q 1‖)
    linarith

/-- A transverse decreasing zero at positive time supplies both endpoint
signs and a closed interval of strictly negative rates. -/
theorem decreasing_zero_collar_within (f d : ℝ → ℝ) {T : ℝ}
    (hT : 0 < T) (hz : f T = 0) (hneg : d T < 0)
    (hc : ContinuousAt d T) (hd : ∀ t, HasDerivAt f (d t) t)
    {U : Set ℝ} (hU : U ∈ 𝓝 T) :
    ∃ a b : ℝ, 0 < a ∧ a < T ∧ T < b ∧
      0 < f a ∧ f b < 0 ∧ ∀ t ∈ Set.Icc a b, d t < 0 ∧ t ∈ U := by
  have hn : {t : ℝ | d t < 0} ∈ 𝓝 T := hc (gt_mem_nhds hneg)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hU)
  let e := min r T/2
  have he : 0 < e := half_pos (lt_min hr hT)
  have her : e < r := by dsimp [e]; linarith [min_le_left r T]
  have heT : e < T := by dsimp [e]; linarith [min_le_right r T]
  have hsmall : ∀ t ∈ Set.Icc (T-e) (T+e), d t < 0 ∧ t ∈ U := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hanti : StrictAntiOn f (Set.Icc (T-e) (T+e)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact (hsmall t (Set.Ioo_subset_Icc_self ht)).1
  have ha : T-e ∈ Set.Icc (T-e) (T+e) := ⟨le_rfl,by linarith⟩
  have hb : T+e ∈ Set.Icc (T-e) (T+e) := ⟨by linarith,le_rfl⟩
  have ht : T ∈ Set.Icc (T-e) (T+e) := ⟨by linarith,by linarith⟩
  have hl := hanti ha ht (by linarith : T-e < T)
  have hr' := hanti ht hb (by linarith : T < T+e)
  rw [hz] at hl hr'
  exact ⟨T-e,T+e,by linarith,by linarith,by linarith,hl,hr',hsmall⟩

theorem decreasing_zero_collar (f d : ℝ → ℝ) {T : ℝ}
    (hT : 0 < T) (hz : f T = 0) (hneg : d T < 0)
    (hc : ContinuousAt d T) (hd : ∀ t, HasDerivAt f (d t) t) :
    ∃ a b : ℝ, 0 < a ∧ a < T ∧ T < b ∧
      0 < f a ∧ f b < 0 ∧ ∀ t ∈ Set.Icc a b, d t < 0 := by
  obtain ⟨a,b,ha,haT,hTb,hl,hr,h⟩ := decreasing_zero_collar_within f d
    hT hz hneg hc hd (U := Set.univ) Filter.univ_mem
  exact ⟨a,b,ha,haT,hTb,hl,hr,fun t ht => (h t ht).1⟩

theorem radialOscillator_crossing_collar {A k : ℝ} (hA : 0 ≤ A) (hk : 0 < k) :
    ∃ a T b : ℝ, 0 < a ∧ a < T ∧ T < b ∧
      radialOscillator A k T = 0 ∧
      0 < radialOscillator A k a ∧ radialOscillator A k b < 0 ∧
      ∀ t ∈ Set.Icc a b, radialOscillatorVelocity A k t < 0 := by
  obtain ⟨T,hT,_,hz,hv⟩ := radialOscillator_collision hA hk
  obtain ⟨a,b,ha,haT,hTb,hl,hr,hd⟩ := decreasing_zero_collar
    (radialOscillator A k) (radialOscillatorVelocity A k) hT hz hv
    (radialOscillatorVelocity_hasDerivAt A k T hk.ne').continuousAt
    (fun t => radialOscillator_hasDerivAt A k t hk.ne')
  exact ⟨a,T,b,ha,haT,hTb,hz,hl,hr,hd⟩

theorem radialParabolic_crossing_collar {A : ℝ} (hA : 0 < A) :
    ∃ a T b : ℝ, 0 < a ∧ a < T ∧ T < b ∧
      radialParabolic A T = 0 ∧
      0 < radialParabolic A a ∧ radialParabolic A b < 0 ∧
      ∀ t ∈ Set.Icc a b, -A/2 < 0 := by
  obtain ⟨hT,hz,hv⟩ := radialParabolic_collision hA
  obtain ⟨a,b,ha,haT,hTb,hl,hr,hd⟩ := decreasing_zero_collar
    (radialParabolic A) (fun _ => -A/2) hT hz hv continuousAt_const
    (fun t => radialParabolic_hasDerivAt A t)
  exact ⟨a,2/A,b,ha,haT,hTb,hz,hl,hr,hd⟩

/-- The crossing signs and a uniform positive response hold on one and
the same collar; continuity is used only at the reference collision. -/
theorem decreasing_zero_response_collar (f d g : ℝ → ℝ) {T : ℝ}
    (hT : 0 < T) (hz : f T = 0) (hneg : d T < 0)
    (hc : ContinuousAt d T) (hd : ∀ t, HasDerivAt f (d t) t)
    (hg : ContinuousAt g T) (hgp : 0 < g T) :
    ∃ a b m : ℝ, 0 < a ∧ a < T ∧ T < b ∧ 0 < m ∧
      0 < f a ∧ f b < 0 ∧ ∀ t ∈ Set.Icc a b, d t < 0 ∧ m ≤ g t := by
  have hn : {t : ℝ | g T/2 < g t} ∈ 𝓝 T :=
    hg (lt_mem_nhds (by linarith : g T/2 < g T))
  obtain ⟨a,b,ha,haT,hTb,hl,hr,h⟩ := decreasing_zero_collar_within f d
    hT hz hneg hc hd hn
  exact ⟨a,b,g T/2,ha,haT,hTb,half_pos hgp,hl,hr,
    fun t ht => ⟨(h t ht).1,(h t ht).2.le⟩⟩

theorem radialOscillator_response_collar {A k : ℝ} (hA : 0 ≤ A) (hk : 0 < k) :
    ∃ a T b m : ℝ, 0 < a ∧ a < T ∧ T < b ∧ 0 < m ∧
      radialOscillator A k T = 0 ∧
      0 < radialOscillator A k a ∧ radialOscillator A k b < 0 ∧
      (∀ t ∈ Set.Icc 0 a, 0 < radialOscillator A k t) ∧
      ∀ t ∈ Set.Icc a b, radialOscillatorVelocity A k t < 0 ∧
        m ≤ radialTransverse k t := by
  obtain ⟨T,hT,hbound,hz,hv⟩ := radialOscillator_collision hA hk
  have hupper : T < Real.pi/k := by
    have hp := div_pos Real.pi_pos hk
    have heq : Real.pi/(2*k) = (Real.pi/k)/2 := by ring
    rw [heq] at hbound
    linarith
  obtain ⟨a,b,m,ha,haT,hTb,hm,hl,hr,hd⟩ := decreasing_zero_response_collar
    (radialOscillator A k) (radialOscillatorVelocity A k) (radialTransverse k)
    hT hz hv (radialOscillatorVelocity_hasDerivAt A k T hk.ne').continuousAt
    (fun t => radialOscillator_hasDerivAt A k t hk.ne')
    (radialTransverse_equations k T hk.ne').1.continuousAt
    (radialTransverse_pos hk hT hupper)
  have hc : Continuous (radialOscillator A k) := by unfold radialOscillator; fun_prop
  have hanti : StrictAntiOn (radialOscillator A k) (Set.Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(radialOscillator_hasDerivAt A k t hk.ne').deriv]
    exact radialOscillator_velocity_neg hA hk ht.1 (ht.2.le.trans hbound)
  refine ⟨a,T,b,m,ha,haT,hTb,hm,hz,hl,hr,?_,hd⟩
  intro t ht
  have h := hanti ⟨ht.1,ht.2.trans haT.le⟩ ⟨hT.le,le_rfl⟩ (ht.2.trans_lt haT)
  simpa only [hz] using h

theorem radialParabolic_response_collar {A : ℝ} (hA : 0 < A) :
    ∃ a T b m : ℝ, 0 < a ∧ a < T ∧ T < b ∧ 0 < m ∧
      radialParabolic A T = 0 ∧
      0 < radialParabolic A a ∧ radialParabolic A b < 0 ∧
      (∀ t ∈ Set.Icc 0 a, 0 < radialParabolic A t) ∧
      ∀ t ∈ Set.Icc a b, -A/2 < 0 ∧ m ≤ t/2 := by
  obtain ⟨hT,hz,hv⟩ := radialParabolic_collision hA
  obtain ⟨a,b,m,ha,haT,hTb,hm,hl,hr,hd⟩ := decreasing_zero_response_collar
    (radialParabolic A) (fun _ => -A/2) (fun t => t/2)
    hT hz hv continuousAt_const (fun t => radialParabolic_hasDerivAt A t)
    (by fun_prop) (half_pos hT)
  refine ⟨a,2/A,b,m,ha,haT,hTb,hm,hz,hl,hr,?_,hd⟩
  intro t ht
  dsimp [radialParabolic] at hl ⊢
  nlinarith [mul_le_mul_of_nonneg_left ht.2 hA.le]

/-- Compact incoming separation and positive collar response jointly
exclude an inner collision on the whole comparison window. -/
theorem lc_reference_launch_window_noncollision (γ v : ℝ → LCParameterState)
    {T m a : ℝ} (hT : 0 < T) (hm : 0 < m)
    (ha0 : 0 ≤ a) (haT : a ≤ T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0))
    (hpos : ∀ t ∈ Set.Icc a T, m ≤ lcRealInnerPosition (v t))
    (hzero : ∀ t ∈ Set.Icc 0 T, lcImagExterior (v t) = 0)
    (hY : ∀ t ∈ Set.Icc 0 T, 0 < (γ t).2.2.2.2.1.re)
    (hbefore : ∀ t ∈ Set.Icc 0 a, (γ t).2.1 ≠ 0) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A Y B k P : ℝ,
      lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
      |k| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A Y B k P → ∀ t ∈ Set.Icc 0 T, (ζ t).2.1 ≠ 0 := by
  have hsub : Set.Icc a T ⊆ Set.Icc 0 T := fun _ ht => ⟨ha0.trans ht.1,ht.2⟩
  obtain ⟨κ,hκ,δ₁,hδ₁,hpositive⟩ := lc_reference_aligned_launch_positive γ v
    hT hm hsub ha hγ hv dv hi hpos hzero hY
  have hO : IsOpen {z : LCParameterState | z.2.1 ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  obtain ⟨δ₂,hδ₂,hnear⟩ := lc_reference_all_solution_open_condition γ hT ha hγ
    isCompact_Icc (fun _ ht => ⟨ht.1,ht.2.trans haT⟩) hO hbefore
  refine ⟨κ,hκ,min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro p A Y B k P hp hn hk hP ζ hζ hiζ t ht
  have hp1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hp
  have hn1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hn
  have hp2 := Metric.ball_subset_ball (min_le_right δ₁ δ₂) hp
  by_cases hta : t ≤ a
  · exact hnear ζ (by simpa only [hiζ] using hp2) hζ t ⟨ht.1,hta⟩
  · have h := (hpositive p A Y B k P hp1 hn1 hk hP ζ hζ hiζ t
        ⟨(lt_of_not_ge hta).le,ht.2⟩).2
    intro hz
    simp [hz,lcAlignedReal] at h


/-- Compact reference admissibility controls both true exterior pair
distances along every nearby actual solution, not only at the event. -/
theorem lc_reference_all_solution_admissible (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ Set.Icc 0 T, LCAdmissible (ζ t) := by
  exact lc_reference_all_solution_open_condition γ hT ha hγ isCompact_Icc
    (fun _ ht => ht) isOpen_lcAdmissible (fun t _ => ha t)

/-- For an inward negative-energy radial launch, every sufficiently close
actual launch with nonzero transverse parameter has a same-ray event.
All collar and variational hypotheses are discharged by the explicit
radial oscillator, rather than assumed of the perturbed trajectory. -/
theorem radialOscillator_actual_event (a b c A k Y : ℝ)
    (hA : 0 ≤ A) (hk : 0 < k) (hY : 0 < Y)
    (hμ : a+b = A^2/2+2*k^2) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      |k'| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A' Y' B' k' P →
      (∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0 ∧ LCAdmissible (ζ t)) ∧
      ∃ t ∈ Set.Ioo l r, (ζ t).2.1 ≠ 0 ∧
        0 < (ζ t).2.2.2.2.1.re ∧
        (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).im = 0 ∧
        0 < (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).re ∧
        HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
          (lcAlignedImagRate (ζ t)) t ∧ lcAlignedImagRate (ζ t) < 0 := by
  have hμ0 : a+b ≠ 0 := by
    have hp := sq_pos_of_pos hk
    nlinarith [sq_nonneg A]
  let γ : ℝ → LCParameterState := fun t => ((a,b,c,0),
    radialKeplerState (radialOscillator A k) (radialOscillatorVelocity A k) (-(2*k^2)) Y t)
  let v : ℝ → LCParameterState := fun t =>
    lcInnerVariation (radialTransverse k t) (radialTransverseVelocity k t)
  obtain ⟨l,T,r,m,hl,hlT,hTr,hm,_,hleft,hright,hbefore,hcollar⟩ :=
    radialOscillator_response_collar hA hk
  have hr : 0 < r := lt_trans hl (lt_trans hlT hTr)
  have hsub : Set.Icc l r ⊆ Set.Icc 0 r := fun _ ht => ⟨hl.le.trans ht.1,ht.2⟩
  have ha : ∀ t, LCAdmissible (γ t) := fun t =>
    radial_reference_admissible _ _ _ Y a b c t hμ0 hY.ne'
  have hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t := fun t =>
    (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialOscillator_reference_ode A k Y a b c t hk)
  have hd : ∀ t, HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t :=
    fun t => radialTransverse_full_variation a b c A k Y t hμ0 hk hY.ne'
  obtain ⟨κ,hκ,δ,hδ,hevent⟩ := lc_reference_launch_collinear_event γ v
    hr (lt_trans hlT hTr) hm hsub ha hγ
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (radialTransverse_variation_initial k)
    (fun t ht => by simpa [v,lcRealInnerPosition,lcInnerVariation] using (hcollar t ht).2)
    (fun t _ => by simp [v,lcImagExterior,lcInnerVariation])
    (fun t _ => by simpa [γ,radialKeplerState] using hY)
    (fun t ht => by
      dsimp [γ]
      rw [radialOscillator_aligned_rate a b c A k Y t hk hY]
      exact (hcollar t ht).1)
    (by simpa [γ] using hleft) (by simpa [γ] using hright)
  obtain ⟨κ₂,hκ₂,δ₂,hδ₂,hnon⟩ := lc_reference_launch_window_noncollision γ v
    hr hm hl.le (lt_trans hlT hTr).le ha hγ
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (radialTransverse_variation_initial k)
    (fun t ht => by simpa [v,lcRealInnerPosition,lcInnerVariation] using (hcollar t ht).2)
    (fun t _ => by simp [v,lcImagExterior,lcInnerVariation])
    (fun t _ => by simpa [γ,radialKeplerState] using hY)
    (fun t ht => by
      intro he
      have hh := congrArg Complex.im he
      simp [γ,radialKeplerState] at hh
      have hp := hbefore t ht
      linarith)
  obtain ⟨δ₃,hδ₃,hadm⟩ := lc_reference_all_solution_admissible γ hr ha hγ
  have hi : γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 0 := by
    exact congrArg (fun s => ((a,b,c,(0 : ℝ)),s))
      (radialOscillator_reference_initial A k Y (a+b) hμ)
  rw [hi] at hevent hnon hadm
  refine ⟨l,r,min κ κ₂,min (min δ δ₂) δ₃,hl,lt_trans hlT hTr,
    lt_min hκ hκ₂,lt_min (lt_min hδ hδ₂) hδ₃,?_⟩
  intro p A' Y' B' k' P hp hn hk' hP ζ hζ hζ0
  have hp3 := Metric.ball_subset_ball (min_le_right (min δ δ₂) δ₃) hp
  have hp := Metric.ball_subset_ball (min_le_left (min δ δ₂) δ₃) hp
  have hn := Metric.ball_subset_ball (min_le_left (min δ δ₂) δ₃) hn
  have hp1 := Metric.ball_subset_ball (min_le_left δ δ₂) hp
  have hn1 := Metric.ball_subset_ball (min_le_left δ δ₂) hn
  have hp2 := Metric.ball_subset_ball (min_le_right δ δ₂) hp
  have hn2 := Metric.ball_subset_ball (min_le_right δ δ₂) hn
  exact ⟨fun t ht => ⟨hnon p A' Y' B' k' P hp2 hn2 (hk'.trans (min_le_right κ κ₂)) hP ζ hζ hζ0 t ht,
      hadm ζ (by simpa only [hζ0] using hp3) hζ t ht⟩,
    hevent p A' Y' B' k' P hp1 hn1 (hk'.trans (min_le_left κ κ₂)) hP ζ hζ hζ0⟩

/-- The zero-energy endpoint of the actual radial event theorem. -/
theorem radialParabolic_actual_event (a b c A Y : ℝ)
    (hA : 0 < A) (hY : 0 < Y)
    (hμ : a+b = A^2/2) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      |k'| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A' Y' B' k' P →
      (∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0 ∧ LCAdmissible (ζ t)) ∧
      ∃ t ∈ Set.Ioo l r, (ζ t).2.1 ≠ 0 ∧
        0 < (ζ t).2.2.2.2.1.re ∧
        (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).im = 0 ∧
        0 < (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).re ∧
        HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
          (lcAlignedImagRate (ζ t)) t ∧ lcAlignedImagRate (ζ t) < 0 := by
  have hμ0 : a+b ≠ 0 := by
    have hp := sq_pos_of_pos hA
    nlinarith
  let γ : ℝ → LCParameterState := fun t => ((a,b,c,0),
    radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t)
  let v : ℝ → LCParameterState := fun t =>
    lcInnerVariation (t/2 : ℝ) (1/2)
  obtain ⟨l,T,r,m,hl,hlT,hTr,hm,_,hleft,hright,hbefore,hcollar⟩ :=
    radialParabolic_response_collar hA
  have hr : 0 < r := lt_trans hl (lt_trans hlT hTr)
  have hsub : Set.Icc l r ⊆ Set.Icc 0 r := fun _ ht => ⟨hl.le.trans ht.1,ht.2⟩
  have ha : ∀ t, LCAdmissible (γ t) := fun t =>
    radial_reference_admissible _ _ _ Y a b c t hμ0 hY.ne'
  have hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t := fun t =>
    (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialParabolic_reference_ode A Y a b c t)
  have hd : ∀ t, HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t :=
    fun t => radialParabolic_full_variation a b c A Y t hμ0 hY.ne'
  obtain ⟨κ,hκ,δ,hδ,hevent⟩ := lc_reference_launch_collinear_event γ v
    hr (lt_trans hlT hTr) hm hsub ha hγ
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (by simp [v,lcInnerVariation,lcLaunchDerivative])
    (fun t ht => by simpa [v,lcRealInnerPosition,lcInnerVariation] using (hcollar t ht).2)
    (fun t _ => by simp [v,lcImagExterior,lcInnerVariation])
    (fun t _ => by simpa [γ,radialKeplerState] using hY)
    (fun t ht => by
      dsimp [γ]
      rw [radialParabolic_aligned_rate a b c A Y t hY]
      exact (hcollar t ht).1)
    (by simpa [γ] using hleft) (by simpa [γ] using hright)
  obtain ⟨κ₂,hκ₂,δ₂,hδ₂,hnon⟩ := lc_reference_launch_window_noncollision γ v
    hr hm hl.le (lt_trans hlT hTr).le ha hγ
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (by simp [v,lcInnerVariation,lcLaunchDerivative])
    (fun t ht => by simpa [v,lcRealInnerPosition,lcInnerVariation] using (hcollar t ht).2)
    (fun t _ => by simp [v,lcImagExterior,lcInnerVariation])
    (fun t _ => by simpa [γ,radialKeplerState] using hY)
    (fun t ht => by
      intro he
      have hh := congrArg Complex.im he
      simp [γ,radialKeplerState] at hh
      have hp := hbefore t ht
      linarith)
  obtain ⟨δ₃,hδ₃,hadm⟩ := lc_reference_all_solution_admissible γ hr ha hγ
  have hi : γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 0 := by
    exact congrArg (fun s => ((a,b,c,(0 : ℝ)),s))
      (radialParabolic_reference_initial A Y (a+b) hμ)
  rw [hi] at hevent hnon hadm
  refine ⟨l,r,min κ κ₂,min (min δ δ₂) δ₃,hl,lt_trans hlT hTr,
    lt_min hκ hκ₂,lt_min (lt_min hδ hδ₂) hδ₃,?_⟩
  intro p A' Y' B' k' P hp hn hk' hP ζ hζ hζ0
  have hp3 := Metric.ball_subset_ball (min_le_right (min δ δ₂) δ₃) hp
  have hp := Metric.ball_subset_ball (min_le_left (min δ δ₂) δ₃) hp
  have hn := Metric.ball_subset_ball (min_le_left (min δ δ₂) δ₃) hn
  have hp1 := Metric.ball_subset_ball (min_le_left δ δ₂) hp
  have hn1 := Metric.ball_subset_ball (min_le_left δ δ₂) hn
  have hp2 := Metric.ball_subset_ball (min_le_right δ δ₂) hp
  have hn2 := Metric.ball_subset_ball (min_le_right δ δ₂) hn
  exact ⟨fun t ht => ⟨hnon p A' Y' B' k' P hp2 hn2 (hk'.trans (min_le_right κ κ₂)) hP ζ hζ hζ0 t ht,
      hadm ζ (by simpa only [hζ0] using hp3) hζ t ht⟩,
    hevent p A' Y' B' k' P hp1 hn1 (hk'.trans (min_le_left κ κ₂)) hP ζ hζ hζ0⟩

/-- Both radial energy regimes, including the zero-energy endpoint. -/
theorem radialNonpositive_actual_event (a b c A Y : ℝ)
    (hA : 0 ≤ A) (hY : 0 < Y) (hμ : 0 < a+b)
    (henergy : A^2/2 ≤ a+b) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      |k'| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A' Y' B' k' P →
      (∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0 ∧ LCAdmissible (ζ t)) ∧
      ∃ t ∈ Set.Ioo l r, (ζ t).2.1 ≠ 0 ∧
        0 < (ζ t).2.2.2.2.1.re ∧
        (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).im = 0 ∧
        0 < (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).re ∧
        HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
          (lcAlignedImagRate (ζ t)) t ∧ lcAlignedImagRate (ζ t) < 0 := by
  by_cases he : a+b = A^2/2
  · have hAp : 0 < A := by
      by_contra h
      have hAz : A = 0 := le_antisymm (le_of_not_gt h) hA
      rw [hAz] at he
      norm_num at he
      linarith
    exact radialParabolic_actual_event a b c A Y hAp hY he
  · have hd : 0 < (a+b-A^2/2)/2 := by
      have hh : A^2/2 < a+b := lt_of_le_of_ne henergy (Ne.symm he)
      linarith
    let k := Real.sqrt ((a+b-A^2/2)/2)
    have hk : 0 < k := Real.sqrt_pos.mpr hd
    have hk2 : k^2 = (a+b-A^2/2)/2 := Real.sq_sqrt hd.le
    exact radialOscillator_actual_event a b c A k Y hA hk hY (by nlinarith)


/-- The LC clock preserves a transverse decreasing event at an ordinary
point. The inverse time derivative is obtained from the clock equation. -/
theorem lc_transverse_event_in_physical_time (Z : ℝ → ℂ) (T f : ℝ → ℝ)
    {s d : ℝ} (hZ : ContinuousAt Z s) (hne : Z s ≠ 0)
    (hT : ∀ᶠ r in 𝓝 s, HasDerivAt T (‖Z r‖^2) r)
    (hf : HasDerivAt f d s) (hz : f s = 0) (hd : d < 0) :
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) ∧
      f (τ (T s)) = 0 ∧
      HasDerivAt (fun t => f (τ t)) (d*(‖Z s‖^2)⁻¹) (T s) ∧
      d*(‖Z s‖^2)⁻¹ < 0 := by
  obtain ⟨τ,hτ,hdτ,_,hright⟩ := lc_clock_local_inverse Z T s hZ hne hT
  refine ⟨τ,hτ,hright,by simpa only [hτ] using hz,?_,?_⟩
  · have hf' : HasDerivAt f d (τ (T s)) := by simpa only [hτ] using hf
    exact hf'.comp (T s) hdτ
  · exact mul_neg_of_neg_of_pos hd (inv_pos.mpr
      (sq_pos_of_pos (norm_pos_iff.mpr hne)))

/-- A positive LC clock preserves the order of ordinary events. -/
theorem lc_clock_strictMonoOn (Z : ℝ → ℂ) (T : ℝ → ℝ) {a b : ℝ}
    (hc : ContinuousOn T (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt T (‖Z t‖^2) t)
    (hne : ∀ t ∈ Set.Ioo a b, Z t ≠ 0) :
    StrictMonoOn T (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro t ht
  rw [interior_Icc] at ht
  rw [(hd t ht).deriv]
  exact sq_pos_of_pos (norm_pos_iff.mpr (hne t ht))

theorem lc_clock_interior_event (Z : ℝ → ℂ) (T : ℝ → ℝ) {a b s : ℝ}
    (hc : ContinuousOn T (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt T (‖Z t‖^2) t)
    (hne : ∀ t ∈ Set.Ioo a b, Z t ≠ 0) (hs : s ∈ Set.Ioo a b) :
    T s ∈ Set.Ioo (T a) (T b) := by
  have hm := lc_clock_strictMonoOn Z T hc hd hne
  have hab := hs.1.trans hs.2
  exact ⟨hm ⟨le_rfl,hab.le⟩ ⟨hs.1.le,hs.2.le⟩ hs.1,
    hm ⟨hs.1.le,hs.2.le⟩ ⟨hab.le,le_rfl⟩ hs.2⟩

/-- The nonzero aligned real factor transfers transversality to the
inner/exterior area, including the time-dependent exterior direction. -/
theorem lc_aligned_area_transverse (Z Y : ℝ → ℂ) {s d : ℝ}
    (hZ : DifferentiableAt ℝ Z s) (hY : DifferentiableAt ℝ Y s)
    (hy : 0 < (Y s).re) (hr : lcAlignedReal (Z s) (Y s) ≠ 0)
    (hz : lcAlignedImag (Z s) (Y s) = 0)
    (hd : HasDerivAt (fun t => lcAlignedImag (Z t) (Y t)) d s) (hne : d ≠ 0) :
    ∃ e : ℝ, e ≠ 0 ∧ (star (Y s)*(Z s)^2).im = 0 ∧
      HasDerivAt (fun t => (star (Y t)*(Z t)^2).im) e s := by
  have hYn : Y s ≠ 0 := by intro h; rw [h] at hy; simp at hy
  have hD : ‖Y s‖+(Y s).re ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hy)
  have hZr := Complex.reCLM.differentiableAt.comp s hZ
  have hZi := Complex.imCLM.differentiableAt.comp s hZ
  have hYr := Complex.reCLM.differentiableAt.comp s hY
  have hYi := Complex.imCLM.differentiableAt.comp s hY
  have hnorm := hY.norm ℂ hYn
  have hR : DifferentiableAt ℝ (fun t => lcAlignedReal (Z t) (Y t)) s :=
    hZr.add ((hZi.mul hYi).div (hnorm.add hYr) hD)
  let C : ℝ → ℝ := fun t => (‖Y t‖+(Y t).re)*lcAlignedReal (Z t) (Y t)
  have hC : DifferentiableAt ℝ C s := (hnorm.add hYr).mul hR
  have he : C s*d ≠ 0 := mul_ne_zero (mul_ne_zero hD hr) hne
  have hprod : HasDerivAt (fun t => C t*lcAlignedImag (Z t) (Y t)) (C s*d) s := by
    convert hC.hasDerivAt.mul hd using 1
    simp only [hz,mul_zero,zero_add]
  have hnear : ∀ᶠ t in 𝓝 s, 0 < (Y t).re := hYr.continuousAt (lt_mem_nhds hy)
  refine ⟨C s*d,he,?_,?_⟩
  · rw [lc_aligned_collinearity_factorization _ _ hy,hz,mul_zero]
  · apply hprod.congr_of_eventuallyEq
    filter_upwards [hnear] with t ht
    exact lc_aligned_collinearity_factorization (Z t) (Y t) ht

theorem lc_physical_area_identity (q : State) (Z Y : ℂ) (s α : ℝ)
    (hu : q 0-q 1 = s • Z^2)
    (hv : q 2-q 1 = Y+α • (q 0-q 1)) :
    area q = s*(star Y*Z^2).im := by
  have he : area q = (star (q 2-q 1)*(q 0-q 1)).im := by
    simp only [area,Complex.mul_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [he,hv,hu]
  simp only [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

/-- Local coordinate identities suffice to transfer the transverse
crossing to the original three-body area, without differentiating a
fixed-direction surrogate. -/
theorem lc_original_area_transverse (q : ℝ → State) (Z Y : ℝ → ℂ)
    {t d s α : ℝ} (hs : s ≠ 0)
    (hZ : DifferentiableAt ℝ Z t) (hY : DifferentiableAt ℝ Y t)
    (hy : 0 < (Y t).re) (hr : lcAlignedReal (Z t) (Y t) ≠ 0)
    (hz : lcAlignedImag (Z t) (Y t) = 0)
    (hd : HasDerivAt (fun r => lcAlignedImag (Z r) (Y r)) d t) (hne : d ≠ 0)
    (hu : ∀ᶠ r in 𝓝 t, q r 0-q r 1 = s • (Z r)^2)
    (hv : ∀ᶠ r in 𝓝 t, q r 2-q r 1 = Y r+α • (q r 0-q r 1)) :
    area (q t) = 0 ∧ ∃ e : ℝ, e ≠ 0 ∧ HasDerivAt (fun r => area (q r)) e t := by
  obtain ⟨e,he,hzero,hder⟩ := lc_aligned_area_transverse Z Y hZ hY hy hr hz hd hne
  have hid : (fun r => area (q r)) =ᶠ[𝓝 t]
      (fun r => s*(star (Y r)*(Z r)^2).im) := by
    filter_upwards [hu,hv] with r hur hvr
    exact lc_physical_area_identity (q r) (Z r) (Y r) s α hur hvr
  refine ⟨?_,s*e,mul_ne_zero hs he,?_⟩
  · calc
      area (q t) = s*(star (Y t)*(Z t)^2).im := hid.self_of_nhds
      _ = 0 := by rw [hzero,mul_zero]
  · exact (hder.const_mul s).congr_of_eventuallyEq hid

/-- Reparametrization by the physical LC clock preserves a nonzero
derivative of the original area, regardless of its orientation. -/
theorem lc_area_physical_clock (q : ℝ → State) (Z : ℝ → ℂ) (T : ℝ → ℝ)
    {t e : ℝ} (hZ : ContinuousAt Z t) (hne : Z t ≠ 0)
    (hT : ∀ᶠ r in 𝓝 t, HasDerivAt T (‖Z r‖^2) r)
    (hz : area (q t) = 0) (he : e ≠ 0)
    (hd : HasDerivAt (fun r => area (q r)) e t) :
    ∃ τ : ℝ → ℝ, τ (T t) = t ∧
      (∀ᶠ r in 𝓝 (T t), T (τ r) = r) ∧
      area (q (τ (T t))) = 0 ∧
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun r => area (q (τ r))) d (T t) := by
  obtain ⟨τ,hτ,hdτ,_,hr⟩ := lc_clock_local_inverse Z T t hZ hne hT
  refine ⟨τ,hτ,hr,by simpa only [hτ] using hz,
    e*(‖Z t‖^2)⁻¹,mul_ne_zero he (inv_ne_zero
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))),?_⟩
  have hd' : HasDerivAt (fun r => area (q r)) e (τ (T t)) := by
    simpa only [hτ] using hd
  exact hd'.comp (T t) hdτ


/-- The regular chart's three nonvanishing conditions are exactly the
three physical pair separations after reconstruction of the positions. -/
theorem lc_chart_collisionFree (q : State) (z : LCParameterState)
    (ha : LCAdmissible z) (hs : z.1.2.2.2 ≠ 0) (hZ : z.2.1 ≠ 0)
    (hu : q 0-q 1 = z.1.2.2.2 • z.2.1^2)
    (hv : q 2-q 1 = z.2.2.2.2.1+
      (z.1.1/(z.1.1+z.1.2.1)) • (q 0-q 1)) : CollisionFree q := by
  have h01 : q 0 ≠ q 1 := sub_ne_zero.mp (by
    rw [hu]
    exact smul_ne_zero hs (pow_ne_zero 2 hZ))
  have h21 : q 2 ≠ q 1 := sub_ne_zero.mp (by
    rw [hv,hu]
    exact ha.2.1)
  have hy : jacobiExterior z.1.1 z.1.2.1 (q 0-q 1) (q 2-q 1) =
      z.2.2.2.2.1 := by
    rw [jacobiExterior,hv]
    simp
  have hm := (jacobi_exterior_distances z.1.1 z.1.2.1
    (q 0-q 1) (q 2-q 1) ha.1).2
  rw [hy,hu] at hm
  have h20 : q 2 ≠ q 0 := sub_ne_zero.mp (by
    have hn := ha.2.2
    rw [hm,← hu] at hn
    convert hn using 1 <;> ring)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Appending parameters to the ODE does not permit them to vary along
an actual trajectory, including at the endpoints of a closed window. -/
theorem lc_augmented_parameters_constant (ζ : ℝ → LCParameterState) {a b : ℝ}
    (hζ : ∀ t ∈ Set.Icc a b, HasDerivAt ζ (lcAugmentedField (ζ t)) t) :
    ∀ t ∈ Set.Icc a b, (ζ t).1 = (ζ a).1 := by
  have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (ζ s).1) 0 t := by
    intro t ht
    exact (ContinuousLinearMap.fst ℝ LCParameters LCState).hasFDerivAt.comp_hasDerivAt t
      (hζ t ht)
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)


/-- Near a nonpositive-energy radial launch, the perturbed trajectory exists
through the transverse event. The finite continuation theorem supplies the
trajectory; no existence assumption on the requested window is needed. -/
theorem radialNonpositive_exists_event (a b c A Y : ℝ)
    (hA : 0 ≤ A) (hY : 0 < Y) (hμ : 0 < a+b)
    (henergy : A^2/2 ≤ a+b) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      |k'| ≤ κ → P ≠ 0 → ∃ ζ : ℝ → LCParameterState,
      ζ 0 = lcAugmentedLaunch p A' Y' B' k' P ∧
      (∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) ∧
      (∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0 ∧ LCAdmissible (ζ t)) ∧
      ∃ t ∈ Set.Ioo l r, (ζ t).2.1 ≠ 0 ∧
        0 < (ζ t).2.2.2.2.1.re ∧
        (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).im = 0 ∧
        0 < (star (ζ t).2.2.2.2.1*(ζ t).2.1^2).re ∧
        HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
          (lcAlignedImagRate (ζ t)) t ∧ lcAlignedImagRate (ζ t) < 0 := by
  obtain ⟨l,r,κ,d,hl,hlr,hκ,hd,hevent⟩ :=
    radialNonpositive_actual_event a b c A Y hA hY hμ henergy
  obtain ⟨s,T,hT,hs0,hs,hrest⟩ :=
    lc_radial_reference_first_collision a b c A Y hμ hA henergy hY.ne'
  let γ : ℝ → LCParameterState := fun t => ((a,b,c,0),s t)
  have hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t := by
    intro t
    exact (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk (hs t).1
  have hγ0 : γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 0 := by
    simp [γ,hs0,lcAugmentedLaunch]
  obtain ⟨e,he,ε,hε,Ξ,hcont,hflow,href⟩ :=
    lc_reference_finite_continuation γ (lt_trans hl hlr) (fun t => (hs t).2) hγ
  refine ⟨l,r,κ,min d e,hl,hlr,hκ,lt_min hd he,?_⟩
  intro p A' Y' B' k' P hp hm hk hP
  have hp' : lcAugmentedLaunch p A' Y' B' k' P ∈
      Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) d :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
  have hm' : lcAugmentedLaunch p A' Y' B' k' (-P) ∈
      Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) d :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hm) (min_le_left _ _))
  have hpflow : lcAugmentedLaunch p A' Y' B' k' P ∈ Metric.ball (γ 0) e := by
    rw [hγ0]
    exact Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _))
  let ζ := Ξ (lcAugmentedLaunch p A' Y' B' k' P)
  have hζ0 : ζ 0 = lcAugmentedLaunch p A' Y' B' k' P := (hflow _ hpflow).1
  have hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t := by
    intro t ht
    exact ((hflow _ hpflow).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩).2
  exact ⟨ζ,hζ0,hζ,hevent p A' Y' B' k' P hp' hm' hk hP ζ hζ hζ0⟩

/-- Centered positions reconstructed from the two differences from body 1. -/
def centeredRelativeState (a b c : ℝ) (u v : ℂ) : State :=
  let Q := (a/(a+b+c)) • u + (c/(a+b+c)) • v
  ![u-Q,-Q,v-Q]

theorem centeredRelativeState_differences (a b c : ℝ) (u v : ℂ) :
    centeredRelativeState a b c u v 0-centeredRelativeState a b c u v 1 = u ∧
    centeredRelativeState a b c u v 2-centeredRelativeState a b c u v 1 = v := by
  simp only [centeredRelativeState, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor <;> abel

theorem centeredRelativeState_centered (a b c : ℝ) (u v : ℂ)
    (hM : a+b+c ≠ 0) :
    ∑ i : Body, (![a,b,c] : Mass) i • centeredRelativeState a b c u v i = 0 := by
  simp only [Fin.sum_univ_three, centeredRelativeState, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im,
      Complex.zero_re, Complex.zero_im, smul_eq_mul] <;> field_simp <;> ring

/-- Positions reconstructed from the regularized inner coordinate and the
Jacobi exterior coordinate, with the center of mass fixed at the origin. -/
def lcPositions (z : LCParameterState) : State :=
  let u := z.1.2.2.2 • z.2.1^2
  centeredRelativeState z.1.1 z.1.2.1 z.1.2.2.1 u
    (z.2.2.2.2.1+(z.1.1/(z.1.1+z.1.2.1)) • u)

theorem lcPositions_collisionFree (z : LCParameterState) (ha : LCAdmissible z)
    (hs : z.1.2.2.2 ≠ 0) (hZ : z.2.1 ≠ 0) : CollisionFree (lcPositions z) := by
  have h := centeredRelativeState_differences z.1.1 z.1.2.1 z.1.2.2.1
    (z.1.2.2.2 • z.2.1^2)
    (z.2.2.2.2.1+(z.1.1/(z.1.1+z.1.2.1)) • (z.1.2.2.2 • z.2.1^2))
  apply lc_chart_collisionFree (lcPositions z) z ha hs hZ h.1
  rw [show lcPositions z 0-lcPositions z 1 = z.1.2.2.2 • z.2.1^2 from h.1]
  exact h.2

theorem lcPositions_aligned_event (z : LCParameterState) (ha : LCAdmissible z)
    (hs : 0 < z.1.2.2.2) (hα : 0 ≤ z.1.1/(z.1.1+z.1.2.1))
    (hZ : z.2.1 ≠ 0) (hY : 0 < z.2.2.2.2.1.re)
    (hz : lcAlignedImagCoordinate z = 0) :
    area (lcPositions z) = 0 ∧ ¬ Middle (lcPositions z) 1 := by
  have h := centeredRelativeState_differences z.1.1 z.1.2.1 z.1.2.2.1
    (z.1.2.2.2 • z.2.1^2)
    (z.2.2.2.2.1+(z.1.1/(z.1.1+z.1.2.1)) • (z.1.2.2.2 • z.2.1^2))
  apply lc_aligned_event_not_middle (lcPositions z) z.2.1 z.2.2.2.2.1 hs hα
    (lcPositions_collisionFree z ha hs.ne' hZ) h.1 _ hY hZ hz
  rw [show lcPositions z 0-lcPositions z 1 = z.1.2.2.2 • z.2.1^2 from h.1]
  exact h.2

/-- Pairwise Newtonian forces have zero mass-weighted sum. -/
theorem force_mass_sum (m : Mass) (q : State) :
    ∑ i : Body, m i • force m q i = 0 := by
  obtain ⟨h0,h1,h2⟩ := force_kernel_three m q
  rw [Fin.sum_univ_three,h0,h1,h2]
  module

/-- Relative positions and the center of mass determine all positions. -/
theorem centeredRelativeState_recover (m : Mass) (q : State)
    (hM : m 0+m 1+m 2 ≠ 0) (hc : ∑ i : Body, m i • q i = 0) :
    centeredRelativeState (m 0) (m 1) (m 2) (q 0-q 1) (q 2-q 1) = q := by
  rw [Fin.sum_univ_three] at hc
  have hr := congrArg Complex.re hc
  have hi := congrArg Complex.im hc
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    Complex.zero_re,Complex.zero_im,smul_eq_mul] at hr hi
  funext i
  fin_cases i <;> dsimp [centeredRelativeState] <;> apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,add_zero,sub_zero,zero_add] <;>
    field_simp <;> nlinarith

/-- Recovering forces requires no further dynamical hypothesis: their
relative differences and zero mass-weighted sum suffice. -/
theorem centeredRelativeState_force (m : Mass) (q : State)
    (hM : m 0+m 1+m 2 ≠ 0) :
    centeredRelativeState (m 0) (m 1) (m 2)
      (force m q 0-force m q 1) (force m q 2-force m q 1) = force m q :=
  centeredRelativeState_recover m (force m q) hM (force_mass_sum m q)

theorem centeredRelativeState_hasDerivAt (a b c : ℝ)
    (u v : ℝ → ℂ) {du dv : ℂ} {t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (i : Body) :
    HasDerivAt (fun s => centeredRelativeState a b c (u s) (v s) i)
      (centeredRelativeState a b c du dv i) t := by
  have hQ := (hu.const_smul (a/(a+b+c))).add (hv.const_smul (c/(a+b+c)))
  fin_cases i
  · exact hu.sub hQ
  · exact hQ.neg
  · exact hv.sub hQ

/-- The two Jacobi acceleration equations reconstruct the original force
on each body, rather than only its relative differences. -/
theorem jacobi_acceleration_reconstruct (m : Mass) (q : State)
    (hm : m 0+m 1 ≠ 0) (hM : m 0+m 1+m 2 ≠ 0) :
    let u := q 0-q 1
    let y := jacobiExterior (m 0) (m 1) u (q 2-q 1)
    let d := -(m 0+m 1) • newtonKernel u+
      jacobiInnerPerturbation (m 0) (m 1) (m 2) u y
    centeredRelativeState (m 0) (m 1) (m 2) d
      (jacobiOuterAcceleration (m 0) (m 1) (m 2) u y+
        (m 0/(m 0+m 1)) • d) = force m q := by
  dsimp only
  rw [← force_jacobi_inner m q hm,← force_jacobi_outer m q hm]
  simp only [sub_add_cancel]
  exact centeredRelativeState_force m q hM

/-- The centered Jacobi reconstruction, used for both positions and velocities. -/
def jacobiPositions (a b c : ℝ) (u y : ℂ) : State :=
  centeredRelativeState a b c u (y+(a/(a+b)) • u)

theorem jacobiPositions_coordinates (a b c : ℝ) (u y : ℂ) :
    let q := jacobiPositions a b c u y
    q 0-q 1 = u ∧ jacobiExterior a b (q 0-q 1) (q 2-q 1) = y := by
  have hd := centeredRelativeState_differences a b c u (y+(a/(a+b)) • u)
  refine ⟨hd.1,?_⟩
  change jacobiExterior a b _ _ = y
  dsimp only [jacobiPositions]
  rw [hd.1,hd.2,jacobiExterior]
  abel

theorem jacobiPositions_hasDerivAt (a b c : ℝ) (u y : ℝ → ℂ)
    {du dy : ℂ} {t : ℝ} (hu : HasDerivAt u du t) (hy : HasDerivAt y dy t)
    (i : Body) :
    HasDerivAt (fun s => jacobiPositions a b c (u s) (y s) i)
      (jacobiPositions a b c du dy i) t :=
  centeredRelativeState_hasDerivAt a b c u (fun s => y s+(a/(a+b)) • u s)
    hu (hy.add (hu.const_smul (a/(a+b)))) i

/-- Pointwise reconstruction of the Newtonian velocity equation from the
full inner and outer Jacobi equations. -/
theorem jacobi_solution_newton (a b c : ℝ) (u y du dy : ℝ → ℂ) {t : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hu : HasDerivAt u (du t) t) (hy : HasDerivAt y (dy t) t)
    (hdu : HasDerivAt du (-(a+b) • newtonKernel (u t)+
      jacobiInnerPerturbation a b c (u t) (y t)) t)
    (hdy : HasDerivAt dy (jacobiOuterAcceleration a b c (u t) (y t)) t) :
    let q := fun s => jacobiPositions a b c (u s) (y s)
    let v := fun s => jacobiPositions a b c (du s) (dy s)
    ∀ i : Body, HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force (![a,b,c] : Mass) (q t) i) t := by
  dsimp only
  let q := jacobiPositions a b c (u t) (y t)
  have hc := jacobiPositions_coordinates a b c (u t) (y t)
  have hacc := jacobi_acceleration_reconstruct (![a,b,c] : Mass) q hab hM
  change centeredRelativeState a b c
    (-(a+b) • newtonKernel (q 0-q 1)+
      jacobiInnerPerturbation a b c (q 0-q 1) (jacobiExterior a b (q 0-q 1) (q 2-q 1)))
    (jacobiOuterAcceleration a b c (q 0-q 1) (jacobiExterior a b (q 0-q 1) (q 2-q 1))+
      (a/(a+b)) • (-(a+b) • newtonKernel (q 0-q 1)+
        jacobiInnerPerturbation a b c (q 0-q 1) (jacobiExterior a b (q 0-q 1) (q 2-q 1)))) =
    force (![a,b,c] : Mass) q at hacc
  rw [hc.2,hc.1] at hacc
  intro i
  refine ⟨jacobiPositions_hasDerivAt a b c u y hu hy i,?_⟩
  have h := jacobiPositions_hasDerivAt a b c du dy hdu hdy i
  change HasDerivAt _ (centeredRelativeState a b c _ _ i) t at h
  rw [hacc] at h
  exact h

/-- Both Jacobi coordinates use the same local inverse of the LC clock.
The exterior acceleration may include the chart's spatial scaling factor. -/
theorem lc_common_clock_equations (Z W Y P : ℝ → ℂ) (T : ℝ → ℝ)
    (s h μ : ℝ) (F G : ℂ)
    (hZ : HasDerivAt Z (W s) s)
    (hW : HasDerivAt W (lcAcceleration (Z s) h F) s)
    (hY : HasDerivAt Y (‖Z s‖^2 • P s) s)
    (hP : HasDerivAt P (‖Z s‖^2 • G) s)
    (hne : Z s ≠ 0) (hc : 2*‖W s‖^2-μ = h*‖Z s‖^2)
    (hT : ∀ᶠ r in 𝓝 s, HasDerivAt T (‖Z r‖^2) r) :
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      HasDerivAt τ (‖Z s‖^2)⁻¹ (T s) ∧
      (∀ᶠ r in 𝓝 s, τ (T r) = r) ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) ∧
      HasDerivAt (fun t => Z (τ t)^2)
        ((‖Z s‖^2)⁻¹ • (2*Z s*W s)) (T s) ∧
      HasDerivAt (fun t => (‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)))
        ((-μ/‖Z s^2‖^3) • (Z s)^2+F) (T s) ∧
      HasDerivAt (fun t => Y (τ t)) (P s) (T s) ∧
      HasDerivAt (fun t => P (τ t)) G (T s) := by
  obtain ⟨τ,hτ,hdτ,hleft,hright⟩ :=
    lc_clock_local_inverse Z T s hZ.continuousAt hne hT
  have hn : ‖Z s‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  refine ⟨τ,hτ,hdτ,hleft,hright,?_,?_,?_,?_⟩
  · have hd := (hZ.mul hZ).scomp_of_eq (T s) hdτ hτ.symm
    convert hd using 1
    · funext t; simp only [Function.comp_apply,Pi.mul_apply,pow_two]
    · congr 1
      ring
  · have hd := (lc_velocity_hasDerivAt Z W h μ s F hZ hW hne hc).scomp_of_eq
      (T s) hdτ hτ.symm
    rw [lc_acceleration_clock_cancellation _ _ _ _ hn] at hd
    convert hd using 1
    · funext t; rfl
    · rw [norm_pow]
  · convert hY.scomp_of_eq (T s) hdτ hτ.symm using 1
    · funext t; rfl
    · simp only [smul_smul,inv_mul_cancel₀ hn,one_smul]
  · convert hP.scomp_of_eq (T s) hdτ hτ.symm using 1
    · funext t; rfl
    · simp only [smul_smul,inv_mul_cancel₀ hn,one_smul]

/-- The energy constraint is propagated by the actual augmented ODE,
including the full exterior perturbation. -/
theorem lc_augmented_constraint_preserved (ζ : ℝ → LCParameterState)
    {a b μ : ℝ} (hab : a ≤ b)
    (hζ : ∀ t ∈ Set.Icc a b, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hinit : 2*‖(ζ a).2.2.1‖^2-μ = (ζ a).2.2.2.1*‖(ζ a).2.1‖^2) :
    ∀ t ∈ Set.Icc a b,
      2*‖(ζ t).2.2.1‖^2-μ = (ζ t).2.2.2.1*‖(ζ t).2.1‖^2 := by
  let F := fun t => (ζ t).1.2.2.2^2 •
    jacobiInnerPerturbation (ζ t).1.1 (ζ t).1.2.1 (ζ t).1.2.2.1
      ((ζ t).1.2.2.2 • (ζ t).2.1^2) (ζ t).2.2.2.2.1
  apply lc_constraint_preserved (fun t => (ζ t).2.1) (fun t => (ζ t).2.2.1)
    F (fun t => (ζ t).2.2.2.1) μ hab _ _ _ hinit
  · intro t ht
    exact (hζ t ht).snd.fst
  · intro t ht
    exact (hζ t ht).snd.snd.fst
  · intro t ht
    exact (hζ t ht).snd.snd.snd.fst

theorem lc_actual_launch_constraint (ζ : ℝ → LCParameterState)
    (p : LCParameters) (A Y B k P : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (h0 : ζ 0 = lcAugmentedLaunch p A Y B k P) :
    ∀ t ∈ Set.Icc 0 r,
      2*‖(ζ t).2.2.1‖^2-(p.1+p.2.1) = (ζ t).2.2.2.1*‖(ζ t).2.1‖^2 := by
  apply lc_augmented_constraint_preserved ζ hr hζ
  rw [h0]
  exact lc_launch_constraint (p.1+p.2.1) A Y B k P

/-- Actual launch solutions satisfy both inner and exterior equations in
one common clock. The energy constraint and fixed parameters are derived
from the launch and augmented ODE. -/
theorem lc_actual_launch_clock_equations (ζ : ℝ → LCParameterState)
    (p : LCParameters) (A Y₀ B k P₀ : ℝ) (T : ℝ → ℝ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : s ∈ Set.Icc 0 r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (h0 : ζ 0 = lcAugmentedLaunch p A Y₀ B k P₀)
    (hne : (ζ s).2.1 ≠ 0)
    (hT : ∀ᶠ t in 𝓝 s, HasDerivAt T (‖(ζ t).2.1‖^2) t) :
    let Z := fun t => (ζ t).2.1
    let W := fun t => (ζ t).2.2.1
    let Y := fun t => (ζ t).2.2.2.2.1
    let P := fun t => (ζ t).2.2.2.2.2
    let F := p.2.2.2^2 • jacobiInnerPerturbation p.1 p.2.1 p.2.2.1
      (p.2.2.2 • Z s^2) (Y s)
    let G := p.2.2.2^3 • jacobiOuterAcceleration p.1 p.2.1 p.2.2.1
      (p.2.2.2 • Z s^2) (Y s)
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      HasDerivAt τ (‖Z s‖^2)⁻¹ (T s) ∧
      (∀ᶠ t in 𝓝 s, τ (T t) = t) ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) ∧
      HasDerivAt (fun t => Z (τ t)^2)
        ((‖Z s‖^2)⁻¹ • (2*Z s*W s)) (T s) ∧
      HasDerivAt (fun t => (‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)))
        ((-(p.1+p.2.1)/‖Z s^2‖^3) • (Z s)^2+F) (T s) ∧
      HasDerivAt (fun t => Y (τ t)) (P s) (T s) ∧
      HasDerivAt (fun t => P (τ t)) G (T s) := by
  dsimp only
  have hp : (ζ s).1 = p := by
    rw [lc_augmented_parameters_constant ζ hζ s hs,h0]
    rfl
  apply lc_common_clock_equations (fun t => (ζ t).2.1) (fun t => (ζ t).2.2.1)
    (fun t => (ζ t).2.2.2.2.1) (fun t => (ζ t).2.2.2.2.2) T s
    (ζ s).2.2.2.1 (p.1+p.2.1) _ _ _ _ _ _ hne
    (lc_actual_launch_constraint ζ p A Y₀ B k P₀ hr hζ h0 s hs) hT
  · exact (hζ s hs).snd.fst
  · have hd : HasDerivAt (fun t => (ζ t).2.2.1)
        (lcAugmentedField (ζ s)).2.2.1 s := (hζ s hs).snd.snd.fst
    simpa only [lcAugmentedField,lcParameterizedField,lcThreeBodyField,hp] using hd
  · exact (hζ s hs).snd.snd.snd.snd.fst
  · have hd : HasDerivAt (fun t => (ζ t).2.2.2.2.2)
        (lcAugmentedField (ζ s)).2.2.2.2.2 s := (hζ s hs).snd.snd.snd.snd.snd
    simpa only [lcAugmentedField,lcParameterizedField,lcThreeBodyField,hp,
      smul_smul,mul_comm] using hd

/-- The integral clock has the required derivative throughout the interior
of a closed solution window; no global extension of the solution is needed. -/
theorem lc_clock_hasDerivAt_on (Z : ℝ → ℂ) {a b t : ℝ}
    (hZ : ContinuousOn Z (Set.Icc a b)) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (lcClock Z a) (‖Z t‖^2) t := by
  have hc : ContinuousOn (fun s => ‖Z s‖^2) (Set.Icc a b) := hZ.norm.pow 2
  have hi : IntervalIntegrable (fun s => ‖Z s‖^2) MeasureTheory.volume a t :=
    (hc.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have ho := hc.mono Set.Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ho.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (ho.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem lc_actual_clock_derivative (ζ : ℝ → LCParameterState) {r s : ℝ}
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hs : s ∈ Set.Ioo 0 r) :
    ∀ᶠ t in 𝓝 s, HasDerivAt (lcClock (fun v => (ζ v).2.1) 0) (‖(ζ t).2.1‖^2) t := by
  have hc : ContinuousOn (fun v => (ζ v).2.1) (Set.Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun v => (ζ v).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact lc_clock_hasDerivAt_on (fun v => (ζ v).2.1) hc ht

theorem newtonKernel_pos_smul (s : ℝ) (z : ℂ) (hs : 0 < s) :
    newtonKernel (s • z) = (s^2)⁻¹ • newtonKernel z := by
  simp only [newtonKernel,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    mul_pow,mul_inv_rev,smul_smul]
  congr 1
  field_simp
  <;> ring

/-- The physical time scale has square equal to the cube of the spatial
scale, as required by Newtonian homogeneity. -/
theorem newton_time_scale (s : ℝ) (hs : 0 < s) :
    0 < s*Real.sqrt s ∧ (s*Real.sqrt s)^2 = s^3 := by
  refine ⟨mul_pos hs (Real.sqrt_pos.mpr hs),?_⟩
  rw [mul_pow,Real.sq_sqrt hs.le]
  ring

theorem lc_inner_scale_cancellation (s κ μ : ℝ) (X F : ℂ)
    (hs : 0 < s) (hκ : κ^2 = s^3) :
    (s/κ^2) • ((-μ) • newtonKernel X+s^2 • F) =
      (-μ) • newtonKernel (s • X)+F := by
  rw [hκ,newtonKernel_pos_smul s X hs]
  apply Complex.ext <;>
    simp only [Complex.smul_re,Complex.smul_im,Complex.add_re,Complex.add_im,
      smul_eq_mul] <;> field_simp <;> ring

theorem lc_outer_scale_cancellation (s κ : ℝ) (G : ℂ)
    (hs : 0 < s) (hκ : κ^2 = s^3) :
    (κ^2)⁻¹ • (s^3 • G) = G := by
  rw [hκ,smul_smul,inv_mul_cancel₀ (pow_ne_zero 3 hs.ne'),one_smul]

theorem hasDerivAt_space_time_rescale (x : ℝ → ℂ) {v : ℂ} {t : ℝ}
    (hx : HasDerivAt x v t) (s κ : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (fun r => s • x (r/κ)) ((s/κ) • v) (κ*t) := by
  have he : t = (κ*t)/κ := by field_simp
  have hd : HasDerivAt (fun r : ℝ => r/κ) (κ⁻¹) (κ*t) := by
    convert (hasDerivAt_id (κ*t)).div_const κ using 1
    · funext r; rfl
    · simp only [one_div]
  have h := (hx.scomp_of_eq (κ*t) hd he).const_smul s
  convert h using 1
  · funext r; rfl
  · simp only [smul_smul,div_eq_mul_inv]

/-- The first and second derivative factors are derived using one spatial
scale and one time scale. -/
theorem space_time_rescaled_equations (x v : ℝ → ℂ) {f : ℂ} {t : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v f t)
    (s κ : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (fun r => s • x (r/κ)) ((s/κ) • v t) (κ*t) ∧
    HasDerivAt (fun r => (s/κ) • v (r/κ)) ((s/κ^2) • f) (κ*t) := by
  refine ⟨hasDerivAt_space_time_rescale x hx s κ hκ,?_⟩
  have h := hasDerivAt_space_time_rescale v hv (s/κ) κ hκ
  convert h using 1
  congr 1
  field_simp

/-- Rescale the inner separation and the common time, leaving the exterior
Jacobi position unscaled. All four equations become the original Jacobi
equations at the rescaled time. -/
theorem scaled_jacobi_equations (a b c σ κ : ℝ) (X V Y P : ℝ → ℂ) {t : ℝ}
    (hσ : 0 < σ) (hκ : κ ≠ 0) (hscale : κ^2 = σ^3)
    (hX : HasDerivAt X (V t) t) (hY : HasDerivAt Y (P t) t)
    (hV : HasDerivAt V (-(a+b) • newtonKernel (X t)+
      σ^2 • jacobiInnerPerturbation a b c (σ • X t) (Y t)) t)
    (hP : HasDerivAt P (σ^3 • jacobiOuterAcceleration a b c (σ • X t) (Y t)) t) :
    let u := fun r => σ • X (r/κ)
    let v := fun r => (σ/κ) • V (r/κ)
    let y := fun r => Y (r/κ)
    let p := fun r => κ⁻¹ • P (r/κ)
    HasDerivAt u (v (κ*t)) (κ*t) ∧
    HasDerivAt y (p (κ*t)) (κ*t) ∧
    HasDerivAt v (-(a+b) • newtonKernel (u (κ*t))+
      jacobiInnerPerturbation a b c (u (κ*t)) (y (κ*t))) (κ*t) ∧
    HasDerivAt p (jacobiOuterAcceleration a b c (u (κ*t)) (y (κ*t))) (κ*t) := by
  dsimp only
  have ht : (κ*t)/κ = t := by field_simp
  rw [ht]
  obtain ⟨hu,hv⟩ := space_time_rescaled_equations X V hX hV σ κ hκ
  obtain ⟨hy,hp⟩ := space_time_rescaled_equations Y P hY hP 1 κ hκ
  rw [lc_inner_scale_cancellation σ κ (a+b) (X t)
    (jacobiInnerPerturbation a b c (σ • X t) (Y t)) hσ hscale] at hv
  simp only [one_smul,one_div] at hy hp
  rw [lc_outer_scale_cancellation σ κ _ hσ hscale] at hp
  exact ⟨hu,hy,hv,hp⟩

/-- The scaled chart yields each body's Newtonian equations after centered
reconstruction. This is pointwise, so it can be applied throughout an
ordinary open time interval. -/
theorem scaled_jacobi_newton (a b c σ κ : ℝ) (X V Y P : ℝ → ℂ) {t : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hσ : 0 < σ) (hκ : κ ≠ 0) (hscale : κ^2 = σ^3)
    (hX : HasDerivAt X (V t) t) (hY : HasDerivAt Y (P t) t)
    (hV : HasDerivAt V (-(a+b) • newtonKernel (X t)+
      σ^2 • jacobiInnerPerturbation a b c (σ • X t) (Y t)) t)
    (hP : HasDerivAt P (σ^3 • jacobiOuterAcceleration a b c (σ • X t) (Y t)) t) :
    let q := fun r => jacobiPositions a b c (σ • X (r/κ)) (Y (r/κ))
    let v := fun r => jacobiPositions a b c ((σ/κ) • V (r/κ)) (κ⁻¹ • P (r/κ))
    ∀ i : Body, HasDerivAt (fun r => q r i) (v (κ*t) i) (κ*t) ∧
      HasDerivAt (fun r => v r i) (force (![a,b,c] : Mass) (q (κ*t)) i) (κ*t) := by
  obtain ⟨hu,hy,hv,hp⟩ := scaled_jacobi_equations a b c σ κ X V Y P
    hσ hκ hscale hX hY hV hP
  exact jacobi_solution_newton a b c (fun r => σ • X (r/κ))
    (fun r => Y (r/κ)) (fun r => (σ/κ) • V (r/κ))
    (fun r => κ⁻¹ • P (r/κ)) hab hM hu hy hv hp

set_option maxHeartbeats 800000 in
/-- An actual LC launch solution reconstructs the Newtonian equations at
each ordinary interior point, using the integral clock and physical scale. -/
theorem lc_actual_launch_local_newton (ζ : ℝ → LCParameterState)
    (a b c σ κ A Y₀ B k P₀ : ℝ) {r s : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hσ : 0 < σ) (hκ : κ ≠ 0) (hscale : κ^2 = σ^3)
    (hs : s ∈ Set.Ioo 0 r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (h0 : ζ 0 = lcAugmentedLaunch (a,b,c,σ) A Y₀ B k P₀)
    (hne : (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      HasDerivAt τ (‖(ζ s).2.1‖^2)⁻¹ (T s) ∧
      (∀ᶠ t in 𝓝 s, τ (T t) = t) ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) ∧
      let q := fun t => jacobiPositions a b c
        (σ • (ζ (τ (t/κ))).2.1^2) (ζ (τ (t/κ))).2.2.2.2.1
      let v := fun t => jacobiPositions a b c
        ((σ/κ) • ((‖(ζ (τ (t/κ))).2.1‖^2)⁻¹ •
          (2*(ζ (τ (t/κ))).2.1*(ζ (τ (t/κ))).2.2.1)))
        (κ⁻¹ • (ζ (τ (t/κ))).2.2.2.2.2)
      ∀ i : Body, HasDerivAt (fun t => q t i) (v (κ*T s) i) (κ*T s) ∧
        HasDerivAt (fun t => v t i) (force (![a,b,c] : Mass) (q (κ*T s)) i) (κ*T s) := by
  dsimp only
  let T := lcClock (fun t => (ζ t).2.1) 0
  obtain ⟨τ,hτ,hdτ,hleft,hright,hX,hV,hY,hP⟩ :=
    lc_actual_launch_clock_equations ζ (a,b,c,σ) A Y₀ B k P₀ T
      (le_of_lt (lt_trans hs.1 hs.2)) ⟨hs.1.le,hs.2.le⟩ hζ h0 hne
      (lc_actual_clock_derivative ζ hζ hs)
  refine ⟨τ,hτ,hdτ,hleft,hright,?_⟩
  dsimp only [T] at hτ hX hV hY hP
  apply scaled_jacobi_newton a b c σ κ
    (fun t => (ζ (τ t)).2.1^2)
    (fun t => (‖(ζ (τ t)).2.1‖^2)⁻¹ • (2*(ζ (τ t)).2.1*(ζ (τ t)).2.2.1))
    (fun t => (ζ (τ t)).2.2.2.2.1) (fun t => (ζ (τ t)).2.2.2.2.2)
    hab hM hσ hκ hscale
  · simpa only [hτ] using hX
  · simpa only [hτ] using hY
  · simpa only [hτ,newtonKernel,smul_smul,div_eq_mul_inv] using hV
  · simpa only [hτ] using hP

/-- A single inverse on the open physical-time window. Its values outside
that window are irrelevant to the reconstructed trajectory. -/
def lcWindowInverse (T : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  Function.invFunOn T (Set.Ioo a b)

theorem lc_window_inverse (T : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn T (Set.Icc a b)) (hm : StrictMonoOn T (Set.Icc a b)) :
    (∀ t ∈ Set.Ioo a b, lcWindowInverse T a b (T t) = t) ∧
    (∀ u ∈ Set.Ioo (T a) (T b), lcWindowInverse T a b u ∈ Set.Ioo a b ∧
      T (lcWindowInverse T a b u) = u) := by
  have hi : Set.InjOn T (Set.Ioo a b) := hm.injOn.mono Set.Ioo_subset_Icc_self
  refine ⟨hi.leftInvOn_invFunOn,?_⟩
  intro u hu
  have he : u ∈ T '' Set.Ioo a b := by
    rw [hc.image_Ioo_of_strictMonoOn hab hm]
    exact hu
  exact Function.invFunOn_pos he

/-- Every continuous local inverse agrees near its base point with the
single window inverse. This permits differential equations to be glued
without choosing an unrelated time parametrization at each point. -/
theorem lc_window_inverse_eventually_eq (T τ : ℝ → ℝ) {a b s : ℝ}
    (hm : StrictMonoOn T (Set.Icc a b)) (hs : s ∈ Set.Ioo a b)
    (hτ : τ (T s) = s) (hc : ContinuousAt τ (T s))
    (hright : ∀ᶠ u in 𝓝 (T s), T (τ u) = u) :
    lcWindowInverse T a b =ᶠ[𝓝 (T s)] τ := by
  have hi : Set.InjOn T (Set.Ioo a b) := hm.injOn.mono Set.Ioo_subset_Icc_self
  have hmem : ∀ᶠ u in 𝓝 (T s), τ u ∈ Set.Ioo a b :=
    hc (isOpen_Ioo.mem_nhds (show τ (T s) ∈ Set.Ioo a b by rw [hτ]; exact hs))
  filter_upwards [hmem,hright] with u hu he
  have h := hi.leftInvOn_invFunOn hu
  change lcWindowInverse T a b (T (τ u)) = τ u at h
  rw [he] at h
  exact h

theorem lc_window_inverse_hasDerivAt (Z : ℝ → ℂ) (T : ℝ → ℝ) {a b s : ℝ}
    (hm : StrictMonoOn T (Set.Icc a b)) (hs : s ∈ Set.Ioo a b)
    (hZ : ContinuousAt Z s) (hne : Z s ≠ 0)
    (hT : ∀ᶠ t in 𝓝 s, HasDerivAt T (‖Z t‖^2) t) :
    HasDerivAt (lcWindowInverse T a b) (‖Z s‖^2)⁻¹ (T s) := by
  obtain ⟨τ,hτ,hd,hleft,hright⟩ := lc_clock_local_inverse Z T s hZ hne hT
  exact hd.congr_of_eventuallyEq
    (lc_window_inverse_eventually_eq T τ hm hs hτ hd.continuousAt hright)

theorem lc_integral_clock_continuousOn (Z : ℝ → ℂ) {a b : ℝ}
    (hab : a ≤ b) (hZ : ContinuousOn Z (Set.Icc a b)) :
    ContinuousOn (lcClock Z a) (Set.Icc a b) := by
  have hi : IntervalIntegrable (fun t => ‖Z t‖^2) MeasureTheory.volume a b :=
    (hZ.norm.pow 2).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
  rw [Set.uIcc_of_le hab] at h
  exact h

theorem lc_actual_integral_clock_strictMono (ζ : ℝ → LCParameterState) {r : ℝ}
    (hr : 0 ≤ r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hne : ∀ t ∈ Set.Ioo 0 r, (ζ t).2.1 ≠ 0) :
    StrictMonoOn (lcClock (fun t => (ζ t).2.1) 0) (Set.Icc 0 r) := by
  have hc : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun v => (ζ v).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  exact lc_clock_strictMonoOn (fun t => (ζ t).2.1) _
    (lc_integral_clock_continuousOn _ hr hc)
    (fun t ht => lc_clock_hasDerivAt_on _ hc ht) hne

def lcPhysicalPositions (ζ : ℝ → LCParameterState) (a b c σ κ : ℝ)
    (τ : ℝ → ℝ) (t : ℝ) : State :=
  jacobiPositions a b c (σ • (ζ (τ (t/κ))).2.1^2) (ζ (τ (t/κ))).2.2.2.2.1

def lcPhysicalVelocities (ζ : ℝ → LCParameterState) (a b c σ κ : ℝ)
    (τ : ℝ → ℝ) (t : ℝ) : State :=
  jacobiPositions a b c
    ((σ/κ) • ((‖(ζ (τ (t/κ))).2.1‖^2)⁻¹ •
      (2*(ζ (τ (t/κ))).2.1*(ζ (τ (t/κ))).2.2.1)))
    (κ⁻¹ • (ζ (τ (t/κ))).2.2.2.2.2)

theorem newton_equations_congr (m : Mass) (q v q' v' : ℝ → State) {t : ℝ}
    (hq : q' =ᶠ[𝓝 t] q) (hv : v' =ᶠ[𝓝 t] v)
    (h : ∀ i : Body, HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force m (q t) i) t) :
    ∀ i : Body, HasDerivAt (fun s => q' s i) (v' t i) t ∧
      HasDerivAt (fun s => v' s i) (force m (q' t) i) t := by
  intro i
  have hqi : (fun s => q' s i) =ᶠ[𝓝 t] (fun s => q s i) :=
    hq.mono (fun s hs => congrFun hs i)
  have hvi : (fun s => v' s i) =ᶠ[𝓝 t] (fun s => v s i) :=
    hv.mono (fun s hs => congrFun hs i)
  rw [hq.self_of_nhds,hv.self_of_nhds]
  exact ⟨(h i).1.congr_of_eventuallyEq hqi,(h i).2.congr_of_eventuallyEq hvi⟩

set_option maxHeartbeats 800000 in
/-- One fixed inverse clock reconstructs the Newtonian equations at all
interior points of the same noncollision LC solution. -/
theorem lc_actual_launch_window_newton (ζ : ℝ → LCParameterState)
    (a b c σ κ A Y₀ B k P₀ : ℝ) {r : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hσ : 0 < σ) (hκ : κ ≠ 0) (hscale : κ^2 = σ^3)
    (hr : 0 ≤ r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (h0 : ζ 0 = lcAugmentedLaunch (a,b,c,σ) A Y₀ B k P₀)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    let τ := lcWindowInverse T 0 r
    let q := lcPhysicalPositions ζ a b c σ κ τ
    let v := lcPhysicalVelocities ζ a b c σ κ τ
    ∀ s ∈ Set.Ioo 0 r, ∀ i : Body,
      HasDerivAt (fun t => q t i) (v (κ*T s) i) (κ*T s) ∧
      HasDerivAt (fun t => v t i) (force (![a,b,c] : Mass) (q (κ*T s)) i) (κ*T s) := by
  dsimp only
  intro s hs
  let T := lcClock (fun t => (ζ t).2.1) 0
  obtain ⟨τ,hτ,hdτ,hleft,hright,hnewton⟩ :=
    lc_actual_launch_local_newton ζ a b c σ κ A Y₀ B k P₀ hab hM hσ hκ hscale
      hs hζ h0 (hne s hs)
  have hm := lc_actual_integral_clock_strictMono ζ hr hζ hne
  have he := lc_window_inverse_eventually_eq T τ hm hs hτ hdτ.continuousAt hright
  have ht : (κ*T s)/κ = T s := by field_simp
  have hc : Tendsto (fun t : ℝ => t/κ) (𝓝 (κ*T s)) (𝓝 (T s)) := by
    have hc' : ContinuousAt (fun t : ℝ => t/κ) (κ*T s) := by fun_prop
    change Tendsto _ _ (𝓝 ((κ*T s)/κ)) at hc'
    rw [ht] at hc'
    exact hc'
  have he' : ∀ᶠ t in 𝓝 (κ*T s), lcWindowInverse T 0 r (t/κ) = τ (t/κ) := hc he
  apply newton_equations_congr (![a,b,c] : Mass)
    (lcPhysicalPositions ζ a b c σ κ τ) (lcPhysicalVelocities ζ a b c σ κ τ)
    (lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r))
    (lcPhysicalVelocities ζ a b c σ κ (lcWindowInverse T 0 r)) _ _ hnewton
  · filter_upwards [he'] with t ht
    simp only [lcPhysicalPositions,ht]
  · filter_upwards [he'] with t ht
    simp only [lcPhysicalVelocities,ht]

set_option maxHeartbeats 800000 in
theorem lc_actual_launch_physical_interval (ζ : ℝ → LCParameterState)
    (a b c σ κ A Y₀ B k P₀ : ℝ) {r : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hσ : 0 < σ) (hκ : 0 < κ) (hscale : κ^2 = σ^3)
    (hr : 0 ≤ r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (h0 : ζ 0 = lcAugmentedLaunch (a,b,c,σ) A Y₀ B k P₀)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    let τ := lcWindowInverse T 0 r
    let q := lcPhysicalPositions ζ a b c σ κ τ
    let v := lcPhysicalVelocities ζ a b c σ κ τ
    ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r), ∀ i : Body,
      HasDerivAt (fun u => q u i) (v t i) t ∧
      HasDerivAt (fun u => v u i) (force (![a,b,c] : Mass) (q t) i) t := by
  dsimp only
  intro t ht
  let T := lcClock (fun t => (ζ t).2.1) 0
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro s hs
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ s).2.2.1 s := (hζ s hs).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hc := lc_integral_clock_continuousOn _ hr hcZ
  have hm := lc_actual_integral_clock_strictMono ζ hr hζ hne
  have hu : t/κ ∈ Set.Ioo (T 0) (T r) := by
    constructor
    · apply (lt_div_iff₀ hκ).mpr
      simpa only [mul_comm] using ht.1
    · apply (div_lt_iff₀ hκ).mpr
      simpa only [mul_comm] using ht.2
  obtain ⟨hs,he⟩ := (lc_window_inverse T hr hc hm).2 (t/κ) hu
  have ht' : κ*T (lcWindowInverse T 0 r (t/κ)) = t := by
    rw [he]
    field_simp
  have h := lc_actual_launch_window_newton ζ a b c σ κ A Y₀ B k P₀
    hab hM hσ hκ.ne' hscale hr hζ h0 hne (lcWindowInverse T 0 r (t/κ)) hs
  change ∀ i : Body, HasDerivAt
    (fun u => lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r) u i)
    (lcPhysicalVelocities ζ a b c σ κ (lcWindowInverse T 0 r) t i) t ∧
    HasDerivAt (fun u => lcPhysicalVelocities ζ a b c σ κ (lcWindowInverse T 0 r) u i)
      (force (![a,b,c] : Mass) (lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r) t) i) t
  change ∀ i : Body, HasDerivAt _ _ (κ*T (lcWindowInverse T 0 r (t/κ))) ∧
    HasDerivAt _ _ (κ*T (lcWindowInverse T 0 r (t/κ))) at h
  rw [ht'] at h
  exact h

theorem lcPhysicalPositions_eq_chart (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) (τ : ℝ → ℝ) (t : ℝ)
    (hp : (ζ (τ (t/κ))).1 = (a,b,c,σ)) :
    lcPhysicalPositions ζ a b c σ κ τ t = lcPositions (ζ (τ (t/κ))) := by
  simp only [lcPhysicalPositions,jacobiPositions,lcPositions,hp]

theorem lcPhysical_centered (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) (τ : ℝ → ℝ) (t : ℝ) (hM : a+b+c ≠ 0) :
    (∑ i : Body, (![a,b,c] : Mass) i • lcPhysicalPositions ζ a b c σ κ τ t i) = 0 ∧
    (∑ i : Body, (![a,b,c] : Mass) i • lcPhysicalVelocities ζ a b c σ κ τ t i) = 0 := by
  exact ⟨centeredRelativeState_centered a b c _ _ hM,
    centeredRelativeState_centered a b c _ _ hM⟩

theorem lc_actual_physical_inverse_mem (ζ : ℝ → LCParameterState) {r κ t : ℝ}
    (hr : 0 ≤ r) (hκ : 0 < κ)
    (hζ : ∀ s ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ s)) s)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0)
    (ht : t ∈ Set.Ioo (κ*lcClock (fun s => (ζ s).2.1) 0 0)
      (κ*lcClock (fun s => (ζ s).2.1) 0 r)) :
    lcWindowInverse (lcClock (fun s => (ζ s).2.1) 0) 0 r (t/κ) ∈ Set.Ioo 0 r := by
  have hcZ : ContinuousOn (fun s => (ζ s).2.1) (Set.Icc 0 r) := by
    intro s hs
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ s).2.2.1 s := (hζ s hs).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hc := lc_integral_clock_continuousOn _ hr hcZ
  have hm := lc_actual_integral_clock_strictMono ζ hr hζ hne
  apply ((lc_window_inverse _ hr hc hm).2 (t/κ) _).1
  constructor
  · apply (lt_div_iff₀ hκ).mpr
    simpa only [mul_comm] using ht.1
  · apply (div_lt_iff₀ hκ).mpr
    simpa only [mul_comm] using ht.2

theorem lc_actual_physical_collisionFree (ζ : ℝ → LCParameterState)
    (a b c σ κ A Y₀ B k P₀ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hσ : σ ≠ 0) (hκ : 0 < κ)
    (hζ : ∀ s ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ s)) s)
    (h0 : ζ 0 = lcAugmentedLaunch (a,b,c,σ) A Y₀ B k P₀)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0)
    (ha : ∀ s ∈ Set.Ioo 0 r, LCAdmissible (ζ s)) :
    let T := lcClock (fun s => (ζ s).2.1) 0
    ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r),
      CollisionFree (lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r) t) := by
  dsimp only
  intro t ht
  let τ := lcWindowInverse (lcClock (fun s => (ζ s).2.1) 0) 0 r
  have hs : τ (t/κ) ∈ Set.Ioo 0 r := lc_actual_physical_inverse_mem ζ hr hκ hζ hne ht
  have hp : (ζ (τ (t/κ))).1 = (a,b,c,σ) := by
    rw [lc_augmented_parameters_constant ζ hζ _ ⟨hs.1.le,hs.2.le⟩,h0]
    rfl
  rw [lcPhysicalPositions_eq_chart ζ a b c σ κ τ t hp]
  apply lcPositions_collisionFree _ (ha _ hs) _ (hne _ hs)
  rw [hp]
  exact hσ

/-- Central pair forces exert zero total torque about the origin. -/
theorem force_total_torque (m : Mass) (q : State) :
    ∑ i : Body, m i * (star (q i)*force m q i).im = 0 := by
  obtain ⟨h0,h1,h2⟩ := force_kernel_three m q
  rw [Fin.sum_univ_three,h0,h1,h2]
  simp only [newtonKernel,Complex.mul_im,Complex.star_def,Complex.conj_re,
    Complex.conj_im,Complex.smul_re,Complex.smul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,smul_eq_mul]
  ring

theorem newton_angularMomentum_hasDerivAt (m : Mass) (q v : ℝ → State) {t : ℝ}
    (hq : ∀ i : Body, HasDerivAt (fun s => q s i) (v t i) t)
    (hv : ∀ i : Body, HasDerivAt (fun s => v s i) (force m (q t) i) t) :
    HasDerivAt (fun s => angularMomentum m (q s) (v s)) 0 t := by
  have hd : ∀ i : Body, HasDerivAt (fun s => m i * (star (q s i)*v s i).im)
      (m i * (star (q t i)*force m (q t) i).im) t := by
    intro i
    simpa only [cross_eq_im] using
      (complex_angular_derivative (fun s => q s i) (fun s => v s i)
        (force m (q t) i) t (hq i) (hv i)).const_mul (m i)
  have hz := force_total_torque m (q t)
  rw [Fin.sum_univ_three] at hz
  convert ((hd 0).add (hd 1)).add (hd 2) using 1
  · funext s
    simp only [angularMomentum,Fin.sum_univ_three,Pi.add_apply]
  · exact hz.symm

theorem newton_angularMomentum_constant (m : Mass) (q v : ℝ → State) {a b : ℝ}
    (h : ∀ t ∈ Set.Icc a b, ∀ i : Body,
      HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force m (q t) i) t) :
    ∀ t ∈ Set.Icc a b, angularMomentum m (q t) (v t) = angularMomentum m (q a) (v a) := by
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => angularMomentum m (q s) (v s)) 0 t := by
    intro t ht
    exact newton_angularMomentum_hasDerivAt m q v
      (fun i => (h t ht i).1) (fun i => (h t ht i).2)
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)

theorem newton_angularMomentum_constant_Ioo (m : Mass) (q v : ℝ → State)
    {a b s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
    (h : ∀ u ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun r => q r i) (v u i) u ∧
      HasDerivAt (fun r => v r i) (force m (q u) i) u) :
    angularMomentum m (q t) (v t) = angularMomentum m (q s) (v s) := by
  by_cases hst : s ≤ t
  · apply newton_angularMomentum_constant m q v (a := s) (b := t) _ t ⟨hst,le_rfl⟩
    intro u hu
    exact h u ⟨lt_of_lt_of_le hs.1 hu.1,lt_of_le_of_lt hu.2 ht.2⟩
  · symm
    apply newton_angularMomentum_constant m q v (a := t) (b := s) _ s
      ⟨(le_of_not_ge hst),le_rfl⟩
    intro u hu
    exact h u ⟨lt_of_lt_of_le ht.1 hu.1,lt_of_le_of_lt hu.2 hs.2⟩

/-- The two reduced masses diagonalize angular momentum in centered
Jacobi coordinates. -/
theorem jacobiPositions_angularMomentum (a b c : ℝ) (u y du dy : ℂ)
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0) :
    angularMomentum (![a,b,c] : Mass) (jacobiPositions a b c u y)
      (jacobiPositions a b c du dy) =
      (a*b/(a+b))*(star u*du).im + (c*(a+b)/(a+b+c))*(star y*dy).im := by
  simp only [angularMomentum,Fin.sum_univ_three,jacobiPositions,centeredRelativeState,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp
  <;> ring

theorem jacobi_launch_angularMomentum (a b c σ κ A Y B k P : ℝ)
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0) :
    angularMomentum (![a,b,c] : Mass)
      (jacobiPositions a b c (-σ : ℂ) (Y : ℂ))
      (jacobiPositions a b c ((σ/κ) • ((A : ℂ)+(P : ℂ)*Complex.I))
        (κ⁻¹ • ((B : ℂ)+(k*P : ℝ)*Complex.I))) =
      (P/κ)*(-(a*b*σ^2/(a+b))+c*(a+b)*Y*k/(a+b+c)) := by
  rw [jacobiPositions_angularMomentum a b c _ _ _ _ hab hM]
  simp only [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.smul_re,Complex.smul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.mul_re,smul_eq_mul]
  ring

/-- The exterior transverse velocity required by zero angular momentum.
The identity is valid for arbitrary radial launch velocities A and B. -/
theorem jacobi_launch_zeroAngular (a b c σ κ A Y B k P : ℝ)
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hk : c*(a+b)^2*Y*k = a*b*(a+b+c)*σ^2) :
    angularMomentum (![a,b,c] : Mass)
      (jacobiPositions a b c (-σ : ℂ) (Y : ℂ))
      (jacobiPositions a b c ((σ/κ) • ((A : ℂ)+(P : ℂ)*Complex.I))
        (κ⁻¹ • ((B : ℂ)+(k*P : ℝ)*Complex.I))) = 0 := by
  rw [jacobi_launch_angularMomentum a b c σ κ A Y B k P hab hM]
  have hz : -(a*b*σ^2/(a+b))+c*(a+b)*Y*k/(a+b+c) = 0 := by
    field_simp
    nlinarith [hk]
  rw [hz,mul_zero]

def lcZeroAngularSlope (a b c σ Y : ℝ) : ℝ :=
  a*b*(a+b+c)*σ^2/(c*(a+b)^2*Y)

theorem lcZeroAngularSlope_identity (a b c σ Y : ℝ)
    (hab : a+b ≠ 0) (hc : c ≠ 0) (hY : Y ≠ 0) :
    c*(a+b)^2*Y*lcZeroAngularSlope a b c σ Y = a*b*(a+b+c)*σ^2 := by
  unfold lcZeroAngularSlope
  field_simp

theorem jacobi_launch_zeroAngular_explicit (a b c σ κ A Y B P : ℝ)
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0) (hc : c ≠ 0) (hY : Y ≠ 0) :
    angularMomentum (![a,b,c] : Mass)
      (jacobiPositions a b c (-σ : ℂ) (Y : ℂ))
      (jacobiPositions a b c ((σ/κ) • ((A : ℂ)+(P : ℂ)*Complex.I))
        (κ⁻¹ • ((B : ℂ)+(lcZeroAngularSlope a b c σ Y*P : ℝ)*Complex.I))) = 0 :=
  jacobi_launch_zeroAngular a b c σ κ A Y B (lcZeroAngularSlope a b c σ Y) P
    hab hM (lcZeroAngularSlope_identity a b c σ Y hab hc hY)

/-- The open-window inverse converges to the initial regularized time at
the initial physical endpoint, even though its value there is unspecified. -/
theorem lc_window_inverse_tendsto_left (T : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn T (Set.Icc a b))
    (hm : StrictMonoOn T (Set.Icc a b)) :
    Tendsto (lcWindowInverse T a b) (𝓝[Set.Ioo (T a) (T b)] (T a)) (𝓝 a) := by
  have hinv := (lc_window_inverse T hab.le hc hm).2
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_trans hl (hinv t ht).1.1
  · intro u hu
    obtain ⟨x,hax,hxu⟩ := exists_between (lt_min hab hu)
    have hxb : x < b := lt_of_lt_of_le hxu (min_le_left _ _)
    have hxu' : x < u := lt_of_lt_of_le hxu (min_le_right _ _)
    have hTx : T a < T x := hm ⟨le_rfl,hab.le⟩ ⟨hax.le,hxb.le⟩ hax
    have hupper : ∀ᶠ t in 𝓝[Set.Ioo (T a) (T b)] (T a), t < T x :=
      (eventually_lt_nhds hTx).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hupper] with t ht htt
    obtain ⟨hi,he⟩ := hinv t ht
    have hix : lcWindowInverse T a b t < x := by
      by_contra hn
      have hv := hm.monotoneOn ⟨hax.le,hxb.le⟩ ⟨hi.1.le,hi.2.le⟩ (le_of_not_gt hn)
      rw [he] at hv
      exact (not_le_of_gt htt) hv
    exact hix.trans hxu'

theorem lc_window_inverse_scaled_tendsto_left (T : ℝ → ℝ) {a b κ : ℝ}
    (hab : a < b) (hκ : 0 < κ) (hc : ContinuousOn T (Set.Icc a b))
    (hm : StrictMonoOn T (Set.Icc a b)) :
    Tendsto (fun t => lcWindowInverse T a b (t/κ))
      (𝓝[Set.Ioo (κ*T a) (κ*T b)] (κ*T a)) (𝓝 a) := by
  have hd : Tendsto (fun t : ℝ => t/κ)
      (𝓝[Set.Ioo (κ*T a) (κ*T b)] (κ*T a))
      (𝓝[Set.Ioo (T a) (T b)] (T a)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hcont : ContinuousAt (fun t : ℝ => t/κ) (κ*T a) := by fun_prop
      have he : (κ*T a)/κ = T a := by field_simp
      change Tendsto _ _ (𝓝 ((κ*T a)/κ)) at hcont
      rw [he] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      constructor
      · apply (lt_div_iff₀ hκ).mpr
        simpa only [mul_comm] using ht.1
      · apply (div_lt_iff₀ hκ).mpr
        simpa only [mul_comm] using ht.2
  exact (lc_window_inverse_tendsto_left T hab hc hm).comp hd

theorem lcPhysical_tendsto {l : Filter ℝ} (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) (τ : ℝ → ℝ) (z : LCParameterState)
    (hz : z.2.1 ≠ 0)
    (h : Tendsto (fun t => ζ (τ (t/κ))) l (𝓝 z)) :
    Tendsto (lcPhysicalPositions ζ a b c σ κ τ) l
      (𝓝 (jacobiPositions a b c (σ • z.2.1^2) z.2.2.2.2.1)) ∧
    Tendsto (lcPhysicalVelocities ζ a b c σ κ τ) l
      (𝓝 (jacobiPositions a b c
        ((σ/κ) • ((‖z.2.1‖^2)⁻¹ • (2*z.2.1*z.2.2.1)))
        (κ⁻¹ • z.2.2.2.2.2))) := by
  have hn : ‖z.2.1‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hq : ContinuousAt (fun w : LCParameterState =>
      jacobiPositions a b c (σ • w.2.1^2) w.2.2.2.2.1) z := by
    apply continuousAt_pi.2
    intro i
    fin_cases i <;> dsimp [jacobiPositions,centeredRelativeState] <;> fun_prop
  have hv : ContinuousAt (fun w : LCParameterState =>
      jacobiPositions a b c ((σ/κ) • ((‖w.2.1‖^2)⁻¹ • (2*w.2.1*w.2.2.1)))
        (κ⁻¹ • w.2.2.2.2.2)) z := by
    apply continuousAt_pi.2
    intro i
    fin_cases i <;> dsimp [jacobiPositions,centeredRelativeState] <;> fun_prop
  exact ⟨hq.tendsto.comp h,hv.tendsto.comp h⟩

set_option maxHeartbeats 800000 in
/-- The physical trajectory approaches the explicitly reconstructed launch
at its initial endpoint, from inside its ordinary time window. -/
theorem lc_actual_launch_endpoint (ζ : ℝ → LCParameterState)
    (a b c σ κ A Y B k P : ℝ) {r : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hζ : ∀ s ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ s)) s)
    (h0 : ζ 0 = lcAugmentedLaunch (a,b,c,σ) A Y B k P)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    let τ := lcWindowInverse T 0 r
    let l := 𝓝[Set.Ioo (κ*T 0) (κ*T r)] (κ*T 0)
    Tendsto (lcPhysicalPositions ζ a b c σ κ τ) l
      (𝓝 (jacobiPositions a b c (-σ : ℂ) (Y : ℂ))) ∧
    Tendsto (lcPhysicalVelocities ζ a b c σ κ τ) l
      (𝓝 (jacobiPositions a b c ((σ/κ) • ((A : ℂ)+(P : ℂ)*Complex.I))
        (κ⁻¹ • ((B : ℂ)+(k*P : ℝ)*Complex.I)))) := by
  dsimp only
  let T := lcClock (fun t => (ζ t).2.1) 0
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hc := lc_integral_clock_continuousOn _ hr.le hcZ
  have hm := lc_actual_integral_clock_strictMono ζ hr.le hζ hne
  have hinv := lc_window_inverse_scaled_tendsto_left T hr hκ hc hm
  have hstate := (hζ 0 ⟨le_rfl,hr.le⟩).continuousAt.tendsto.comp hinv
  rw [h0] at hstate
  have hz : (lcAugmentedLaunch (a,b,c,σ) A Y B k P).2.1 ≠ 0 := by
    exact Complex.I_ne_zero
  obtain ⟨hq,hv⟩ := lcPhysical_tendsto ζ a b c σ κ (lcWindowInverse T 0 r)
    (lcAugmentedLaunch (a,b,c,σ) A Y B k P) hz hstate
  constructor
  · convert hq using 1
    congr 2
    simp [lcAugmentedLaunch,lcLaunchState]
  · change Tendsto _ _ (𝓝 (jacobiPositions a b c
      ((σ/κ) • ((‖(lcLaunchState (a+b) A Y B k P).1‖^2)⁻¹ •
        (2*(lcLaunchState (a+b) A Y B k P).1*(lcLaunchState (a+b) A Y B k P).2.1)))
      (κ⁻¹ • ((B : ℂ)+(k*P : ℝ)*Complex.I)))) at hv
    rw [lc_launch_velocity] at hv
    simpa only [lcLaunchState,Complex.norm_I,one_pow,inv_one,one_smul] using hv

/-- Conservation on an open interval and a one-sided initial limit fix
the value of angular momentum, without evaluating the trajectory outside
its physical domain. -/
theorem newton_zeroAngular_of_endpoint (m : Mass) (q v : ℝ → State)
    (q₀ v₀ : State) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force m (q t) i) t)
    (hq : Tendsto q (𝓝[Set.Ioo a b] a) (𝓝 q₀))
    (hv : Tendsto v (𝓝[Set.Ioo a b] a) (𝓝 v₀))
    (hL : angularMomentum m q₀ v₀ = 0) :
    ∀ t ∈ Set.Ioo a b, angularMomentum m (q t) (v t) = 0 := by
  haveI : NeBot (𝓝[Set.Ioo a b] a) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl,hab.le⟩)
  have hc : Continuous (fun z : State × State => angularMomentum m z.1 z.2) := by
    unfold angularMomentum
    fun_prop
  have hlim : Tendsto (fun s => angularMomentum m (q s) (v s))
      (𝓝[Set.Ioo a b] a) (𝓝 0) := by
    have hl := hc.continuousAt.tendsto.comp (hq.prodMk_nhds hv)
    rw [hL] at hl
    exact hl
  intro t ht
  have he : (fun s => angularMomentum m (q s) (v s)) =ᶠ[𝓝[Set.Ioo a b] a]
      (fun _ => angularMomentum m (q t) (v t)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact newton_angularMomentum_constant_Ioo m q v ht hs h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hlim

end ACS4

