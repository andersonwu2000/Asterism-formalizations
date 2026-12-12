import ACS4.RadialReference

/-!
# The aligned event is the first collinearity after the launch

`radialNonpositive_exists_event` produces an aligned (same-ray) event on
nearby actual LC solutions, but does not exclude an earlier collinearity.
Here the whole launch window is controlled:

* near the launch, the divided aligned real coordinate grows linearly,
  because its derivative `Re W / P` is uniformly close to the reference
  inner velocity response, and the exterior imaginary part grows at most
  like a small multiple of the elapsed time;
* away from the launch, the previously proved positive response applies;
* the aligned imaginary coordinate is positive before the collar and
  strictly decreasing on it.

Consequently `Im (conj Y * Z^2)`, the LC collinearity quantity, is nonzero
on the whole open interval between the launch and the event.
-/

noncomputable section
namespace ACS4
open Filter Topology

/-- Real part of the regularized inner velocity `W`. -/
def lcRealInnerVelocity : LCParameterState →L[ℝ] ℝ where
  toFun z := z.2.2.1.re
  map_add' x y := by rfl
  map_smul' c z := by simp
  cont := by fun_prop

@[simp] theorem lcRealInnerVelocity_apply (z : LCParameterState) :
    lcRealInnerVelocity z = z.2.2.1.re := rfl

/-- Imaginary part of the exterior momentum `Pext`. -/
def lcImagExteriorVelocity : LCParameterState →L[ℝ] ℝ where
  toFun z := z.2.2.2.2.2.im
  map_add' x y := by rfl
  map_smul' c z := by simp
  cont := by fun_prop

@[simp] theorem lcImagExteriorVelocity_apply (z : LCParameterState) :
    lcImagExteriorVelocity z = z.2.2.2.2.2.im := rfl

theorem lcRealInnerVelocity_reflect (z : LCParameterState) :
    lcRealInnerVelocity (lcAugmentedReflect z) = -lcRealInnerVelocity z := by
  simp [lcAugmentedReflect, lcReflect]

theorem lcImagExteriorVelocity_reflect (z : LCParameterState) :
    lcImagExteriorVelocity (lcAugmentedReflect z) = -lcImagExteriorVelocity z := by
  simp [lcAugmentedReflect, lcReflect]

/-- Any linear observable that is odd under the physical reflection has
its one-sided divided value uniformly close to the reference response. -/
theorem lc_reference_odd_divided_approximation (γ v : ℝ → LCParameterState)
    (ℓ : LCParameterState →L[ℝ] ℝ) (hodd : ∀ z, ℓ (lcAugmentedReflect z) = -ℓ z)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (ha : ∀ t, LCAdmissible (γ t))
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
      ∀ t ∈ Set.Icc 0 T, |ℓ (ζ t)/P-ℓ (v t)| < ε := by
  have hden : 0 < ‖ℓ‖+1 := by positivity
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
  have hs : ‖ℓ ((2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t)‖ < ε := by
    calc
      _ ≤ ‖ℓ‖*‖(2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t‖ := ℓ.le_opNorm _
      _ ≤ (‖ℓ‖+1)*‖(2*P)⁻¹ • (Ξ xp t-Ξ xn t)-v t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖ℓ‖+1)*(ε/(‖ℓ‖+1)) := mul_lt_mul_of_pos_left he hden
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hden)
  rw [map_sub,Real.norm_eq_abs] at hs
  have href := lc_opposite_launch_solutions_reflect (Ξ xp) (Ξ xn) p A Y B k P hT
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2)
    (fun u hu => ((hflow _ hn).2 u hu).2) (hflow _ hp).1 (hflow _ hn).1 t ht
  rw [← href] at hs
  have hid : ℓ ((2*P)⁻¹ • (Ξ xp t-lcAugmentedReflect (Ξ xp t))) = ℓ (Ξ xp t)/P := by
    rw [map_smul,map_sub,hodd,smul_eq_mul]
    field_simp
    ring
  rw [hid] at hs
  have heq := lc_augmented_solution_unique_on_Icc (Ξ xp) ζ hT
    (fun u hu => ((hflow _ hp).2 u hu).1)
    (fun u hu => ((hflow _ hp).2 u hu).2) hζ ((hflow _ hp).1.trans hiζ.symm)
  rwa [heq ht] at hs

/-- Linear growth from zero under a derivative lower bound, and linear
smallness under a derivative magnitude bound. -/
theorem initial_linear_bounds (f g f' g' : ℝ → ℝ) {η c e : ℝ}
    (hf : ∀ t ∈ Set.Icc 0 η, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc 0 η, HasDerivAt g (g' t) t)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf' : ∀ t ∈ Set.Icc 0 η, c ≤ f' t) (hg' : ∀ t ∈ Set.Icc 0 η, |g' t| ≤ e) :
    ∀ t ∈ Set.Icc 0 η, c*t ≤ f t ∧ |g t| ≤ e*t := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 η := ⟨le_rfl,ht.1.trans ht.2⟩
  constructor
  · have hd : ∀ s ∈ Set.Icc 0 η, HasDerivAt (fun x => f x-c*x) (f' s-c) s := by
      intro s hs
      exact (hf s hs).sub (((hasDerivAt_id' s).const_mul c).congr_deriv (mul_one c))
    have hmono : MonotoneOn (fun x => f x-c*x) (Set.Icc 0 η) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 η)
      · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hd s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hd s (Set.Ioo_subset_Icc_self hs)).deriv]
        linarith [hf' s (Set.Ioo_subset_Icc_self hs)]
    have h := hmono h0 ht ht.1
    simp only [hf0,mul_zero,sub_zero] at h
    linarith
  · have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g') (a := 0) (b := η)
      (fun s hs => (hg s hs).hasDerivWithinAt)
      (fun s hs => by simpa only [Real.norm_eq_abs] using hg' s (Set.Ico_subset_Icc_self hs)) t ht
    simpa only [hg0,sub_zero,Real.norm_eq_abs] using hb

theorem isOpen_lc_aligned_imag_positive :
    IsOpen {z : LCParameterState | 0 < z.2.2.2.2.1.re ∧ 0 < lcAlignedImagCoordinate z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hYc : ContinuousAt (fun w : LCParameterState => w.2.2.2.2.1.re) z := by fun_prop
  have hY : ∀ᶠ w in 𝓝 z, 0 < w.2.2.2.2.1.re := hYc (lt_mem_nhds hz.1)
  have hI : ∀ᶠ w in 𝓝 z, 0 < lcAlignedImagCoordinate w :=
    (lc_aligned_imag_contDiffAt hz.1).continuousAt (lt_mem_nhds hz.2)
  exact hY.and hI

/-- The aligned event is the first collinearity after the launch: on the
whole open interval between them both aligned factors are positive. -/
theorem lc_reference_launch_first_event (γ v : ℝ → LCParameterState)
    {r l η m c : ℝ} (hη : 0 < η) (hηl : η ≤ l) (hlr : l < r) (hm : 0 < m) (hc : 0 < c)
    (ha : ∀ t, LCAdmissible (γ t))
    (hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 r))
    (dv : ∀ t ∈ Set.Ico 0 r,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative 0 0))
    (hpos : ∀ t ∈ Set.Icc η r, m ≤ lcRealInnerPosition (v t))
    (hvel : ∀ t ∈ Set.Icc 0 η, c ≤ lcRealInnerVelocity (v t))
    (hzero : ∀ t ∈ Set.Icc 0 r, lcImagExterior (v t) = 0)
    (hzeroE : ∀ t ∈ Set.Icc 0 r, lcImagExteriorVelocity (v t) = 0)
    (hY : ∀ t ∈ Set.Icc 0 r, 0 < (γ t).2.2.2.2.1.re)
    (hrate : ∀ t ∈ Set.Icc l r, lcAlignedImagRate (γ t) < 0)
    (hbefore : ∀ t ∈ Set.Icc 0 l, 0 < lcAlignedImagCoordinate (γ t))
    (hright : lcAlignedImagCoordinate (γ r) < 0) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈ Metric.ball (γ 0) δ →
      |k'| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A' Y' B' k' P →
      (∀ t ∈ Set.Icc 0 r, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re) ∧
      (∀ t ∈ Set.Ioc 0 r, 0 < lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1/P) ∧
      ∃ te ∈ Set.Ioo l r, lcAlignedImagCoordinate (ζ te) = 0 ∧
        HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
          (lcAlignedImagRate (ζ te)) te ∧
        lcAlignedImagRate (ζ te) < 0 ∧
        ∀ s ∈ Set.Ico 0 te, 0 < lcAlignedImagCoordinate (ζ s) := by
  have hl : 0 < l := hη.trans_le hηl
  have hr : 0 < r := hl.trans hlr
  have hlsub : Set.Icc 0 l ⊆ Set.Icc 0 r := fun t ht => ⟨ht.1,ht.2.trans hlr.le⟩
  have hηsub : Set.Icc 0 η ⊆ Set.Icc 0 r := fun t ht => ⟨ht.1,ht.2.trans (hηl.trans hlr.le)⟩
  have hcsub : Set.Icc l r ⊆ Set.Icc 0 r := fun t ht => ⟨hl.le.trans ht.1,ht.2⟩
  -- uniform tube bounds
  obtain ⟨δ₀,hδ₀,C,hC,hfactor⟩ := lc_reference_all_solution_alignment_bound γ hr ha hγ hY
  have hcγ : ContinuousOn γ (Set.Icc 0 r) := fun t _ => (hγ t).continuousAt.continuousWithinAt
  obtain ⟨Bd,hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcγ
  obtain ⟨δ₁,hδ₁,hnear⟩ := lc_reference_all_solution_proximity γ hr one_pos ha hγ
  set M : ℝ := (Bd+1)^2 with hMdef
  have hM : 0 ≤ M := sq_nonneg _
  have hden : 0 < 2*(1+C*M) := by positivity
  set ε : ℝ := c/(2*(1+C*M)) with hεdef
  have hε : 0 < ε := div_pos hc hden
  have hεC : ε*(1+C*M) = c/2 := by
    rw [hεdef]
    field_simp
  -- divided response estimates
  obtain ⟨κ₁,hκ₁,δ₂,hδ₂,hW⟩ := lc_reference_odd_divided_approximation γ v
    lcRealInnerVelocity lcRealInnerVelocity_reflect hr hε ha hγ hv dv hi
  obtain ⟨κ₂,hκ₂,δ₃,hδ₃,hE⟩ := lc_reference_odd_divided_approximation γ v
    lcImagExteriorVelocity lcImagExteriorVelocity_reflect hr hε ha hγ hv dv hi
  obtain ⟨κ₃,hκ₃,δ₄,hδ₄,hJ⟩ := lc_reference_aligned_launch_positive γ v
    (J := Set.Icc η r) hr hm (fun t ht => ⟨hη.le.trans ht.1,ht.2⟩) ha hγ hv dv hi hpos hzero hY
  -- aligned imaginary coordinate before and on the collar
  obtain ⟨δ₅,hδ₅,hpre⟩ := lc_reference_all_solution_open_condition γ hr ha hγ
    (J := Set.Icc 0 l) isCompact_Icc hlsub isOpen_lc_aligned_imag_positive
    (fun t ht => ⟨hY t (hlsub ht),hbefore t ht⟩)
  obtain ⟨δ₆,hδ₆,hrateζ⟩ := lc_reference_negative_rate_persists γ hr ha hγ
    (J := Set.Icc l r) isCompact_Icc hcsub (fun t ht => hY t (hcsub ht)) hrate
  have hrmem : r ∈ Set.Icc 0 r := ⟨hr.le,le_rfl⟩
  obtain ⟨δ₇,hδ₇,hend⟩ := lc_reference_observable_at_time γ hr hrmem
    (half_pos (neg_pos.mpr hright)) ha hγ lcAlignedImagCoordinate
    (lc_aligned_imag_contDiffAt (hY r hrmem)).continuousAt
  obtain ⟨δ₈,hδ₈,hadm⟩ := lc_reference_all_solution_admissible γ hr ha hγ
  let κ := min κ₁ (min κ₂ κ₃)
  let δ := min δ₀ (min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ (min δ₆ (min δ₇ δ₈)))))))
  have hκ : 0 < κ := lt_min hκ₁ (lt_min hκ₂ hκ₃)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄
    (lt_min hδ₅ (lt_min hδ₆ (lt_min hδ₇ hδ₈)))))))
  refine ⟨κ,hκ,δ,hδ,?_⟩
  intro p A' Y' B' k' P hp hn hk hP ζ hζ hiζ
  have hle : ∀ d : ℝ, (δ ≤ d) → ∀ z, z ∈ Metric.ball (γ 0) δ → z ∈ Metric.ball (γ 0) d :=
    fun d hd z hz => Metric.ball_subset_ball hd hz
  have h0 : δ ≤ δ₀ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h1 : δ ≤ δ₁ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h2 : δ ≤ δ₂ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h3 : δ ≤ δ₃ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h4 : δ ≤ δ₄ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h5 : δ ≤ δ₅ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h6 : δ ≤ δ₆ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h7 : δ ≤ δ₇ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h8 : δ ≤ δ₈ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have k1 : |k'| ≤ κ₁ := hk.trans (min_le_left _ _)
  have k2 : |k'| ≤ κ₂ := hk.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : |k'| ≤ κ₃ := hk.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hz : ∀ d : ℝ, δ ≤ d → ζ 0 ∈ Metric.ball (γ 0) d := by
    intro d hd
    rw [hiζ]
    exact hle d hd _ hp
  have hfac := hfactor ζ (hz _ h0) hζ
  -- admissibility and exterior positivity
  have hadmζ : ∀ t ∈ Set.Icc 0 r, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re :=
    fun t ht => ⟨hadm ζ (hz _ h8) hζ t ht,(hfac t ht).1⟩
  refine ⟨hadmζ,?_,?_⟩
  · -- positivity of the divided aligned real coordinate
    intro t ht
    by_cases htη : η ≤ t
    · exact (hJ p A' Y' B' k' P (hle _ h4 _ hp) (hle _ h4 _ hn) k3 hP ζ hζ hiζ t
        ⟨htη,ht.2⟩).2
    · have htη' : t ∈ Set.Icc 0 η := ⟨ht.1.le,(lt_of_not_ge htη).le⟩
      -- derivative of the real inner coordinate and of the exterior imaginary part
      have hfd : ∀ s ∈ Set.Icc 0 η, HasDerivAt (fun x => (ζ x).2.1.re/P)
          ((ζ s).2.2.1.re/P) s := by
        intro s hs
        have hZ : HasDerivAt (fun x => (ζ x).2.1) (ζ s).2.2.1 s := (hζ s (hηsub hs)).snd.fst
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hZ
        simp only [Function.comp_def, Complex.reCLM_apply] at hre
        exact hre.div_const P
      have hgd : ∀ s ∈ Set.Icc 0 η, HasDerivAt (fun x => (ζ x).2.2.2.2.1.im/P)
          (‖(ζ s).2.1‖^2*(ζ s).2.2.2.2.2.im/P) s := by
        intro s hs
        have hYd : HasDerivAt (fun x => (ζ x).2.2.2.2.1)
            (‖(ζ s).2.1‖^2 • (ζ s).2.2.2.2.2) s := (hζ s (hηsub hs)).snd.snd.snd.snd.fst
        have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hYd
        simp only [Complex.imCLM_apply, Function.comp_def, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
        exact him.div_const P
      have hf0 : (ζ 0).2.1.re/P = 0 := by
        simp [hiζ, lcAugmentedLaunch, lcLaunchState]
      have hg0 : (ζ 0).2.2.2.2.1.im/P = 0 := by
        simp [hiζ, lcAugmentedLaunch, lcLaunchState]
      have hf' : ∀ s ∈ Set.Icc 0 η, c-ε ≤ (ζ s).2.2.1.re/P := by
        intro s hs
        have h := hW p A' Y' B' k' P (hle _ h2 _ hp) (hle _ h2 _ hn) k1 hP ζ hζ hiζ s (hηsub hs)
        have hv' := hvel s hs
        simp only [lcRealInnerVelocity_apply] at h hv'
        have := (abs_lt.mp h).1
        linarith
      have hg' : ∀ s ∈ Set.Icc 0 η, |‖(ζ s).2.1‖^2*(ζ s).2.2.2.2.2.im/P| ≤ M*ε := by
        intro s hs
        have h := hE p A' Y' B' k' P (hle _ h3 _ hp) (hle _ h3 _ hn) k2 hP ζ hζ hiζ s (hηsub hs)
        rw [hzeroE s (hηsub hs), sub_zero] at h
        simp only [lcImagExteriorVelocity_apply] at h
        have hdist := hnear ζ (hz _ h1) hζ s (hηsub hs)
        have hZn : ‖(ζ s).2.1‖ ≤ Bd+1 := by
          calc
            ‖(ζ s).2.1‖ ≤ ‖(ζ s).2‖ := norm_fst_le _
            _ ≤ ‖ζ s‖ := norm_snd_le _
            _ ≤ ‖γ s‖+‖ζ s-γ s‖ := norm_le_norm_add_norm_sub' _ _
            _ ≤ Bd+1 := by
              rw [← dist_eq_norm]
              exact add_le_add (hBd s (hηsub hs)) hdist.le
        have hZ2 : ‖(ζ s).2.1‖^2 ≤ M := pow_le_pow_left₀ (norm_nonneg _) hZn 2
        rw [mul_div_assoc, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hZ2 h.le (abs_nonneg _) hM
      obtain ⟨hfb,hgb⟩ := initial_linear_bounds _ _ _ _ hfd hgd hf0 hg0 hf' hg' t htη'
      have hfactor_t := (hfac t (hηsub htη')).2
      have hprod : |lcAlignmentFactor (ζ t)*((ζ t).2.2.2.2.1.im/P)| ≤ C*(M*ε*t) := by
        rw [abs_mul]
        exact mul_le_mul hfactor_t hgb (abs_nonneg _) hC
      have hneg := neg_abs_le (lcAlignmentFactor (ζ t)*((ζ t).2.2.2.2.1.im/P))
      have hkey : (c-ε)*t-C*(M*ε*t) = (c/2)*t := by
        have hc2 : c = 2*(ε*(1+C*M)) := by linarith [hεC]
        rw [hc2]
        ring
      have ht0 : 0 < (c/2)*t := mul_pos (half_pos hc) ht.1
      rw [lc_aligned_divided_real]
      change 0 < (ζ t).2.1.re/P+lcAlignmentFactor (ζ t)*((ζ t).2.2.2.2.1.im/P)
      linarith
  · -- the aligned event and positivity of the imaginary factor before it
    have hrt := hrateζ ζ (hz _ h6) hζ
    have hlmem : l ∈ Set.Icc 0 l := ⟨hl.le,le_rfl⟩
    have hlpos : 0 < lcAlignedImagCoordinate (ζ l) := (hpre ζ (hz _ h5) hζ l hlmem).2
    have hrneg : lcAlignedImagCoordinate (ζ r) < 0 := by
      have h := (abs_lt.mp (hend ζ (hz _ h7) hζ)).2
      linarith
    obtain ⟨te,hte,hzero',hd,hneg⟩ := negative_rate_transverse_zero
      (fun s => lcAlignedImagCoordinate (ζ s)) (fun s => lcAlignedImagRate (ζ s)) hlr
      (fun s hs => (hrt s hs).1.continuousAt.continuousWithinAt) hlpos hrneg
      (fun s hs => hrt s (Set.Ioo_subset_Icc_self hs))
    refine ⟨te,hte,hzero',hd,hneg,?_⟩
    have hanti : StrictAntiOn (fun s => lcAlignedImagCoordinate (ζ s)) (Set.Icc l r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc l r)
        (fun s hs => (hrt s hs).1.continuousAt.continuousWithinAt)
      intro s hs
      rw [interior_Icc] at hs
      rw [(hrt s (Set.Ioo_subset_Icc_self hs)).1.deriv]
      exact (hrt s (Set.Ioo_subset_Icc_self hs)).2
    intro s hs
    by_cases hsl : s ≤ l
    · exact (hpre ζ (hz _ h5) hζ s ⟨hs.1,hsl⟩).2
    · have hls : l < s := lt_of_not_ge hsl
      have h := hanti ⟨hls.le,(hs.2.trans hte.2).le⟩ ⟨hte.1.le,hte.2.le⟩ hs.2
      simpa only [hzero'] using h

/-- The conclusion of the first-event theorems for one actual solution. -/
def LCFirstEvent (ζ : ℝ → LCParameterState) (l r P : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 r, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re) ∧
  (∀ t ∈ Set.Ioc 0 r, 0 < lcAlignedReal (ζ t).2.1 (ζ t).2.2.2.2.1/P) ∧
  ∃ te ∈ Set.Ioo l r, lcAlignedImagCoordinate (ζ te) = 0 ∧
    HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
      (lcAlignedImagRate (ζ te)) te ∧
    lcAlignedImagRate (ζ te) < 0 ∧
    ∀ s ∈ Set.Ico 0 te, 0 < lcAlignedImagCoordinate (ζ s)

/-- In terms of the LC collinearity quantity: no inner collision on the
window, one same-ray collinearity, and no collinearity strictly between the
launch and that event. -/
theorem LCFirstEvent.collinearity {ζ : ℝ → LCParameterState} {l r P : ℝ}
    (h : LCFirstEvent ζ l r P) (hl : 0 ≤ l) (hZ0 : (ζ 0).2.1 = Complex.I) :
    (∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0) ∧
    ∃ te ∈ Set.Ioo l r, lcAlignedImagCoordinate (ζ te) = 0 ∧
      (star (ζ te).2.2.2.2.1*(ζ te).2.1^2).im = 0 ∧
      0 < (star (ζ te).2.2.2.2.1*(ζ te).2.1^2).re ∧
      HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
        (lcAlignedImagRate (ζ te)) te ∧
      lcAlignedImagRate (ζ te) < 0 ∧
      ∀ s ∈ Set.Ioo 0 te, (star (ζ s).2.2.2.2.1*(ζ s).2.1^2).im ≠ 0 := by
  obtain ⟨hadm,hreal,te,hte,hzero,hd,hneg,hbefore⟩ := h
  have hne : ∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0 := by
    intro t ht hz
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      rw [hZ0] at hz
      exact Complex.I_ne_zero hz
    · have := hreal t ⟨hpos,ht.2⟩
      simp [hz,lcAlignedReal] at this
  have hter : te ∈ Set.Icc 0 r := ⟨hl.trans hte.1.le,hte.2.le⟩
  refine ⟨hne,te,hte,hzero,?_,?_,hd,hneg,?_⟩
  · rw [lc_aligned_collinearity_factorization _ _ (hadm te hter).2]
    change _*_*lcAlignedImagCoordinate (ζ te) = 0
    rw [hzero,mul_zero]
  · exact lc_aligned_zero_positive_ray _ _ (hadm te hter).2 (hne te hter) hzero
  · intro s hs
    have hsr : s ∈ Set.Icc 0 r := ⟨hs.1.le,(hs.2.trans hte.2).le⟩
    have hY := (hadm s hsr).2
    rw [lc_aligned_collinearity_factorization _ _ hY]
    have hD : 0 < ‖(ζ s).2.2.2.2.1‖+(ζ s).2.2.2.2.1.re :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hY
    have hR : lcAlignedReal (ζ s).2.1 (ζ s).2.2.2.2.1 ≠ 0 := by
      intro h0
      have := hreal s ⟨hs.1,(hs.2.trans hte.2).le⟩
      rw [h0,zero_div] at this
      exact lt_irrefl 0 this
    have hI : lcAlignedImag (ζ s).2.1 (ζ s).2.2.2.2.1 ≠ 0 :=
      ne_of_gt (hbefore s ⟨hs.1.le,hs.2⟩)
    exact mul_ne_zero (mul_ne_zero hD.ne' hR) hI

theorem lc_launch_inner_position (p : LCParameters) (A Y B k P : ℝ) :
    (lcAugmentedLaunch p A Y B k P).2.1 = Complex.I := rfl

/-- Negative-energy radial reference: the aligned event is the first
collinearity of every nearby actual launch. -/
theorem radialOscillator_first_event (a b c A k Y : ℝ)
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
      LCFirstEvent ζ l r P := by
  have hμ0 : a+b ≠ 0 := by
    have hp := sq_pos_of_pos hk
    nlinarith [sq_nonneg A]
  let γ : ℝ → LCParameterState := fun t => ((a,b,c,0),
    radialKeplerState (radialOscillator A k) (radialOscillatorVelocity A k) (-(2*k^2)) Y t)
  let v : ℝ → LCParameterState := fun t =>
    lcInnerVariation (radialTransverse k t) (radialTransverseVelocity k t)
  obtain ⟨l,T,r,m,hl,hlT,hTr,hm,_,_,hright,hbefore,hcollar⟩ :=
    radialOscillator_response_collar hA hk
  have hlr : l < r := lt_trans hlT hTr
  have hkpi : k*(Real.pi/k) = Real.pi := by field_simp
  have hlπ : l < Real.pi/k := by
    by_contra hcon
    have h := hbefore (Real.pi/k) ⟨(div_pos Real.pi_pos hk).le,le_of_not_gt hcon⟩
    simp [radialOscillator,hkpi] at h
    linarith
  let η := min l (Real.pi/(3*k))
  have hη : 0 < η := lt_min hl (div_pos Real.pi_pos (by positivity))
  have hηl : η ≤ l := min_le_left _ _
  have hcont : Continuous (radialTransverse k) := by unfold radialTransverse; fun_prop
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hηl) hcont.continuousOn
  have hm' : 0 < radialTransverse k t₀ :=
    radialTransverse_pos hk (hη.trans_le ht₀.1) (ht₀.2.trans_lt hlπ)
  have ha : ∀ t, LCAdmissible (γ t) := fun t =>
    radial_reference_admissible _ _ _ Y a b c t hμ0 hY.ne'
  have hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t := fun t =>
    (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialOscillator_reference_ode A k Y a b c t hk)
  have hd : ∀ t, HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t :=
    fun t => radialTransverse_full_variation a b c A k Y t hμ0 hk hY.ne'
  obtain ⟨κ,hκ,δ,hδ,hevent⟩ := lc_reference_launch_first_event γ v
    (m := min m (radialTransverse k t₀)) (c := 1/4)
    hη hηl hlr (lt_min hm hm') (by norm_num) ha hγ
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (radialTransverse_variation_initial k)
    (by
      intro t ht
      simp only [v,lcRealInnerPosition_apply,lcInnerVariation,Complex.ofReal_re]
      by_cases htl : t ≤ l
      · exact (min_le_right _ _).trans (hmin ⟨ht.1,htl⟩)
      · exact (min_le_left _ _).trans (hcollar t ⟨(lt_of_not_ge htl).le,ht.2⟩).2)
    (by
      intro t ht
      simp only [v,lcRealInnerVelocity_apply,lcInnerVariation,Complex.ofReal_re,
        radialTransverseVelocity]
      have hkt : k*t ≤ Real.pi/3 := by
        have h := ht.2.trans (min_le_right _ _)
        have h3 : k*(Real.pi/(3*k)) = Real.pi/3 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h hk.le]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hk.le ht.1)
        (by linarith [Real.pi_pos]) hkt
      rw [Real.cos_pi_div_three] at hc
      linarith)
    (fun t _ => by simp [v,lcImagExterior,lcInnerVariation])
    (fun t _ => by simp [v,lcInnerVariation])
    (fun t _ => by simpa [γ,radialKeplerState] using hY)
    (fun t ht => by
      dsimp [γ]
      rw [radialOscillator_aligned_rate a b c A k Y t hk hY]
      exact (hcollar t ht).1)
    (fun t ht => by simpa [γ] using hbefore t ht)
    (by simpa [γ] using hright)
  have hi : γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 0 := by
    exact congrArg (fun s => ((a,b,c,(0 : ℝ)),s))
      (radialOscillator_reference_initial A k Y (a+b) hμ)
  rw [hi] at hevent
  exact ⟨l,r,κ,δ,hl,hlr,hκ,hδ,hevent⟩

/-- Zero-energy radial reference. -/
theorem radialParabolic_first_event (a b c A Y : ℝ)
    (hA : 0 < A) (hY : 0 < Y) (hμ : a+b = A^2/2) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      |k'| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A' Y' B' k' P →
      LCFirstEvent ζ l r P := by
  have hμ0 : a+b ≠ 0 := by
    have hp := sq_pos_of_pos hA
    nlinarith
  let γ : ℝ → LCParameterState := fun t => ((a,b,c,0),
    radialKeplerState (radialParabolic A) (fun _ => -A/2) 0 Y t)
  let v : ℝ → LCParameterState := fun t => lcInnerVariation (t/2 : ℝ) (1/2)
  obtain ⟨l,T,r,m,hl,hlT,hTr,hm,_,_,hright,hbefore,hcollar⟩ :=
    radialParabolic_response_collar hA
  have hlr : l < r := lt_trans hlT hTr
  have ha : ∀ t, LCAdmissible (γ t) := fun t =>
    radial_reference_admissible _ _ _ Y a b c t hμ0 hY.ne'
  have hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t := fun t =>
    (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk
      (radialParabolic_reference_ode A Y a b c t)
  have hd : ∀ t, HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t :=
    fun t => radialParabolic_full_variation a b c A Y t hμ0 hY.ne'
  obtain ⟨κ,hκ,δ,hδ,hevent⟩ := lc_reference_launch_first_event γ v
    (m := l/2) (c := 1/2)
    hl le_rfl hlr (half_pos hl) (by norm_num) ha hγ
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (by simp [v,lcInnerVariation,lcLaunchDerivative])
    (by
      intro t ht
      simp only [v,lcRealInnerPosition_apply,lcInnerVariation,Complex.ofReal_re]
      linarith [ht.1])
    (by
      intro t _
      simp [v,lcInnerVariation])
    (fun t _ => by simp [v,lcImagExterior,lcInnerVariation])
    (fun t _ => by simp [v,lcInnerVariation])
    (fun t _ => by simpa [γ,radialKeplerState] using hY)
    (fun t ht => by
      dsimp [γ]
      rw [radialParabolic_aligned_rate a b c A Y t hY]
      exact (hcollar t ht).1)
    (fun t ht => by simpa [γ] using hbefore t ht)
    (by simpa [γ] using hright)
  have hi : γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 0 := by
    exact congrArg (fun s => ((a,b,c,(0 : ℝ)),s))
      (radialParabolic_reference_initial A Y (a+b) hμ)
  rw [hi] at hevent
  exact ⟨l,r,κ,δ,hl,hlr,hκ,hδ,hevent⟩

/-- Both nonpositive radial energy regimes. -/
theorem radialNonpositive_first_event (a b c A Y : ℝ)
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
      LCFirstEvent ζ l r P := by
  by_cases he : a+b = A^2/2
  · have hAp : 0 < A := by
      by_contra h
      have hAz : A = 0 := le_antisymm (le_of_not_gt h) hA
      rw [hAz] at he
      norm_num at he
      linarith
    exact radialParabolic_first_event a b c A Y hAp hY he
  · have hd : 0 < (a+b-A^2/2)/2 := by
      have hh : A^2/2 < a+b := lt_of_le_of_ne henergy (Ne.symm he)
      linarith
    let k := Real.sqrt ((a+b-A^2/2)/2)
    have hk : 0 < k := Real.sqrt_pos.mpr hd
    have hk2 : k^2 = (a+b-A^2/2)/2 := Real.sq_sqrt hd.le
    exact radialOscillator_first_event a b c A k Y hA hk hY (by nlinarith)

end ACS4
