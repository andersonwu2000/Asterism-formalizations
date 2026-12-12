import ACS4.LCFinite
import ACS4.NonradialReference

/-!
# First event with the full linearized aligned response

`lcF_launch_first_event` requires the reference variation to have vanishing exterior
imaginary components.  Here the aligned real coordinate and its rate are controlled through
their full (nonlinear) derivatives along the reference variation.
-/

noncomputable section
namespace ACS4
open Filter Topology
open scoped ContDiff

/-! ### Reflection as a continuous linear map -/

/-- The physical reflection, as a linear map. -/
def lcAugmentedReflectLin : LCParameterState →ₗ[ℝ] LCParameterState where
  toFun := lcAugmentedReflect
  map_add' x y := by
    apply Prod.ext
    · rfl
    · simp [lcAugmentedReflect, lcReflect]
      exact ⟨by ring, by ring⟩
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · simp [lcAugmentedReflect, lcReflect]

/-- The reflection as a continuous linear map. -/
def lcAugmentedReflectCLM : LCParameterState →L[ℝ] LCParameterState :=
  LinearMap.toContinuousLinearMap lcAugmentedReflectLin

theorem lcAugmentedReflectCLM_apply (z : LCParameterState) :
    lcAugmentedReflectCLM z = lcAugmentedReflect z := rfl

theorem lcAugmentedField_reflect (z : LCParameterState) :
    lcAugmentedField (lcAugmentedReflect z) = lcAugmentedReflect (lcAugmentedField z) := by
  simp only [lcAugmentedField, lcAugmentedReflect, lcParameterizedField]
  rw [lcThreeBodyField_reflect]

/-! ### Oddness of the aligned real coordinate and its rate -/

theorem lcAlignedRealCoordinate_reflect (z : LCParameterState) :
    lcAlignedRealCoordinate (lcAugmentedReflect z) = -lcAlignedRealCoordinate z := by
  simp only [lcAlignedRealCoordinate, lcAlignedReal, lcAugmentedReflect, lcReflect]
  have : ‖star z.2.2.2.2.1‖ = ‖z.2.2.2.2.1‖ := norm_star _
  simp only [this]
  simp
  ring

theorem lcAugmentedReflect_Y_re (z : LCParameterState) :
    (lcAugmentedReflect z).2.2.2.2.1.re = z.2.2.2.2.1.re := by
  simp [lcAugmentedReflect, lcReflect]

theorem lcAlignedRealRate_reflect {z : LCParameterState}
    (hz : 0 < z.2.2.2.2.1.re) :
    lcAlignedRealRate (lcAugmentedReflect z) = -lcAlignedRealRate z := by
  have hzr : 0 < (lcAugmentedReflect z).2.2.2.2.1.re := by
    rw [lcAugmentedReflect_Y_re]; exact hz
  have hev : (lcAlignedRealCoordinate ∘ lcAugmentedReflectCLM) =ᶠ[𝓝 z]
      (fun w => -lcAlignedRealCoordinate w) :=
    Filter.Eventually.of_forall (fun w => lcAlignedRealCoordinate_reflect w)
  have hd : DifferentiableAt ℝ lcAlignedRealCoordinate (lcAugmentedReflectCLM z) :=
    ((lc_aligned_real_contDiffAt hzr).differentiableAt (by simp))
  have hcomp := hd.hasFDerivAt.comp z lcAugmentedReflectCLM.hasFDerivAt
  have h1 := hcomp.fderiv
  have h2 : fderiv ℝ (lcAlignedRealCoordinate ∘ lcAugmentedReflectCLM) z =
      -fderiv ℝ lcAlignedRealCoordinate z := by
    rw [hev.fderiv_eq, fderiv_fun_neg]
  have h3 : (fderiv ℝ lcAlignedRealCoordinate (lcAugmentedReflect z)).comp
      lcAugmentedReflectCLM = -fderiv ℝ lcAlignedRealCoordinate z := by
    rw [← h2, h1]; rfl
  unfold lcAlignedRealRate
  rw [lcAugmentedField_reflect]
  have := congrArg (fun L => L (lcAugmentedField z)) h3
  simpa [lcAugmentedReflectCLM_apply] using this


/-! ### Secant error at an arbitrary reference transverse coefficient -/

theorem lc_augmented_launch_secant_error_at (p : LCParameters) (A Y B k k₀ P : ℝ)
    (hP : P ≠ 0) :
    ‖(2*P)⁻¹ • (lcAugmentedLaunch p A Y B k P-lcAugmentedLaunch p A Y B k (-P))-
      (0,lcLaunchDerivative k₀ 0)‖ = |k-k₀| := by
  rw [lc_augmented_launch_symmetric_secant p A Y B k P hP]
  simp [lcLaunchDerivative,Prod.norm_def,Prod.mk_sub_mk]
  rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-! ### Uniform linearization of a C^1 observable near a compact reference arc -/

theorem lcF_uniform_linearization (γ : ℝ → LCParameterState) (φ : LCParameterState → ℝ)
    {T ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn γ (Set.Icc 0 T))
    {O : Set LCParameterState} (hO : IsOpen O) (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ O)
    (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z) :
    ∃ ρ > (0 : ℝ), ∃ Bφ : ℝ, ∀ t ∈ Set.Icc 0 T,
      Metric.ball (γ t) ρ ⊆ O ∧ ‖fderiv ℝ φ (γ t)‖ ≤ Bφ ∧
      ∀ x ∈ Metric.ball (γ t) ρ, ∀ y ∈ Metric.ball (γ t) ρ,
        |φ x-φ y-(fderiv ℝ φ (γ t)) (x-y)| ≤ ε*‖x-y‖ := by
  have hK : IsCompact (γ '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨r,hr,htube⟩ := hK.exists_cthickening_subset_open hO
    (by rintro z ⟨t,ht,rfl⟩; exact hmem t ht)
  have hKr := hK.cthickening (r := r)
  have hD : ContinuousOn (fderiv ℝ φ) (Metric.cthickening r (γ '' Set.Icc 0 T)) :=
    fun z hz => ((hφ z (htube hz)).continuousAt_fderiv (by simp)).continuousWithinAt
  have hu := hKr.uniformContinuousOn_of_continuous hD
  obtain ⟨δ,hδ,hδD⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨Bφ,hB⟩ := hKr.exists_bound_of_continuousOn hD
  have hsubc : ∀ t ∈ Set.Icc 0 T, ∀ z, dist z (γ t) ≤ r →
      z ∈ Metric.cthickening r (γ '' Set.Icc 0 T) := fun t ht z hz =>
    Metric.closedBall_subset_cthickening (Set.mem_image_of_mem γ ht) r (by simpa using hz)
  refine ⟨min δ r,lt_min hδ hr,Bφ,?_⟩
  intro t ht
  have hball : Metric.ball (γ t) (min δ r) ⊆ Metric.cthickening r (γ '' Set.Icc 0 T) :=
    fun z hz => hsubc t ht z (by
      have := Metric.mem_ball.mp hz
      exact (this.trans_le (min_le_right _ _)).le)
  have hγt : γ t ∈ Metric.cthickening r (γ '' Set.Icc 0 T) :=
    hsubc t ht _ (by simp [hr.le])
  refine ⟨fun z hz => htube (hball hz),hB _ hγt,?_⟩
  intro x hx y hy
  let g : LCParameterState → ℝ := fun z => φ z-(fderiv ℝ φ (γ t)) z
  have hgd : ∀ z ∈ Metric.ball (γ t) (min δ r), DifferentiableAt ℝ g z := fun z hz =>
    (((hφ z (htube (hball hz))).differentiableAt (by simp)).sub
      (fderiv ℝ φ (γ t)).differentiableAt)
  have hgb : ∀ z ∈ Metric.ball (γ t) (min δ r), ‖fderiv ℝ g z‖ ≤ ε := by
    intro z hz
    have h1 : fderiv ℝ g z = fderiv ℝ φ z-fderiv ℝ φ (γ t) := by
      have := ((hφ z (htube (hball hz))).differentiableAt (by simp)).hasFDerivAt.sub
        (fderiv ℝ φ (γ t)).hasFDerivAt
      exact this.fderiv
    rw [h1,← dist_eq_norm]
    exact (hδD z (hball hz) (γ t) hγt (by
      have := Metric.mem_ball.mp hz
      exact this.trans_le (min_le_left _ _))).le
  have := (convex_ball (γ t) (min δ r)).norm_image_sub_le_of_norm_fderiv_le hgd hgb hy hx
  simp only [g, Real.norm_eq_abs] at this
  have e : φ x-φ y-(fderiv ℝ φ (γ t)) (x-y) =
      (φ x-(fderiv ℝ φ (γ t)) x)-(φ y-(fderiv ℝ φ (γ t)) y) := by
    rw [map_sub]; ring
  rw [e]
  exact this


/-! ### Nonlinear odd divided approximation -/

/-- A C^1 observable that is odd under the physical reflection has its one-sided divided
value uniformly close to its full linearization along the reference variation. -/
theorem lcF_odd_nonlinear_divided_approximation (γ v : ℝ → LCParameterState)
    (φ : LCParameterState → ℝ) {O : Set LCParameterState} (hO : IsOpen O)
    (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z)
    (hodd : ∀ z ∈ O, φ (lcAugmentedReflect z) = -φ z)
    {T ε k₀ : ℝ} (hT : 0 < T) (hε : 0 < ε) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ O)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative k₀ 0)) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A Y B k P : ℝ,
      lcAugmentedLaunch p A Y B k P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A Y B k (-P) ∈ Metric.ball (γ 0) δ →
      |k-k₀| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ζ 0 = lcAugmentedLaunch p A Y B k P →
      ∀ t ∈ Set.Icc 0 T, |φ (ζ t)/P-(fderiv ℝ φ (γ t)) (v t)| < ε := by
  have hcγ := lcF_continuousOn γ hη₀ hγ
  obtain ⟨Bv,hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hBv1 : 0 < |Bv|+1 := by positivity
  have hε₁ : 0 < ε/(2*(|Bv|+1)) := by positivity
  obtain ⟨ρ,hρ,Bφ,hlin⟩ := lcF_uniform_linearization γ φ hε₁ hcγ hO hmem hφ
  have hBφ1 : 0 < |Bφ|+1 := by positivity
  have hε₂ : 0 < min 1 (ε/(2*(|Bφ|+1))) := lt_min one_pos (by positivity)
  obtain ⟨η,hη,δ₁,hδ₁,Ξ,hflow,hclose⟩ := lcF_secant_uniform_approximation γ v hT hε₂ hη₀ hγ hv dv
  obtain ⟨δ₂,hδ₂,hnear⟩ := lcF_all_solution_proximity γ hT hρ hη₀ hγ
  refine ⟨η,hη,min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro p A Y B k P hp hn hk hP ζ hζ hiζ t ht
  have hp1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hp
  have hn1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hn
  have hp2 := Metric.ball_subset_ball (min_le_right δ₁ δ₂) hp
  have hn2 := Metric.ball_subset_ball (min_le_right δ₁ δ₂) hn
  let xp := lcAugmentedLaunch p A Y B k P
  let xn := lcAugmentedLaunch p A Y B k (-P)
  have herr : ‖(2*P)⁻¹ • (xp-xn)-v 0‖ ≤ η := by
    rw [hi,lc_augmented_launch_secant_error_at p A Y B k k₀ P hP]
    exact hk
  have he := hclose xn hn1 xp hp1 (2*P)⁻¹ herr t ht
  have href := lc_opposite_launch_solutions_reflect (Ξ xp) (Ξ xn) p A Y B k P hT
    (fun u hu => ((hflow _ hp1).2 u hu).1)
    (fun u hu => ((hflow _ hp1).2 u hu).2)
    (fun u hu => ((hflow _ hn1).2 u hu).2) (hflow _ hp1).1 (hflow _ hn1).1 t ht
  have heq := lc_augmented_solution_unique_on_Icc (Ξ xp) ζ hT
    (fun u hu => ((hflow _ hp1).2 u hu).1)
    (fun u hu => ((hflow _ hp1).2 u hu).2) hζ ((hflow _ hp1).1.trans hiζ.symm)
  rw [← heq ht]
  obtain ⟨hball,hDB,hmv⟩ := hlin t ht
  have hxb : Ξ xp t ∈ Metric.ball (γ t) ρ := by
    rw [Metric.mem_ball]
    exact hnear (Ξ xp) (by rw [(hflow _ hp1).1]; exact hp2)
      (fun u hu => ((hflow _ hp1).2 u hu).2) t ht
  have hyb : Ξ xn t ∈ Metric.ball (γ t) ρ := by
    rw [Metric.mem_ball]
    exact hnear (Ξ xn) (by rw [(hflow _ hn1).1]; exact hn2)
      (fun u hu => ((hflow _ hn1).2 u hu).2) t ht
  have hodd' : φ (Ξ xn t) = -φ (Ξ xp t) := by
    rw [← href]; exact hodd _ (hball hxb)
  have hm := hmv _ hxb _ hyb
  set x := Ξ xp t
  set y := Ξ xn t
  set w := (2*P)⁻¹ • (x-y) with hw
  set D := fderiv ℝ φ (γ t)
  have hP2 : (2*P)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hP)
  have hid : φ x/P-D w = (2*P)⁻¹*(φ x-φ y-D (x-y)) := by
    rw [hw, map_smul, smul_eq_mul, hodd']
    field_simp
    ring
  have hwn : ‖w‖ = |(2*P)⁻¹| * ‖x-y‖ := by
    rw [hw, norm_smul, Real.norm_eq_abs]
  have h1 : |φ x/P-D w| ≤ ε/(2*(|Bv|+1))*(|Bv|+1) := by
    rw [hid, abs_mul]
    calc |(2*P)⁻¹| * |φ x-φ y-D (x-y)| ≤ |(2*P)⁻¹| * (ε/(2*(|Bv|+1))*‖x-y‖) :=
          mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = ε/(2*(|Bv|+1))*‖w‖ := by rw [hwn]; ring
      _ ≤ ε/(2*(|Bv|+1))*(|Bv|+1) := by
          apply mul_le_mul_of_nonneg_left _ hε₁.le
          have h2 : ‖w-v t‖ < 1 := he.trans_le (min_le_left _ _)
          calc ‖w‖ ≤ ‖v t‖+‖w-v t‖ := norm_le_norm_add_norm_sub' _ _
            _ ≤ |Bv|+1 := add_le_add ((hBv t ht).trans (le_abs_self _)) h2.le
  have h2 : |D w-D (v t)| < ε/2 := by
    rw [← map_sub, ← Real.norm_eq_abs]
    calc ‖D (w-v t)‖ ≤ ‖D‖*‖w-v t‖ := D.le_opNorm _
      _ ≤ (|Bφ|+1)*‖w-v t‖ :=
          mul_le_mul_of_nonneg_right (hDB.trans ((le_abs_self _).trans (by linarith)))
            (norm_nonneg _)
      _ < (|Bφ|+1)*(ε/(2*(|Bφ|+1))) :=
          mul_lt_mul_of_pos_left (he.trans_le (min_le_right _ _)) hBφ1
      _ = ε/2 := by field_simp
  have h3 : ε/(2*(|Bv|+1))*(|Bv|+1) = ε/2 := by field_simp
  have h4 : |φ x/P-D (v t)| ≤ |φ x/P-D w|+|D w-D (v t)| := by
    have := abs_add_le (φ x/P-D w) (D w-D (v t))
    rwa [sub_add_sub_cancel] at this
  linarith

/-! ### Regularity of the observables -/

theorem isOpen_lc_Y_pos : IsOpen {z : LCParameterState | 0 < z.2.2.2.2.1.re} :=
  isOpen_lt continuous_const (by fun_prop)

theorem lcAlignedRealRate_contDiffAt {z : LCParameterState} (ha : LCAdmissible z)
    (hz : 0 < z.2.2.2.2.1.re) : ContDiffAt ℝ 1 lcAlignedRealRate z := by
  have hc := lc_aligned_real_contDiffAt hz
  have hf : ContDiffAt ℝ 1 (fderiv ℝ lcAlignedRealCoordinate) z :=
    hc.fderiv_right (by simp)
  exact hf.clm_apply ((contDiffAt_lcAugmentedField ha).of_le (by simp))

/-! ### General first event -/

/-- The aligned event is the first collinearity after the launch, with the aligned real
coordinate controlled through its full linearized response along the reference variation:
`hD` away from the launch, `hDrate` on the collar near it. The launch coefficient `k`
need only be close to the fixed `k₀` of the reference variation. -/
theorem lcF_launch_first_event_general (γ v : ℝ → LCParameterState)
    {r l η m c k₀ : ℝ} (hη : 0 < η) (hηl : η ≤ l) (hlr : l < r) (hm : 0 < m) (hc : 0 < c)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (r+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hv : ContinuousOn v (Set.Icc 0 r))
    (dv : ∀ t ∈ Set.Ico 0 r,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hi : v 0 = (0,lcLaunchDerivative k₀ 0))
    (hD : ∀ t ∈ Set.Icc η r, m ≤ (fderiv ℝ lcAlignedRealCoordinate (γ t)) (v t))
    (hDrate : ∀ t ∈ Set.Icc 0 η, c ≤ (fderiv ℝ lcAlignedRealRate (γ t)) (v t))
    (hY : ∀ t ∈ Set.Icc 0 r, 0 < (γ t).2.2.2.2.1.re)
    (hrate : ∀ t ∈ Set.Icc l r, lcAlignedImagRate (γ t) < 0)
    (hbefore : ∀ t ∈ Set.Icc 0 l, 0 < lcAlignedImagCoordinate (γ t))
    (hright : lcAlignedImagCoordinate (γ r) < 0) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈ Metric.ball (γ 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈ Metric.ball (γ 0) δ →
      |k'-k₀| ≤ κ → P ≠ 0 → ∀ ζ : ℝ → LCParameterState,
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
  have hDsub : Set.Icc η r ⊆ Set.Icc 0 r := fun t ht => ⟨hη.le.trans ht.1,ht.2⟩
  obtain ⟨δ₀,hδ₀,C,hC,hfactor⟩ := lcF_all_solution_alignment_bound γ hr hη₀ hγ hY
  -- nonlinear divided estimates
  obtain ⟨κ₁,hκ₁,δ₂,hδ₂,hreal⟩ := lcF_odd_nonlinear_divided_approximation γ v
    lcAlignedRealCoordinate isOpen_lc_Y_pos
    (fun z hz => (lc_aligned_real_contDiffAt hz).of_le (by simp))
    (fun z _ => lcAlignedRealCoordinate_reflect z) hr (half_pos hm) hη₀ hγ
    (fun t ht => hY t ht) hv dv hi
  obtain ⟨κ₂,hκ₂,δ₃,hδ₃,hrt⟩ := lcF_odd_nonlinear_divided_approximation γ v
    lcAlignedRealRate (isOpen_lcAdmissible.inter isOpen_lc_Y_pos)
    (fun z hz => lcAlignedRealRate_contDiffAt hz.1 hz.2)
    (fun z hz => lcAlignedRealRate_reflect hz.2) hr (half_pos hc) hη₀ hγ
    (fun t ht => ⟨(hγ t (lcF_mem_Ioo hη₀ ht)).1,hY t ht⟩) hv dv hi
  -- aligned imaginary coordinate before and on the collar
  obtain ⟨δ₅,hδ₅,hpre⟩ := lcF_all_solution_open_condition γ hr hη₀ hγ
    (J := Set.Icc 0 l) isCompact_Icc hlsub isOpen_lc_aligned_imag_positive
    (fun t ht => ⟨hY t (hlsub ht),hbefore t ht⟩)
  obtain ⟨δ₆,hδ₆,hrateζ⟩ := lcF_negative_rate_persists γ hr hη₀ hγ
    (J := Set.Icc l r) isCompact_Icc hcsub (fun t ht => hY t (hcsub ht)) hrate
  have hrmem : r ∈ Set.Icc 0 r := ⟨hr.le,le_rfl⟩
  obtain ⟨δ₇,hδ₇,hend⟩ := lcF_observable_at_time γ hr hrmem
    (half_pos (neg_pos.mpr hright)) hη₀ hγ lcAlignedImagCoordinate
    (lc_aligned_imag_contDiffAt (hY r hrmem)).continuousAt
  obtain ⟨δ₈,hδ₈,hadm⟩ := lcF_all_solution_admissible γ hr hη₀ hγ
  let κ := min κ₁ κ₂
  let δ := min δ₀ (min δ₂ (min δ₃ (min δ₅ (min δ₆ (min δ₇ δ₈)))))
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₅
    (lt_min hδ₆ (lt_min hδ₇ hδ₈)))))
  refine ⟨κ,hκ,δ,hδ,?_⟩
  intro p A' Y' B' k' P hp hn hk hP ζ hζ hiζ
  have hle : ∀ d : ℝ, (δ ≤ d) → ∀ z, z ∈ Metric.ball (γ 0) δ → z ∈ Metric.ball (γ 0) d :=
    fun d hd z hz => Metric.ball_subset_ball hd hz
  have h0 : δ ≤ δ₀ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h2 : δ ≤ δ₂ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h3 : δ ≤ δ₃ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h5 : δ ≤ δ₅ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h6 : δ ≤ δ₆ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h7 : δ ≤ δ₇ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h8 : δ ≤ δ₈ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have k1 : |k'-k₀| ≤ κ₁ := hk.trans (min_le_left _ _)
  have k2 : |k'-k₀| ≤ κ₂ := hk.trans (min_le_right _ _)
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
    · have h := hreal p A' Y' B' k' P (hle _ h2 _ hp) (hle _ h2 _ hn) k1 hP ζ hζ hiζ t
        ⟨ht.1.le,ht.2⟩
      have hD' := hD t ⟨htη,ht.2⟩
      have := (abs_lt.mp h).1
      change 0 < lcAlignedRealCoordinate (ζ t)/P
      linarith
    · have hmono : StrictMonoOn (fun s => lcAlignedRealCoordinate (ζ s)/P) (Set.Icc 0 η) := by
        have hd : ∀ s ∈ Set.Icc 0 η, HasDerivAt (fun x => lcAlignedRealCoordinate (ζ x)/P)
            (lcAlignedRealRate (ζ s)/P) s := fun s hs =>
          (lc_aligned_real_trajectory_derivative ζ s (hfac s (hηsub hs)).1
            (hζ s (hηsub hs))).div_const P
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hsm : s ∈ Set.Icc 0 η := ⟨hs.1.le,hs.2.le⟩
          rw [(hd s hsm).deriv]
          have h := hrt p A' Y' B' k' P (hle _ h3 _ hp) (hle _ h3 _ hn) k2 hP ζ hζ hiζ s
            (hηsub hsm)
          have hD' := hDrate s hsm
          have := (abs_lt.mp h).1
          linarith
      have hf0 : lcAlignedRealCoordinate (ζ 0)/P = 0 := by
        simp [hiζ, lcAugmentedLaunch, lcLaunchState, lcAlignedRealCoordinate, lcAlignedReal]
      have := hmono ⟨le_rfl,hη.le⟩ ⟨ht.1.le,(lt_of_not_ge htη).le⟩ ht.1
      change 0 < lcAlignedRealCoordinate (ζ t)/P
      simp only [hf0] at this
      exact this
  · -- the aligned event and positivity of the imaginary factor before it
    have hrt' := hrateζ ζ (hz _ h6) hζ
    have hlmem : l ∈ Set.Icc 0 l := ⟨hl.le,le_rfl⟩
    have hlpos : 0 < lcAlignedImagCoordinate (ζ l) := (hpre ζ (hz _ h5) hζ l hlmem).2
    have hrneg : lcAlignedImagCoordinate (ζ r) < 0 := by
      have h := (abs_lt.mp (hend ζ (hz _ h7) hζ)).2
      linarith
    obtain ⟨te,hte,hzero',hd,hneg⟩ := negative_rate_transverse_zero
      (fun s => lcAlignedImagCoordinate (ζ s)) (fun s => lcAlignedImagRate (ζ s)) hlr
      (fun s hs => (hrt' s hs).1.continuousAt.continuousWithinAt) hlpos hrneg
      (fun s hs => hrt' s (Set.Ioo_subset_Icc_self hs))
    refine ⟨te,hte,hzero',hd,hneg,?_⟩
    have hanti : StrictAntiOn (fun s => lcAlignedImagCoordinate (ζ s)) (Set.Icc l r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc l r)
        (fun s hs => (hrt' s hs).1.continuousAt.continuousWithinAt)
      intro s hs
      rw [interior_Icc] at hs
      rw [(hrt' s (Set.Ioo_subset_Icc_self hs)).1.deriv]
      exact (hrt' s (Set.Ioo_subset_Icc_self hs)).2
    intro s hs
    by_cases hsl : s ≤ l
    · exact (hpre ζ (hz _ h5) hζ s ⟨hs.1,hsl⟩).2
    · have hls : l < s := lt_of_not_ge hsl
      have h := hanti ⟨hls.le,(hs.2.trans hte.2).le⟩ ⟨hte.1.le,hte.2.le⟩ hs.2
      simpa only [hzero'] using h

end ACS4
