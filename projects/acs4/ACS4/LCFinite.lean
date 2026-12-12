import ACS4.FirstEvent
import ACS4.GenericContinuation

/-!
# Finite-interval regularized comparison theorems

The regularized (LC) comparison theorems of `RadialReference` and `FirstEvent` assume a global
reference solution.  Here the reference is only required on `Set.Ioo (-η₀) (T+η₀)`, where it is
admissible and solves the augmented LC equations; the conclusions concern `[0,T]`.  Existence of
nearby solutions comes from `ACS4.Generic.reference_finite_continuation`, applied to
`F := lcAugmentedField` on the open set `{z | LCAdmissible z}`.
-/

noncomputable section
namespace ACS4
open Filter Topology

theorem lcF_mem_Ioo {T η₀ t : ℝ} (hη₀ : 0 < η₀) (ht : t ∈ Set.Icc 0 T) :
    t ∈ Set.Ioo (-η₀) (T+η₀) := ⟨by linarith [ht.1, hη₀], by linarith [ht.2, hη₀]⟩

theorem lcF_continuousOn (γ : ℝ → LCParameterState) {T η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ContinuousOn γ (Set.Icc 0 T) :=
  fun t ht => (hγ t (lcF_mem_Ioo hη₀ ht)).2.continuousAt.continuousWithinAt

/-- Nearby solutions exist on `[0,T]` and stay in a tube around the finite-interval reference. -/
theorem lcF_continuation_in_tube (γ : ℝ → LCParameterState) {T ρ : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ∃ δ > (0 : ℝ), ∃ Ξ : LCParameterState → ℝ → LCParameterState,
      ∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Ξ z t) ∧ HasDerivAt (Ξ z) (lcAugmentedField (Ξ z t)) t ∧
        dist (Ξ z t) (γ t) < ρ := by
  have hγ' : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      HasDerivAt γ (lcAugmentedField (γ t)) t ∧ γ t ∈ {z : LCParameterState | LCAdmissible z} :=
    fun t ht => ⟨(hγ t ht).2, (hγ t ht).1⟩
  have hF1 : ∀ z ∈ {z : LCParameterState | LCAdmissible z},
      ContDiffAt ℝ 1 lcAugmentedField z :=
    fun z hz => (contDiffAt_lcAugmentedField hz).of_le (by simp)
  obtain ⟨δ, hδ, ε, hε, Ξ, hsol, hcont⟩ := Generic.reference_finite_continuation
    lcAugmentedField {z : LCParameterState | LCAdmissible z} isOpen_lcAdmissible hF1 γ hT hη₀ hγ'
  have hsub : Set.Icc 0 T ⊆ Set.Ioo (-ε) (T+ε) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ0 : γ 0 ∈ Metric.ball (γ 0) δ := Metric.mem_ball_self hδ
  have href : ∀ t ∈ Set.Icc (0:ℝ) T, Ξ (γ 0) t = γ t := by
    have := Generic.eqOn_Icc_of_solutions lcAugmentedField hT γ (Ξ (γ 0))
      (fun t ht => hF1 _ (hγ t (lcF_mem_Ioo hη₀ ht)).1)
      (fun t ht => (hγ t (lcF_mem_Ioo hη₀ ht)).2)
      (fun t ht => ((hsol _ hγ0).2 t (hsub ht)).2) ((hsol _ hγ0).1.symm)
    exact fun t ht => (this ht).symm
  have hnear : ∀ᶠ z in 𝓝 (γ 0), ∀ t ∈ Set.Icc (0:ℝ) T, dist (Ξ z t) (γ t) < ρ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : ContinuousAt (Function.uncurry Ξ) (γ 0, t) :=
      hcont.continuousAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
        ⟨hγ0, hsub ht⟩)
    have hd : ContinuousAt (fun z : LCParameterState × ℝ => dist (Ξ z.1 z.2) (γ z.2))
        (γ 0, t) :=
      hc.dist ((hγ t (lcF_mem_Ioo hη₀ ht)).2.continuousAt.comp continuousAt_snd)
    have hlt : dist (Ξ (γ 0) t) (γ t) < ρ := by rw [href t ht, dist_self]; exact hρ
    exact hd (gt_mem_nhds hlt)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp
    (hnear.and (Metric.isOpen_ball.mem_nhds hγ0))
  refine ⟨δ₁, hδ₁, Ξ, ?_⟩
  intro z hz
  have h := hball hz
  exact ⟨(hsol z h.2).1, fun t ht => ⟨((hsol z h.2).2 t (hsub ht)).1,
    ((hsol z h.2).2 t (hsub ht)).2, h.1 t ht⟩⟩

/-- Uniform proximity for every actual solution with nearby initial data, finite-interval
reference. -/
theorem lcF_all_solution_proximity (γ : ℝ → LCParameterState) {T ρ : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ Set.Icc 0 T, dist (ζ t) (γ t) < ρ := by
  obtain ⟨δ,hδ,Ξ,hflow⟩ := lcF_continuation_in_tube γ hT hρ hη₀ hγ
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ
  have heq := lc_augmented_solution_unique_on_Icc (Ξ (ζ 0)) ζ hT
    (fun t ht => ((hflow _ hz).2 t ht).1)
    (fun t ht => ((hflow _ hz).2 t ht).2.1) hζ (hflow _ hz).1
  intro t ht
  rw [← heq ht]
  exact ((hflow _ hz).2 t ht).2.2

/-- Any open state condition holding on a compact part of the reference
trajectory also holds for every sufficiently nearby actual solution. -/
theorem lcF_all_solution_open_condition (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Set.Icc 0 T)
    {O : Set LCParameterState} (hO : IsOpen O) (hmem : ∀ t ∈ J, γ t ∈ O) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ J, ζ t ∈ O := by
  have hc : ContinuousOn γ J := (lcF_continuousOn γ hη₀ hγ).mono hJT
  have hcompact := hJ.image_of_continuousOn hc
  obtain ⟨r,hr,htube⟩ := hcompact.exists_cthickening_subset_open hO
    (by rintro z ⟨t,ht,rfl⟩; exact hmem t ht)
  obtain ⟨δ,hδ,hnear⟩ := lcF_all_solution_proximity γ hT hr hη₀ hγ
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ t ht
  exact htube (Metric.closedBall_subset_cthickening (Set.mem_image_of_mem γ ht) r
    (hnear ζ hz hζ t (hJT ht)).le)



open scoped ContDiff NNReal in
/-- The secant estimate applied to actual LC solutions along an entire
admissible reference interval. The common field bounds and the nearby
solutions are constructed here, rather than assumed. -/
theorem lcF_secant_estimate (γ v : ℝ → LCParameterState) {T B : ℝ}
    (hT : 0 < T) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  have hc := lcF_continuousOn γ hη₀ hγ
  obtain ⟨r,hr,L,K,hK,hbounds⟩ := lc_compact_reference_derivative_lipschitz γ
    (a := 0) (b := T) hc (fun t ht => (hγ t (lcF_mem_Ioo hη₀ ht)).1)
  refine ⟨r,hr,L,K+1,by linarith,?_⟩
  intro ρ hρ hρr
  obtain ⟨δ,hδ,Ξ,hΞ⟩ := lcF_continuation_in_tube γ hT hρ hη₀ hγ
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

/-- Scaled differences of actual nearby LC trajectories approximate a
reference variation uniformly, with independent control of the data
neighborhood and the initial secant error. -/
theorem lcF_secant_uniform_approximation (γ v : ℝ → LCParameterState) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨r,hr,L,K,hK,hest⟩ := lcF_secant_estimate γ v hT hη₀ hγ hv dv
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
theorem lcF_secant_positive (γ v : ℝ → LCParameterState)
    (ℓ : LCParameterState →L[ℝ] ℝ) {T m : ℝ} {J : Set ℝ}
    (hT : 0 < T) (hm : 0 < m) (hJ : J ⊆ Set.Icc 0 T)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨η,hη,δ,hδ,Ξ,hflow,hclose⟩ := lcF_secant_uniform_approximation γ v hT
    (div_pos hm hden) hη₀ hγ hv dv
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

/-- A vanishing exterior component of the reference variation yields a
uniformly small exterior divided response of nearby opposite launches. -/
theorem lcF_exterior_divided_small (γ v : ℝ → LCParameterState) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨κ,hκ,δ,hδ,Ξ,hflow,hclose⟩ := lcF_secant_uniform_approximation γ v hT
    (div_pos hε hden) hη₀ hγ hv dv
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

theorem lcF_all_solution_alignment_bound (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hY : ∀ t ∈ Set.Icc 0 T, 0 < (γ t).2.2.2.2.1.re) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ Set.Icc 0 T, 0 < (ζ t).2.2.2.2.1.re ∧ |lcAlignmentFactor (ζ t)| ≤ C := by
  have hc : ContinuousOn γ (Set.Icc 0 T) := lcF_continuousOn γ hη₀ hγ
  obtain ⟨r,hr,C,hC,hbound⟩ := lc_compact_alignment_tube γ hc hY
  obtain ⟨δ,hδ,hnear⟩ := lcF_all_solution_proximity γ hT hr hη₀ hγ
  refine ⟨δ,hδ,C,hC,?_⟩
  intro ζ hz hζ t ht
  exact hbound t ht (ζ t) (hnear ζ hz hζ t ht).le

/-- Quantitative approximation of the one-sided inner divided response. -/
theorem lcF_inner_divided_approximation (γ v : ℝ → LCParameterState) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨κ,hκ,δ,hδ,Ξ,hflow,hclose⟩ := lcF_secant_uniform_approximation γ v hT
    (div_pos hε hden) hη₀ hγ hv dv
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
theorem lcF_aligned_launch_positive (γ v : ℝ → LCParameterState)
    {T m : ℝ} {J : Set ℝ} (hT : 0 < T) (hm : 0 < m)
    (hJ : J ⊆ Set.Icc 0 T) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨δ₀,hδ₀,C,hC,hfactor⟩ := lcF_all_solution_alignment_bound γ hT hη₀ hγ hY
  obtain ⟨κ₁,hκ₁,δ₁,hδ₁,hinner⟩ := lcF_inner_divided_approximation γ v hT
    (half_pos hm) hη₀ hγ hv dv hi
  have heps : 0 < (m/2)/(C+1) := div_pos (half_pos hm) (by linarith)
  obtain ⟨κ₂,hκ₂,δ₂,hδ₂,houter⟩ := lcF_exterior_divided_small γ v hT
    heps hη₀ hγ hv dv hi hzero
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

theorem lcF_negative_rate_persists (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Set.Icc 0 T)
    (hY : ∀ t ∈ J, 0 < (γ t).2.2.2.2.1.re)
    (hrate : ∀ t ∈ J, lcAlignedImagRate (γ t) < 0) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ J, HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
        (lcAlignedImagRate (ζ t)) t ∧ lcAlignedImagRate (ζ t) < 0 := by
  obtain ⟨δ,hδ,hnear⟩ := lcF_all_solution_open_condition γ hT hη₀ hγ hJ hJT
    isOpen_lc_aligned_negative_rate (fun t ht => ⟨(hγ t (lcF_mem_Ioo hη₀ (hJT ht))).1,hY t ht,hrate t ht⟩)
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ t ht
  have h := hnear ζ hz hζ t ht
  exact ⟨lc_aligned_imag_trajectory_derivative ζ t h.2.1 (hζ t (hJT ht)),h.2.2⟩

/-- A continuous observable at one reference time is controlled for every
nearby actual solution. This supplies the endpoint signs for a crossing. -/
theorem lcF_observable_at_time (γ : ℝ → LCParameterState) {T t ε : ℝ}
    (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) (hε : 0 < ε)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    (f : LCParameterState → ℝ) (hf : ContinuousAt f (γ t)) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ s ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ s)) s) →
      |f (ζ t)-f (γ t)| < ε := by
  have hn : f ⁻¹' Metric.ball (f (γ t)) ε ∈ 𝓝 (γ t) := hf (Metric.ball_mem_nhds _ hε)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨δ,hδ,hnear⟩ := lcF_all_solution_proximity γ hT hr hη₀ hγ
  refine ⟨δ,hδ,?_⟩
  intro ζ hz hζ
  have h := hball (hnear ζ hz hζ t ht)
  simpa only [Set.mem_preimage,Metric.mem_ball,Real.dist_eq] using h

/-- A strictly decreasing reference crossing persists as a transverse
zero of the aligned imaginary coordinate for every nearby actual solution. -/
theorem lcF_transverse_crossing (γ : ℝ → LCParameterState) {T a b : ℝ}
    (hT : 0 < T) (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Icc 0 T)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨δ₀,hδ₀,hder⟩ := lcF_negative_rate_persists γ hT hη₀ hγ isCompact_Icc hsub hY hrate
  obtain ⟨δ₁,hδ₁,hl⟩ := lcF_observable_at_time γ hT (hsub hia) (half_pos hleft) hη₀ hγ
    lcAlignedImagCoordinate (lc_aligned_imag_contDiffAt (hY a hia)).continuousAt
  obtain ⟨δ₂,hδ₂,hr⟩ := lcF_observable_at_time γ hT (hsub hib)
    (half_pos (neg_pos.mpr hright)) hη₀ hγ lcAlignedImagCoordinate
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

/-- Compact reference admissibility controls both true exterior pair
distances along every nearby actual solution, not only at the event. -/
theorem lcF_all_solution_admissible (γ : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℝ → LCParameterState,
      ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) →
      ∀ t ∈ Set.Icc 0 T, LCAdmissible (ζ t) := by
  exact lcF_all_solution_open_condition γ hT hη₀ hγ isCompact_Icc
    (fun _ ht => ht) isOpen_lcAdmissible (fun t ht => (hγ t (lcF_mem_Ioo hη₀ ht)).1)

/-- Any linear observable that is odd under the physical reflection has
its one-sided divided value uniformly close to the reference response. -/
theorem lcF_odd_divided_approximation (γ v : ℝ → LCParameterState)
    (ℓ : LCParameterState →L[ℝ] ℝ) (hodd : ∀ z, ℓ (lcAugmentedReflect z) = -ℓ z)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (T+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨κ,hκ,δ,hδ,Ξ,hflow,hclose⟩ := lcF_secant_uniform_approximation γ v hT
    (div_pos hε hden) hη₀ hγ hv dv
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

/-- The aligned event is the first collinearity after the launch: on the
whole open interval between them both aligned factors are positive. -/
theorem lcF_launch_first_event (γ v : ℝ → LCParameterState)
    {r l η m c : ℝ} (hη : 0 < η) (hηl : η ≤ l) (hlr : l < r) (hm : 0 < m) (hc : 0 < c)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (r+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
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
  obtain ⟨δ₀,hδ₀,C,hC,hfactor⟩ := lcF_all_solution_alignment_bound γ hr hη₀ hγ hY
  have hcγ : ContinuousOn γ (Set.Icc 0 r) := lcF_continuousOn γ hη₀ hγ
  obtain ⟨Bd,hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcγ
  obtain ⟨δ₁,hδ₁,hnear⟩ := lcF_all_solution_proximity γ hr one_pos hη₀ hγ
  set M : ℝ := (Bd+1)^2 with hMdef
  have hM : 0 ≤ M := sq_nonneg _
  have hden : 0 < 2*(1+C*M) := by positivity
  set ε : ℝ := c/(2*(1+C*M)) with hεdef
  have hε : 0 < ε := div_pos hc hden
  have hεC : ε*(1+C*M) = c/2 := by
    rw [hεdef]
    field_simp
  -- divided response estimates
  obtain ⟨κ₁,hκ₁,δ₂,hδ₂,hW⟩ := lcF_odd_divided_approximation γ v
    lcRealInnerVelocity lcRealInnerVelocity_reflect hr hε hη₀ hγ hv dv hi
  obtain ⟨κ₂,hκ₂,δ₃,hδ₃,hE⟩ := lcF_odd_divided_approximation γ v
    lcImagExteriorVelocity lcImagExteriorVelocity_reflect hr hε hη₀ hγ hv dv hi
  obtain ⟨κ₃,hκ₃,δ₄,hδ₄,hJ⟩ := lcF_aligned_launch_positive γ v
    (J := Set.Icc η r) hr hm (fun t ht => ⟨hη.le.trans ht.1,ht.2⟩) hη₀ hγ hv dv hi hpos hzero hY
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

end ACS4
