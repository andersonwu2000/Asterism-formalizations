import ACS4.GenericContinuation
import ACS4.HelioField
import ACS4.FirstEventGeneral

/-!
# Generic secant approximation, reflection, and odd divided approximation

For a `C²` field `F` on an open set `U` of a proper real normed space, a reference solution `γ`
on `(-η, T+η)` and a variation `v` on `[0,T]`, scaled differences of nearby solutions approximate
`v` uniformly.  If a continuous linear isometric involution `R` commutes with `F`, fixes the
reference, and an observable `φ` is `R`-odd, then the divided value `φ (ζ t) / p` of a solution
launched from `x` with `R x` also near the reference approximates the linearization of `φ`.
The heliocentric field is an instance (conjugation on each component).
-/

noncomputable section

open Filter Topology Set
open scoped NNReal ContDiff

namespace ACS4
namespace Generic

section Odd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Uniform bounds on `fderiv F` and a common Lipschitz constant for it on a closed tube around
a compact subset of `U`, for a `C²` field. -/
theorem tube_lipschitz (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 2 F z) {K₀ : Set E} (hK : IsCompact K₀) (hKU : K₀ ⊆ U) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∃ K ≥ (0 : ℝ), ∀ z ∈ K₀,
      (∀ w ∈ Metric.closedBall z r, w ∈ U ∧ ‖fderiv ℝ F w‖ ≤ K) ∧
      LipschitzOnWith L (fderiv ℝ F) (Metric.closedBall z r) := by
  obtain ⟨r, hr, htube⟩ := hK.exists_cthickening_subset_open hU hKU
  have hct := hK.cthickening (r := r)
  have hd : ∀ z ∈ Metric.cthickening r K₀, ContDiffAt ℝ 1 (fderiv ℝ F) z := by
    intro z hz
    exact (hF z (htube hz)).fderiv_right (by norm_num)
  have hD : ContinuousOn (fderiv ℝ F) (Metric.cthickening r K₀) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hDD : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (Metric.cthickening r K₀) := by
    intro z hz
    exact ((hd z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨K, hK'⟩ := hct.exists_bound_of_continuousOn hD
  obtain ⟨L, hL⟩ := hct.exists_bound_of_continuousOn hDD
  refine ⟨r, hr, ⟨max L 0, le_max_right _ _⟩, max K 0, le_max_right _ _, ?_⟩
  intro z hz
  have hball : Metric.closedBall z r ⊆ Metric.cthickening r K₀ :=
    Metric.closedBall_subset_cthickening hz r
  constructor
  · intro w hw
    exact ⟨htube (hball hw), (hK' w (hball hw)).trans (le_max_left _ _)⟩
  · apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    · intro w hw
      exact (hd w (hball hw)).differentiableAt (by simp)
    · intro w hw
      exact_mod_cast (hL w (hball hw)).trans (le_max_left L 0)
    · exact convex_closedBall z r

/-- The secant estimate along nearby solutions with explicit Gronwall constants. -/
theorem secant_estimate (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 2 F z) (γ v : ℝ → E) {T η B : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U)
    (hv : ContinuousOn v (Icc 0 T))
    (dv : ∀ t ∈ Ico 0 T, HasDerivAt v ((fderiv ℝ F (γ t)) (v t)) t)
    (hB : ∀ t ∈ Ico 0 T, ‖v t‖ ≤ B) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∃ K > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∃ δ > (0 : ℝ), ∃ Ξ : E → ℝ → E,
        (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Icc 0 T,
          Ξ z t ∈ U ∧ HasDerivAt (Ξ z) (F (Ξ z t)) t) ∧
        ∀ x ∈ Metric.ball (γ 0) δ, ∀ y ∈ Metric.ball (γ 0) δ, ∀ c e : ℝ,
          ‖c • (y - x) - v 0‖ ≤ e → ∀ t ∈ Icc 0 T,
          ‖c • (Ξ y t - Ξ x t) - v t‖ ≤ gronwallBound e (K + L * ρ) (L * ρ * B) t := by
  have hF1 : ∀ z ∈ U, ContDiffAt ℝ 1 F z := fun z hz => (hF z hz).of_le (by norm_num)
  have hIcc : ∀ t ∈ Icc (0:ℝ) T, t ∈ Ioo (-η) (T+η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcγ : ContinuousOn γ (Icc 0 T) := fun t ht =>
    (hγ t (hIcc t ht)).1.continuousAt.continuousWithinAt
  have hK : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hcγ
  have hKU : γ '' Icc 0 T ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact (hγ t (hIcc t ht)).2
  obtain ⟨r, hr, L, K, hK0, hbounds⟩ := tube_lipschitz F U hU hF hK hKU
  refine ⟨r, hr, L, K + 1, by linarith, ?_⟩
  intro ρ hρ hρr
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, Ξ, hsol, -⟩ := reference_finite_continuation F U hU hF1 γ hT hη hγ
  obtain ⟨δ₂, hδ₂, hprox⟩ := reference_all_solution_proximity F U hU hF1 γ hT hη hγ hρ
  have hIcc2 : Icc (0:ℝ) T ⊆ Ioo (-ε₁) (T+ε₁) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb1 : ∀ z ∈ Metric.ball (γ 0) (min δ₁ δ₂), z ∈ Metric.ball (γ 0) δ₁ :=
    fun z hz => Metric.ball_subset_ball (min_le_left _ _) hz
  have hb2 : ∀ z ∈ Metric.ball (γ 0) (min δ₁ δ₂), z ∈ Metric.ball (γ 0) δ₂ :=
    fun z hz => Metric.ball_subset_ball (min_le_right _ _) hz
  have hflow : ∀ z ∈ Metric.ball (γ 0) (min δ₁ δ₂), Ξ z 0 = z ∧ ∀ t ∈ Icc (0:ℝ) T,
      Ξ z t ∈ U ∧ HasDerivAt (Ξ z) (F (Ξ z t)) t := fun z hz =>
    ⟨((hsol z (hb1 z hz)).1), fun t ht => (hsol z (hb1 z hz)).2 t (hIcc2 ht)⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Ξ, hflow, ?_⟩
  intro x hx y hy c e hinit t ht
  have hnearz : ∀ z ∈ Metric.ball (γ 0) (min δ₁ δ₂), ∀ s ∈ Icc (0:ℝ) T,
      dist (Ξ z s) (γ s) < ρ := by
    intro z hz s hs
    have := hprox (Ξ z) (by rw [(hflow z hz).1]; exact hb2 z hz)
      (fun u hu => ((hflow z hz).2 u hu).2) s hs
    exact this.2
  have hxc : ContinuousOn (Ξ x) (Icc 0 T) :=
    fun s hs => ((hflow x hx).2 s hs).2.continuousAt.continuousWithinAt
  have hyc : ContinuousOn (Ξ y) (Icc 0 T) :=
    fun s hs => ((hflow y hy).2 s hs).2.continuousAt.continuousWithinAt
  have h := exact_trajectory_secant_bound F
    (fun s => Metric.closedBall (γ s) r) γ (Ξ x) (Ξ y) v c hρ.le
    (fun s _ => convex_closedBall (γ s) r)
    (fun s hs z hz => (hF z ((hbounds (γ s) (mem_image_of_mem γ (Ico_subset_Icc_self hs))).1 z hz).1).differentiableAt
      (by norm_num))
    (fun s hs => (hbounds (γ s) (mem_image_of_mem γ (Ico_subset_Icc_self hs))).2)
    hxc hyc hv
    (fun s hs => ((hflow x hx).2 s (Ico_subset_Icc_self hs)).2)
    (fun s hs => ((hflow y hy).2 s (Ico_subset_Icc_self hs)).2) dv
    (fun s hs => (((hbounds (γ s) (mem_image_of_mem γ (Ico_subset_Icc_self hs))).1 (γ s)
      (Metric.mem_closedBall_self hr.le)).2).trans (by linarith : K ≤ K + 1)) hB
    (by
      intro s hs
      have hs' := Ico_subset_Icc_self hs
      have hxs := hnearz x hx s hs'
      have hys := hnearz y hy s hs'
      exact ⟨Metric.mem_closedBall.mpr (hxs.le.trans hρr),
        Metric.mem_closedBall.mpr (hys.le.trans hρr), Metric.mem_closedBall_self hr.le,
        Metric.mem_closedBall.mpr hxs.le, Metric.mem_closedBall.mpr hys.le⟩)
    (by simpa only [(hflow x hx).1, (hflow y hy).1] using hinit)
  simpa only [sub_zero] using h t ht

/-- **Uniform secant approximation.** Scaled differences of nearby solutions approximate the
reference variation uniformly on `[0,T]`. -/
theorem secant_uniform_approximation (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 2 F z) (γ v : ℝ → E) {T η ε : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hε : 0 < ε)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U)
    (hv : ContinuousOn v (Icc 0 T))
    (dv : ∀ t ∈ Ico 0 T, HasDerivAt v ((fderiv ℝ F (γ t)) (v t)) t) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Ξ : E → ℝ → E,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Icc 0 T,
        Ξ z t ∈ U ∧ HasDerivAt (Ξ z) (F (Ξ z t)) t) ∧
      ∀ x ∈ Metric.ball (γ 0) δ, ∀ y ∈ Metric.ball (γ 0) δ, ∀ c : ℝ,
        ‖c • (y - x) - v 0‖ ≤ κ → ∀ t ∈ Icc 0 T,
        ‖c • (Ξ y t - Ξ x t) - v t‖ < ε := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨r, hr, L, K, hK, hest⟩ := secant_estimate F U hU hF γ v hT hη hγ hv dv
    (fun t ht => hB t (Ico_subset_Icc_self ht))
  obtain ⟨σ, hσ, hsmall⟩ := gronwall_small_uniform (L := (L : ℝ)) (B := B)
    hK hε (Icc 0 T) isCompact_Icc
  have hρ : 0 < min r (σ/2) := lt_min hr (half_pos hσ)
  have hρr : min r (σ/2) ≤ r := min_le_left _ _
  have hρσ : min r (σ/2) < σ := (min_le_right r (σ/2)).trans_lt (half_lt_self hσ)
  obtain ⟨δ, hδ, Ξ, hflow, hbound⟩ := hest _ hρ hρr
  refine ⟨min r (σ/2), hρ, δ, hδ, Ξ, hflow, ?_⟩
  intro x hx y hy c hi t ht
  have hmb : min r (σ/2) ∈ Metric.ball (0:ℝ) σ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ]
    exact hρσ
  exact (hbound x hx y hy c _ hi t ht).trans_lt (hsmall _ hmb t ht)

/-- **Uniform secant approximation, all solutions.** The same estimate for arbitrary
solutions on `[0,T]` (by uniqueness). -/
theorem secant_uniform_approximation_all (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 2 F z) (γ v : ℝ → E) {T η ε : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hε : 0 < ε)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U)
    (hv : ContinuousOn v (Icc 0 T))
    (dv : ∀ t ∈ Ico 0 T, HasDerivAt v ((fderiv ℝ F (γ t)) (v t)) t) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ζx ζy : ℝ → E,
      ζx 0 ∈ Metric.ball (γ 0) δ → ζy 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Icc 0 T, HasDerivAt ζx (F (ζx t)) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt ζy (F (ζy t)) t) → ∀ c : ℝ,
      ‖c • (ζy 0 - ζx 0) - v 0‖ ≤ κ → ∀ t ∈ Icc 0 T,
      ‖c • (ζy t - ζx t) - v t‖ < ε := by
  have hF1 : ∀ z ∈ U, ContDiffAt ℝ 1 F z := fun z hz => (hF z hz).of_le (by norm_num)
  obtain ⟨κ, hκ, δ, hδ, Ξ, hflow, hclose⟩ :=
    secant_uniform_approximation F U hU hF γ v hT hη hε hγ hv dv
  refine ⟨κ, hκ, δ, hδ, ?_⟩
  intro ζx ζy hx hy dx dy c hc t ht
  have ex : ∀ s ∈ Icc (0:ℝ) T, Ξ (ζx 0) s = ζx s := fun s hs =>
    eqOn_Icc_of_solutions F hT (Ξ (ζx 0)) ζx
      (fun u hu => hF1 _ ((hflow _ hx).2 u hu).1) (fun u hu => ((hflow _ hx).2 u hu).2) dx
      (hflow _ hx).1 hs
  have ey : ∀ s ∈ Icc (0:ℝ) T, Ξ (ζy 0) s = ζy s := fun s hs =>
    eqOn_Icc_of_solutions F hT (Ξ (ζy 0)) ζy
      (fun u hu => hF1 _ ((hflow _ hy).2 u hu).1) (fun u hu => ((hflow _ hy).2 u hu).2) dy
      (hflow _ hy).1 hs
  have := hclose _ hx _ hy c hc t ht
  rwa [ey t ht, ex t ht] at this

/-! ### Reflection -/

omit [ProperSpace E] in
/-- Reflection of a solution is a solution (for a linear map commuting with `F` on `U`). -/
theorem reflect_hasDerivAt (F : E → E) (U : Set E) (R : E →L[ℝ] E)
    (hFR : ∀ z ∈ U, F (R z) = R (F z)) {ζ : ℝ → E} {t : ℝ} (hz : ζ t ∈ U)
    (h : HasDerivAt ζ (F (ζ t)) t) : HasDerivAt (fun s => R (ζ s)) (F (R (ζ t))) t := by
  rw [hFR _ hz]
  exact R.hasFDerivAt.comp_hasDerivAt t h

omit [ProperSpace E] in
/-- **Reflection uniqueness.** If `ζ` is a solution on `[0,T]` in `U`, then the solution from
`R (ζ 0)` is `R ∘ ζ`, provided `R` preserves `U` and commutes with `F` there. -/
theorem reflect_solution_eq (F : E → E) (U : Set E) (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (R : E →L[ℝ] E) (hFR : ∀ z ∈ U, F (R z) = R (F z)) (hRU : ∀ z ∈ U, R z ∈ U)
    {T : ℝ} (hT : 0 < T) (ζ ζ' : ℝ → E)
    (hζ : ∀ t ∈ Icc (0:ℝ) T, ζ t ∈ U ∧ HasDerivAt ζ (F (ζ t)) t)
    (hζ' : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ' (F (ζ' t)) t) (h0 : ζ' 0 = R (ζ 0)) :
    ∀ t ∈ Icc (0:ℝ) T, ζ' t = R (ζ t) := by
  intro t ht
  exact (eqOn_Icc_of_solutions F hT (fun s => R (ζ s)) ζ'
    (fun s hs => hF _ (hRU _ (hζ s hs).1))
    (fun s hs => reflect_hasDerivAt F U R hFR (hζ s hs).1 (hζ s hs).2) hζ' h0.symm ht).symm

omit [ProperSpace E] in
/-- Family form: the solution from `R x` is `R` of the solution from `x`. -/
theorem reflect_family (F : E → E) (U : Set E) (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (R : E →L[ℝ] E) (hFR : ∀ z ∈ U, F (R z) = R (F z)) (hRU : ∀ z ∈ U, R z ∈ U)
    {T : ℝ} (hT : 0 < T) (Ξ : E → ℝ → E) {x : E}
    (hx : Ξ x 0 = x ∧ ∀ t ∈ Icc (0:ℝ) T, Ξ x t ∈ U ∧ HasDerivAt (Ξ x) (F (Ξ x t)) t)
    (hRx : Ξ (R x) 0 = R x ∧ ∀ t ∈ Icc (0:ℝ) T,
      Ξ (R x) t ∈ U ∧ HasDerivAt (Ξ (R x)) (F (Ξ (R x) t)) t) :
    ∀ t ∈ Icc (0:ℝ) T, Ξ (R x) t = R (Ξ x t) :=
  reflect_solution_eq F U hF R hFR hRU hT (Ξ x) (Ξ (R x)) hx.2 (fun t ht => (hRx.2 t ht).2)
    (by rw [hRx.1, hx.1])

/-! ### Uniform linearization -/

theorem uniform_linearization (γ : ℝ → E) (φ : E → ℝ)
    {T ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn γ (Icc 0 T))
    {O : Set E} (hO : IsOpen O) (hmem : ∀ t ∈ Icc 0 T, γ t ∈ O)
    (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z) :
    ∃ ρ > (0 : ℝ), ∃ Bφ : ℝ, ∀ t ∈ Icc 0 T,
      Metric.ball (γ t) ρ ⊆ O ∧ ‖fderiv ℝ φ (γ t)‖ ≤ Bφ ∧
      ∀ x ∈ Metric.ball (γ t) ρ, ∀ y ∈ Metric.ball (γ t) ρ,
        |φ x - φ y - (fderiv ℝ φ (γ t)) (x - y)| ≤ ε * ‖x - y‖ := by
  have hK : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨r, hr, htube⟩ := hK.exists_cthickening_subset_open hO
    (by rintro z ⟨t, ht, rfl⟩; exact hmem t ht)
  have hKr := hK.cthickening (r := r)
  have hD : ContinuousOn (fderiv ℝ φ) (Metric.cthickening r (γ '' Icc 0 T)) :=
    fun z hz => ((hφ z (htube hz)).continuousAt_fderiv (by simp)).continuousWithinAt
  have hu := hKr.uniformContinuousOn_of_continuous hD
  obtain ⟨δ, hδ, hδD⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨Bφ, hB⟩ := hKr.exists_bound_of_continuousOn hD
  have hsubc : ∀ t ∈ Icc (0:ℝ) T, ∀ z, dist z (γ t) ≤ r →
      z ∈ Metric.cthickening r (γ '' Icc 0 T) := fun t ht z hz =>
    Metric.closedBall_subset_cthickening (mem_image_of_mem γ ht) r (by simpa using hz)
  refine ⟨min δ r, lt_min hδ hr, Bφ, ?_⟩
  intro t ht
  have hball : Metric.ball (γ t) (min δ r) ⊆ Metric.cthickening r (γ '' Icc 0 T) :=
    fun z hz => hsubc t ht z (by
      have := Metric.mem_ball.mp hz
      exact (this.trans_le (min_le_right _ _)).le)
  have hγt : γ t ∈ Metric.cthickening r (γ '' Icc 0 T) :=
    hsubc t ht _ (by simp [hr.le])
  refine ⟨fun z hz => htube (hball hz), hB _ hγt, ?_⟩
  intro x hx y hy
  let g : E → ℝ := fun z => φ z - (fderiv ℝ φ (γ t)) z
  have hgd : ∀ z ∈ Metric.ball (γ t) (min δ r), DifferentiableAt ℝ g z := fun z hz =>
    (((hφ z (htube (hball hz))).differentiableAt (by simp)).sub
      (fderiv ℝ φ (γ t)).differentiableAt)
  have hgb : ∀ z ∈ Metric.ball (γ t) (min δ r), ‖fderiv ℝ g z‖ ≤ ε := by
    intro z hz
    have h1 : fderiv ℝ g z = fderiv ℝ φ z - fderiv ℝ φ (γ t) := by
      have := ((hφ z (htube (hball hz))).differentiableAt (by simp)).hasFDerivAt.sub
        (fderiv ℝ φ (γ t)).hasFDerivAt
      exact this.fderiv
    rw [h1, ← dist_eq_norm]
    exact (hδD z (hball hz) (γ t) hγt (by
      have := Metric.mem_ball.mp hz
      exact this.trans_le (min_le_left _ _))).le
  have := (convex_ball (γ t) (min δ r)).norm_image_sub_le_of_norm_fderiv_le hgd hgb hy hx
  simp only [g, Real.norm_eq_abs] at this
  have e : φ x - φ y - (fderiv ℝ φ (γ t)) (x - y) =
      (φ x - (fderiv ℝ φ (γ t)) x) - (φ y - (fderiv ℝ φ (γ t)) y) := by
    rw [map_sub]; ring
  rw [e]
  exact this

/-! ### Odd divided approximation -/

/-- **Odd divided approximation.** For an `R`-odd `C¹` observable `φ`, the divided value
`φ (ζ t) / p` of any solution launched from `x` (with `R x` also near the reference, and
`(2p)⁻¹ • (x - R x)` near `v 0`) is uniformly close to `φ'(γ t) (v t)`. -/
theorem odd_divided_approximation (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 2 F z) (R : E →L[ℝ] E)
    (hRnorm : ∀ z, ‖R z‖ = ‖z‖) (hFR : ∀ z ∈ U, F (R z) = R (F z))
    (γ v : ℝ → E) {T η ε : ℝ} (hT : 0 < T) (hη : 0 < η) (hε : 0 < ε)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U)
    (hRγ : ∀ t ∈ Icc (0:ℝ) T, R (γ t) = γ t)
    (hv : ContinuousOn v (Icc 0 T))
    (dv : ∀ t ∈ Ico 0 T, HasDerivAt v ((fderiv ℝ F (γ t)) (v t)) t)
    (φ : E → ℝ) {O : Set E} (hO : IsOpen O) (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z)
    (hodd : ∀ z ∈ O, φ (R z) = -φ z) (hmem : ∀ t ∈ Icc (0:ℝ) T, γ t ∈ O) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : E, x ∈ Metric.ball (γ 0) δ →
      R x ∈ Metric.ball (γ 0) δ → ∀ p : ℝ, p ≠ 0 →
      ‖(2 * p)⁻¹ • (x - R x) - v 0‖ ≤ κ → ∀ ζ : ℝ → E,
      (∀ t ∈ Icc 0 T, HasDerivAt ζ (F (ζ t)) t) → ζ 0 = x →
      ∀ t ∈ Icc 0 T, |φ (ζ t) / p - (fderiv ℝ φ (γ t)) (v t)| < ε := by
  have hIcc : ∀ t ∈ Icc (0:ℝ) T, t ∈ Ioo (-η) (T+η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcγ : ContinuousOn γ (Icc 0 T) := fun t ht =>
    (hγ t (hIcc t ht)).1.continuousAt.continuousWithinAt
  have hF1 : ∀ z ∈ U, ContDiffAt ℝ 1 F z := fun z hz => (hF z hz).of_le (by norm_num)
  obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hBv1 : 0 < |Bv| + 1 := by positivity
  have hε₁ : 0 < ε / (2 * (|Bv| + 1)) := by positivity
  obtain ⟨ρ, hρ, Bφ, hlin⟩ := uniform_linearization γ φ hε₁ hcγ hO hmem hφ
  have hBφ1 : 0 < |Bφ| + 1 := by positivity
  have hε₂ : 0 < min 1 (ε / (2 * (|Bφ| + 1))) := lt_min one_pos (by positivity)
  obtain ⟨κ, hκ, δ₁, hδ₁, hall⟩ :=
    secant_uniform_approximation_all F U hU hF γ v hT hη hε₂ hγ hv dv
  obtain ⟨δ₂, hδ₂, hnear⟩ := reference_all_solution_proximity F U hU hF1 γ hT hη hγ hρ
  refine ⟨κ, hκ, min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx hRx p hp hk ζ hζ hiζ t ht
  have hx1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hx
  have hRx1 := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hRx
  have hx2 := Metric.ball_subset_ball (min_le_right δ₁ δ₂) hx
  have hprox := hnear ζ (by rw [hiζ]; exact hx2) hζ
  have hζU : ∀ s ∈ Icc (0:ℝ) T, ζ s ∈ U := fun s hs => (hprox s hs).1
  have hRζ : ∀ s ∈ Icc (0:ℝ) T, HasDerivAt (fun u => R (ζ u)) (F (R (ζ s))) s := fun s hs =>
    reflect_hasDerivAt F U R hFR (hζU s hs) (hζ s hs)
  have he := hall (fun u => R (ζ u)) ζ (by simpa [hiζ] using hRx1) (by rw [hiζ]; exact hx1)
    hRζ hζ (2 * p)⁻¹ (by simpa [hiζ] using hk) t ht
  obtain ⟨hball, hDB, hmv⟩ := hlin t ht
  have hxb : ζ t ∈ Metric.ball (γ t) ρ := by
    rw [Metric.mem_ball]; exact (hprox t ht).2
  have hyb : R (ζ t) ∈ Metric.ball (γ t) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : R (ζ t) - γ t = R (ζ t - γ t) := by rw [map_sub, hRγ t ht]
    rw [this, hRnorm, ← dist_eq_norm]
    exact (hprox t ht).2
  have hodd' : φ (R (ζ t)) = -φ (ζ t) := hodd _ (hball hxb)
  have hm := hmv _ hxb _ hyb
  set x' := ζ t
  set y := R (ζ t)
  set w := (2 * p)⁻¹ • (x' - y) with hw
  set D := fderiv ℝ φ (γ t)
  have hP2 : (2 * p)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hp)
  have hid : φ x' / p - D w = (2 * p)⁻¹ * (φ x' - φ y - D (x' - y)) := by
    rw [hw, map_smul, smul_eq_mul, hodd']
    field_simp
    ring
  have hwn : ‖w‖ = |(2 * p)⁻¹| * ‖x' - y‖ := by
    rw [hw, norm_smul, Real.norm_eq_abs]
  have hwv : ‖w - v t‖ < min 1 (ε / (2 * (|Bφ| + 1))) := by
    have : w - v t = (2 * p)⁻¹ • (x' - y) - v t := rfl
    rw [this]
    have h' := he
    rwa [show (2 * p)⁻¹ • (ζ t - R (ζ t)) - v t = w - v t from rfl] at h'
  have h1 : |φ x' / p - D w| ≤ ε / (2 * (|Bv| + 1)) * (|Bv| + 1) := by
    rw [hid, abs_mul]
    calc |(2 * p)⁻¹| * |φ x' - φ y - D (x' - y)|
        ≤ |(2 * p)⁻¹| * (ε / (2 * (|Bv| + 1)) * ‖x' - y‖) :=
          mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = ε / (2 * (|Bv| + 1)) * ‖w‖ := by rw [hwn]; ring
      _ ≤ ε / (2 * (|Bv| + 1)) * (|Bv| + 1) := by
          apply mul_le_mul_of_nonneg_left _ hε₁.le
          have h2 : ‖w - v t‖ < 1 := hwv.trans_le (min_le_left _ _)
          calc ‖w‖ ≤ ‖v t‖ + ‖w - v t‖ := norm_le_norm_add_norm_sub' _ _
            _ ≤ |Bv| + 1 := add_le_add ((hBv t ht).trans (le_abs_self _)) h2.le
  have h2 : |D w - D (v t)| < ε / 2 := by
    rw [← map_sub, ← Real.norm_eq_abs]
    calc ‖D (w - v t)‖ ≤ ‖D‖ * ‖w - v t‖ := D.le_opNorm _
      _ ≤ (|Bφ| + 1) * ‖w - v t‖ :=
          mul_le_mul_of_nonneg_right (hDB.trans ((le_abs_self _).trans (by linarith)))
            (norm_nonneg _)
      _ < (|Bφ| + 1) * (ε / (2 * (|Bφ| + 1))) :=
          mul_lt_mul_of_pos_left (hwv.trans_le (min_le_right _ _)) hBφ1
      _ = ε / 2 := by field_simp
  have h3 : ε / (2 * (|Bv| + 1)) * (|Bv| + 1) = ε / 2 := by field_simp
  have h4 : |φ x' / p - D (v t)| ≤ |φ x' / p - D w| + |D w - D (v t)| := by
    have := abs_add_le (φ x' / p - D w) (D w - D (v t))
    rwa [sub_add_sub_cancel] at this
  linarith

end Odd

end Generic

/-! ### The heliocentric field -/

/-- Complex conjugation on each of the four components of a heliocentric state. -/
def helioReflect : HState →L[ℝ] HState :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)))

theorem helioReflect_apply (s : HState) :
    helioReflect s = (starRingEnd ℂ s.1, starRingEnd ℂ s.2.1, starRingEnd ℂ s.2.2.1,
      starRingEnd ℂ s.2.2.2) := rfl

theorem helioReflect_involutive (s : HState) : helioReflect (helioReflect s) = s := by
  simp [helioReflect_apply]

theorem helioReflect_norm (s : HState) : ‖helioReflect s‖ = ‖s‖ := by
  simp [helioReflect_apply, Prod.norm_def]

theorem kern_conj (w : ℂ) : kern (starRingEnd ℂ w) = starRingEnd ℂ (kern w) := by
  simp [kern, Complex.real_smul]

/-- The heliocentric field commutes with the reflection (everywhere). -/
theorem helioField_reflect (a c ε : ℝ) (s : HState) :
    helioField a c ε (helioReflect s) = helioReflect (helioField a c ε s) := by
  simp only [helioReflect_apply, helioField, kern_conj, ← map_sub, Complex.real_smul]
  simp [kern, Complex.real_smul]

/-- The collision-free set. -/
theorem isOpen_helioFree : IsOpen {s : HState | HelioFree s} := by
  have h1 : IsOpen {s : HState | s.1 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have h2 : IsOpen {s : HState | s.2.2.1 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have h3 : IsOpen {s : HState | s.2.2.1 ≠ s.1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem helioReflect_free {s : HState} (h : HelioFree s) : HelioFree (helioReflect s) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa [helioReflect_apply] using h1
  · simpa [helioReflect_apply] using h2
  · intro h
    exact h3 ((starRingEnd ℂ).injective (by simpa [helioReflect_apply] using h))

theorem contDiffAt_kern_n {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    {x : X} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => kern (f y)) x := by
  have hn : ContDiffAt ℝ n (fun y => ‖f y‖) x := (contDiffAt_norm ℝ h).comp x hf
  have hn3 : ContDiffAt ℝ n (fun y => ‖f y‖ ^ 3) x := hn.pow 3
  have hne : ‖f x‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 h)
  exact hn3.inv hne |>.smul hf

/-- For frozen parameters the heliocentric field is `C²` at collision-free states. -/
theorem contDiffAt_helioField_fixed_two (a c ε : ℝ) (s : HState) (h : HelioFree s) :
    ContDiffAt ℝ 2 (helioField a c ε) s := by
  have cu : ContDiff ℝ 2 (fun x : HState => x.1) := by fun_prop
  have cdu : ContDiff ℝ 2 (fun x : HState => x.2.1) := by fun_prop
  have cv : ContDiff ℝ 2 (fun x : HState => x.2.2.1) := by fun_prop
  have cdv : ContDiff ℝ 2 (fun x : HState => x.2.2.2) := by fun_prop
  have ku := contDiffAt_kern_n (cu.contDiffAt (x := s)) h.1
  have kv := contDiffAt_kern_n (cv.contDiffAt (x := s)) h.2.1
  have kvu := contDiffAt_kern_n ((cv.sub cu).contDiffAt (x := s)) (sub_ne_zero.2 h.2.2)
  have kuv := contDiffAt_kern_n ((cu.sub cv).contDiffAt (x := s))
    (sub_ne_zero.2 (Ne.symm h.2.2))
  unfold helioField
  refine ContDiffAt.prodMk cdu.contDiffAt (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk
    cdv.contDiffAt ?_))
  · exact (ku.const_smul (-(1 + ε * a))).add ((kvu.sub kv).const_smul (ε * c))
  · exact (kv.const_smul (-(1 + ε * c))).add ((kuv.sub ku).const_smul (ε * a))

/-- **Heliocentric odd divided approximation.** For the (fixed `ε`) heliocentric field and a
real reference (fixed by `helioReflect`) with a variation `v`, a `C¹` observable odd under
the reflection has its divided value along every solution uniformly close to its
linearization along `v`. -/
theorem helio_odd_divided_approximation (a c ε : ℝ) (γ v : ℝ → HState)
    {T η σ : ℝ} (hT : 0 < T) (hη : 0 < η) (hσ : 0 < σ)
    (hγ : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt γ (helioField a c ε (γ t)) t ∧ HelioFree (γ t))
    (hRγ : ∀ t ∈ Icc (0:ℝ) T, helioReflect (γ t) = γ t)
    (hv : ContinuousOn v (Icc 0 T))
    (dv : ∀ t ∈ Ico 0 T,
      HasDerivAt v ((fderiv ℝ (helioField a c ε) (γ t)) (v t)) t)
    (φ : HState → ℝ) {O : Set HState} (hO : IsOpen O) (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z)
    (hodd : ∀ z ∈ O, φ (helioReflect z) = -φ z) (hmem : ∀ t ∈ Icc (0:ℝ) T, γ t ∈ O) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : HState, x ∈ Metric.ball (γ 0) δ →
      helioReflect x ∈ Metric.ball (γ 0) δ → ∀ p : ℝ, p ≠ 0 →
      ‖(2 * p)⁻¹ • (x - helioReflect x) - v 0‖ ≤ κ → ∀ ζ : ℝ → HState,
      (∀ t ∈ Icc 0 T, HasDerivAt ζ (helioField a c ε (ζ t)) t) → ζ 0 = x →
      ∀ t ∈ Icc 0 T, |φ (ζ t) / p - (fderiv ℝ φ (γ t)) (v t)| < σ :=
  Generic.odd_divided_approximation (helioField a c ε) {s : HState | HelioFree s}
    isOpen_helioFree (fun z hz => contDiffAt_helioField_fixed_two a c ε z hz) helioReflect
    helioReflect_norm (fun z _ => helioField_reflect a c ε z) γ v hT hη hσ hγ hRγ hv dv φ hO hφ
    hodd hmem

end ACS4
