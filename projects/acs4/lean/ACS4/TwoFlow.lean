import ACS4.NewtonUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! Continuous dependence on initial data and parameters on a compact time interval (Lemma 2.4(a),
without the explicit constant), and even extension by a reversing symmetry. -/

noncomputable section
open Filter Topology Set
open scoped NNReal
namespace ACS4.Two

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous map that is continuous on each of two open sets is continuous on any set
covered by them. -/
theorem continuousOn_of_open_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hs : s ⊆ A ∪ B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : ContinuousOn f s := by
  intro x hx
  rcases hs hx with h | h
  · exact (hfA.continuousAt (hA.mem_nhds h)).continuousWithinAt
  · exact (hfB.continuousAt (hB.mem_nhds h)).continuousWithinAt

/-- Uniqueness on a closed interval `[0,T]` when one solution stays in the `C¹` region. -/
theorem eqOn_Icc_of_solutions (F : E → E) {T : ℝ} (hT : 0 < T) (Z Z' : ℝ → E)
    (hF : ∀ t ∈ Icc (0:ℝ) T, ContDiffAt ℝ 1 F (Z t))
    (hZ : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt Z (F (Z t)) t)
    (hZ' : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt Z' (F (Z' t)) t) (h0 : Z 0 = Z' 0) :
    EqOn Z Z' (Icc 0 T) := by
  have h0mem : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hTmem : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have hIoo : ∀ t ∈ Ioo (0:ℝ) T, t ∈ Icc (0:ℝ) T := fun t ht => ⟨ht.1.le, ht.2.le⟩
  have hl : Tendsto Z (𝓝[>] 0) (𝓝 (Z 0)) :=
    (hZ 0 h0mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl' : Tendsto Z' (𝓝[>] 0) (𝓝 (Z 0)) := by
    rw [h0]
    exact (hZ' 0 h0mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEq : EqOn Z Z' (Ioo 0 T) :=
    ode_unique_right_limit F hT Z Z' (Z 0) (hF 0 h0mem) (fun t ht => hF t (hIoo t ht))
      (fun t ht => hZ t (hIoo t ht)) (fun t ht => hZ' t (hIoo t ht)) hl hl'
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h; exact h0
  rcases ht.2.eq_or_lt with h' | h'
  · subst h'
    have h1 : Tendsto Z (𝓝[<] t) (𝓝 (Z t)) :=
      (hZ t hTmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto Z' (𝓝[<] t) (𝓝 (Z' t)) :=
      (hZ' t hTmem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Z =ᶠ[𝓝[<] t] Z' := by
      filter_upwards [Ioo_mem_nhdsLT hT] with u hu using hEq hu
    exact tendsto_nhds_unique (h1.congr' h3) h2
  · exact hEq ⟨h, h'⟩

end Basic


section Flows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- One closed tube around a compact subset of `U` carries uniform bounds. -/
theorem tube_bounds (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ R > (0:ℝ), ∃ B ≥ (0:ℝ), ∃ L ≥ (0:ℝ), ∀ z ∈ K, ∀ w ∈ Metric.closedBall z R,
      w ∈ U ∧ ‖F w‖ ≤ B ∧ ‖fderiv ℝ F w‖ ≤ L := by
  obtain ⟨R, hR, htube⟩ := hK.exists_cthickening_subset_open hU hKU
  have hct := hK.cthickening (r := R)
  have hFc : ContinuousOn F (Metric.cthickening R K) := fun z hz =>
    (hF z (htube hz)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fderiv ℝ F) (Metric.cthickening R K) := fun z hz =>
    ((hF z (htube hz)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B, hB⟩ := hct.exists_bound_of_continuousOn hFc
  obtain ⟨L, hL⟩ := hct.exists_bound_of_continuousOn hD
  refine ⟨R, hR, max B 0, le_max_right _ _, max L 0, le_max_right _ _, ?_⟩
  intro z hz w hw
  have hw' := Metric.closedBall_subset_cthickening hz R hw
  exact ⟨htube hw', (hB w hw').trans (le_max_left _ _), (hL w hw').trans (le_max_left _ _)⟩

/-- Local flows with a common time radius at every point of the reference on `[0,T]`. -/
theorem local_flows (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) (γ : ℝ → E) {T η : ℝ} (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U) :
    ∃ ε > (0:ℝ), ε ≤ η/2 ∧ ∀ t ∈ Icc (0:ℝ) T, ∃ r > (0:ℝ), ∃ Φ : E → ℝ → E,
      (∀ z ∈ Metric.closedBall (γ t) r, Φ z 0 = z ∧ ∀ s ∈ Icc (-ε) ε,
        HasDerivAt (Φ z) (F (Φ z s)) s ∧ Φ z s ∈ U) ∧
      ContinuousOn (Function.uncurry Φ) (Metric.closedBall (γ t) r ×ˢ Icc (-ε) ε) := by
  have hIcc : Icc (-(η/2)) (T+η/2) ⊆ Ioo (-η) (T+η) := by
    intro t ht; constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn γ (Icc (-(η/2)) (T+η/2)) := fun t ht =>
    (hγ t (hIcc ht)).1.continuousAt.continuousWithinAt
  have hK : IsCompact (γ '' Icc (-(η/2)) (T+η/2)) := isCompact_Icc.image_of_continuousOn hcont
  have hKU : γ '' Icc (-(η/2)) (T+η/2) ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact (hγ t (hIcc ht)).2
  obtain ⟨R, hR, B, hB, L, hL, hbd⟩ := tube_bounds F U hU hF hK hKU
  set εP : ℝ := min (R/(2*(B+1))) (η/2) with hεP
  have hεP0 : 0 < εP := lt_min (div_pos hR (by positivity)) (by linarith)
  have hεP1 : εP ≤ R/(2*(B+1)) := min_le_left _ _
  have hεP2 : εP ≤ η/2 := min_le_right _ _
  refine ⟨εP/2, by positivity, by linarith, ?_⟩
  intro t ht
  have htK : γ t ∈ γ '' Icc (-(η/2)) (T+η/2) :=
    ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => F)
      (⟨0, by constructor <;> linarith⟩ : Icc (-εP) εP) (γ t) ⟨R, hR.le⟩ ⟨R/2, by positivity⟩
      ⟨B, hB⟩ ⟨L, hL⟩ := by
    constructor
    · intro s hs
      apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      · intro z hz
        exact (hF z (hbd _ htK z hz).1).differentiableAt (by simp)
      · intro z hz
        exact_mod_cast (hbd _ htK z hz).2.2
      · exact convex_closedBall _ _
    · intro z hz
      exact continuousOn_const
    · intro s hs z hz
      exact (hbd _ htK z hz).2.1
    · change B * max (εP-0) (0-(-εP)) ≤ R-R/2
      simp only [sub_zero, sub_neg_eq_add, zero_add, max_self]
      have h1 : (B+1)*εP ≤ R/2 := by
        calc (B+1)*εP ≤ (B+1)*(R/(2*(B+1))) := by gcongr
          _ = R/2 := by field_simp
      nlinarith
  obtain ⟨Φ, hΦ, L', hLip⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  set r : ℝ := min (R/2) (R/(2*((L':ℝ)+1))) with hrdef
  have hr : 0 < r := lt_min (by positivity) (div_pos hR (by positivity))
  have hrR : r ≤ R/2 := min_le_left _ _
  have hrL : (L':ℝ) * r ≤ R/2 := by
    have h1 : r ≤ R/(2*((L':ℝ)+1)) := min_le_right _ _
    have hL0 : (0:ℝ) ≤ L' := L'.coe_nonneg
    calc (L':ℝ)*r ≤ ((L':ℝ)+1)*r := by nlinarith
      _ ≤ ((L':ℝ)+1)*(R/(2*((L':ℝ)+1))) := by gcongr
      _ = R/2 := by field_simp
  have hcen : γ t ∈ Metric.closedBall (γ t) (R/2) := Metric.mem_closedBall_self (by positivity)
  have hfl : ∀ z ∈ Metric.closedBall (γ t) (R/2), ∀ s ∈ Ioo (-εP) εP,
      HasDerivAt (Φ z) (F (Φ z s)) s := fun z hz s hs =>
    ((hΦ z hz).2 s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hbase : ∀ s ∈ Ioo (-εP) εP, γ (t+s) = Φ (γ t) s := by
    have hs0 : (0:ℝ) ∈ Ioo (-εP) εP := ⟨by linarith, hεP0⟩
    have hmemγ : ∀ s ∈ Ioo (-εP) εP, t+s ∈ Ioo (-η) (T+η) := fun s hs =>
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have := ode_unique_interior F (fun s => γ (t+s)) (Φ (γ t)) hs0
      (fun s hs => hF _ (hγ _ (hmemγ s hs)).2)
      (fun s hs => HasDerivAt.comp_const_add t s (hγ _ (hmemγ s hs)).1)
      (fun s hs => hfl (γ t) hcen s hs)
      (by rw [add_zero]; exact ((hΦ (γ t) hcen).1).symm)
    exact fun s hs => this hs
  refine ⟨r, hr, Φ, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Metric.closedBall (γ t) (R/2) := Metric.closedBall_subset_closedBall hrR hz
    refine ⟨(hΦ z hz').1, ?_⟩
    intro s hs
    have hs' : s ∈ Ioo (-εP) εP := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨hfl z hz' s hs', ?_⟩
    have hd : dist (Φ z s) (γ (t+s)) ≤ R/2 := by
      rw [hbase s hs']
      have h1 := (hLip s ⟨hs'.1.le, hs'.2.le⟩).dist_le_mul z hz' (γ t) hcen
      calc dist (Φ z s) (Φ (γ t) s) ≤ L' * dist z (γ t) := h1
        _ ≤ L' * r := by
          gcongr
          exact Metric.mem_closedBall.mp hz
        _ ≤ R/2 := hrL
    have hk : γ (t+s) ∈ γ '' Icc (-(η/2)) (T+η/2) :=
      ⟨t+s, ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩, rfl⟩
    exact (hbd _ hk (Φ z s) (by rw [Metric.mem_closedBall]; linarith)).1
  · have hc : ContinuousOn (Function.uncurry Φ)
        (Metric.closedBall (γ t) (R/2) ×ˢ Icc (-εP) εP) := by
      apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hLip
      exact fun z hz => HasDerivWithinAt.continuousOn (hΦ z hz).2
    exact hc.mono (Set.prod_mono (Metric.closedBall_subset_closedBall hrR)
      (Icc_subset_Icc (by linarith) (by linarith)))

/-- **Existence for every nearby datum**, jointly continuous, on a slightly enlarged interval. -/
theorem reference_finite_continuation (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) (γ : ℝ → E) {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U) :
    ∃ δ > (0:ℝ), ∃ ε > (0:ℝ), ∃ Ξ : E → ℝ → E,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Ioo (-ε) (T+ε),
        Ξ z t ∈ U ∧ HasDerivAt (Ξ z) (F (Ξ z t)) t) ∧
      ContinuousOn (Function.uncurry Ξ) (Metric.ball (γ 0) δ ×ˢ Ioo (-ε) (T+ε)) := by
  obtain ⟨ε₁, hε₁, hε₁η, hflow⟩ := local_flows F U hU hF γ hη hγ
  set h : ℝ := ε₁/2 with hh
  have hh0 : 0 < h := by positivity
  have h2 : 2*h = ε₁ := by rw [hh]; ring
  have key : ∀ n : ℕ, (n:ℝ)*h ≤ T → ∃ δ > (0:ℝ), ∃ Ξ : E → ℝ → E,
      (∀ z ∈ Metric.ball (γ 0) δ, Ξ z 0 = z ∧ ∀ t ∈ Ioo (-ε₁) (((n:ℝ)+2)*h),
        Ξ z t ∈ U ∧ HasDerivAt (Ξ z) (F (Ξ z t)) t) ∧
      ContinuousOn (Function.uncurry Ξ) (Metric.ball (γ 0) δ ×ˢ Ioo (-ε₁) (((n:ℝ)+2)*h)) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨r, hr, Φ, hΦ, hΦc⟩ := hflow 0 ⟨le_rfl, hT.le⟩
      have hdom : Ioo (-ε₁) ((((0:ℕ):ℝ)+2)*h) ⊆ Icc (-ε₁) ε₁ := by
        intro t ht
        have : (((0:ℕ):ℝ)+2)*h = ε₁ := by simp [← h2]
        rw [this] at ht
        exact ⟨ht.1.le, ht.2.le⟩
      refine ⟨r, hr, Φ, ?_, ?_⟩
      · intro z hz
        have hz' := Metric.ball_subset_closedBall hz
        exact ⟨(hΦ z hz').1, fun t ht => ((hΦ z hz').2 t (hdom ht)).symm⟩
      · exact hΦc.mono (Set.prod_mono Metric.ball_subset_closedBall hdom)
    | succ n ih =>
      intro hn1
      push_cast at hn1
      have hn : (n:ℝ)*h ≤ T := by linarith
      obtain ⟨δₙ, hδₙ, Ξₙ, hsol, hcont⟩ := ih hn
      set b : ℝ := ((n:ℝ)+1)*h with hb
      set a : ℝ := ((n:ℝ)+2)*h with ha
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hb0 : 0 ≤ b := by rw [hb]; positivity
      have hbT : b ≤ T := hn1
      have hba : b + h = a := by rw [hb, ha]; ring
      have hbε : b + ε₁ = (((n+1:ℕ):ℝ)+2)*h := by push_cast; rw [hb, ← h2]; ring
      have haT : a ≤ T + ε₁ := by rw [ha, ← h2]; nlinarith
      obtain ⟨r, hr, Φ, hΦ, hΦc⟩ := hflow b ⟨hb0, hbT⟩
      -- the old family at the reference datum is the reference
      have hγ0 : γ 0 ∈ Metric.ball (γ 0) δₙ := Metric.mem_ball_self hδₙ
      have hrefeq : EqOn γ (Ξₙ (γ 0)) (Ioo (-ε₁) a) := by
        refine ode_unique_interior F γ (Ξₙ (γ 0)) (t₀ := 0) ⟨by linarith, by rw [ha]; positivity⟩
          ?_ ?_ (fun t ht => (hsol _ hγ0).2 t ht |>.2) ((hsol _ hγ0).1.symm)
        · intro t ht
          exact hF _ (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
        · intro t ht
          exact (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      have hbmem : b ∈ Ioo (-ε₁) a := ⟨by linarith, by linarith⟩
      have hgb : Ξₙ (γ 0) b = γ b := (hrefeq hbmem).symm
      have hgcont : ContinuousAt (fun z => Ξₙ z b) (γ 0) := by
        have hc : ContinuousOn (fun z => Function.uncurry Ξₙ (z, b)) (Metric.ball (γ 0) δₙ) :=
          hcont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun z hz => ⟨hz, hbmem⟩)
        exact hc.continuousAt (Metric.isOpen_ball.mem_nhds hγ0)
      have hev : ∀ᶠ z in 𝓝 (γ 0), Ξₙ z b ∈ Metric.ball (γ b) r := by
        apply hgcont.eventually_mem
        rw [hgb]
        exact Metric.ball_mem_nhds _ hr
      obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.mp
        (hev.and (Metric.isOpen_ball.mem_nhds hγ0 : Metric.ball (γ 0) δₙ ∈ 𝓝 (γ 0)))
      refine ⟨δ', hδ', fun z t => if t < a then Ξₙ z t else Φ (Ξₙ z b) (t - b), ?_⟩
      rw [← hbε]
      have hball : ∀ z ∈ Metric.ball (γ 0) δ', Ξₙ z b ∈ Metric.closedBall (γ b) r ∧
          z ∈ Metric.ball (γ 0) δₙ := fun z hz =>
        ⟨Metric.ball_subset_closedBall (hsub hz).1, (hsub hz).2⟩
      -- overlap
      have hov : ∀ z ∈ Metric.ball (γ 0) δ', ∀ t ∈ Ioo (b - ε₁) a,
          Ξₙ z t = Φ (Ξₙ z b) (t - b) := by
        intro z hz
        obtain ⟨hw, hzn⟩ := hball z hz
        have hΦw := hΦ _ hw
        have := ode_unique_interior F (Ξₙ z) (fun t => Φ (Ξₙ z b) (t - b)) (t₀ := b)
          (a := b - ε₁) (b := a) ⟨by linarith, by linarith⟩
          (fun t ht => hF _ ((hsol z hzn).2 t ⟨by linarith [ht.1], ht.2⟩).1)
          (fun t ht => ((hsol z hzn).2 t ⟨by linarith [ht.1], ht.2⟩).2)
          (fun t ht => HasDerivAt.comp_sub_const t b
            (hΦw.2 (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
          (by simp [hΦw.1])
        exact fun t ht => this ht
      have hA : ∀ z t, t < a → (if t < a then Ξₙ z t else Φ (Ξₙ z b) (t - b)) = Ξₙ z t :=
        fun z t ht => by simp [ht]
      have hB : ∀ z ∈ Metric.ball (γ 0) δ', ∀ t ∈ Ioo (b - ε₁) (b + ε₁),
          (if t < a then Ξₙ z t else Φ (Ξₙ z b) (t - b)) = Φ (Ξₙ z b) (t - b) := by
        intro z hz t ht
        by_cases hta : t < a
        · simp only [hta, ↓reduceIte]; exact hov z hz t ⟨ht.1, hta⟩
        · simp only [hta, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro z hz
        beta_reduce
        obtain ⟨hw, hzn⟩ := hball z hz
        refine ⟨?_, ?_⟩
        · exact (hA z 0 (by rw [ha]; positivity)).trans (hsol z hzn).1
        · intro t ht
          by_cases hta : t < a
          · have hmem : t ∈ Ioo (-ε₁) a := ⟨ht.1, hta⟩
            refine ⟨?_, ?_⟩
            · rw [hA z t hta]; exact ((hsol z hzn).2 t hmem).1
            · have hev' : (fun t => if t < a then Ξₙ z t else Φ (Ξₙ z b) (t - b)) =ᶠ[𝓝 t] Ξₙ z := by
                filter_upwards [Iio_mem_nhds hta] with u hu using hA z u hu
              rw [hA z t hta]
              exact ((hsol z hzn).2 t hmem).2.congr_of_eventuallyEq hev'
          · have hmem : t ∈ Ioo (b - ε₁) (b + ε₁) := ⟨by linarith, ht.2⟩
            have hts : t - b ∈ Icc (-ε₁) ε₁ := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
            have hΦw := hΦ _ hw
            refine ⟨?_, ?_⟩
            · rw [hB z hz t hmem]; exact (hΦw.2 _ hts).2
            · have hev' : (fun t => if t < a then Ξₙ z t else Φ (Ξₙ z b) (t - b)) =ᶠ[𝓝 t]
                  fun t => Φ (Ξₙ z b) (t - b) := by
                filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with u hu using hB z hz u hu
              rw [hB z hz t hmem]
              exact HasDerivAt.congr_of_eventuallyEq
                (HasDerivAt.comp_sub_const t b (hΦw.2 _ hts).1) hev'
      · have hOA : IsOpen (Metric.ball (γ 0) δ' ×ˢ Ioo (-ε₁) a) :=
          Metric.isOpen_ball.prod isOpen_Ioo
        have hOB : IsOpen (Metric.ball (γ 0) δ' ×ˢ Ioo (b - ε₁) (b + ε₁)) :=
          Metric.isOpen_ball.prod isOpen_Ioo
        refine continuousOn_of_open_cover hOA hOB ?_ ?_ ?_
        · intro p hp
          by_cases hta : p.2 < a
          · exact Or.inl ⟨hp.1, hp.2.1, hta⟩
          · exact Or.inr ⟨hp.1, by linarith, hp.2.2⟩
        · refine (hcont.mono (Set.prod_mono (fun z hz => (hsub hz).2) subset_rfl)).congr ?_
          intro p hp
          simp only [Function.uncurry]
          exact hA p.1 p.2 hp.2.2
        · have hg : ContinuousOn (fun p : E × ℝ => (Ξₙ p.1 b, p.2 - b))
              (Metric.ball (γ 0) δ' ×ˢ Ioo (b - ε₁) (b + ε₁)) := by
            refine ContinuousOn.prodMk ?_ ?_
            · have hc : ContinuousOn (fun z => Function.uncurry Ξₙ (z, b))
                  (Metric.ball (γ 0) δ') :=
                hcont.comp (continuousOn_id.prodMk continuousOn_const)
                  (fun z hz => ⟨(hsub hz).2, hbmem⟩)
              exact hc.comp continuousOn_fst (fun p hp => hp.1)
            · exact (continuous_snd.sub continuous_const).continuousOn
          have hcomp := hΦc.comp hg (fun p hp => ⟨(hball p.1 hp.1).1,
            ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
          refine hcomp.congr ?_
          intro p hp
          simp only [Function.uncurry, Function.comp]
          exact hB p.1 hp.1 p.2 hp.2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N:ℝ)*h ≤ T ∧ T < ((N:ℝ)+1)*h := by
    refine ⟨⌊T/h⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg hT.le hh0.le : 0 ≤ T/h)
      calc (⌊T/h⌋₊:ℝ)*h ≤ (T/h)*h := by gcongr
        _ = T := by field_simp
    · have := Nat.lt_floor_add_one (T/h)
      calc T = (T/h)*h := by field_simp
        _ < ((⌊T/h⌋₊:ℝ)+1)*h := by gcongr
  obtain ⟨δ, hδ, Ξ, hsol, hcont⟩ := key N hN.1
  have hsubI : Ioo (-h) (T+h) ⊆ Ioo (-ε₁) (((N:ℝ)+2)*h) := by
    intro t ht
    exact ⟨by linarith [ht.1], by nlinarith [ht.2, hN.2]⟩
  refine ⟨δ, hδ, h, hh0, Ξ, fun z hz => ⟨(hsol z hz).1, fun t ht => (hsol z hz).2 t (hsubI ht)⟩,
    hcont.mono (Set.prod_mono subset_rfl hsubI)⟩

/-- **Uniform proximity.** Every solution on `[0,T]` starting near `γ 0` stays in `U` and within
`ρ` of the reference throughout `[0,T]`. -/
theorem reference_all_solution_proximity (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) (γ : ℝ → E) {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∀ ζ : ℝ → E, ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (F (ζ t)) t) →
      ∀ t ∈ Icc (0:ℝ) T, ζ t ∈ U ∧ dist (ζ t) (γ t) < ρ := by
  obtain ⟨δ, hδ, ε, hε, Ξ, hsol, hcont⟩ := reference_finite_continuation F U hU hF γ hT hη hγ
  have hIcc : Icc (0:ℝ) T ⊆ Ioo (-ε) (T+ε) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hC : IsCompact (Metric.closedBall (γ 0) (δ/2) ×ˢ Icc (0:ℝ) T) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hCsub : Metric.closedBall (γ 0) (δ/2) ×ˢ Icc (0:ℝ) T ⊆
      Metric.ball (γ 0) δ ×ˢ Ioo (-ε) (T+ε) :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) hIcc
  have huc := hC.uniformContinuousOn_of_continuous (hcont.mono hCsub)
  obtain ⟨δ₁, hδ₁, hu⟩ := Metric.uniformContinuousOn_iff.mp huc ρ hρ
  -- the reference is the member of the family starting at `γ 0`
  have hγ0 : γ 0 ∈ Metric.ball (γ 0) δ := Metric.mem_ball_self hδ
  have href : ∀ t ∈ Icc (0:ℝ) T, Ξ (γ 0) t = γ t := by
    have := eqOn_Icc_of_solutions F hT γ (Ξ (γ 0))
      (fun t ht => hF _ (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2)
      (fun t ht => (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
      (fun t ht => ((hsol _ hγ0).2 t (hIcc ht)).2) ((hsol _ hγ0).1.symm)
    exact fun t ht => (this ht).symm
  refine ⟨min (δ/2) δ₁, lt_min (by linarith) hδ₁, ?_⟩
  intro ζ hζ0 hζ t ht
  have hz : ζ 0 ∈ Metric.ball (γ 0) (min (δ/2) δ₁) := hζ0
  have hz1 : dist (ζ 0) (γ 0) < δ/2 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : dist (ζ 0) (γ 0) < δ₁ := lt_of_lt_of_le hz (min_le_right _ _)
  have hzδ : ζ 0 ∈ Metric.ball (γ 0) δ := by
    rw [Metric.mem_ball]; linarith
  have hEq : ∀ t ∈ Icc (0:ℝ) T, Ξ (ζ 0) t = ζ t := by
    have := eqOn_Icc_of_solutions F hT (Ξ (ζ 0)) ζ
      (fun t ht => hF _ ((hsol _ hzδ).2 t (hIcc ht)).1)
      (fun t ht => ((hsol _ hzδ).2 t (hIcc ht)).2) hζ ((hsol _ hzδ).1)
    exact fun t ht => this ht
  have hd : dist (Ξ (ζ 0) t) (Ξ (γ 0) t) < ρ := by
    have := hu (ζ 0, t) ⟨Metric.mem_closedBall.mpr hz1.le, ht⟩ (γ 0, t)
      ⟨Metric.mem_closedBall_self (by linarith), ht⟩ (by
        rw [Prod.dist_eq]; simpa using hz2)
    exact this
  refine ⟨?_, ?_⟩
  · rw [← hEq t ht]; exact ((hsol _ hzδ).2 t (hIcc ht)).1
  · rw [← hEq t ht, ← href t ht]; exact hd

/-- **Open condition.** Solutions on `[0,T]` starting near `γ 0` have, on a compact set of times,
values in any prescribed open neighbourhood of the reference values. -/
theorem reference_all_solution_open_condition (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) (γ : ℝ → E) {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Icc (0:ℝ) T) {O : Set E} (hO : IsOpen O)
    (hJO : ∀ t ∈ J, γ t ∈ O) :
    ∃ δ > (0:ℝ), ∀ ζ : ℝ → E, ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (F (ζ t)) t) → ∀ t ∈ J, ζ t ∈ O := by
  have hcont : ContinuousOn γ J := fun t ht =>
    (hγ t ⟨by linarith [(hJT ht).1, hη], by linarith [(hJT ht).2, hη]⟩).1.continuousAt.continuousWithinAt
  have hK : IsCompact (γ '' J) := hJ.image_of_continuousOn hcont
  obtain ⟨ρ, hρ, hth⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨t, ht, rfl⟩; exact hJO t ht)
  obtain ⟨δ, hδ, hprox⟩ := reference_all_solution_proximity F U hU hF γ hT hη hγ hρ
  refine ⟨δ, hδ, fun ζ hζ0 hζ t ht => hth ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨γ t, Set.mem_image_of_mem γ ht, (hprox ζ hζ0 hζ t (hJT ht)).2⟩


/-- A continuous observable along every nearby solution is uniformly close to its
reference values on `[0,T]`. -/
theorem reference_observable_close (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) (γ : ℝ → E) {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U)
    {φ : E → ℝ} (hφ : ContinuousOn φ U) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > (0:ℝ), ∀ ζ : ℝ → E, ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (F (ζ t)) t) →
      ∀ t ∈ Icc (0:ℝ) T, ζ t ∈ U ∧ |φ (ζ t) - φ (γ t)| < κ := by
  have hmem : ∀ t ∈ Icc (0:ℝ) T, t ∈ Ioo (-η) (T+η) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn γ (Icc (0:ℝ) T) := fun t ht =>
    (hγ t (hmem t ht)).1.continuousAt.continuousWithinAt
  have hK : IsCompact (γ '' Icc (0:ℝ) T) := isCompact_Icc.image_of_continuousOn hcont
  have hKU : γ '' Icc (0:ℝ) T ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact (hγ t (hmem t ht)).2
  obtain ⟨r, hr, hth⟩ := hK.exists_cthickening_subset_open hU hKU
  have hC : IsCompact (Metric.cthickening r (γ '' Icc (0:ℝ) T)) := hK.cthickening
  have hφc : ContinuousOn φ (Metric.cthickening r (γ '' Icc (0:ℝ) T)) := hφ.mono hth
  have huc := hC.uniformContinuousOn_of_continuous hφc
  obtain ⟨ρ₁, hρ₁, hu⟩ := Metric.uniformContinuousOn_iff.mp huc κ hκ
  obtain ⟨δ, hδ, hprox⟩ := reference_all_solution_proximity F U hU hF γ hT hη hγ
    (lt_min hr hρ₁)
  refine ⟨δ, hδ, fun ζ hζ0 hζ t ht => ?_⟩
  obtain ⟨hU', hd⟩ := hprox ζ hζ0 hζ t ht
  refine ⟨hU', ?_⟩
  have hγt : γ t ∈ Metric.cthickening r (γ '' Icc (0:ℝ) T) :=
    Metric.self_subset_cthickening _ ⟨t, ht, rfl⟩
  have hζt : ζ t ∈ Metric.cthickening r (γ '' Icc (0:ℝ) T) :=
    Metric.mem_cthickening_of_dist_le _ (γ t) r _ ⟨t, ht, rfl⟩
      ((hd.trans_le (min_le_left _ _)).le)
  have := hu (ζ t) hζt (γ t) hγt (hd.trans_le (min_le_right _ _))
  rwa [Real.dist_eq] at this

end Flows

section Parameterized

variable {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [ProperSpace S]

omit [ProperSpace P] [ProperSpace S] in
/-- The field `(p, s) ↦ (0, f p s)` with frozen parameters. -/
theorem contDiffAt_frozen (f : P → S → S) {x : P × S}
    (hf : ContDiffAt ℝ 1 (fun x : P × S => f x.1 x.2) x) :
    ContDiffAt ℝ 1 (fun x : P × S => ((0 : P), f x.1 x.2)) x :=
  contDiffAt_const.prodMk hf

/-- **Parameterized continuation.** Parameters are frozen: for every parameter `p` and datum `s`
near the reference `(p₀, γ 0)` the equation `s' = f p s` has a solution on `(-ε, T+ε)` staying in
the open region `V`, jointly continuous in `(p, s, t)`. -/
theorem parameterized_finite_continuation (f : P → S → S) (V : Set (P × S)) (hV : IsOpen V)
    (hf : ∀ x ∈ V, ContDiffAt ℝ 1 (fun x : P × S => f x.1 x.2) x) (p₀ : P) (γ : ℝ → S)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (f p₀ (γ t)) t ∧ (p₀, γ t) ∈ V) :
    ∃ δ > (0:ℝ), ∃ ε > (0:ℝ), ∃ Ξ : P → S → ℝ → S,
      (∀ p ∈ Metric.ball p₀ δ, ∀ s ∈ Metric.ball (γ 0) δ, Ξ p s 0 = s ∧
        ∀ t ∈ Ioo (-ε) (T+ε), (p, Ξ p s t) ∈ V ∧ HasDerivAt (Ξ p s) (f p (Ξ p s t)) t) ∧
      ContinuousOn (fun x : P × S × ℝ => Ξ x.1 x.2.1 x.2.2)
        (Metric.ball p₀ δ ×ˢ Metric.ball (γ 0) δ ×ˢ Ioo (-ε) (T+ε)) := by
  obtain ⟨δ, hδ, ε, hε, Ξ', hsol, hcont⟩ := reference_finite_continuation
    (fun x : P × S => ((0 : P), f x.1 x.2)) V hV (fun x hx => contDiffAt_frozen f (hf x hx))
    (fun t => (p₀, γ t)) hT hη
    (fun t ht => ⟨(hasDerivAt_const t p₀).prodMk (hγ t ht).1, (hγ t ht).2⟩)
  have hball : ∀ p s, (p, s) ∈ Metric.ball (p₀, γ 0) δ ↔
      p ∈ Metric.ball p₀ δ ∧ s ∈ Metric.ball (γ 0) δ := by
    intro p s
    simp [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  have hconst : ∀ p ∈ Metric.ball p₀ δ, ∀ s ∈ Metric.ball (γ 0) δ,
      ∀ t ∈ Ioo (-ε) (T+ε), (Ξ' (p, s) t).1 = p := by
    intro p hp s hs t ht
    have hm := (hball p s).mpr ⟨hp, hs⟩
    have h0 : (0:ℝ) ∈ Ioo (-ε) (T+ε) := ⟨by linarith, by linarith⟩
    have hd : ∀ u ∈ Ioo (-ε) (T+ε), HasDerivAt (fun u => (Ξ' (p, s) u).1) 0 u :=
      fun u hu => ((hsol _ hm).2 u hu).2.fst
    have := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun u => (Ξ' (p, s) u).1)
      (isPreconnected_Ioo) (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht h0
    rw [this]
    exact congrArg Prod.fst (hsol _ hm).1
  refine ⟨δ, hδ, ε, hε, fun p s t => (Ξ' (p, s) t).2, ?_, ?_⟩
  · intro p hp s hs
    have hm := (hball p s).mpr ⟨hp, hs⟩
    refine ⟨congrArg Prod.snd (hsol _ hm).1, fun t ht => ?_⟩
    have h1 := hconst p hp s hs t ht
    obtain ⟨hU, hD⟩ := (hsol _ hm).2 t ht
    refine ⟨?_, ?_⟩
    · have : Ξ' (p, s) t = (p, (Ξ' (p, s) t).2) := Prod.ext h1 rfl
      rw [← this]; exact hU
    · have := hD.snd
      rw [h1] at this
      exact this
  · have hmap : ContinuousOn (fun x : P × S × ℝ => ((x.1, x.2.1), x.2.2))
        (Metric.ball p₀ δ ×ˢ Metric.ball (γ 0) δ ×ˢ Ioo (-ε) (T+ε)) :=
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)).continuousOn
    have hc := hcont.comp hmap (fun x hx => ⟨(hball x.1 x.2.1).mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩)
    exact continuous_snd.comp_continuousOn hc

/-- Parameterized uniform proximity: solutions with nearby parameter and datum stay near. -/
theorem parameterized_all_solution_proximity (f : P → S → S) (V : Set (P × S)) (hV : IsOpen V)
    (hf : ∀ x ∈ V, ContDiffAt ℝ 1 (fun x : P × S => f x.1 x.2) x) (p₀ : P) (γ : ℝ → S)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (f p₀ (γ t)) t ∧ (p₀, γ t) ∈ V)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∀ p ∈ Metric.ball p₀ δ, ∀ ζ : ℝ → S, ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (f p (ζ t)) t) →
      ∀ t ∈ Icc (0:ℝ) T, (p, ζ t) ∈ V ∧ dist (ζ t) (γ t) < ρ := by
  obtain ⟨δ, hδ, hprox⟩ := reference_all_solution_proximity
    (fun x : P × S => ((0 : P), f x.1 x.2)) V hV (fun x hx => contDiffAt_frozen f (hf x hx))
    (fun t => (p₀, γ t)) hT hη
    (fun t ht => ⟨(hasDerivAt_const t p₀).prodMk (hγ t ht).1, (hγ t ht).2⟩) hρ
  refine ⟨δ, hδ, fun p hp ζ hζ0 hζ t ht => ?_⟩
  have hm : (p, ζ 0) ∈ Metric.ball (p₀, γ 0) δ := by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp hζ0 ⊢
    exact ⟨hp, hζ0⟩
  have := hprox (fun t => (p, ζ t)) hm
    (fun t ht => (hasDerivAt_const t p).prodMk (hζ t ht)) t ht
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  rw [Prod.dist_eq, max_lt_iff] at h2
  exact h2.2


/-- Parameterized open condition: the frozen-parameter version of
`reference_all_solution_open_condition`, conditions read on `P × S`. -/
theorem parameterized_open_condition (f : P → S → S) (V : Set (P × S)) (hV : IsOpen V)
    (hf : ∀ x ∈ V, ContDiffAt ℝ 1 (fun x : P × S => f x.1 x.2) x) (p₀ : P) (γ : ℝ → S)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (-η) (T+η), HasDerivAt γ (f p₀ (γ t)) t ∧ (p₀, γ t) ∈ V)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Icc (0:ℝ) T) {O : Set (P × S)} (hO : IsOpen O)
    (hJO : ∀ t ∈ J, (p₀, γ t) ∈ O) :
    ∃ δ > (0:ℝ), ∀ p ∈ Metric.ball p₀ δ, ∀ ζ : ℝ → S, ζ 0 ∈ Metric.ball (γ 0) δ →
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (f p (ζ t)) t) → ∀ t ∈ J, (p, ζ t) ∈ O := by
  obtain ⟨δ, hδ, hopen⟩ := reference_all_solution_open_condition
    (fun x : P × S => ((0 : P), f x.1 x.2)) V hV (fun x hx => contDiffAt_frozen f (hf x hx))
    (fun t => (p₀, γ t)) hT hη
    (fun t ht => ⟨(hasDerivAt_const t p₀).prodMk (hγ t ht).1, (hγ t ht).2⟩) hJ hJT hO hJO
  refine ⟨δ, hδ, fun p hp ζ hζ0 hζ t ht => ?_⟩
  have hm : (p, ζ 0) ∈ Metric.ball (p₀, γ 0) δ := by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp hζ0 ⊢
    exact ⟨hp, hζ0⟩
  exact hopen (fun t => (p, ζ t)) hm
    (fun t ht => (hasDerivAt_const t p).prodMk (hζ t ht)) t ht

end Parameterized

/-- Even extension by a reversing symmetry (Section 5.4). `Rf` reverses the field; a solution through a fixed point of `Rf` at `t = 0`
extends to `(-T, T)` by `t ↦ Rf (ζ (-t))` for `t < 0`. -/
theorem even_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (Rf : E →L[ℝ] E) (hR : ∀ s, F (Rf s) = -Rf (F s))
    {ζ : ℝ → E} {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    (hζ : ∀ t ∈ Ioo (-ε) T, HasDerivAt ζ (F (ζ t)) t)
    (hF : ∀ t ∈ Ioo (-ε) T, ContDiffAt ℝ 1 F (ζ t)) (h0 : Rf (ζ 0) = ζ 0) :
    ∀ t ∈ Ioo (-T) T,
      HasDerivAt (fun t => if 0 ≤ t then ζ t else Rf (ζ (-t)))
        (F (if 0 ≤ t then ζ t else Rf (ζ (-t)))) t := by
  -- the reflected solution
  have hrefl : ∀ s ∈ Ioo (-T) ε, HasDerivAt (fun t => Rf (ζ (-t))) (F (Rf (ζ (-s)))) s := by
    intro s hs
    have hs' : -s ∈ Ioo (-ε) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : HasDerivAt (fun t => ζ (-t)) (-F (ζ (-s))) s := by
      have h2 := HasDerivAt.scomp s (hζ (-s) hs') (hasDerivAt_neg' s)
      rw [neg_smul, one_smul] at h2
      exact h2
    have h3 := Rf.hasFDerivAt.comp_hasDerivAt s h1
    rw [hR]
    rw [map_neg] at h3
    exact h3
  have hεmem : ∀ s ∈ Ioo (-ε) ε, s ∈ Ioo (-ε) T := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have huniq : EqOn ζ (fun t => Rf (ζ (-t))) (Ioo (-ε) ε) := by
    refine ode_unique_interior F ζ (fun t => Rf (ζ (-t))) (t₀ := 0) ⟨by linarith, hε⟩
      (fun t ht => hF t (hεmem t ht)) (fun t ht => hζ t (hεmem t ht))
      (fun t ht => hrefl t ⟨by linarith [ht.1], ht.2⟩) (by simp [h0])
  have hw : ∀ t ∈ Ioo (-ε) T, (if 0 ≤ t then ζ t else Rf (ζ (-t))) = ζ t := by
    intro t ht
    by_cases h : 0 ≤ t
    · simp [h]
    · have h' : t < 0 := not_le.mp h
      simp only [h, ite_false]
      exact (huniq ⟨ht.1, by linarith⟩).symm
  intro t ht
  by_cases hte : -ε < t
  · have hmem : t ∈ Ioo (-ε) T := ⟨hte, ht.2⟩
    have hev : (fun t => if 0 ≤ t then ζ t else Rf (ζ (-t))) =ᶠ[𝓝 t] ζ := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with u hu using hw u hu
    rw [hw t hmem]
    exact (hζ t hmem).congr_of_eventuallyEq hev
  · have hte' : t ≤ -ε := not_lt.mp hte
    have hneg : t < 0 := by linarith
    have hev : (fun t => if 0 ≤ t then ζ t else Rf (ζ (-t))) =ᶠ[𝓝 t]
        fun t => Rf (ζ (-t)) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu
      simp [not_le.mpr (mem_Iio.mp hu)]
    have : ¬ (0 ≤ t) := not_le.mpr hneg
    simp only [this, ite_false]
    exact (hrefl t ⟨ht.1, by linarith⟩).congr_of_eventuallyEq hev

end ACS4.Two
