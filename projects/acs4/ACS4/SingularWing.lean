import ACS4.FirstEvent
import ACS4.NewtonUnique

/-!
# Singular-gap radial wing at the level of Newtonian trajectories

Normalized launch data near a nonpositive-energy radial reference, with
nonzero transverse parameter `P`, determine a regularized LC solution whose
first collinearity after the launch is a same-ray event with body 1 not in
the middle (`FirstEvent.lean`). Here this is transferred to every Newtonian
trajectory with the same physical data at a time `t₀`, by uniqueness from
the one-sided limit at the launch (`NewtonUnique.lean`).

The conclusion is stated as: if the area does not vanish strictly between
`t₀` and `t₂` but vanishes at `t₂`, then body 1 is not the middle body at
`t₂`. In other words, the next syzygy after the launch is not a B syzygy.
-/

noncomputable section
namespace ACS4
open Filter Topology

theorem eq_at_right_endpoint {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : ContinuousAt f b) (hg : ContinuousAt g b)
    (heq : ∀ t ∈ Set.Ioo a b, f t = g t) : f b = g b := by
  have he : f =ᶠ[𝓝[<] b] g := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact heq t ht
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem lcPositions_area (z : LCParameterState) :
    area (lcPositions z) = z.1.2.2.2*(star z.2.2.2.2.1*z.2.1^2).im := by
  have h := centeredRelativeState_differences z.1.1 z.1.2.1 z.1.2.2.1
    (z.1.2.2.2 • z.2.1^2)
    (z.2.2.2.2.1+(z.1.1/(z.1.1+z.1.2.1)) • (z.1.2.2.2 • z.2.1^2))
  apply lc_physical_area_identity (lcPositions z) z.2.1 z.2.2.2.2.1 _ (z.1.1/(z.1.1+z.1.2.1)) h.1
  rw [show lcPositions z 0-lcPositions z 1 = z.1.2.2.2 • z.2.1^2 from h.1]
  exact h.2

theorem continuousAt_of_newton {m : Mass} {q v : ℝ → State} {t : ℝ}
    (h : ∀ i : Body, HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force m (q t) i) t) :
    ContinuousAt q t ∧ ContinuousAt v t :=
  ⟨continuousAt_pi.2 fun i => (h i).1.continuousAt,
    continuousAt_pi.2 fun i => (h i).2.continuousAt⟩

set_option maxHeartbeats 1600000 in
/-- **Singular-gap radial wing.** For data near a nonpositive-energy radial
LC reference with nonzero transverse parameter, the next syzygy after the
launch of any Newtonian trajectory with these data is not a body-1-middle
syzygy. -/
theorem singular_radial_wing (a b c A Y : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hμ : 0 < a+b)
    (henergy : A^2/2 ≤ a+b) :
    ∃ κ₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ a' b' c' σ A' Y' B' k' P : ℝ, 0 < σ → 0 ≤ a'/(a'+b') → a'+b' ≠ 0 →
      a'+b'+c' ≠ 0 → P ≠ 0 → |k'| ≤ κ₀ →
      lcAugmentedLaunch (a',b',c',σ) A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
      lcAugmentedLaunch (a',b',c',σ) A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 0) δ →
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
  obtain ⟨l,r,κ₀,δ₁,hl,hlr,hκ₀,hδ₁,hfirst⟩ :=
    radialNonpositive_first_event a b c A Y hA hY hμ henergy
  have hr : 0 < r := hl.trans hlr
  obtain ⟨s,T₁,_,hs0,hs,-⟩ :=
    lc_radial_reference_first_collision a b c A Y hμ hA henergy hY.ne'
  let γ : ℝ → LCParameterState := fun t => ((a,b,c,0),s t)
  have hγ : ∀ t, HasDerivAt γ (lcAugmentedField (γ t)) t := fun t =>
    (hasDerivAt_const t (a,b,c,(0 : ℝ))).prodMk (hs t).1
  have hγ0 : γ 0 = lcAugmentedLaunch (a,b,c,0) A Y 0 0 0 := by
    simp [γ,hs0,lcAugmentedLaunch]
  obtain ⟨e,he,ε,hε,Ξ,-,hflow,-⟩ :=
    lc_reference_finite_continuation γ hr (fun t => (hs t).2) hγ
  refine ⟨κ₀,hκ₀,min δ₁ e,lt_min hδ₁ he,?_⟩
  intro a' b' c' σ A' Y' B' k' P hσ hα hab hM hP hk hp hn q v t₀ t₂ ht₀₂ hnewton hcf
    hq0 hv0 harea hzero
  set κ : ℝ := σ*Real.sqrt σ with hκdef
  have hκ : 0 < κ := mul_pos hσ (Real.sqrt_pos.mpr hσ)
  have hscale : κ^2 = σ^3 := by
    rw [hκdef,mul_pow,Real.sq_sqrt hσ.le]
    ring
  set L := lcAugmentedLaunch (a',b',c',σ) A' Y' B' k' P with hLdef
  have hp1 := Metric.ball_subset_ball (min_le_left δ₁ e) hp
  have hn1 := Metric.ball_subset_ball (min_le_left δ₁ e) hn
  have hpe : L ∈ Metric.ball (γ 0) e := by
    rw [hγ0]
    exact Metric.ball_subset_ball (min_le_right δ₁ e) hp
  set ζ := Ξ L with hζdef
  have hζ0 : ζ 0 = L := (hflow L hpe).1
  have hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t := fun t ht =>
    ((hflow L hpe).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩).2
  have hFE := hfirst (a',b',c',σ) A' Y' B' k' P hp1 hn1 hk hP ζ hζ hζ0
  have hadm := hFE.1
  obtain ⟨hne,te,hte,hzeroI,-,-,-,-,hbefore⟩ :=
    hFE.collinearity hl.le (by rw [hζ0]; rfl)
  have hpar : ∀ t ∈ Set.Icc 0 r, (ζ t).1 = (a',b',c',σ) := fun t ht => by
    rw [lc_augmented_parameters_constant ζ hζ t ht,hζ0,hLdef]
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

end ACS4
