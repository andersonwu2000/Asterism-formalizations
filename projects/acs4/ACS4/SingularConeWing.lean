import ACS4.NonradialReference
import ACS4.SingularWing

/-!
# Singular-gap nonradial wing at the level of Newtonian trajectories

For data near a zero-scale reference with transverse launch parameter
`P₀ > 0`, every Newtonian trajectory with these data at `t₀` whose next
syzygy is at `t₂` reaches, strictly before `t₂`, a time at which all the
physical launch conditions of the nearest-pair cone hold. Combined with
`Orbit.cone_launch_excludes_next_B` this excludes a next B syzygy.
-/

noncomputable section
namespace ACS4
open Filter Topology

theorem cross_lc_inner_velocity (σ κ : ℝ) (Z W : ℂ) (hZ : Z ≠ 0) :
    cross (components (σ • Z^2)) (components ((σ/κ) • ((‖Z‖^2)⁻¹ • (2*Z*W)))) =
      2*σ^2/κ*(star Z*W).im := by
  rw [cross_eq_im]
  have hn : Z.re^2+Z.im^2 ≠ 0 := by
    intro h
    apply hZ
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith [sq_nonneg Z.re, sq_nonneg Z.im]
    · simp only [Complex.zero_im]; nlinarith [sq_nonneg Z.re, sq_nonneg Z.im]
  have hnorm : ‖Z‖^2 = Z.re^2+Z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm]
  simp only [Complex.mul_im,Complex.mul_re,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    Complex.star_def,Complex.conj_re,Complex.conj_im,sq,Complex.re_ofNat,Complex.im_ofNat]
  by_cases hκ : κ = 0
  · subst hκ; simp
  · field_simp
    ring

set_option maxHeartbeats 1600000 in
/-- **Singular-gap nonradial wing.** -/
theorem singular_nonradial_wing (a b c A Y P₀ : ℝ) (hA : 0 ≤ A) (hY : 0 < Y) (hP₀ : 0 < P₀)
    (hμ : 0 < a+b) (hE : (A^2+P₀^2)/2 ≤ a+b) :
    ∃ δ > (0 : ℝ),
      ∀ a' b' c' σ A' Y' B' k' P : ℝ, 0 < σ → 0 ≤ a'/(a'+b') → a'/(a'+b') ≤ 1/4 →
      a'+b' ≠ 0 → a'+b'+c' ≠ 0 →
      lcAugmentedLaunch (a',b',c',σ) A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (a,b,c,0) A Y 0 0 P₀) δ →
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
      ∃ th ∈ Set.Ioo t₀ t₂,
        ‖q th 0-q th 1‖ < ‖q th 2-q th 1‖ ∧
        cross (components (q th 0-q th 1)) (components (q th 2-q th 1)) < 0 ∧
        separationAngle (q th 0-q th 1) (q th 2-q th 1) < Real.pi/3 ∧
        cross (components (q th 0-q th 1)) (components (v th 0-v th 1)) < 0 ∧
        jacobiMagnitude (a'/(a'+b')) (q th 0-q th 1) (q th 2-q th 1) ≤
          angleEnvelope (a'/(a'+b')) (Real.pi/12) := by
  obtain ⟨T,hT,δ₁,hδ₁,hhit⟩ := nonradial_actual_physical a b c A Y P₀ hA hY hP₀ hμ hE
  obtain ⟨γ,hγ0,hγ,hγa,-,-⟩ := nonradial_reference_hit a b c A Y P₀ (Real.pi/4) hA hY hP₀
    hμ hE (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨e,he,ε,hε,Ξ,-,hflow,-⟩ :=
    lc_reference_finite_continuation γ (show (0 : ℝ) < 2*T by linarith) hγa hγ
  refine ⟨min δ₁ e,lt_min hδ₁ he,?_⟩
  intro a' b' c' σ A' Y' B' k' P hσ hα0 hα4 hab hM hp q v t₀ t₂ ht₀₂ hnewton hcf
    hq0 hv0 harea hzero
  set κ : ℝ := σ*Real.sqrt σ with hκdef
  have hκ : 0 < κ := mul_pos hσ (Real.sqrt_pos.mpr hσ)
  have hscale : κ^2 = σ^3 := by
    rw [hκdef,mul_pow,Real.sq_sqrt hσ.le]
    ring
  set L := lcAugmentedLaunch (a',b',c',σ) A' Y' B' k' P with hLdef
  have hpe : L ∈ Metric.ball (γ 0) e := by
    rw [hγ0]
    exact Metric.ball_subset_ball (min_le_right δ₁ e) hp
  set ζ := Ξ L with hζdef
  have hζ0 : ζ 0 = L := (hflow L hpe).1
  have hζ2 : ∀ t ∈ Set.Icc 0 (2*T),
      HasDerivAt ζ (lcAugmentedField (ζ t)) t ∧ LCAdmissible (ζ t) := fun t ht =>
    ⟨((hflow L hpe).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩).2,
      ((hflow L hpe).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩).1⟩
  have hH := hhit ζ (by rw [hζ0]; exact Metric.ball_subset_ball (min_le_left δ₁ e) hp)
    (fun t ht => (hζ2 t ⟨ht.1,by linarith [ht.2]⟩).1)
    ⟨(a',b',c',σ),A',Y',B',k',P,hζ0⟩
    (by rw [hζ0]; exact hα0) (by rw [hζ0]; exact hα4) (by rw [hζ0]; exact hσ)
  obtain ⟨hwin,hpos,-,hnear,hcross,hsep,hmag,hang⟩ := hH
  -- parameters are constant
  have hpar : ∀ t ∈ Set.Icc 0 (2*T), (ζ t).1 = (a',b',c',σ) := fun t ht => by
    rw [lc_augmented_parameters_constant ζ (fun s hs => (hζ2 s hs).1) t ht,hζ0,hLdef]
    rfl
  -- nonvanishing of Z slightly past T
  have hT2 : T ∈ Set.Icc 0 (2*T) := ⟨hT.le,by linarith⟩
  have hZT : (ζ T).2.1 ≠ 0 := (hwin T ⟨hT.le,le_rfl⟩).2.2
  have hZd : HasDerivAt (fun u => (ζ u).2.1) (ζ T).2.2.1 T := (hζ2 T hT2).1.snd.fst
  obtain ⟨η,hη,hηb⟩ := Metric.eventually_nhds_iff.mp (hZd.continuousAt.eventually_ne hZT)
  set r : ℝ := min (T+η/2) (2*T) with hrdef
  have hTr : T < r := lt_min (by linarith) (by linarith)
  have hr2 : r ≤ 2*T := min_le_right _ _
  have hr : 0 < r := hT.trans hTr
  have hsub : ∀ t ∈ Set.Icc 0 r, t ∈ Set.Icc 0 (2*T) := fun t ht => ⟨ht.1,ht.2.trans hr2⟩
  have hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t := fun t ht =>
    (hζ2 t (hsub t ht)).1
  have hne : ∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0 := by
    intro t ht
    by_cases htT : t ≤ T
    · exact (hwin t ⟨ht.1,htT⟩).2.2
    · apply hηb
      rw [Real.dist_eq,abs_lt]
      constructor
      · linarith [lt_of_not_ge htT]
      · linarith [ht.2.trans (min_le_left (T+η/2) (2*T))]
  -- clock and physical reconstruction (as in `singular_radial_wing`)
  set Tc := lcClock (fun t => (ζ t).2.1) 0 with hTcdef
  have hneIoo : ∀ t ∈ Set.Ioo 0 r, (ζ t).2.1 ≠ 0 := fun t ht =>
    hne t (Set.Ioo_subset_Icc_self ht)
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hTc : ContinuousOn Tc (Set.Icc 0 r) := lc_integral_clock_continuousOn _ hr.le hcZ
  have hTm : StrictMonoOn Tc (Set.Icc 0 r) := lc_actual_integral_clock_strictMono ζ hr.le hζ hneIoo
  have hT0 : Tc 0 = 0 := by simp [hTcdef,lcClock]
  have hinv := lc_window_inverse Tc hr.le hTc hTm
  set τ := lcWindowInverse Tc 0 r with hτdef
  have hr0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl,hr.le⟩
  have hrr : r ∈ Set.Icc 0 r := ⟨hr.le,le_rfl⟩
  have hTcr : 0 < Tc r := by
    have h := hTm hr0 hrr hr
    rwa [hT0] at h
  set W : ℝ := κ*Tc r with hWdef
  have hW : 0 < W := mul_pos hκ hTcr
  have hphys : ∀ t ∈ Set.Ioo (κ*Tc 0) (κ*Tc r), ∀ i : Body,
      HasDerivAt (fun u => lcPhysicalPositions ζ a' b' c' σ κ τ u i)
        (lcPhysicalVelocities ζ a' b' c' σ κ τ t i) t ∧
      HasDerivAt (fun u => lcPhysicalVelocities ζ a' b' c' σ κ τ u i)
        (force (![a',b',c'] : Mass) (lcPhysicalPositions ζ a' b' c' σ κ τ t) i) t :=
    lc_actual_launch_physical_interval ζ a' b' c' σ κ A' Y' B' k' P hab hM hσ hκ hscale
      hr.le hζ hζ0 hneIoo
  have hcoll : ∀ t ∈ Set.Ioo (κ*Tc 0) (κ*Tc r),
      CollisionFree (lcPhysicalPositions ζ a' b' c' σ κ τ t) :=
    lc_actual_physical_collisionFree ζ a' b' c' σ κ A' Y' B' k' P hr.le hσ.ne' hκ hζ hζ0
      hneIoo (fun t ht => (hζ2 t (hsub t (Set.Ioo_subset_Icc_self ht))).2)
  have hend : Tendsto (lcPhysicalPositions ζ a' b' c' σ κ τ)
        (𝓝[Set.Ioo (κ*Tc 0) (κ*Tc r)] (κ*Tc 0)) (𝓝 (jacobiPositions a' b' c' (-σ : ℂ) (Y' : ℂ))) ∧
      Tendsto (lcPhysicalVelocities ζ a' b' c' σ κ τ) (𝓝[Set.Ioo (κ*Tc 0) (κ*Tc r)] (κ*Tc 0))
        (𝓝 (jacobiPositions a' b' c' ((σ/κ) • ((A' : ℂ)+(P : ℂ)*Complex.I))
          (κ⁻¹ • ((B' : ℂ)+(k'*P : ℝ)*Complex.I)))) :=
    lc_actual_launch_endpoint ζ a' b' c' σ κ A' Y' B' k' P hr hκ hζ hζ0 hneIoo
  rw [hT0,mul_zero] at hphys hcoll hend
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
  have hchart : ∀ u ∈ Set.Ioo 0 W,
      τ (u/κ) ∈ Set.Ioo 0 r ∧ Tc (τ (u/κ)) = u/κ ∧
      lcPhysicalPositions ζ a' b' c' σ κ τ u = lcPositions (ζ (τ (u/κ))) := by
    intro u hu
    have huκ : u/κ ∈ Set.Ioo (Tc 0) (Tc r) := by
      rw [hT0]
      constructor
      · exact div_pos hu.1 hκ
      · rw [div_lt_iff₀ hκ]
        have := hu.2
        rw [hWdef] at this
        linarith
    obtain ⟨hmem,hTτ⟩ := hinv.2 (u/κ) huκ
    refine ⟨hmem,hTτ,?_⟩
    exact lcPhysicalPositions_eq_chart ζ a' b' c' σ κ τ u
      (hpar _ (hsub _ (Set.Ioo_subset_Icc_self hmem)))
  -- the hit time
  have hT0r : T ∈ Set.Ioo 0 r := ⟨hT,hTr⟩
  have hTI : T ∈ Set.Icc 0 r := Set.Ioo_subset_Icc_self hT0r
  have hTcT : 0 < Tc T ∧ Tc T < Tc r := by
    have h1 := hTm hr0 hTI hT
    have h2 := hTm hTI hrr hTr
    rw [hT0] at h1
    exact ⟨h1,h2⟩
  set th := t₀+κ*Tc T with hthdef
  have hth_mem : th-t₀ ∈ Set.Ioo 0 W := by
    constructor
    · simp only [hthdef,add_sub_cancel_left]
      exact mul_pos hκ hTcT.1
    · simp only [hthdef,add_sub_cancel_left,hWdef]
      exact mul_lt_mul_of_pos_left hTcT.2 hκ
  have hth_lt : th < t₀+W := by linarith [hth_mem.2]
  have hth_gt : t₀ < th := by linarith [hth_mem.1]
  have hτT : τ ((th-t₀)/κ) = T := by
    have : (th-t₀)/κ = Tc T := by
      simp only [hthdef,add_sub_cancel_left]
      field_simp
    rw [this]
    exact hinv.1 T hT0r
  have hQcont : ∀ t ∈ Set.Ioo t₀ (t₀+W), ContinuousAt Q t := fun t ht =>
    (continuousAt_of_newton (hQ t ht)).1
  -- the next syzygy cannot come before the hit
  have hth_t₂ : th < t₂ := by
    by_contra hcon
    have ht₂le : t₂ ≤ th := le_of_not_gt hcon
    have ht₂W : t₂ < t₀+W := ht₂le.trans_lt hth_lt
    have hb : bnd = t₂ := min_eq_left ht₂W.le
    have ht₂I : t₂ ∈ Set.Icc t₀ t₂ := ⟨ht₀₂.le,le_rfl⟩
    have hQq : Q t₂ = q t₂ := eq_at_right_endpoint ht₀₂
      (hQcont t₂ ⟨ht₀₂,ht₂W⟩) (continuousAt_of_newton (hnewton t₂ ht₂I)).1
      (fun t ht => (hqq t (hb ▸ ht)).1)
    have hu : t₂-t₀ ∈ Set.Ioo 0 W := ⟨by linarith,by linarith⟩
    obtain ⟨hmem,hTτ,heq⟩ := hchart (t₂-t₀) hu
    have hle : τ ((t₂-t₀)/κ) ≤ T := by
      by_contra hc
      have hlt := hTm hTI (Set.Ioo_subset_Icc_self hmem) (lt_of_not_ge hc)
      rw [hTτ] at hlt
      have : (t₂-t₀)/κ ≤ Tc T := by
        rw [div_le_iff₀ hκ]
        have := ht₂le
        rw [hthdef] at this
        linarith
      linarith
    have hlam : τ ((t₂-t₀)/κ) ∈ Set.Ioc 0 T := ⟨hmem.1,hle⟩
    have hz := hzero
    rw [← hQq] at hz
    change area (lcPhysicalPositions ζ a' b' c' σ κ τ (t₂-t₀)) = 0 at hz
    rw [heq,lcPositions_area,hpar _ (hsub _ (Set.Ioo_subset_Icc_self hmem))] at hz
    have hY' := (hwin _ ⟨hmem.1.le,hle⟩).2.1
    rw [lc_aligned_collinearity_factorization _ _ hY'] at hz
    have hD : 0 < ‖(ζ (τ ((t₂-t₀)/κ))).2.2.2.2.1‖+(ζ (τ ((t₂-t₀)/κ))).2.2.2.2.1.re :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hY'
    have hpp := hpos _ hlam
    have : (σ : ℝ)*((‖(ζ (τ ((t₂-t₀)/κ))).2.2.2.2.1‖+(ζ (τ ((t₂-t₀)/κ))).2.2.2.2.1.re)*
        lcAlignedReal (ζ (τ ((t₂-t₀)/κ))).2.1 (ζ (τ ((t₂-t₀)/κ))).2.2.2.2.1*
        lcAlignedImag (ζ (τ ((t₂-t₀)/κ))).2.1 (ζ (τ ((t₂-t₀)/κ))).2.2.2.2.1) > 0 := by
      have := mul_pos (mul_pos hD hpp.1) hpp.2
      exact mul_pos hσ this
    linarith
  refine ⟨th,⟨hth_gt,hth_t₂⟩,?_⟩
  have hin : th ∈ Set.Ioo t₀ bnd := ⟨hth_gt,lt_min hth_t₂ hth_lt⟩
  have hqth := (hqq th hin).1
  have hvth := (hqq th hin).2
  have hQth : Q th = lcPositions (ζ T) := by
    have h := hchart (th-t₀) hth_mem
    change lcPhysicalPositions ζ a' b' c' σ κ τ (th-t₀) = _
    rw [h.2.2,hτT]
  have hparT := hpar T hT2
  have hdiff := centeredRelativeState_differences (ζ T).1.1 (ζ T).1.2.1 (ζ T).1.2.2.1
    ((ζ T).1.2.2.2 • (ζ T).2.1^2)
    ((ζ T).2.2.2.2.1+((ζ T).1.1/((ζ T).1.1+(ζ T).1.2.1)) • ((ζ T).1.2.2.2 • (ζ T).2.1^2))
  have hu : q th 0-q th 1 = lcPhysU (ζ T) := by
    rw [← hqth,hQth]
    exact hdiff.1
  have hv : q th 2-q th 1 = lcPhysV (ζ T) := by
    rw [← hqth,hQth]
    exact hdiff.2
  have hα : lcPhysAlpha (ζ T) = a'/(a'+b') := by
    simp only [lcPhysAlpha,hparT]
  have hVth : V th = jacobiPositions a' b' c'
      ((σ/κ) • ((‖(ζ T).2.1‖^2)⁻¹ • (2*(ζ T).2.1*(ζ T).2.2.1)))
      (κ⁻¹ • (ζ T).2.2.2.2.2) := by
    change lcPhysicalVelocities ζ a' b' c' σ κ τ (th-t₀) = _
    simp only [lcPhysicalVelocities,hτT]
  have hdu : v th 0-v th 1 = (σ/κ) • ((‖(ζ T).2.1‖^2)⁻¹ • (2*(ζ T).2.1*(ζ T).2.2.1)) := by
    rw [← hvth,hVth]
    exact (jacobiPositions_coordinates a' b' c' _ _).1
  have huσ : lcPhysU (ζ T) = σ • (ζ T).2.1^2 := by
    simp only [lcPhysU,hparT]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hu,hv]; exact hnear
  · rw [hu,hv]; exact hcross
  · rw [hu,hv]; exact hsep
  · rw [hu,hdu,huσ,cross_lc_inner_velocity σ κ _ _ hZT]
    have : 0 < 2*σ^2/κ := by positivity
    exact mul_neg_of_pos_of_neg this hang
  · rw [hu,hv,← hα]; exact hmag

end ACS4
