import ACS4.SeparatedReference

noncomputable section
namespace ACS4
open Filter Topology

theorem sepRef_alignedImag (σ h : ℝ) (ζ ζ' R Rv : ℝ → ℝ) (t : ℝ) :
    lcAlignedImagCoordinate (sepRefState σ h ζ ζ' R Rv t) = ζ t := by
  simp [lcAlignedImagCoordinate, lcAlignedImag, sepRefState]

theorem sepRef_alignedImagRate {σ h : ℝ} {ζ ζ' R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hin : SepInner h ζ ζ') (hex : SepExterior σ R Rv sa sb) {t : ℝ}
    (ht : sepClock ζ t ∈ Set.Ioo sa sb) :
    lcAlignedImagRate (sepRefState σ h ζ ζ' R Rv t) = ζ' t := by
  have hd := lc_aligned_imag_trajectory_derivative (sepRefState σ h ζ ζ' R Rv) t
    (by simpa [sepRefState] using hex.pos _ ht) (sepRef_hasDerivAt hin hex ht)
  have hfun : (fun s => lcAlignedImagCoordinate (sepRefState σ h ζ ζ' R Rv s)) = ζ :=
    funext (sepRef_alignedImag σ h ζ ζ' R Rv)
  rw [hfun] at hd
  exact hd.unique (hin.d1 t)

theorem sepClock_continuous {h : ℝ} {ζ ζ' : ℝ → ℝ} (hin : SepInner h ζ ζ') :
    Continuous (sepClock ζ) :=
  continuous_iff_continuousAt.2 fun t => (sepClock_hasDerivAt hin t).continuousAt

theorem sepClock_monotone {h : ℝ} {ζ ζ' : ℝ → ℝ} (hin : SepInner h ζ ζ') :
    Monotone (sepClock ζ) := by
  apply monotone_of_deriv_nonneg
  · exact fun t => (sepClock_hasDerivAt hin t).differentiableAt
  · intro t
    rw [(sepClock_hasDerivAt hin t).deriv]
    positivity

theorem sepPhi_nonneg {Y₀ k₀ : ℝ} (hY : 0 ≤ Y₀) (hk : 0 ≤ k₀) (R : ℝ → ℝ) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ sepPhi Y₀ k₀ R s := by
  unfold sepPhi
  exact mul_nonneg (mul_nonneg hY hk)
    (intervalIntegral.integral_nonneg hs fun x _ => by positivity)


/-- Generic first-event theorem for the separated reference, in terms of an inner Kepler
reference `ζ` (with transverse variation `d`) and an exterior radial solution. -/
theorem separated_first_event_core {σ h A Y₀ B k₀ : ℝ} {ζ ζ' d e R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hσ : 0 ≤ σ) (hY : 0 < Y₀) (hk : 0 ≤ k₀) (hsa : sa < 0)
    (hin : SepInner h ζ ζ') (hdin : SepInner h d e) (hex : SepExterior σ R Rv sa sb)
    (hζ0 : ζ 0 = 1) (hζ'0 : ζ' 0 = -A/2) (hh : h = A^2/2-1)
    (hd0 : d 0 = 0) (he0 : e 0 = 1/2) (hR0 : R 0 = Y₀) (hRv0 : Rv 0 = B)
    (hcol : ∃ T, 0 < T ∧ ζ T = 0 ∧ ζ' T < 0 ∧ (∀ s ∈ Set.Ico 0 T, 0 < ζ s) ∧
      ∀ s ∈ Set.Ioc 0 T, 0 < d s)
    (hsep : ∀ T, 0 < T → ζ T = 0 → (∀ μ ∈ Set.Ioo 0 T, ζ μ ≠ 0) → sepClock ζ T < sb) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ p : LCParameters, ∀ A' Y' B' k' P : ℝ,
      lcAugmentedLaunch p A' Y' B' k' P ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ) A Y₀ B k₀ 0) δ →
      lcAugmentedLaunch p A' Y' B' k' (-P) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,σ) A Y₀ B k₀ 0) δ →
      |k'-k₀| ≤ κ → P ≠ 0 →
      (∃ Z : ℝ → LCParameterState, Z 0 = lcAugmentedLaunch p A' Y' B' k' P ∧
        ∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) ∧
      ∀ Z : ℝ → LCParameterState,
        (∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) →
        Z 0 = lcAugmentedLaunch p A' Y' B' k' P → LCFirstEvent Z l r P := by
  obtain ⟨T,hT,hζT,hζ'T,hpos,hdpos⟩ := hcol
  have hSc := sepClock_continuous hin
  have hSmono := sepClock_monotone hin
  have hSpos := sepClock_pos hin hζ0 hT
  have hSTsb : sepClock ζ T < sb :=
    hsep T hT hζT (fun μ hμ => (hpos μ ⟨hμ.1.le,hμ.2⟩).ne')
  have hSTmem : sepClock ζ T ∈ Set.Ioo sa sb := ⟨by linarith, hSTsb⟩
  have h0mem : (0:ℝ) ∈ Set.Ioo sa sb := ⟨hsa, by linarith⟩
  have hnn : ∀ t, 0 ≤ t → 0 ≤ sepClock ζ t := fun t ht => by
    simpa [sepClock_zero] using hSmono ht
  let O : Set ℝ := {t | sepClock ζ t ∈ Set.Ioo sa sb}
  have hO : IsOpen O := isOpen_Ioo.preimage hSc
  have hTO : T ∈ O := hSTmem
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℝ, ∀ t, D t =
      d t + ζ t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) := ⟨_, fun t => rfl⟩
  have hDT : D T = d T := by simp [hDdef, hζT]
  have hdT := hdpos T ⟨hT, le_rfl⟩
  have hDc : ContinuousAt D T := by
    have hw : ContinuousAt (fun t => sepW Y₀ k₀ R (sepClock ζ t)) T :=
      (sepW_hasDerivAt hex h0mem hSTmem).continuousAt.comp (hSc.continuousAt)
    have hR : ContinuousAt (fun t => R (sepClock ζ t)) T :=
      (hex.d1 _ hSTmem).continuousAt.comp (hSc.continuousAt)
    have hpT : 0 < R (sepClock ζ T) := hex.pos _ hSTmem
    have hRne : 2 * R (sepClock ζ T) ≠ 0 := by positivity
    have : D = fun t => d t + ζ t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) :=
      funext hDdef
    rw [this]
    exact (hdin.d1 T).continuousAt.add (((hin.d1 T).continuousAt.mul hw).div
      (continuousAt_const.mul hR) hRne)
  have hU : {t | D T/2 < D t} ∩ O ∈ 𝓝 T :=
    inter_mem (hDc (lt_mem_nhds (show D T/2 < D T by rw [hDT]; linarith))) (hO.mem_nhds hTO)
  obtain ⟨a,b,ha,haT,hTb,hfa,hfb,hab⟩ := decreasing_zero_collar_within ζ ζ' hT hζT hζ'T
    (hin.d2 T).continuousAt hin.d1 hU
  have hbO : b ∈ O := (hab b ⟨(haT.trans hTb).le, le_rfl⟩).2.2
  have hwin1 : ∀ t ∈ Set.Icc 0 b, t ∈ O := fun t ht =>
    ⟨lt_of_lt_of_le hsa (hnn t ht.1), lt_of_le_of_lt (hSmono ht.2) hbO.2⟩
  have h0O : (0:ℝ) ∈ O := hwin1 0 ⟨le_rfl, (ha.trans (haT.trans hTb)).le⟩
  have hbpos : 0 < b := ha.trans (haT.trans hTb)
  obtain ⟨ε₀,hε₀,hb₀⟩ := Metric.isOpen_iff.1 hO 0 h0O
  obtain ⟨ε₁,hε₁,hb₁⟩ := Metric.isOpen_iff.1 hO b hbO
  let η₀ := min ε₀ ε₁
  have hη₀ : 0 < η₀ := lt_min hε₀ hε₁
  have hwin : ∀ t ∈ Set.Ioo (-η₀) (b+η₀), sepClock ζ t ∈ Set.Ioo sa sb := by
    intro t ht
    by_cases h1 : t < 0
    · apply hb₀
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]
      linarith [ht.1, min_le_left ε₀ ε₁]
    · by_cases h2 : t ≤ b
      · exact hwin1 t ⟨not_lt.1 h1, h2⟩
      · apply hb₁
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [not_le.1 h2] : 0 < t - b)]
        linarith [ht.2, min_le_right ε₀ ε₁]
  have hwinI : ∀ t ∈ Set.Icc 0 b, t ∈ Set.Ioo (-η₀) (b+η₀) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hSmem : ∀ t ∈ Set.Icc 0 b, sepClock ζ t ∈ Set.Ioo sa sb := fun t ht =>
    hwin t (hwinI t ht)
  -- the rate near the launch
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, ∀ t, F t =
      e t + ζ' t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) +
        ζ t ^ 3 * (Y₀ * k₀) / (2 * R (sepClock ζ t) ^ 2) := ⟨_, fun t => rfl⟩
  have hF0 : 1/2 ≤ F 0 := by
    rw [hFdef]
    simp only [sepClock_zero, sepW_zero, hζ0, he0, hR0, mul_zero, zero_div, add_zero, one_pow,
      one_mul]
    have : 0 ≤ Y₀ * k₀ / (2 * Y₀ ^ 2) := by positivity
    linarith
  have hFc : ContinuousAt F 0 := by
    have hw : ContinuousAt (fun t => sepW Y₀ k₀ R (sepClock ζ t)) 0 :=
      (sepW_hasDerivAt hex h0mem (by simpa [sepClock_zero] using h0mem)).continuousAt.comp
        hSc.continuousAt
    have hR : ContinuousAt (fun t => R (sepClock ζ t)) 0 :=
      (hex.d1 _ (by simpa [sepClock_zero] using h0mem)).continuousAt.comp hSc.continuousAt
    have hp0 : 0 < R (sepClock ζ 0) := hex.pos _ (by simpa [sepClock_zero] using h0mem)
    have hRne : 2 * R (sepClock ζ 0) ≠ 0 := by positivity
    have hRne2 : 2 * R (sepClock ζ 0) ^ 2 ≠ 0 := by positivity
    have : F = fun t => e t + ζ' t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) +
        ζ t ^ 3 * (Y₀ * k₀) / (2 * R (sepClock ζ t) ^ 2) := funext hFdef
    rw [this]
    exact ((hdin.d2 0).continuousAt.add (((hin.d2 0).continuousAt.mul hw).div
      (continuousAt_const.mul hR) hRne)).add
      ((((hin.d1 0).continuousAt.pow 3).mul continuousAt_const).div
        (continuousAt_const.mul (hR.pow 2)) hRne2)
  obtain ⟨ε₂,hε₂,hF⟩ := Metric.eventually_nhds_iff.1
    (hFc (lt_mem_nhds (by linarith : (1:ℝ)/4 < F 0)))
  let η := min a (ε₂/2)
  have hη : 0 < η := lt_min ha (half_pos hε₂)
  have hηa : η ≤ a := min_le_left _ _
  have hηε : η < ε₂ := by have := min_le_right a (ε₂/2); linarith
  -- positivity of d on [η,a]
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun t => (hdin.d1 t).continuousAt
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hηa) hdc.continuousOn
  have hm₁ : 0 < d t₀ := hdpos t₀ ⟨hη.trans_le ht₀.1, ht₀.2.trans (haT.le.trans (le_refl _))⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min (d t₀) (D T/2) := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; exact lt_min hm₁ (by rw [hDT]; linarith)
  have hγ := sepRef_window (h := h) (ζ' := ζ') hσ hin hex hwin
  have hγ' : ∀ t ∈ Set.Ioo (-η₀) (b+η₀), LCAdmissible (sepRefState σ h ζ ζ' R Rv t) ∧
      HasDerivAt (sepRefState σ h ζ ζ' R Rv) (lcAugmentedField (sepRefState σ h ζ ζ' R Rv t)) t :=
    fun t ht => ⟨(hγ t ht).2, (hγ t ht).1⟩
  have hvd := sepVar_window (Y₀ := Y₀) (k₀ := k₀) (d := d) (e := e) hσ hη₀
    (by linarith : 0 < b+η₀) hin hdin hex hwin
  have hal := fun t (ht : t ∈ Set.Icc 0 b) =>
    sepRef_aligned (σ := σ) (h := h) (Y₀ := Y₀) (k₀ := k₀) (ζ' := ζ') (d := d) (e := e)
      hσ hex (hSmem t ht)
  have hD : ∀ t ∈ Set.Icc η b, m ≤ (fderiv ℝ lcAlignedRealCoordinate
      (sepRefState σ h ζ ζ' R Rv t)) (sepVar Y₀ k₀ ζ R Rv d e t) := by
    intro t ht
    have htb : t ∈ Set.Icc 0 b := ⟨hη.le.trans ht.1, ht.2⟩
    rw [(hal t htb).1]
    by_cases hta : t ≤ a
    · have h1 : d t₀ ≤ d t := isMinOn_iff.1 hmin t ⟨ht.1, hta⟩
      have h2 : 0 < ζ t := hpos t ⟨htb.1, lt_of_le_of_lt hta haT⟩
      have hR := hex.pos _ (hSmem t htb)
      have h3 : 0 ≤ sepW Y₀ k₀ R (sepClock ζ t) :=
        mul_nonneg hR.le (sepPhi_nonneg hY.le hk R (hnn t htb.1))
      have h4 : 0 ≤ ζ t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) :=
        div_nonneg (mul_nonneg h2.le h3) (by positivity)
      have := min_le_left (d t₀) (D T/2)
      linarith
    · have h6 : D T/2 < D t := (hab t ⟨(not_le.1 hta).le, ht.2⟩).2.1
      have h5 := hDdef t
      have := min_le_right (d t₀) (D T/2)
      linarith
  have hDrate : ∀ t ∈ Set.Icc 0 η, 1/4 ≤ (fderiv ℝ lcAlignedRealRate
      (sepRefState σ h ζ ζ' R Rv t)) (sepVar Y₀ k₀ ζ R Rv d e t) := by
    intro t ht
    have htb : t ∈ Set.Icc 0 b := ⟨ht.1, ht.2.trans (hηa.trans (haT.le.trans hTb.le))⟩
    rw [(hal t htb).2.2]
    have hd : dist t 0 < ε₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    have this : 1/4 < F t := hF hd
    rw [hFdef] at this
    linarith
  have hY' : ∀ t ∈ Set.Icc 0 b, 0 < (sepRefState σ h ζ ζ' R Rv t).2.2.2.2.1.re := by
    intro t ht
    simpa [sepRefState] using hex.pos _ (hSmem t ht)
  have hsub : ∀ t ∈ Set.Icc 0 b, t ∈ Set.Ioo (-η₀) (b+η₀) := hwinI
  obtain ⟨κ,hκ,δ,hδ,hevent⟩ := lcF_launch_first_event_general
    (sepRefState σ h ζ ζ' R Rv) (sepVar Y₀ k₀ ζ R Rv d e) (k₀ := k₀)
    hη hηa (haT.trans hTb) hmpos (by norm_num : (0:ℝ) < 1/4) hη₀ hγ'
    (fun t ht => (hvd t (hsub t ⟨ht.1, ht.2⟩)).continuousAt.continuousWithinAt)
    (fun t ht => hvd t (hsub t ⟨ht.1, ht.2.le⟩))
    (sepVar_initial hY.ne' hR0 hd0 he0) hD hDrate hY'
    (fun t ht => by
      rw [sepRef_alignedImagRate hin hex (hSmem t ⟨ha.le.trans ht.1, ht.2⟩)]
      exact (hab t ht).1)
    (fun t ht => by
      rw [sepRef_alignedImag]
      exact hpos t ⟨ht.1, lt_of_le_of_lt ht.2 haT⟩)
    (by rw [sepRef_alignedImag]; exact hfb)
  have hi : sepRefState σ h ζ ζ' R Rv 0 = lcAugmentedLaunch (0,1,0,σ) A Y₀ B k₀ 0 :=
    sepRef_initial hζ0 hζ'0 hh hR0 hRv0
  rw [hi] at hevent
  obtain ⟨δ₁,hδ₁,Ξ,hΞ⟩ := lcF_continuation_in_tube (sepRefState σ h ζ ζ' R Rv) hbpos one_pos hη₀ hγ'
  rw [hi] at hΞ
  refine ⟨a,b,κ,min δ δ₁,ha,haT.trans hTb,hκ,lt_min hδ hδ₁,?_⟩
  intro p A' Y' B' k' P hp hn hk' hP
  refine ⟨⟨Ξ (lcAugmentedLaunch p A' Y' B' k' P),
    (hΞ _ (Metric.ball_subset_ball (min_le_right _ _) hp)).1,
    fun t ht => (hΞ _ (Metric.ball_subset_ball (min_le_right _ _) hp)).2 t ht |>.2.1⟩,?_⟩
  intro Z hZ hZ0
  exact (hevent p A' Y' B' k' P (Metric.ball_subset_ball (min_le_left _ _) hp)
    (Metric.ball_subset_ball (min_le_left _ _) hn) hk' hP Z hZ hZ0)


/-- Inner Kepler reference of the energy regime `A²/2 ≤ 1` (inner mass sum `1`):
the oscillator if `A²/2 < 1`, the parabolic reference if `A²/2 = 1`. -/
def sepInnerZeta (A t : ℝ) : ℝ :=
  if A^2/2 < 1 then radialOscillator A (Real.sqrt ((1-A^2/2)/2)) t else radialParabolic A t

theorem sep_oscillator_collision {A k : ℝ} (hA : 0 ≤ A) (hk : 0 < k) :
    ∃ T, 0 < T ∧ radialOscillator A k T = 0 ∧ radialOscillatorVelocity A k T < 0 ∧
      (∀ s ∈ Set.Ico 0 T, 0 < radialOscillator A k s) ∧
      ∀ s ∈ Set.Ioc 0 T, 0 < radialTransverse k s := by
  obtain ⟨T,hT,hbound,hz,hv⟩ := radialOscillator_collision hA hk
  have hupper : T < Real.pi/k := by
    have hp := div_pos Real.pi_pos hk
    have heq : Real.pi/(2*k) = (Real.pi/k)/2 := by ring
    rw [heq] at hbound
    linarith
  have hc : Continuous (radialOscillator A k) := by unfold radialOscillator; fun_prop
  have hanti : StrictAntiOn (radialOscillator A k) (Set.Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(radialOscillator_hasDerivAt A k t hk.ne').deriv]
    exact radialOscillator_velocity_neg hA hk ht.1 (ht.2.le.trans hbound)
  refine ⟨T,hT,hz,hv,?_,?_⟩
  · intro s hs
    have h := hanti ⟨hs.1,hs.2.le⟩ ⟨hT.le,le_rfl⟩ hs.2
    simpa only [hz] using h
  · intro s hs
    exact radialTransverse_pos hk hs.1 (lt_of_le_of_lt hs.2 hupper)

theorem sep_parabolic_collision {A : ℝ} (hA : 0 < A) :
    ∃ T, 0 < T ∧ radialParabolic A T = 0 ∧ (-A/2 : ℝ) < 0 ∧
      (∀ s ∈ Set.Ico 0 T, 0 < radialParabolic A s) ∧
      ∀ s ∈ Set.Ioc 0 T, 0 < (s/2 : ℝ) := by
  obtain ⟨hT,hz,hv⟩ := radialParabolic_collision hA
  refine ⟨2/A,hT,hz,hv,?_,fun s hs => by linarith [hs.1]⟩
  intro s hs
  have hh := (lt_div_iff₀ hA).mp hs.2
  dsimp [radialParabolic]
  nlinarith

/-- First-event theorem for the separated reference (masses `(0,1,0)`, inner mass sum `1`).
`hsep`: the first inner collision of the reference occurs while the exterior clock is still
inside the window of the exterior radial solution. -/
theorem separated_first_event (σ₀ A Y₀ B k₀ : ℝ) (hσ : 0 < σ₀) (hA : 0 ≤ A) (hE : A^2/2 ≤ 1)
    (hY : 0 < Y₀) (hk : 0 ≤ k₀) (R Rv : ℝ → ℝ) {sa sb : ℝ} (hsa : sa < 0)
    (hex : SepExterior σ₀ R Rv sa sb) (hR0 : R 0 = Y₀) (hRv0 : Rv 0 = B)
    (hsep : ∀ T : ℝ, 0 < T → sepInnerZeta A T = 0 →
      (∀ μ ∈ Set.Ioo 0 T, sepInnerZeta A μ ≠ 0) → sepClock (sepInnerZeta A) T < sb) :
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
        ζ 0 = lcAugmentedLaunch p A' Y' B' k' P → LCFirstEvent ζ l r P := by
  by_cases hlt : A^2/2 < 1
  · have hd : 0 < (1-A^2/2)/2 := by linarith
    obtain ⟨k,hkdef⟩ : ∃ k, k = Real.sqrt ((1-A^2/2)/2) := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hkdef]; exact Real.sqrt_pos.2 hd
    have hk2 : k^2 = (1-A^2/2)/2 := by rw [hkdef]; exact Real.sq_sqrt hd.le
    have hfun : sepInnerZeta A = radialOscillator A k := by
      funext t; simp [sepInnerZeta, hlt, hkdef]
    rw [hfun] at hsep
    exact separated_first_event_core hσ.le hY hk hsa (sepInner_oscillator A k hk0.ne')
      (sepInner_transverse k hk0.ne') hex (by simp [radialOscillator])
      (by simp [radialOscillatorVelocity]; ring) (by nlinarith)
      (by simp [radialTransverse]) (by simp [radialTransverseVelocity]) hR0 hRv0
      (sep_oscillator_collision hA hk0) hsep
  · have hEq : A^2/2 = 1 := le_antisymm hE (not_lt.1 hlt)
    have hAp : 0 < A := by
      rcases hA.eq_or_lt with h0 | h0
      · rw [← h0] at hEq; norm_num at hEq
      · exact h0
    have hfun : sepInnerZeta A = radialParabolic A := by
      funext t; simp [sepInnerZeta, hlt]
    rw [hfun] at hsep
    exact separated_first_event_core hσ.le hY hk hsa (sepInner_parabolic A)
      sepInner_parabolic_transverse hex (by simp [radialParabolic]) rfl (by linarith)
      (by simp) (by simp) hR0 hRv0 (sep_parabolic_collision hAp) hsep


/-- Bounded oscillator reference with any sign of `A`: first zero `T = θ/k`, `θ ∈ (0,π)`. -/
theorem sep_oscillator_collision' (A : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ T, 0 < T ∧ radialOscillator A k T = 0 ∧ radialOscillatorVelocity A k T < 0 ∧
      (∀ s ∈ Set.Ico 0 T, 0 < radialOscillator A k s) ∧
      ∀ s ∈ Set.Ioc 0 T, 0 < radialTransverse k s := by
  have hg : Continuous fun x : ℝ => Real.cos x - A/(2*k) * Real.sin x := by fun_prop
  have hb : (0:ℝ) ∈ Set.Icc (Real.cos Real.pi - A/(2*k) * Real.sin Real.pi)
      (Real.cos 0 - A/(2*k) * Real.sin 0) := by simp
  obtain ⟨θ,hθ,hz⟩ := intermediate_value_Icc' Real.pi_pos.le hg.continuousOn hb
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hz
  have hθπ : θ ≠ Real.pi := by rintro rfl; simp at hz
  have hθ0' : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
  have hθπ' : θ < Real.pi := lt_of_le_of_ne hθ.2 hθπ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0' hθπ'
  have hcos : Real.cos θ = A/(2*k) * Real.sin θ := by simpa [sub_eq_zero] using hz
  have hid : ∀ s, Real.sin θ * radialOscillator A k s = Real.sin (θ - k*s) := by
    intro s
    rw [Real.sin_sub, hcos]
    unfold radialOscillator
    ring
  have hT : 0 < θ/k := div_pos hθ0' hk
  have hkT : k*(θ/k) = θ := by field_simp
  refine ⟨θ/k, hT, ?_, ?_, ?_, ?_⟩
  · have := hid (θ/k)
    rw [hkT, sub_self, Real.sin_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hsin.ne'
  · unfold radialOscillatorVelocity
    rw [hkT, hcos]
    have : 0 < Real.sin θ * (k + A^2/(4*k)) := by positivity
    have e : -k*Real.sin θ - A/2*(A/(2*k)*Real.sin θ) = -(Real.sin θ * (k + A^2/(4*k))) := by
      field_simp
      ring
    rw [e]
    linarith
  · intro s hs
    have hks : k*s < θ := by
      have := (mul_lt_mul_of_pos_left hs.2 hk); rwa [hkT] at this
    have hks0 : 0 ≤ k*s := mul_nonneg hk.le hs.1
    have h1 : 0 < Real.sin (θ - k*s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [← hid s] at h1
    exact pos_of_mul_pos_right h1 hsin.le
  · intro s hs
    refine radialTransverse_pos hk hs.1 ?_
    have : s < Real.pi/k := by
      rw [lt_div_iff₀ hk]
      have := (mul_le_mul_of_nonneg_left hs.2 hk.le); rw [hkT] at this
      nlinarith
    exact this

/-- Generalization of `separated_first_event` allowing an outbound bounded inner launch
(`A` of either sign when `A²/2 < 1`) or the inbound parabolic launch. -/
theorem separated_first_event' (σ₀ A Y₀ B k₀ : ℝ) (hσ : 0 < σ₀)
    (hAE : A^2/2 < 1 ∨ (A^2/2 = 1 ∧ 0 < A))
    (hY : 0 < Y₀) (hk : 0 ≤ k₀) (R Rv : ℝ → ℝ) {sa sb : ℝ} (hsa : sa < 0)
    (hex : SepExterior σ₀ R Rv sa sb) (hR0 : R 0 = Y₀) (hRv0 : Rv 0 = B)
    (hsep : ∀ T : ℝ, 0 < T → sepInnerZeta A T = 0 →
      (∀ μ ∈ Set.Ioo 0 T, sepInnerZeta A μ ≠ 0) → sepClock (sepInnerZeta A) T < sb) :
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
        ζ 0 = lcAugmentedLaunch p A' Y' B' k' P → LCFirstEvent ζ l r P := by
  by_cases hlt : A^2/2 < 1
  · have hd : 0 < (1-A^2/2)/2 := by linarith
    obtain ⟨k,hkdef⟩ : ∃ k, k = Real.sqrt ((1-A^2/2)/2) := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hkdef]; exact Real.sqrt_pos.2 hd
    have hk2 : k^2 = (1-A^2/2)/2 := by rw [hkdef]; exact Real.sq_sqrt hd.le
    have hfun : sepInnerZeta A = radialOscillator A k := by
      funext t; simp [sepInnerZeta, hlt, hkdef]
    rw [hfun] at hsep
    exact separated_first_event_core hσ.le hY hk hsa (sepInner_oscillator A k hk0.ne')
      (sepInner_transverse k hk0.ne') hex (by simp [radialOscillator])
      (by simp [radialOscillatorVelocity]; ring) (by nlinarith)
      (by simp [radialTransverse]) (by simp [radialTransverseVelocity]) hR0 hRv0
      (sep_oscillator_collision' A hk0) hsep
  · have hAp : 0 < A ∧ A^2/2 = 1 := by
      rcases hAE with h | h
      · exact absurd h hlt
      · exact ⟨h.2, h.1⟩
    have hfun : sepInnerZeta A = radialParabolic A := by
      funext t; simp [sepInnerZeta, hlt]
    rw [hfun] at hsep
    exact separated_first_event_core hσ.le hY hk hsa (sepInner_parabolic A)
      sepInner_parabolic_transverse hex (by simp [radialParabolic]) rfl (by linarith [hAp.2])
      (by simp) (by simp) hR0 hRv0 (sep_parabolic_collision hAp.1) hsep

end ACS4
