import ACS4.SeparatedFirstEvent
import ACS4.GenericOdd

noncomputable section
namespace ACS4
open Filter Topology

theorem lcAugmentedReflectCLM_norm (z : LCParameterState) :
    ‖lcAugmentedReflectCLM z‖ = ‖z‖ := by
  simp [lcAugmentedReflectCLM_apply, lcAugmentedReflect, lcReflect, Prod.norm_def]

/-- Odd divided approximation for the augmented LC field and the physical reflection, for a
reference fixed by the reflection and a general (non-launch) initial pair `x`, `R x`. -/
theorem lcG_odd_divided (φ : LCParameterState → ℝ) {O : Set LCParameterState} (hO : IsOpen O)
    (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z)
    (hodd : ∀ z ∈ O, φ (lcAugmentedReflect z) = -φ z)
    (γ v : ℝ → LCParameterState) {T η ε : ℝ} (hT : 0 < T) (hη : 0 < η) (hε : 0 < ε)
    (hγ : ∀ t ∈ Set.Ioo (-η) (T+η),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hRγ : ∀ t ∈ Set.Icc 0 T, lcAugmentedReflect (γ t) = γ t)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (dv : ∀ t ∈ Set.Ico 0 T, HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ O) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : LCParameterState, x ∈ Metric.ball (γ 0) δ →
      lcAugmentedReflect x ∈ Metric.ball (γ 0) δ → ∀ p : ℝ, p ≠ 0 →
      ‖(2*p)⁻¹ • (x - lcAugmentedReflect x) - v 0‖ ≤ κ →
      ∀ ζ : ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (lcAugmentedField (ζ t)) t) → ζ 0 = x →
      ∀ t ∈ Set.Icc 0 T, |φ (ζ t) / p - (fderiv ℝ φ (γ t)) (v t)| < ε := by
  have hF : ∀ z ∈ {z : LCParameterState | LCAdmissible z}, ContDiffAt ℝ 2 lcAugmentedField z :=
    fun z hz => (contDiffAt_lcAugmentedField hz).of_le (by simp)
  exact Generic.odd_divided_approximation lcAugmentedField {z | LCAdmissible z}
    isOpen_lcAdmissible hF lcAugmentedReflectCLM lcAugmentedReflectCLM_norm
    (fun z _ => lcAugmentedField_reflect z) γ v hT hη hε
    (fun t ht => ⟨(hγ t ht).2, (hγ t ht).1⟩) hRγ hv dv φ hO hφ hodd hmem


/-- First event for general (non-launch) initial data `x`: positivity of the aligned real
coordinate divided by `J`, one aligned imaginary zero with negative rate, positivity before it,
and existence of the actual solution on `[0,r]`.  The start is controlled either by the full
linearized response on all of `[0,r]`, or by the rate on `[0,η]` plus the response on `[η,r]`
together with `0 ≤ lcAlignedRealCoordinate x / J`. -/
theorem lcG_first_event_general (γ v : ℝ → LCParameterState)
    {r l η m c : ℝ} (hη : 0 < η) (hηl : η ≤ l) (hlr : l < r) (hm : 0 < m) (hc : 0 < c)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hγ : ∀ t ∈ Set.Ioo (-η₀) (r+η₀),
      LCAdmissible (γ t) ∧ HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hRγ : ∀ t ∈ Set.Icc 0 r, lcAugmentedReflect (γ t) = γ t)
    (hv : ContinuousOn v (Set.Icc 0 r))
    (dv : ∀ t ∈ Set.Ico 0 r,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (hstart : (∀ t ∈ Set.Icc 0 r, m ≤ (fderiv ℝ lcAlignedRealCoordinate (γ t)) (v t)) ∨
      ((∀ t ∈ Set.Icc η r, m ≤ (fderiv ℝ lcAlignedRealCoordinate (γ t)) (v t)) ∧
       (∀ t ∈ Set.Icc 0 η, c ≤ (fderiv ℝ lcAlignedRealRate (γ t)) (v t))))
    (hY : ∀ t ∈ Set.Icc 0 r, 0 < (γ t).2.2.2.2.1.re)
    (hrate : ∀ t ∈ Set.Icc l r, lcAlignedImagRate (γ t) < 0)
    (hbefore : ∀ t ∈ Set.Icc 0 l, 0 < lcAlignedImagCoordinate (γ t))
    (hright : lcAlignedImagCoordinate (γ r) < 0) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : LCParameterState, x ∈ Metric.ball (γ 0) δ →
      lcAugmentedReflect x ∈ Metric.ball (γ 0) δ → ∀ J : ℝ, J ≠ 0 →
      ‖(2*J)⁻¹ • (x - lcAugmentedReflect x) - v 0‖ ≤ κ →
      0 ≤ lcAlignedRealCoordinate x / J →
      (∃ Z : ℝ → LCParameterState, Z 0 = x ∧
        ∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) ∧
      ∀ Z : ℝ → LCParameterState,
        (∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) → Z 0 = x →
        LCFirstEvent Z l r J := by
  have hl : 0 < l := hη.trans_le hηl
  have hr : 0 < r := hl.trans hlr
  have hlsub : Set.Icc 0 l ⊆ Set.Icc 0 r := fun t ht => ⟨ht.1,ht.2.trans hlr.le⟩
  have hηsub : Set.Icc 0 η ⊆ Set.Icc 0 r := fun t ht => ⟨ht.1,ht.2.trans (hηl.trans hlr.le)⟩
  have hcsub : Set.Icc l r ⊆ Set.Icc 0 r := fun t ht => ⟨hl.le.trans ht.1,ht.2⟩
  obtain ⟨δ₀,hδ₀,C,hC,hfactor⟩ := lcF_all_solution_alignment_bound γ hr hη₀ hγ hY
  obtain ⟨κ₁,hκ₁,δ₂,hδ₂,hreal⟩ := lcG_odd_divided lcAlignedRealCoordinate
    isOpen_lc_Y_pos (fun z hz => (lc_aligned_real_contDiffAt hz).of_le (by simp))
    (fun z _ => lcAlignedRealCoordinate_reflect z) γ v hr hη₀ (half_pos hm) hγ hRγ hv dv
    (fun t ht => hY t ht)
  obtain ⟨κ₂,hκ₂,δ₃,hδ₃,hrt⟩ := lcG_odd_divided lcAlignedRealRate
    (isOpen_lcAdmissible.inter isOpen_lc_Y_pos)
    (fun z hz => lcAlignedRealRate_contDiffAt hz.1 hz.2)
    (fun z hz => lcAlignedRealRate_reflect hz.2) γ v hr hη₀ (half_pos hc) hγ hRγ hv dv
    (fun t ht => ⟨(hγ t (lcF_mem_Ioo hη₀ ht)).1,hY t ht⟩)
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
  obtain ⟨δ₉,hδ₉,Ξ,hΞ⟩ := lcF_continuation_in_tube γ hr one_pos hη₀ hγ
  let κ := min κ₁ κ₂
  let δ := min δ₀ (min δ₂ (min δ₃ (min δ₅ (min δ₆ (min δ₇ (min δ₈ δ₉))))))
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₅
    (lt_min hδ₆ (lt_min hδ₇ (lt_min hδ₈ hδ₉))))))
  refine ⟨κ,hκ,δ,hδ,?_⟩
  intro x hx hRx J hJ hk hx0
  have hle : ∀ d : ℝ, (δ ≤ d) → ∀ z, z ∈ Metric.ball (γ 0) δ → z ∈ Metric.ball (γ 0) d :=
    fun d hd z hz => Metric.ball_subset_ball hd hz
  have h0 : δ ≤ δ₀ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h2 : δ ≤ δ₂ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h3 : δ ≤ δ₃ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h5 : δ ≤ δ₅ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h6 : δ ≤ δ₆ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h7 : δ ≤ δ₇ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h8 : δ ≤ δ₈ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have h9 : δ ≤ δ₉ := by simp only [δ, min_le_iff, le_refl, true_or, or_true]
  have k1 : ‖(2*J)⁻¹ • (x - lcAugmentedReflect x) - v 0‖ ≤ κ₁ := hk.trans (min_le_left _ _)
  have k2 : ‖(2*J)⁻¹ • (x - lcAugmentedReflect x) - v 0‖ ≤ κ₂ := hk.trans (min_le_right _ _)
  have hxb : ∀ d : ℝ, δ ≤ d → x ∈ Metric.ball (γ 0) d := fun d hd => hle d hd _ hx
  refine ⟨⟨Ξ x, (hΞ x (hxb _ h9)).1, fun t ht => ((hΞ x (hxb _ h9)).2 t ht).2.1⟩,?_⟩
  intro ζ hζ hiζ
  have hz : ∀ d : ℝ, δ ≤ d → ζ 0 ∈ Metric.ball (γ 0) d := by
    intro d hd
    rw [hiζ]
    exact hxb d hd
  have hfac := hfactor ζ (hz _ h0) hζ
  have hadmζ : ∀ t ∈ Set.Icc 0 r, LCAdmissible (ζ t) ∧ 0 < (ζ t).2.2.2.2.1.re :=
    fun t ht => ⟨hadm ζ (hz _ h8) hζ t ht,(hfac t ht).1⟩
  refine ⟨hadmζ,?_,?_⟩
  · intro t ht
    have happ := hreal x (hxb _ h2) (hle _ h2 _ hRx) J hJ k1 ζ hζ hiζ t ⟨ht.1.le,ht.2⟩
    have habs := (abs_lt.mp happ).1
    change 0 < lcAlignedRealCoordinate (ζ t)/J
    rcases hstart with hD0 | ⟨hD,hDrate⟩
    · have := hD0 t ⟨ht.1.le,ht.2⟩
      linarith
    · by_cases htη : η ≤ t
      · have hD' := hD t ⟨htη,ht.2⟩
        linarith
      · have hmono : StrictMonoOn (fun s => lcAlignedRealCoordinate (ζ s)/J) (Set.Icc 0 η) := by
          have hd : ∀ s ∈ Set.Icc 0 η, HasDerivAt (fun x => lcAlignedRealCoordinate (ζ x)/J)
              (lcAlignedRealRate (ζ s)/J) s := fun s hs =>
            (lc_aligned_real_trajectory_derivative ζ s (hfac s (hηsub hs)).1
              (hζ s (hηsub hs))).div_const J
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
          · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
          · intro s hs
            rw [interior_Icc] at hs
            have hsm : s ∈ Set.Icc 0 η := ⟨hs.1.le,hs.2.le⟩
            rw [(hd s hsm).deriv]
            have h := hrt x (hxb _ h3) (hle _ h3 _ hRx) J hJ k2 ζ hζ hiζ s (hηsub hsm)
            have hD' := hDrate s hsm
            have := (abs_lt.mp h).1
            linarith
        have hf0 : 0 ≤ lcAlignedRealCoordinate (ζ 0)/J := by rw [hiζ]; exact hx0
        have := hmono ⟨le_rfl,hη.le⟩ ⟨ht.1.le,(lt_of_not_ge htη).le⟩ ht.1
        linarith
  · have hrt' := hrateζ ζ (hz _ h6) hζ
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


/-! ### General exterior transverse variation `w = R (α + β ∫₀ˢ R⁻²)` -/

/-- `w(s) = R(s) (α + β ∫₀ˢ 1/R²)`; `α = 0, β = Y₀ k₀` recovers `sepW`. -/
def sepWG (α β : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := R s * (α + sepPhi β 1 R s)

/-- `π = w'`. -/
def sepPiG (α β : ℝ) (R Rv : ℝ → ℝ) (s : ℝ) : ℝ := Rv s * (α + sepPhi β 1 R s) + β / R s

theorem sepWG_hasDerivAt {σ α β : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {s : ℝ}
    (hs : s ∈ Set.Ioo sa sb) : HasDerivAt (sepWG α β R) (sepPiG α β R Rv s) s := by
  have hΦ := (sepPhi_hasDerivAt (Y₀ := β) (k₀ := 1) hex h0 hs).const_add α
  have := (hex.d1 s hs).mul hΦ
  have hR := (hex.pos s hs).ne'
  refine HasDerivAt.congr_deriv this ?_
  unfold sepPiG
  field_simp

theorem sepPiG_hasDerivAt {σ α β : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {s : ℝ}
    (hs : s ∈ Set.Ioo sa sb) :
    HasDerivAt (sepPiG α β R Rv) (-(σ^3)*sepWG α β R s/(R s)^3) s := by
  have hΦ := (sepPhi_hasDerivAt (Y₀ := β) (k₀ := 1) hex h0 hs).const_add α
  have hR := (hex.pos s hs).ne'
  have hinv : HasDerivAt (fun x => β/R x) (-(β*Rv s/(R s)^2)) s := by
    have := ((hex.d1 s hs).inv hR).const_mul β
    convert this using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp
  have := ((hex.d2 s hs).mul hΦ).add hinv
  refine HasDerivAt.congr_deriv this ?_
  unfold sepWG
  field_simp
  ring

/-- The general variation curve. -/
def sepVarG (α β : ℝ) (ζ R Rv d e : ℝ → ℝ) (t : ℝ) : LCParameterState :=
  ((0 : LCParameters),((d t : ℂ),(e t : ℂ),(0 : ℝ),
    (sepWG α β R (sepClock ζ t) : ℂ)*Complex.I,
    (sepPiG α β R Rv (sepClock ζ t) : ℂ)*Complex.I))

theorem sepVarG_hasDerivAt {σ h α β : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb : ℝ}
    (hσ : 0 ≤ σ) (hin : SepInner h ζ ζ') (hdin : SepInner h d e)
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {t : ℝ}
    (ht : sepClock ζ t ∈ Set.Ioo sa sb) :
    HasDerivAt (sepVarG α β ζ R Rv d e)
      ((fderiv ℝ lcAugmentedField (sepRefState σ h ζ ζ' R Rv t))
        (sepVarG α β ζ R Rv d e t)) t := by
  have hR := hex.pos _ ht
  have hfd := sep_fderiv_apply (σ := σ) (ζt := ζ t) (ζt' := ζ' t) (h := h)
    (r := R (sepClock ζ t)) (rv := Rv (sepClock ζ t)) (d := d t) (e := e t)
    (w := sepWG α β R (sepClock ζ t)) (p := sepPiG α β R Rv (sepClock ζ t)) hσ hR
  have hfd' : (fderiv ℝ lcAugmentedField (sepRefState σ h ζ ζ' R Rv t))
        (sepVarG α β ζ R Rv d e t) = _ := hfd
  rw [hfd']
  have hS := sepClock_hasDerivAt hin t
  have hZ := (hdin.d1 t).ofReal_comp
  have hW : HasDerivAt (fun x => (e x : ℂ)) ((h/2) • (d t : ℂ)) t := by
    convert (hdin.d2 t).ofReal_comp using 1
    simp [Complex.real_smul]
  have hw : HasDerivAt (fun x => sepWG α β R (sepClock ζ x))
      ((sepPiG α β R Rv (sepClock ζ t)) * (ζ t)^2) t :=
    (sepWG_hasDerivAt hex h0 ht).comp t hS
  have hp : HasDerivAt (fun x => sepPiG α β R Rv (sepClock ζ x))
      ((-(σ^3)*sepWG α β R (sepClock ζ t)/(R (sepClock ζ t))^3) * (ζ t)^2) t :=
    (sepPiG_hasDerivAt hex h0 ht).comp t hS
  have hw' := hw.ofReal_comp.mul_const Complex.I
  have hp' := hp.ofReal_comp.mul_const Complex.I
  refine (hasDerivAt_const t (0 : LCParameters)).prodMk (hZ.prodMk (hW.prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hw'.prodMk hp')))) |>.congr_deriv ?_
  ext <;> simp <;> ring

theorem sepVarG_window {σ h α β : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb t₀ t₁ : ℝ}
    (hσ : 0 ≤ σ) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hin : SepInner h ζ ζ')
    (hdin : SepInner h d e) (hex : SepExterior σ R Rv sa sb)
    (hwin : ∀ t ∈ Set.Ioo (-t₀) t₁, sepClock ζ t ∈ Set.Ioo sa sb) :
    ∀ t ∈ Set.Ioo (-t₀) t₁,
      HasDerivAt (sepVarG α β ζ R Rv d e)
        ((fderiv ℝ lcAugmentedField (sepRefState σ h ζ ζ' R Rv t))
          (sepVarG α β ζ R Rv d e t)) t := by
  have h0 : (0:ℝ) ∈ Set.Ioo sa sb := by
    have := hwin 0 ⟨by linarith, ht₁⟩
    rwa [sepClock_zero] at this
  exact fun t ht => sepVarG_hasDerivAt hσ hin hdin hex h0 (hwin t ht)

theorem sepVarG_zero {α β : ℝ} {ζ R Rv d e : ℝ → ℝ} :
    sepVarG α β ζ R Rv d e 0 =
      ((0 : LCParameters),((d 0 : ℂ),(e 0 : ℂ),(0 : ℝ),
        ((R 0 * α : ℝ) : ℂ)*Complex.I,((Rv 0 * α + β / R 0 : ℝ) : ℂ)*Complex.I)) := by
  simp [sepVarG, sepClock_zero, sepWG, sepPiG, sepPhi]

/-- Aligned response on the reference for the general variation. -/
theorem sepRefG_aligned {σ h α β : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb : ℝ}
    (hσ : 0 ≤ σ) (hex : SepExterior σ R Rv sa sb) {t : ℝ}
    (ht : sepClock ζ t ∈ Set.Ioo sa sb) :
    (fderiv ℝ lcAlignedRealCoordinate (sepRefState σ h ζ ζ' R Rv t))
        (sepVarG α β ζ R Rv d e t) =
      d t + ζ t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) ∧
    (fderiv ℝ lcAlignedRealRate (sepRefState σ h ζ ζ' R Rv t))
        (sepVarG α β ζ R Rv d e t) =
      e t + ζ' t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) +
        ζ t ^ 3 * β / (2 * R (sepClock ζ t) ^ 2) := by
  have hR := hex.pos _ ht
  have h1 := sep_aligned_real_apply (σ := σ) (ζt := ζ t) (ζt' := ζ' t) (h := h)
    (r := R (sepClock ζ t)) (rv := Rv (sepClock ζ t)) (d := d t) (e := e t)
    (w := sepWG α β R (sepClock ζ t)) (p := sepPiG α β R Rv (sepClock ζ t)) hR
  have h2 := sep_aligned_rate_apply (σ := σ) (ζt := ζ t) (ζt' := ζ' t) (h := h)
    (r := R (sepClock ζ t)) (rv := Rv (sepClock ζ t)) (d := d t) (e := e t)
    (w := sepWG α β R (sepClock ζ t)) (p := sepPiG α β R Rv (sepClock ζ t)) hσ hR
  have h1' : (fderiv ℝ lcAlignedRealCoordinate (sepRefState σ h ζ ζ' R Rv t))
        (sepVarG α β ζ R Rv d e t) = _ := h1
  have h2' : (fderiv ℝ lcAlignedRealRate (sepRefState σ h ζ ζ' R Rv t))
        (sepVarG α β ζ R Rv d e t) = _ := h2
  refine ⟨h1', ?_⟩
  rw [h2']
  unfold sepWG sepPiG
  field_simp
  ring

/-! ### Monotone divided angle -/

/-- The inner divided angular momentum `e ζ - d ζ'` is constant. -/
theorem sep_wronskian_const {h : ℝ} {ζ ζ' d e : ℝ → ℝ} (hin : SepInner h ζ ζ')
    (hdin : SepInner h d e) (t : ℝ) :
    e t * ζ t - d t * ζ' t = e 0 * ζ 0 - d 0 * ζ' 0 := by
  have hd : ∀ x, HasDerivAt (fun x => e x * ζ x - d x * ζ' x) 0 x := by
    intro x
    have := ((hdin.d2 x).mul (hin.d1 x)).sub ((hdin.d1 x).mul (hin.d2 x))
    refine HasDerivAt.congr_deriv this ?_
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0

/-- Derivative of the divided angle `d/ζ + w/(2R)`. -/
theorem sepG_q_hasDerivAt {σ h α β : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb : ℝ}
    (hin : SepInner h ζ ζ') (hdin : SepInner h d e) (hex : SepExterior σ R Rv sa sb)
    (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {t : ℝ} (ht : sepClock ζ t ∈ Set.Ioo sa sb)
    (hζ : ζ t ≠ 0) :
    HasDerivAt (fun x => d x / ζ x + sepWG α β R (sepClock ζ x) / (2 * R (sepClock ζ x)))
      ((e t * ζ t - d t * ζ' t) / (ζ t)^2 +
        β * (ζ t)^2 / (2 * R (sepClock ζ t)^2)) t := by
  have hR := (hex.pos _ ht).ne'
  have hS := sepClock_hasDerivAt hin t
  have hw : HasDerivAt (fun x => sepWG α β R (sepClock ζ x))
      ((sepPiG α β R Rv (sepClock ζ t)) * (ζ t)^2) t :=
    (sepWG_hasDerivAt hex h0 ht).comp t hS
  have hr : HasDerivAt (fun x => R (sepClock ζ x)) (Rv (sepClock ζ t) * (ζ t)^2) t :=
    (hex.d1 _ ht).comp t hS
  have h1 := (hdin.d1 t).div (hin.d1 t) hζ
  have h2 := hw.div (hr.const_mul 2) (by positivity)
  refine HasDerivAt.congr_deriv (h1.add h2) ?_
  unfold sepPiG sepWG
  field_simp
  ring


/-- Positivity of the aligned real response on `(0,T)` before the first inner collision `T`:
`D = ζ q` with `q = d/ζ + w/(2R)` strictly increasing (`q' = W_in/ζ² + β ζ²/(2R²)`),
`W_in = e₀ζ₀ - d₀ζ'₀ > 0`, `β ≥ 0`, and `q(0) = d₀ + α/2 ≥ 0`. -/
theorem sepG_D_pos {σ h α β : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb T : ℝ}
    (hin : SepInner h ζ ζ') (hdin : SepInner h d e) (hex : SepExterior σ R Rv sa sb)
    (hζ0 : ζ 0 = 1) (hT : 0 < T)
    (hpos : ∀ s ∈ Set.Ico 0 T, 0 < ζ s)
    (hwin : ∀ t ∈ Set.Ico 0 T, sepClock ζ t ∈ Set.Ioo sa sb)
    (hWin : 0 < e 0 * ζ 0 - d 0 * ζ' 0) (hβ : 0 ≤ β) (hD0 : 0 ≤ d 0 + α/2) :
    ∀ t ∈ Set.Ioo 0 T, 0 < d t + ζ t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) := by
  have h0 : (0:ℝ) ∈ Set.Ioo sa sb := by
    have := hwin 0 ⟨le_rfl, hT⟩
    rwa [sepClock_zero] at this
  have hq : ∀ t ∈ Set.Ico 0 T, HasDerivAt
      (fun x => d x / ζ x + sepWG α β R (sepClock ζ x) / (2 * R (sepClock ζ x)))
      ((e t * ζ t - d t * ζ' t) / (ζ t)^2 + β * (ζ t)^2 / (2 * R (sepClock ζ t)^2)) t :=
    fun t ht => sepG_q_hasDerivAt (α := α) (β := β) hin hdin hex h0 (hwin t ht)
      (hpos t ht).ne'
  have hmono : StrictMonoOn
      (fun x => d x / ζ x + sepWG α β R (sepClock ζ x) / (2 * R (sepClock ζ x)))
      (Set.Ico 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 T)
    · exact fun t ht => (hq t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht' : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
      rw [(hq t ht').deriv, sep_wronskian_const hin hdin t]
      have hz := hpos t ht'
      have hR := hex.pos _ (hwin t ht')
      have h1 : 0 < (e 0 * ζ 0 - d 0 * ζ' 0) / (ζ t)^2 := div_pos hWin (by positivity)
      have h2 : 0 ≤ β * (ζ t)^2 / (2 * R (sepClock ζ t)^2) := by positivity
      linarith
  have hq0 : d 0 / ζ 0 + sepWG α β R (sepClock ζ 0) / (2 * R (sepClock ζ 0)) = d 0 + α/2 := by
    have hR := (hex.pos _ (by simpa [sepClock_zero] using h0)).ne'
    simp only [sepClock_zero, hζ0, sepWG, sepPhi] at *
    simp
    field_simp
  intro t ht
  have hz := hpos t ⟨ht.1.le, ht.2⟩
  have hR := hex.pos _ (hwin t ⟨ht.1.le, ht.2⟩)
  have := hmono ⟨le_rfl, hT⟩ ⟨ht.1.le, ht.2⟩ ht.1
  simp only [] at this
  rw [hq0] at this
  have hqpos : 0 < d t / ζ t + sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) := by
    linarith
  have := mul_pos hz hqpos
  have e : ζ t * (d t / ζ t + sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t))) =
      d t + ζ t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) := by
    field_simp
  linarith

/-- Value of the response at the first inner collision: `d(T) = -W_in/ζ'(T) > 0`. -/
theorem sepG_d_at_collision {h : ℝ} {ζ ζ' d e : ℝ → ℝ} {T : ℝ}
    (hin : SepInner h ζ ζ') (hdin : SepInner h d e) (hζT : ζ T = 0) (hζ'T : ζ' T < 0)
    (hWin : 0 < e 0 * ζ 0 - d 0 * ζ' 0) : 0 < d T := by
  have := sep_wronskian_const hin hdin T
  rw [hζT, mul_zero, zero_sub] at this
  nlinarith


theorem sepRef_reflect_fixed (σ h : ℝ) (ζ ζ' R Rv : ℝ → ℝ) (t : ℝ) :
    lcAugmentedReflect (sepRefState σ h ζ ζ' R Rv t) = sepRefState σ h ζ ζ' R Rv t := by
  simp [lcAugmentedReflect, lcReflect, sepRefState]

/-- First event for general (non-launch) initial data near the separated reference, with a
general transverse initial variation `(d₀, e₀, α, β)`.  Hypotheses of the divided-angle
mechanism: `W_in = e₀ζ₀ - d₀ζ'₀ > 0`, `β ≥ 0`, `d₀ + α/2 ≥ 0`. -/
theorem separated_general_first_event_core {σ h α β : ℝ} {ζ ζ' d e R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hσ : 0 ≤ σ) (hsa : sa < 0)
    (hin : SepInner h ζ ζ') (hdin : SepInner h d e) (hex : SepExterior σ R Rv sa sb)
    (hζ0 : ζ 0 = 1)
    (hcol : ∃ T, 0 < T ∧ ζ T = 0 ∧ ζ' T < 0 ∧ ∀ s ∈ Set.Ico 0 T, 0 < ζ s)
    (hsep : ∀ T, 0 < T → ζ T = 0 → (∀ μ ∈ Set.Ioo 0 T, ζ μ ≠ 0) → sepClock ζ T < sb)
    (hWin : 0 < e 0 * ζ 0 - d 0 * ζ' 0) (hβ : 0 ≤ β) (hD0 : 0 ≤ d 0 + α/2) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ x : LCParameterState, x ∈ Metric.ball (sepRefState σ h ζ ζ' R Rv 0) δ →
      lcAugmentedReflect x ∈ Metric.ball (sepRefState σ h ζ ζ' R Rv 0) δ →
      ∀ J : ℝ, J ≠ 0 →
      ‖(2*J)⁻¹ • (x - lcAugmentedReflect x) - sepVarG α β ζ R Rv d e 0‖ ≤ κ →
      0 ≤ lcAlignedRealCoordinate x / J →
      (∃ Z : ℝ → LCParameterState, Z 0 = x ∧
        ∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) ∧
      ∀ Z : ℝ → LCParameterState,
        (∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) → Z 0 = x →
        LCFirstEvent Z l r J := by
  obtain ⟨T,hT,hζT,hζ'T,hpos⟩ := hcol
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
      d t + ζ t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) := ⟨_, fun t => rfl⟩
  have hDT : D T = d T := by simp [hDdef, hζT]
  have hdT : 0 < d T := sepG_d_at_collision hin hdin hζT hζ'T hWin
  have hDcont : ∀ t, sepClock ζ t ∈ Set.Ioo sa sb → ContinuousAt D t := by
    intro t ht
    have hw : ContinuousAt (fun t => sepWG α β R (sepClock ζ t)) t :=
      (sepWG_hasDerivAt hex h0mem ht).continuousAt.comp (hSc.continuousAt)
    have hR : ContinuousAt (fun t => R (sepClock ζ t)) t :=
      (hex.d1 _ ht).continuousAt.comp (hSc.continuousAt)
    have hp : 0 < R (sepClock ζ t) := hex.pos _ ht
    have hRne : 2 * R (sepClock ζ t) ≠ 0 := by positivity
    have : D = fun t => d t + ζ t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) :=
      funext hDdef
    rw [this]
    exact (hdin.d1 t).continuousAt.add (((hin.d1 t).continuousAt.mul hw).div
      (continuousAt_const.mul hR) hRne)
  have hDc := hDcont T hSTmem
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
  -- positivity of D before the collision
  have hwinT : ∀ t ∈ Set.Ico 0 T, sepClock ζ t ∈ Set.Ioo sa sb := fun t ht =>
    ⟨lt_of_lt_of_le hsa (hnn t ht.1), lt_of_le_of_lt (hSmono ht.2.le) hSTsb⟩
  have hDpos : ∀ t ∈ Set.Ioo 0 T, 0 < D t := by
    intro t ht
    rw [hDdef]
    exact sepG_D_pos hin hdin hex hζ0 hT hpos hwinT hWin hβ hD0 t ht
  -- a uniform lower bound on `[η',a]` and the collar
  have hmin : ∀ η' : ℝ, 0 ≤ η' → η' ≤ a → (∀ t ∈ Set.Icc η' a, 0 < D t) →
      ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc η' b, m ≤ D t := by
    intro η' hη'0 hη'a hDp
    have hcont : ContinuousOn D (Set.Icc η' a) := fun t ht =>
      (hDcont t (hSmem t ⟨hη'0.trans ht.1, ht.2.trans (haT.le.trans hTb.le)⟩)).continuousWithinAt
    obtain ⟨t₀,ht₀,hmn⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hη'a) hcont
    refine ⟨min (D t₀) (D T/2), lt_min (hDp t₀ ht₀) (by rw [hDT]; linarith), ?_⟩
    intro t ht
    by_cases hta : t ≤ a
    · have := isMinOn_iff.1 hmn t ⟨ht.1, hta⟩
      exact (min_le_left _ _).trans this
    · have h6 : D T/2 < D t := (hab t ⟨(not_le.1 hta).le, ht.2⟩).2.1
      exact (min_le_right _ _).trans h6.le
  -- the rate function near the launch
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, ∀ t, F t =
      e t + ζ' t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) +
        ζ t ^ 3 * β / (2 * R (sepClock ζ t) ^ 2) := ⟨_, fun t => rfl⟩
  have hp0 : 0 < R (sepClock ζ 0) := hex.pos _ (by simpa [sepClock_zero] using h0mem)
  have hFc : ContinuousAt F 0 := by
    have hw : ContinuousAt (fun t => sepWG α β R (sepClock ζ t)) 0 :=
      (sepWG_hasDerivAt hex h0mem (by simpa [sepClock_zero] using h0mem)).continuousAt.comp
        hSc.continuousAt
    have hR : ContinuousAt (fun t => R (sepClock ζ t)) 0 :=
      (hex.d1 _ (by simpa [sepClock_zero] using h0mem)).continuousAt.comp hSc.continuousAt
    have hRne : 2 * R (sepClock ζ 0) ≠ 0 := by positivity
    have hRne2 : 2 * R (sepClock ζ 0) ^ 2 ≠ 0 := by positivity
    have : F = fun t => e t + ζ' t * sepWG α β R (sepClock ζ t) / (2 * R (sepClock ζ t)) +
        ζ t ^ 3 * β / (2 * R (sepClock ζ t) ^ 2) := funext hFdef
    rw [this]
    exact ((hdin.d2 0).continuousAt.add (((hin.d2 0).continuousAt.mul hw).div
      (continuousAt_const.mul hR) hRne)).add
      ((((hin.d1 0).continuousAt.pow 3).mul continuousAt_const).div
        (continuousAt_const.mul (hR.pow 2)) hRne2)
  have hD0eq : D 0 = d 0 + α/2 := by
    have hR0 : R 0 ≠ 0 := by simpa [sepClock_zero] using hp0.ne'
    rw [hDdef]
    simp only [sepClock_zero, hζ0, sepWG, sepPhi]
    simp
    field_simp
  have hstart : ∃ η m c : ℝ, 0 < η ∧ η ≤ a ∧ 0 < m ∧ 0 < c ∧
      ((∀ t ∈ Set.Icc 0 b, m ≤ D t) ∨
        ((∀ t ∈ Set.Icc η b, m ≤ D t) ∧ (∀ t ∈ Set.Icc 0 η, c ≤ F t))) := by
    by_cases hD0pos : 0 < D 0
    · obtain ⟨m,hm,hmb⟩ := hmin 0 le_rfl ha.le (by
        intro t ht
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0]; exact hD0pos
        · exact hDpos t ⟨h0, lt_of_le_of_lt ht.2 haT⟩)
      exact ⟨a, m, 1, ha, le_rfl, hm, one_pos, Or.inl hmb⟩
    · have hDz : D 0 = 0 := le_antisymm (not_lt.1 hD0pos) (by rw [hD0eq]; exact hD0)
      have hdz : d 0 = -α/2 := by rw [hD0eq] at hDz; linarith
      have hF0 : 0 < F 0 := by
        have hR0 : R 0 ≠ 0 := by simpa [sepClock_zero] using hp0.ne'
        have hF0eq : F 0 = (e 0 * ζ 0 - d 0 * ζ' 0) + β / (2 * R 0 ^ 2) := by
          rw [hFdef]
          simp only [sepClock_zero, hζ0, sepWG, sepPhi, hdz]
          simp
          field_simp
          ring
        have : 0 ≤ β / (2 * R 0 ^ 2) := by positivity
        rw [hF0eq]
        linarith
      obtain ⟨ε₂,hε₂,hF⟩ := Metric.eventually_nhds_iff.1
        (hFc (lt_mem_nhds (by linarith : F 0/2 < F 0)))
      have hη : 0 < min a (ε₂/2) := lt_min ha (half_pos hε₂)
      have hηε : min a (ε₂/2) < ε₂ := by have := min_le_right a (ε₂/2); linarith
      obtain ⟨m,hm,hmb⟩ := hmin (min a (ε₂/2)) hη.le (min_le_left _ _) (fun t ht =>
        hDpos t ⟨lt_of_lt_of_le hη ht.1, lt_of_le_of_lt ht.2 haT⟩)
      refine ⟨min a (ε₂/2), m, F 0/2, hη, min_le_left _ _, hm, by linarith, Or.inr ⟨hmb, ?_⟩⟩
      intro t ht
      have hd : dist t 0 < ε₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
      have this : F 0/2 < F t := hF hd
      exact this.le
  obtain ⟨η,m,c,hη,hηa,hmpos,hcpos,hst⟩ := hstart
  have hγ := sepRef_window (h := h) (ζ' := ζ') hσ hin hex hwin
  have hγ' : ∀ t ∈ Set.Ioo (-η₀) (b+η₀), LCAdmissible (sepRefState σ h ζ ζ' R Rv t) ∧
      HasDerivAt (sepRefState σ h ζ ζ' R Rv) (lcAugmentedField (sepRefState σ h ζ ζ' R Rv t)) t :=
    fun t ht => ⟨(hγ t ht).2, (hγ t ht).1⟩
  have hvd := sepVarG_window (α := α) (β := β) (d := d) (e := e) hσ hη₀
    (by linarith : 0 < b+η₀) hin hdin hex hwin
  have hal := fun t (ht : t ∈ Set.Icc 0 b) =>
    sepRefG_aligned (σ := σ) (h := h) (α := α) (β := β) (ζ' := ζ') (d := d) (e := e)
      hσ hex (hSmem t ht)
  have hY' : ∀ t ∈ Set.Icc 0 b, 0 < (sepRefState σ h ζ ζ' R Rv t).2.2.2.2.1.re := by
    intro t ht
    simpa [sepRefState] using hex.pos _ (hSmem t ht)
  have hsub : ∀ t ∈ Set.Icc 0 b, t ∈ Set.Ioo (-η₀) (b+η₀) := hwinI
  have hηb : η ≤ b := hηa.trans (haT.le.trans hTb.le)
  have hstart' : (∀ t ∈ Set.Icc 0 b, m ≤ (fderiv ℝ lcAlignedRealCoordinate
        (sepRefState σ h ζ ζ' R Rv t)) (sepVarG α β ζ R Rv d e t)) ∨
      ((∀ t ∈ Set.Icc η b, m ≤ (fderiv ℝ lcAlignedRealCoordinate
        (sepRefState σ h ζ ζ' R Rv t)) (sepVarG α β ζ R Rv d e t)) ∧
       (∀ t ∈ Set.Icc 0 η, c ≤ (fderiv ℝ lcAlignedRealRate
        (sepRefState σ h ζ ζ' R Rv t)) (sepVarG α β ζ R Rv d e t))) := by
    rcases hst with h1 | ⟨h1,h2⟩
    · left
      intro t ht
      rw [(hal t ht).1, ← hDdef]
      exact h1 t ht
    · right
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have htb : t ∈ Set.Icc 0 b := ⟨hη.le.trans ht.1, ht.2⟩
        rw [(hal t htb).1, ← hDdef]
        exact h1 t ht
      · have htb : t ∈ Set.Icc 0 b := ⟨ht.1, ht.2.trans hηb⟩
        rw [(hal t htb).2, ← hFdef]
        exact h2 t ht
  obtain ⟨κ,hκ,δ,hδ,hevent⟩ := lcG_first_event_general
    (sepRefState σ h ζ ζ' R Rv) (sepVarG α β ζ R Rv d e) hη hηa (haT.trans hTb) hmpos hcpos
    hη₀ hγ' (fun t _ => sepRef_reflect_fixed σ h ζ ζ' R Rv t)
    (fun t ht => (hvd t (hsub t ⟨ht.1, ht.2⟩)).continuousAt.continuousWithinAt)
    (fun t ht => hvd t (hsub t ⟨ht.1, ht.2.le⟩)) hstart' hY'
    (fun t ht => by
      rw [sepRef_alignedImagRate hin hex (hSmem t ⟨ha.le.trans ht.1, ht.2⟩)]
      exact (hab t ht).1)
    (fun t ht => by
      rw [sepRef_alignedImag]
      exact hpos t ⟨ht.1, lt_of_le_of_lt ht.2 haT⟩)
    (by rw [sepRef_alignedImag]; exact hfb)
  exact ⟨a,b,κ,δ,ha,haT.trans hTb,hκ,hδ,hevent⟩

end ACS4
