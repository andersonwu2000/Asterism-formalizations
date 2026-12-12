import ACS4.KeplerPairEntry
import ACS4.SingularOrbit
import ACS4.Wings

/-!
# Comparable-mass cone orbits
-/

noncomputable section
namespace ACS4
open Filter Topology Set

/-- `Im (conj u * v)` of a heliocentric state. -/
def ccW (s : HState) : ℝ := (star s.1 * s.2.2.1).im

/-- The rate of `ccW` along a solution. -/
def ccR (s : HState) : ℝ := (star s.2.1 * s.2.2.1 + star s.1 * s.2.2.2).im

theorem hasDerivAt_comp_fst₁ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ζ : ℝ → E × F} {z : E × F} {t : ℝ}
    (h : HasDerivAt ζ z t) : HasDerivAt (fun t => (ζ t).1) z.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_comp_snd₁ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ζ : ℝ → E × F} {z : E × F} {t : ℝ}
    (h : HasDerivAt ζ z t) : HasDerivAt (fun t => (ζ t).2) z.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h

theorem ccW_hasDerivAt {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) :
    HasDerivAt (fun t => ccW (ζ t)) (ccR (ζ t)) t := by
  have h1 : HasDerivAt (fun t => (ζ t).1) (ζ t).2.1 t := hasDerivAt_comp_fst₁ h
  have h3 : HasDerivAt (fun t => (ζ t).2.2.1) (ζ t).2.2.2 t :=
    hasDerivAt_comp_fst₁ (hasDerivAt_comp_snd₁ (hasDerivAt_comp_snd₁ h))
  have h4 := (h1.star.mul h3)
  have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h4
  exact h5

theorem helioField_zero (a c : ℝ) (s : HState) :
    helioField a c 0 s = (s.2.1, -kern s.1, s.2.2.2, -kern s.2.2.1) := by
  simp [helioField]

theorem im_star_self (w : ℂ) : (star w * w).im = 0 := by
  simp [Complex.mul_im]
  ring

theorem im_star_mul_kern (w : ℂ) : (star w * kern w).im = 0 := by
  unfold kern
  rw [mul_smul_comm, Complex.smul_im, im_star_self, smul_zero]

/-- The two Kepler angular momenta of a solution of the `ε = 0` field are constant. -/
theorem kepler_angular_const (a c : ℝ) {γ : ℝ → HState}
    (hγ : ∀ t, HasDerivAt γ (helioField a c 0 (γ t)) t) (t : ℝ) :
    (star (γ t).1 * (γ t).2.1).im = (star (γ 0).1 * (γ 0).2.1).im ∧
    (star (γ t).2.2.1 * (γ t).2.2.2).im = (star (γ 0).2.2.1 * (γ 0).2.2.2).im := by
  have hd1 : ∀ t, HasDerivAt (fun t => (star (γ t).1 * (γ t).2.1).im) 0 t := by
    intro t
    have h := hγ t
    rw [helioField_zero] at h
    have h1 : HasDerivAt (fun t => (γ t).1) (γ t).2.1 t := hasDerivAt_comp_fst₁ h
    have h2 : HasDerivAt (fun t => (γ t).2.1) (-kern (γ t).1) t :=
      hasDerivAt_comp_fst₁ (hasDerivAt_comp_snd₁ h)
    have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h1.star.mul h2)
    refine (h5 : HasDerivAt (fun t => (star (γ t).1 * (γ t).2.1).im) _ t).congr_deriv ?_
    simp only [Complex.imCLM_apply, mul_neg, Complex.add_im, Complex.neg_im, im_star_self,
      im_star_mul_kern]
    simp
  have hd2 : ∀ t, HasDerivAt (fun t => (star (γ t).2.2.1 * (γ t).2.2.2).im) 0 t := by
    intro t
    have h := hγ t
    rw [helioField_zero] at h
    have h1 : HasDerivAt (fun t => (γ t).2.2.1) (γ t).2.2.2 t :=
      hasDerivAt_comp_fst₁ (hasDerivAt_comp_snd₁ (hasDerivAt_comp_snd₁ h))
    have h2 : HasDerivAt (fun t => (γ t).2.2.2) (-kern (γ t).2.2.1) t :=
      hasDerivAt_comp_snd₁ (hasDerivAt_comp_snd₁ (hasDerivAt_comp_snd₁ h))
    have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h1.star.mul h2)
    refine (h5 : HasDerivAt (fun t => (star (γ t).2.2.1 * (γ t).2.2.2).im) _ t).congr_deriv ?_
    simp only [Complex.imCLM_apply, mul_neg, Complex.add_im, Complex.neg_im, im_star_self,
      im_star_mul_kern]
    simp
  exact ⟨is_const_of_deriv_eq_zero (fun t => (hd1 t).differentiableAt)
      (fun t => (hd1 t).deriv) t 0,
    is_const_of_deriv_eq_zero (fun t => (hd2 t).differentiableAt) (fun t => (hd2 t).deriv) t 0⟩

theorem continuous_ccW : Continuous ccW := by
  unfold ccW; fun_prop

theorem continuous_ccR : Continuous ccR := by
  unfold ccR; fun_prop

/-- No syzygy near a reference with a transverse start and no earlier syzygy. -/
theorem no_syzygy_near (a c : ℝ) {γ : ℝ → HState} (hγc : Continuous γ) {T : ℝ} (hT : 0 < T)
    (hneg : ∀ t ∈ Ioc 0 T, ccW (γ t) < 0) (hR0 : ccR (γ 0) < 0) :
    ∃ r > (0:ℝ), ∀ (ε : ℝ) (ζ : ℝ → HState),
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (helioField a c ε (ζ t)) t) → ccW (ζ 0) = 0 →
      (∀ t ∈ Icc (0:ℝ) T, dist (ζ t) (γ t) < r) → ∀ t ∈ Ioc 0 T, ccW (ζ t) < 0 := by
  have hRc : Continuous fun t => ccR (γ t) := continuous_ccR.comp hγc
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), ccR (γ t) < 0 :=
    (hRc.continuousAt).eventually_lt continuousAt_const hR0
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff.1 hev
  set η' := min T (r₀/2) with hη'
  have hη'pos : 0 < η' := lt_min hT (by linarith)
  have hη'T : η' ≤ T := min_le_left _ _
  have hRneg : ∀ t ∈ Icc (0:ℝ) η', ccR (γ t) < 0 := by
    intro t ht
    apply hr₀'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have := min_le_right T (r₀/2)
    linarith [ht.2]
  have hK1 : IsCompact (γ '' Icc (0:ℝ) η') := isCompact_Icc.image hγc
  have hK2 : IsCompact (γ '' Icc η' T) := isCompact_Icc.image hγc
  have hU1 : IsOpen {s : HState | ccR s < 0} := isOpen_Iio.preimage continuous_ccR
  have hU2 : IsOpen {s : HState | ccW s < 0} := isOpen_Iio.preimage continuous_ccW
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hK1.exists_cthickening_subset_open hU1 (by
    rintro _ ⟨t, ht, rfl⟩; exact hRneg t ht)
  obtain ⟨δ₂, hδ₂, hs₂⟩ := hK2.exists_cthickening_subset_open hU2 (by
    rintro _ ⟨t, ht, rfl⟩; exact hneg t ⟨hη'pos.trans_le ht.1, ht.2⟩)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε ζ hζ hζ0 hd => ?_⟩
  have hR : ∀ t ∈ Icc (0:ℝ) η', ccR (ζ t) < 0 := by
    intro t ht
    have hmem := Metric.mem_cthickening_of_dist_le (ζ t) (γ t) δ₁ (γ '' Icc (0:ℝ) η')
      (mem_image_of_mem γ ht) ((hd t ⟨ht.1, ht.2.trans hη'T⟩).le.trans (min_le_left _ _))
    exact hs₁ hmem
  have hanti : StrictAntiOn (fun t => ccW (ζ t)) (Icc (0:ℝ) η') := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro t ht
      exact (ccW_hasDerivAt (hζ t ⟨ht.1, ht.2.trans hη'T⟩)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(ccW_hasDerivAt (hζ t ⟨ht.1.le, ht.2.le.trans hη'T⟩)).deriv]
      exact hR t ⟨ht.1.le, ht.2.le⟩
  intro t ht
  rcases le_or_gt t η' with h | h
  · have := hanti ⟨le_rfl, hη'pos.le⟩ ⟨ht.1.le, h⟩ ht.1
    simp only at this
    rw [hζ0] at this
    exact this
  · have hmem := Metric.mem_cthickening_of_dist_le (ζ t) (γ t) δ₂ (γ '' Icc η' T)
      (mem_image_of_mem γ ⟨h.le, ht.2⟩) ((hd t ⟨ht.1.le, ht.2⟩).le.trans (min_le_right _ _))
    exact hs₂ hmem

/-! ### The cone conditions at a reference state, uniformly in `ε` -/

/-- The outer (C-side) cone magnitude formula of `Orbit.outerMagnitude`. -/
def outerMag (α : ℝ) (u v : ℂ) : ℝ :=
  Real.arctan (-cross (components u) (components v) /
    (dot (components u) (components v) - α * ‖v‖^2))

theorem dot_eq_re (u v : ℂ) : dot (components u) (components v) = (star u * v).re := by
  simp [dot, components, Complex.mul_re]

theorem arctan_lt_envelope_zero (d k N : ℝ) (hd : 0 < d)
    (hk : -k < Real.tan (Real.pi/24) * d) :
    Real.arctan (-k / (d - 0 * N)) < angleEnvelope 0 (Real.pi/12) := by
  have hpi := Real.pi_pos
  have hq : -k/(d - 0*N) < Real.tan (Real.pi/24) := by
    rw [zero_mul, sub_zero, div_lt_iff₀ hd]; linarith
  have h1 : Real.arctan (-k/(d-0*N)) < Real.pi/24 := by
    calc _ < Real.arctan (Real.tan (Real.pi/24)) := Real.arctan_strictMono hq
      _ = Real.pi/24 := Real.arctan_tan (by linarith) (by linarith)
  have h2 : angleEnvelope 0 (Real.pi/12) = Real.pi/12 := by
    unfold angleEnvelope
    rw [sub_zero, ← Real.tan_eq_sin_div_cos]
    exact Real.arctan_tan (by linarith) (by linarith)
  rw [h2]; linarith

theorem separation_lt_of_cone (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hre : 0 < (star u * v).re) (him : (star u * v).im < 0)
    (hlt : -(star u * v).im < Real.tan (Real.pi/24) * (star u * v).re) :
    separationAngle u v < Real.pi/3 := by
  have hpi := Real.pi_pos
  have htan : Real.tan (Real.pi/24) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have hid := dot_cross_norm_identity u v
  rw [dot_eq_re, cross_eq_im] at hid
  have hN : 0 < ‖u‖*‖v‖ := mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv)
  have h1 : -(star u * v).im < (star u * v).re := by nlinarith
  have h2 : ‖u‖*‖v‖ < 2 * (star u * v).re := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith
  unfold separationAngle
  rw [dot_eq_re]
  have hcos : Real.arccos (1/2) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by linarith) (by linarith)
  rw [← hcos]
  apply Real.arccos_lt_arccos (by norm_num)
  · rw [lt_div_iff₀ hN]; linarith
  · rw [div_le_one hN]
    have := (dot_norm_bounds u v).2
    rw [dot_eq_re] at this
    exact this

section cont
variable {X : Type*} [TopologicalSpace X] {u v : X → ℂ} {α : X → ℝ} {x : X}

theorem ca_cross (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => cross (components (u y)) (components (v y))) x := by
  simp only [cross, components]
  fun_prop

theorem ca_dot (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => dot (components (u y)) (components (v y))) x := by
  simp only [dot, components]
  fun_prop

theorem ca_sep (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hu0 : u x ≠ 0) (hv0 : v x ≠ 0) :
    ContinuousAt (fun y => separationAngle (u y) (v y)) x := by
  unfold separationAngle
  apply Real.continuous_arccos.continuousAt.comp
  exact (ca_dot hu hv).div (hu.norm.mul hv.norm)
    (mul_ne_zero (norm_ne_zero_iff.mpr hu0) (norm_ne_zero_iff.mpr hv0))

theorem ca_jac (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hα : ContinuousAt α x)
    (hne : dot (components (u x)) (components (v x)) - α x * ‖u x‖^2 ≠ 0) :
    ContinuousAt (fun y => jacobiMagnitude (α y) (u y) (v y)) x := by
  unfold jacobiMagnitude
  apply Real.continuous_arctan.continuousAt.comp
  exact (ca_cross hu hv).neg.div ((ca_dot hu hv).sub (hα.mul (hu.norm.pow 2))) hne

theorem ca_outer (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hα : ContinuousAt α x)
    (hne : dot (components (u x)) (components (v x)) - α x * ‖v x‖^2 ≠ 0) :
    ContinuousAt (fun y => outerMag (α y) (u y) (v y)) x := by
  unfold outerMag
  apply Real.continuous_arctan.continuousAt.comp
  exact (ca_cross hu hv).neg.div ((ca_dot hu hv).sub (hα.mul (hv.norm.pow 2))) hne

theorem ca_env (θ : ℝ) (hα : ContinuousAt α x) (hne : Real.cos θ - α x ≠ 0) :
    ContinuousAt (fun y => angleEnvelope (α y) θ) x := by
  unfold angleEnvelope
  apply Real.continuous_arctan.continuousAt.comp
  exact continuousAt_const.div (continuousAt_const.sub hα) hne

end cont

/-- The cone conditions (A side and C side at once) for a state, at `ε`. -/
def coneGood (a c ε : ℝ) (s : HState) : Prop :=
  separationAngle s.1 s.2.2.1 < Real.pi/3 ∧
  cross (components s.1) (components s.2.2.1) < 0 ∧
  cross (components s.1) (components s.2.1) < 0 ∧
  0 < cross (components s.2.2.1) (components s.2.2.2) ∧
  jacobiMagnitude (ε*a/(ε*a+1)) s.1 s.2.2.1 ≤ angleEnvelope (ε*a/(ε*a+1)) (Real.pi/12) ∧
  outerMag (ε*c/(ε*c+1)) s.1 s.2.2.1 ≤ angleEnvelope (ε*c/(ε*c+1)) (Real.pi/12) ∧
  ε*a/(ε*a+1) ≤ 1/4 ∧ ε*c/(ε*c+1) ≤ 1/4

theorem coneGood_near (a c : ℝ) {s₀ : HState} (hu : s₀.1 ≠ 0) (hv : s₀.2.2.1 ≠ 0)
    (hre : 0 < (star s₀.1 * s₀.2.2.1).re) (him : (star s₀.1 * s₀.2.2.1).im < 0)
    (hlt : -(star s₀.1 * s₀.2.2.1).im < Real.tan (Real.pi/24) * (star s₀.1 * s₀.2.2.1).re)
    (hLu : (star s₀.1 * s₀.2.1).im < 0) (hLv : 0 < (star s₀.2.2.1 * s₀.2.2.2).im) :
    ∃ ρ > (0:ℝ), ∀ ε : ℝ, |ε| < ρ → ∀ s : HState, dist s s₀ < ρ → coneGood a c ε s := by
  have hpi := Real.pi_pos
  have cu : ContinuousAt (fun p : ℝ × HState => p.2.1) (0, s₀) :=
    (by fun_prop : Continuous fun p : ℝ × HState => p.2.1).continuousAt
  have cdu : ContinuousAt (fun p : ℝ × HState => p.2.2.1) (0, s₀) :=
    (by fun_prop : Continuous fun p : ℝ × HState => p.2.2.1).continuousAt
  have cv : ContinuousAt (fun p : ℝ × HState => p.2.2.2.1) (0, s₀) :=
    (by fun_prop : Continuous fun p : ℝ × HState => p.2.2.2.1).continuousAt
  have cdv : ContinuousAt (fun p : ℝ × HState => p.2.2.2.2) (0, s₀) :=
    (by fun_prop : Continuous fun p : ℝ × HState => p.2.2.2.2).continuousAt
  have cna : ContinuousAt (fun p : ℝ × HState => p.1*a) (0, s₀) :=
    (by fun_prop : Continuous fun p : ℝ × HState => p.1*a).continuousAt
  have cnc : ContinuousAt (fun p : ℝ × HState => p.1*c) (0, s₀) :=
    (by fun_prop : Continuous fun p : ℝ × HState => p.1*c).continuousAt
  have cαa : ContinuousAt (fun p : ℝ × HState => p.1*a/(p.1*a+1)) (0, s₀) :=
    cna.div (cna.add continuousAt_const) (by simp)
  have cαc : ContinuousAt (fun p : ℝ × HState => p.1*c/(p.1*c+1)) (0, s₀) :=
    cnc.div (cnc.add continuousAt_const) (by simp)
  have hd : 0 < dot (components s₀.1) (components s₀.2.2.1) := by rw [dot_eq_re]; exact hre
  have hcr : cross (components s₀.1) (components s₀.2.2.1) < 0 := by rw [cross_eq_im]; exact him
  have hmag : ∀ N : ℝ, Real.arctan (-cross (components s₀.1) (components s₀.2.2.1) /
      (dot (components s₀.1) (components s₀.2.2.1) - 0 * N)) < angleEnvelope 0 (Real.pi/12) := by
    intro N
    apply arctan_lt_envelope_zero _ _ _ hd
    rw [dot_eq_re, cross_eq_im]; exact hlt
  have hcosθ : 0 < Real.cos (Real.pi/12) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hα0 : ∀ b : ℝ, (0:ℝ)*b/(0*b+1) = 0 := fun b => by simp
  have e1 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), separationAngle p.2.1 p.2.2.2.1 < Real.pi/3 := by
    have hc := ca_sep cu cv hu hv
    have h0 : separationAngle s₀.1 s₀.2.2.1 < Real.pi/3 :=
      separation_lt_of_cone _ _ hu hv hre him hlt
    exact hc.eventually_lt continuousAt_const h0
  have e2 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), cross (components p.2.1) (components p.2.2.2.1) < 0 :=
    (ca_cross cu cv).eventually_lt continuousAt_const hcr
  have e3 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), cross (components p.2.1) (components p.2.2.1) < 0 := by
    have h0 : cross (components s₀.1) (components s₀.2.1) < 0 := by rw [cross_eq_im]; exact hLu
    exact (ca_cross cu cdu).eventually_lt continuousAt_const h0
  have e4 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), 0 < cross (components p.2.2.2.1) (components p.2.2.2.2) := by
    have h0 : 0 < cross (components s₀.2.2.1) (components s₀.2.2.2) := by
      rw [cross_eq_im]; exact hLv
    exact continuousAt_const.eventually_lt (ca_cross cv cdv) h0
  have e5 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), jacobiMagnitude (p.1*a/(p.1*a+1)) p.2.1 p.2.2.2.1 <
      angleEnvelope (p.1*a/(p.1*a+1)) (Real.pi/12) := by
    have hj := ca_jac cu cv cαa (by
      show dot (components s₀.1) (components s₀.2.2.1) - (0:ℝ)*a/(0*a+1) * ‖s₀.1‖^2 ≠ 0
      rw [hα0, zero_mul, sub_zero]; exact hd.ne')
    have he := ca_env (Real.pi/12) cαa (by
      show Real.cos (Real.pi/12) - (0:ℝ)*a/(0*a+1) ≠ 0
      rw [hα0, sub_zero]; exact hcosθ.ne')
    refine hj.eventually_lt he ?_
    show jacobiMagnitude ((0:ℝ)*a/(0*a+1)) s₀.1 s₀.2.2.1 < angleEnvelope ((0:ℝ)*a/(0*a+1)) (Real.pi/12)
    rw [hα0]
    exact hmag _
  have e6 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), outerMag (p.1*c/(p.1*c+1)) p.2.1 p.2.2.2.1 <
      angleEnvelope (p.1*c/(p.1*c+1)) (Real.pi/12) := by
    have hj := ca_outer cu cv cαc (by
      show dot (components s₀.1) (components s₀.2.2.1) - (0:ℝ)*c/(0*c+1) * ‖s₀.2.2.1‖^2 ≠ 0
      rw [hα0, zero_mul, sub_zero]; exact hd.ne')
    have he := ca_env (Real.pi/12) cαc (by
      show Real.cos (Real.pi/12) - (0:ℝ)*c/(0*c+1) ≠ 0
      rw [hα0, sub_zero]; exact hcosθ.ne')
    refine hj.eventually_lt he ?_
    show outerMag ((0:ℝ)*c/(0*c+1)) s₀.1 s₀.2.2.1 < angleEnvelope ((0:ℝ)*c/(0*c+1)) (Real.pi/12)
    rw [hα0]
    exact hmag _
  have e7 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), p.1*a/(p.1*a+1) < 1/4 :=
    cαa.eventually_lt continuousAt_const (by show (0:ℝ)*a/(0*a+1) < 1/4; rw [hα0]; norm_num)
  have e8 : ∀ᶠ p in 𝓝 ((0:ℝ), s₀), p.1*c/(p.1*c+1) < 1/4 :=
    cαc.eventually_lt continuousAt_const (by show (0:ℝ)*c/(0*c+1) < 1/4; rw [hα0]; norm_num)
  have hall := (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and e8)))))))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨ρ, hρ, fun ε hε s hs => ?_⟩
  have hdist : dist ((ε, s) : ℝ × HState) (0, s₀) < ρ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq, sub_zero]; exact hε, hs⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hball hdist
  exact ⟨k1, k2, k3, k4, k5.le, k6.le, k7.le, k8.le⟩

/-! ### The rescaled orbit as a heliocentric solution -/

/-- Relative state (with respect to body 1) of the rescaled trajectory. -/
def bmS {m : Mass} (o : Orbit m) (t₀ x y s : ℝ) : HState :=
  (bmq o t₀ x y s 0 - bmq o t₀ x y s 1, bmv o t₀ x y s 0 - bmv o t₀ x y s 1,
   bmq o t₀ x y s 2 - bmq o t₀ x y s 1, bmv o t₀ x y s 2 - bmv o t₀ x y s 1)

theorem bmS_hasDerivAt {a c ε : ℝ} (o : Orbit (dominantMass a c ε)) (t₀ : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) {s : ℝ} (hs : t₀ + s / bmKapLam x y ∈ o.domain) :
    HasDerivAt (bmS o t₀ x y) (helioField a c ε (bmS o t₀ x y s)) s := by
  have n0 := bm_newton o t₀ x y hx hy s hs 0
  have n1 := bm_newton o t₀ x y hx hy s hs 1
  have n2 := bm_newton o t₀ x y hx hy s hs 2
  have key : HasDerivAt (bmS o t₀ x y)
      (bmv o t₀ x y s 0 - bmv o t₀ x y s 1,
        force (dominantMass a c ε) (bmq o t₀ x y s) 0 -
          force (dominantMass a c ε) (bmq o t₀ x y s) 1,
        bmv o t₀ x y s 2 - bmv o t₀ x y s 1,
        force (dominantMass a c ε) (bmq o t₀ x y s) 2 -
          force (dominantMass a c ε) (bmq o t₀ x y s) 1) s :=
    (n0.1.sub n1.1).prodMk ((n0.2.sub n1.2).prodMk ((n2.1.sub n1.1).prodMk (n2.2.sub n1.2)))
  have hf := force_rel_dominant a c ε (bmq o t₀ x y s)
  have hf1 := congrArg Prod.fst hf
  have hf2 := congrArg Prod.snd hf
  refine key.congr_deriv ?_
  simp only [bmS, helioField] at *
  rw [hf1, hf2]

theorem bmS_free {m : Mass} (o : Orbit m) (t₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {s : ℝ}
    (hs : t₀ + s / bmKapLam x y ∈ o.domain) : HelioFree (bmS o t₀ x y s) := by
  have inj := bm_collisionFree o t₀ x y hx hy s hs
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : bmq o t₀ x y s 0 = bmq o t₀ x y s 1 := sub_eq_zero.1 h
    exact absurd (inj this) (by decide)
  · intro h
    have : bmq o t₀ x y s 2 = bmq o t₀ x y s 1 := sub_eq_zero.1 h
    exact absurd (inj this) (by decide)
  · intro h
    have : bmq o t₀ x y s 2 = bmq o t₀ x y s 0 := sub_left_inj.1 h
    exact absurd (inj this) (by decide)

theorem bmS_zero_ccW {m : Mass} (o : Orbit m) {t₀ x y : ℝ}
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hx : 0 < x) (hy : 0 < y) : ccW (bmS o t₀ x y 0) = 0 := by
  unfold ccW bmS
  simp only
  rw [bmq_zero_diff0 o hx hy h0, bmq_zero_diff2 o h2]
  simp [Complex.mul_im]

theorem bmS_ccW_eq_area {m : Mass} (o : Orbit m) (t₀ x y s : ℝ) :
    ccW (bmS o t₀ x y s) = -area (bmq o t₀ x y s) := by
  rw [area_eq_neg_cross, neg_neg, cross_eq_im]
  rfl

theorem outerMag_smul {c : ℝ} (hc : 0 < c) (α : ℝ) (u v : ℂ) :
    outerMag α (c • u) (c • v) = outerMag α u v := by
  unfold outerMag
  rw [cross_smul, dot_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  congr 1
  have hc2 : c*c ≠ 0 := by positivity
  by_cases h : dot (components u) (components v)-α*‖v‖^2 = 0
  · have h' : c*c*dot (components u) (components v)-α*(c*‖v‖)^2 = 0 := by
      calc c*c*dot (components u) (components v)-α*(c*‖v‖)^2
          = c*c*(dot (components u) (components v)-α*‖v‖^2) := by ring
        _ = 0 := by rw [h,mul_zero]
    rw [h,h',div_zero,div_zero]
  · have h' : c*c*dot (components u) (components v)-α*(c*‖v‖)^2 =
        c*c*(dot (components u) (components v)-α*‖v‖^2) := by ring
    rw [h',neg_div,neg_div,mul_div_mul_left _ _ hc2]

/-- A rescaled cone state excludes a body-1-middle endpoint of the orbit. -/
theorem cone_exclusion_scaled {a c ε : ℝ} (o : Orbit (dominantMass a c ε))
    (hm : PositiveMass (dominantMass a c ε))
    (ha4 : ε*a/(ε*a+1) ≤ 1/4) (hc4 : ε*c/(ε*c+1) ≤ 1/4)
    {s t₂ l k : ℝ} (hl : 0 < l) (hk : 0 < k) (hst : s < t₂) (hdom : Icc s t₂ ⊆ o.domain)
    (harea : ∀ t ∈ Ico s t₂, area (o.q t) ≠ 0)
    (hgood : coneGood a c ε (l • (o.q s 0 - o.q s 1), (l/k) • (o.v s 0 - o.v s 1),
      l • (o.q s 2 - o.q s 1), (l/k) • (o.v s 2 - o.v s 1))) :
    ¬ Middle (o.q t₂) 1 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, -, -⟩ := hgood
  have hlk : 0 < l/k := div_pos hl hk
  simp only at k1 k2 k3 k4 k5 k6
  rw [separationAngle_smul hl] at k1
  rw [cross_smul] at k2 k3 k4
  rw [jacobiMagnitude_smul hl] at k5
  rw [outerMag_smul hl] at k6
  have k2' := neg_of_mul_neg_right k2 (mul_pos hl hl).le
  have k3' := neg_of_mul_neg_right k3 (mul_pos hl hlk).le
  have k4' : 0 < cross (components (o.q s 2 - o.q s 1)) (components (o.v s 2 - o.v s 1)) := by
    have := mul_pos hl hlk
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith
  have hcr := o.cross_neg_of_area_ne hdom harea k2'
  rcases le_total ‖o.q s 0 - o.q s 1‖ ‖o.q s 2 - o.q s 1‖ with hn | hn
  · exact o.cone_excludes_middle_endpoint hm ha4 hc4 hst hdom hcr NearestSide.A hn
      ⟨k1, k3', k5⟩
  · exact o.cone_excludes_middle_endpoint hm ha4 hc4 hst hdom hcr NearestSide.C hn
      ⟨k1, k4', k6⟩

/-- **Comparable cone orbit.** A rescaled B-wing orbit of the dominant-mass problem whose
launch is close to a reference with nonzero transverse velocities and a good energy condition
does not exist for small `ε`. -/
theorem comparable_cone_orbit (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (x₀ y₀ A B p : ℝ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hp : 0 < p)
    (hgood : ‖(A : ℂ) + p * Complex.I‖^2/2 - 1/x₀ < 0 ∨
             ‖(B : ℂ) + (a*x₀/(c*y₀)) * p * Complex.I‖^2/2 - 1/y₀ < 0 ∨
             (‖(A : ℂ) + p * Complex.I‖^2/2 - 1/x₀ = 0 ∧ 0 ≤ A) ∨
             (‖(B : ℂ) + (a*x₀/(c*y₀)) * p * Complex.I‖^2/2 - 1/y₀ = 0 ∧ B ≤ 0)) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-(x₀ : ℂ), (A : ℂ) + p * Complex.I, (y₀ : ℂ),
          (B : ℂ) + (a*x₀/(c*y₀)) * p * Complex.I) < δ →
      False := by
  obtain ⟨σ₀, hσdef⟩ : ∃ σ₀ : ℝ, σ₀ = a*x₀/(c*y₀) := ⟨_, rfl⟩
  have hσ : 0 < σ₀ := by rw [hσdef]; positivity
  obtain ⟨γ, hγ0, hγd, T, hT, η, hη, hfree, hneg, hre, hlt⟩ :=
    kepler_pair_cone_entry a c x₀ y₀ A B p σ₀ hx₀ hy₀ hp hσ
      (by rw [hσdef]; push_cast; exact hgood)
  have hγ0' : γ 0 = (-(x₀ : ℂ), (A : ℂ) + p * Complex.I, (y₀ : ℂ),
      (B : ℂ) + (a*x₀/(c*y₀)) * p * Complex.I) := by
    rw [hγ0, hσdef]; push_cast; rfl
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
  have hTmem : T ∈ Ioo (-η) (T+η) := ⟨by linarith, by linarith⟩
  have hLu0 : (star (γ 0).1 * (γ 0).2.1).im = -(x₀*p) := by
    rw [hγ0]; simp [Complex.mul_im]
  have hLv0 : (star (γ 0).2.2.1 * (γ 0).2.2.2).im = y₀*(σ₀*p) := by
    rw [hγ0]; simp [Complex.mul_im]
  have hLuT : (star (γ T).1 * (γ T).2.1).im < 0 := by
    rw [(kepler_angular_const a c hγd T).1, hLu0]
    have := mul_pos hx₀ hp; linarith
  have hLvT : 0 < (star (γ T).2.2.1 * (γ T).2.2.2).im := by
    rw [(kepler_angular_const a c hγd T).2, hLv0]
    exact mul_pos hy₀ (mul_pos hσ hp)
  obtain ⟨ρ₁, hρ₁, hcone⟩ := coneGood_near a c (hfree T hTmem).1 (hfree T hTmem).2.1 hre
    (hneg T ⟨hT, le_rfl⟩) hlt hLuT hLvT
  have hR0 : ccR (γ 0) < 0 := by
    have : ccR (γ 0) = -(p*y₀) - x₀*(σ₀*p) := by
      unfold ccR; rw [hγ0]; simp [Complex.mul_im]; ring
    rw [this]
    have h1 := mul_pos hp hy₀
    have h2 := mul_pos hx₀ (mul_pos hσ hp)
    linarith
  obtain ⟨r, hr, hnosyz⟩ := no_syzygy_near a c hγc hT (fun t ht => hneg t ht) hR0
  obtain ⟨δ₀, hδ₀, hcomp⟩ := helio_comparison a c hT hη γ
    (fun t ht => ⟨hγd t, hfree t ht⟩) (ρ := min ρ₁ r) (lt_min hρ₁ hr)
  refine ⟨min δ₀ ρ₁, lt_min hδ₀ hρ₁, ?_⟩
  intro ε hε0 hεδ o t₀ t₂ x y hx hy h0 h2 hB hdist
  have hεδ₀ : |ε| < δ₀ := by
    rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ (min_le_left _ _)
  have hερ : |ε| < ρ₁ := by
    rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ (min_le_right _ _)
  have hdist0 : dist (bmS o t₀ x y 0) (γ 0) < δ₀ := by
    rw [hγ0']; exact lt_of_lt_of_le hdist (min_le_left _ _)
  obtain ⟨ζ, hζ0, hζd, -, hζp, huniq⟩ := hcomp ε hεδ₀ (bmS o t₀ x y 0) hdist0
  obtain ⟨ht, hdom, -, -, -, harea, hzero, hmid⟩ := hB
  have hk := bmKapLam_pos hx hy
  have hl := bmLam_pos hx hy
  have hs₂ : 0 < (t₂-t₀)*bmKapLam x y := mul_pos (by linarith) hk
  have hmem : ∀ s ∈ Icc 0 ((t₂-t₀)*bmKapLam x y), t₀ + s/bmKapLam x y ∈ o.domain := by
    intro s hs
    apply hdom
    constructor
    · have := div_nonneg hs.1 hk.le
      linarith
    · have h := div_le_div_of_nonneg_right hs.2 hk.le
      rw [mul_div_assoc, div_self hk.ne', mul_one] at h
      linarith
  have hW0 : ccW (ζ 0) = 0 := by rw [hζ0]; exact bmS_zero_ccW o h0 h2 hx hy
  have hnosy : ∀ t ∈ Ioc 0 T, ccW (ζ t) < 0 :=
    hnosyz ε ζ hζd hW0 (fun t ht => lt_of_lt_of_le (hζp t ht) (min_le_right _ _))
  have hTs₂ : T < (t₂-t₀)*bmKapLam x y := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have heq := huniq _ hs₂ hcon (bmS o t₀ x y) rfl
      (fun s hs => bmS_hasDerivAt o t₀ hx hy (hmem s hs))
      (fun s hs => bmS_free o t₀ hx hy (hmem s hs))
    have h1 : bmS o t₀ x y ((t₂-t₀)*bmKapLam x y) = ζ ((t₂-t₀)*bmKapLam x y) :=
      heq ⟨hs₂.le, le_rfl⟩
    have h3 := hnosy _ ⟨hs₂, hcon⟩
    rw [← h1, bmS_ccW_eq_area, bm_area, bm_time_inv hx hy, hzero] at h3
    simp at h3
  have heqT := huniq T hT le_rfl (bmS o t₀ x y) rfl
    (fun s hs => bmS_hasDerivAt o t₀ hx hy (hmem s ⟨hs.1, hs.2.trans hTs₂.le⟩))
    (fun s hs => bmS_free o t₀ hx hy (hmem s ⟨hs.1, hs.2.trans hTs₂.le⟩))
  have hST : bmS o t₀ x y T = ζ T := heqT ⟨hT.le, le_rfl⟩
  have hgoodT : coneGood a c ε (ζ T) :=
    hcone ε hερ (ζ T) (lt_of_lt_of_le (hζp T ⟨hT.le, le_rfl⟩) (min_le_left _ _))
  rw [← hST] at hgoodT
  have ha4 := hgoodT.2.2.2.2.2.2.1
  have hc4 := hgoodT.2.2.2.2.2.2.2
  have hTk : 0 < T / bmKapLam x y := div_pos hT hk
  have hlt' : t₀ + T / bmKapLam x y < t₂ := by
    have h := div_lt_div_of_pos_right hTs₂ hk
    rw [mul_div_assoc, div_self hk.ne', mul_one] at h
    linarith
  have hS : bmS o t₀ x y T = (bmLam x y • (o.q (t₀ + T / bmKapLam x y) 0 -
        o.q (t₀ + T / bmKapLam x y) 1),
      (bmLam x y / bmKapLam x y) • (o.v (t₀ + T / bmKapLam x y) 0 -
        o.v (t₀ + T / bmKapLam x y) 1),
      bmLam x y • (o.q (t₀ + T / bmKapLam x y) 2 - o.q (t₀ + T / bmKapLam x y) 1),
      (bmLam x y / bmKapLam x y) • (o.v (t₀ + T / bmKapLam x y) 2 -
        o.v (t₀ + T / bmKapLam x y) 1)) := by
    simp only [bmS, bmq, bmv, Pi.smul_apply, smul_sub]
  rw [hS] at hgoodT
  exact cone_exclusion_scaled o (dominantMass_positive a c ε ha hc hε0) ha4 hc4 hl hk hlt'
    (fun t ht => hdom ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => harea t ⟨by linarith [ht.1], ht.2⟩) hgoodT hmid

end ACS4
