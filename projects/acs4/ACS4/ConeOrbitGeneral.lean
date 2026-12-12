import ACS4.ComparableConeOrbit
import ACS4.KeplerPairEntryGeneral

/-!
# Cone orbits from an arbitrary start, rotation and rescaling
-/

noncomputable section
namespace ACS4
open Filter Topology Set

/-! ### No syzygy near a reference, general start -/

theorem no_syzygy_near_neg {γ : ℝ → HState} (hγc : Continuous γ) {T : ℝ}
    (hneg : ∀ t ∈ Icc (0:ℝ) T, ccW (γ t) < 0) :
    ∃ r > (0:ℝ), ∀ ζ : ℝ → HState,
      (∀ t ∈ Icc (0:ℝ) T, dist (ζ t) (γ t) < r) → ∀ t ∈ Icc (0:ℝ) T, ccW (ζ t) < 0 := by
  have hK : IsCompact (γ '' Icc (0:ℝ) T) := isCompact_Icc.image hγc
  have hU : IsOpen {s : HState | ccW s < 0} := isOpen_Iio.preimage continuous_ccW
  obtain ⟨δ, hδ, hs⟩ := hK.exists_cthickening_subset_open hU (by
    rintro _ ⟨t, ht, rfl⟩; exact hneg t ht)
  refine ⟨δ, hδ, fun ζ hd t ht => ?_⟩
  exact hs (Metric.mem_cthickening_of_dist_le (ζ t) (γ t) δ _ (mem_image_of_mem γ ht)
    (hd t ht).le)

/-- Like `no_syzygy_near`, with the start only required to satisfy `ccW ≤ 0`. -/
theorem no_syzygy_near_le (a c : ℝ) {γ : ℝ → HState} (hγc : Continuous γ) {T : ℝ} (hT : 0 < T)
    (hneg : ∀ t ∈ Ioc 0 T, ccW (γ t) < 0) (hR0 : ccR (γ 0) < 0) :
    ∃ r > (0:ℝ), ∀ (ε : ℝ) (ζ : ℝ → HState),
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (helioField a c ε (ζ t)) t) → ccW (ζ 0) ≤ 0 →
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
    exact lt_of_lt_of_le this hζ0
  · have hmem := Metric.mem_cthickening_of_dist_le (ζ t) (γ t) δ₂ (γ '' Icc η' T)
      (mem_image_of_mem γ ⟨h.le, ht.2⟩) ((hd t ⟨ht.1.le, ht.2⟩).le.trans (min_le_right _ _))
    exact hs₂ hmem

/-- Start condition: either strictly before the syzygy, or at it with negative rate. -/
theorem no_syzygy_near_start (a c : ℝ) {γ : ℝ → HState} (hγc : Continuous γ) {T : ℝ}
    (hT : 0 < T) (hneg : ∀ t ∈ Ioc 0 T, ccW (γ t) < 0)
    (hstart : ccW (γ 0) < 0 ∨ ccR (γ 0) < 0) :
    ∃ r > (0:ℝ), ∀ (ε : ℝ) (ζ : ℝ → HState),
      (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (helioField a c ε (ζ t)) t) → ccW (ζ 0) ≤ 0 →
      (∀ t ∈ Icc (0:ℝ) T, dist (ζ t) (γ t) < r) → ∀ t ∈ Ioc 0 T, ccW (ζ t) < 0 := by
  rcases hstart with h | h
  · obtain ⟨r, hr, hn⟩ := no_syzygy_near_neg hγc (T := T) (fun t ht => by
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]; exact h
      · exact hneg t ⟨h0, ht.2⟩)
    exact ⟨r, hr, fun ε ζ _ _ hd t ht => hn ζ hd t ⟨ht.1.le, ht.2⟩⟩
  · exact no_syzygy_near_le a c hγc hT hneg h

/-- At an opposite-ray start the syzygy rate is negative. -/
theorem ccR_neg_of_opposite (u du v dv : ℂ) (hu : u ≠ 0)
    (hw0 : (star u * v).im = 0) (hwr : (star u * v).re < 0)
    (hℓu : (star u * du).im < 0) (hℓv : 0 < (star v * dv).im) :
    ccR (u, du, v, dv) < 0 := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  obtain ⟨e, f⟩ := du
  obtain ⟨g, h⟩ := dv
  simp only [ccR, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at *
  have hn : 0 < a^2 + b^2 := by
    rcases (show a ≠ 0 ∨ b ≠ 0 by
      by_contra hcon
      have := not_or.1 hcon
      exact hu (Complex.ext (by simpa using this.1) (by simpa using this.2))) with h | h
    · positivity
    · positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = -(a*c + b*d)/(a^2+b^2) := ⟨_, rfl⟩
  have hkn : k * (a^2+b^2) = -(a*c + b*d) := by
    rw [hk]; exact div_mul_cancel₀ _ hn.ne'
  have hkpos : 0 < k := by
    rw [hk]; apply div_pos _ hn; nlinarith
  have hc : c = -k*a := by
    apply mul_right_cancel₀ hn.ne'
    linear_combination (-b)*hw0 + a*hkn
  have hd : d = -k*b := by
    apply mul_right_cancel₀ hn.ne'
    linear_combination a*hw0 + b*hkn
  clear hk hkn
  subst hc hd
  have h1 : (-k*a) * h - (-k*b) * g = -k * (a*h - b*g) := by ring
  have h2 : a*h - b*g < 0 := by
    by_contra hcon
    have := not_lt.1 hcon
    nlinarith
  have h3 : e*(-k*b) - f*(-k*a) = k * (a*f - b*e) := by ring
  nlinarith

/-! ### Rescaled relative state -/

theorem kern_smul {l : ℝ} (hl : 0 < l) (w : ℂ) : kern (l • w) = (l^2)⁻¹ • kern w := by
  unfold kern
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl, smul_smul, smul_smul, mul_pow, mul_inv]
  congr 1
  field_simp

/-- Rescaled relative state of an orbit at time `s`. -/
def relScaled {m : Mass} (o : Orbit m) (s l : ℝ) : HState :=
  (l • (relState o s).1, (l / simKappa l) • (relState o s).2.1,
   l • (relState o s).2.2.1, (l / simKappa l) • (relState o s).2.2.2)

/-- Rescaled rotated relative state. -/
def relRS {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) : HState :=
  (l • (ω * (relState o s).1), (l / simKappa l) • (ω * (relState o s).2.1),
   l • (ω * (relState o s).2.2.1), (l / simKappa l) • (ω * (relState o s).2.2.2))

theorem relRS_eq {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) (hω : ‖ω‖ = 1) :
    relRS o s l ω = relScaled (o.rotate ω hω) s l := by
  simp only [relRS, relScaled, relState, Orbit.rotate, mul_sub]

theorem relScaled_hasDerivAt {a c ε : ℝ} (o : Orbit (dominantMass a c ε)) {l : ℝ} (hl : 0 < l)
    (s : ℝ) {τ : ℝ} (hτ : s + τ / simKappa l ∈ o.domain) :
    HasDerivAt (fun τ => relScaled o (s + τ / simKappa l) l)
      (helioField a c ε (relScaled o (s + τ / simKappa l) l)) τ := by
  have hk := simKappa_pos hl
  have hh : HasDerivAt (fun τ : ℝ => s + τ / simKappa l) (1 / simKappa l) τ := by
    simpa using ((hasDerivAt_id τ).div_const (simKappa l)).const_add s
  have hY0 := HasDerivAt.scomp (g₁ := relState o) (h := fun τ : ℝ => s + τ / simKappa l) τ
    (relState_hasDerivAt o hτ) hh
  have hY : HasDerivAt (fun τ => relState o (s + τ / simKappa l))
      ((1 / simKappa l) • helioField a c ε (relState o (s + τ / simKappa l))) τ := hY0
  have h1 := (hasDerivAt_comp_fst₁ hY).const_smul l
  have h2 := (hasDerivAt_comp_fst₁ (hasDerivAt_comp_snd₁ hY)).const_smul (l / simKappa l)
  have h3 := (hasDerivAt_comp_fst₁ (hasDerivAt_comp_snd₁ (hasDerivAt_comp_snd₁ hY))).const_smul l
  have h4 := (hasDerivAt_comp_snd₁ (hasDerivAt_comp_snd₁ (hasDerivAt_comp_snd₁ hY))).const_smul
    (l / simKappa l)
  refine (h1.prodMk (h2.prodMk (h3.prodMk h4))).congr_deriv ?_
  have hcoef : l / simKappa l * (simKappa l)⁻¹ = (l^2)⁻¹ := by
    have h2 := simKappa_sq hl
    field_simp
    nlinarith
  have e : ∀ X : ℝ, l / simKappa l * ((simKappa l)⁻¹ * X) = X * (l^2)⁻¹ := fun X => by
    rw [← mul_assoc, hcoef]; ring
  simp only [helioField, relScaled, Prod.smul_fst, Prod.smul_snd, kern_smul hl, ← smul_sub,
    smul_add, smul_smul, one_div, e]
  simp only [div_eq_mul_inv]

theorem ccW_relScaled {m : Mass} (o : Orbit m) (s l : ℝ) :
    ccW (relScaled o s l) = -(l^2 * area (o.q s)) := by
  unfold ccW relScaled
  simp only
  rw [← cross_eq_im, cross_smul, area_eq_neg_cross]
  simp only [relState]
  ring

theorem ccW_relState {m : Mass} (o : Orbit m) (s : ℝ) :
    ccW (relState o s) = -area (o.q s) := by
  unfold ccW
  rw [← cross_eq_im, area_eq_neg_cross]
  simp [relState]

theorem relScaled_free {a c ε : ℝ} (o : Orbit (dominantMass a c ε)) {l : ℝ} (hl : 0 < l) {s : ℝ}
    (hs : s ∈ o.domain) : HelioFree (relScaled o s l) := by
  obtain ⟨h1, h2, h3⟩ := relState_free o hs
  refine ⟨smul_ne_zero hl.ne' h1, smul_ne_zero hl.ne' h2, fun h => h3 ?_⟩
  exact smul_right_injective ℂ hl.ne' h

/-- Core statement for an unrotated orbit. -/
theorem cone_orbit_core (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (u₀ du₀ v₀ dv₀ : ℂ)
    (hu : u₀ ≠ 0) (hv : v₀ ≠ 0)
    (hℓu : (star u₀ * du₀).im < 0) (hℓv : 0 < (star v₀ * dv₀).im)
    (hgood : ‖du₀‖^2/2 - 1/‖u₀‖ < 0 ∨ ‖dv₀‖^2/2 - 1/‖v₀‖ < 0 ∨
      (‖du₀‖^2/2 - 1/‖u₀‖ = 0 ∧ (star u₀ * du₀).re ≤ 0) ∨
      (‖dv₀‖^2/2 - 1/‖v₀‖ = 0 ∧ (star v₀ * dv₀).re ≤ 0))
    (hw : (star u₀ * v₀).im ≤ 0) (hwr : (star u₀ * v₀).re < 0) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (s t₂ l : ℝ), 0 < l → s < t₂ →
      Icc s t₂ ⊆ o.domain → (∀ t ∈ Ioo s t₂, area (o.q t) ≠ 0) → area (o.q t₂) = 0 →
      ccW (relState o s) ≤ 0 →
      dist (relScaled o s l) (u₀, du₀, v₀, dv₀) < δ → ¬ Middle (o.q t₂) 1 := by
  obtain ⟨γ, hγ0, hγd, T, hT, η, hη, hfree, hneg, hre, hlt⟩ :=
    kepler_pair_cone_entry_general_good a c u₀ du₀ v₀ dv₀ hu hv hℓu hℓv hgood hw hwr
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
  have hTmem : T ∈ Ioo (-η) (T+η) := ⟨by linarith, by linarith⟩
  have hLuT : (star (γ T).1 * (γ T).2.1).im < 0 := by
    rw [(kepler_angular_const a c hγd T).1, hγ0]; exact hℓu
  have hLvT : 0 < (star (γ T).2.2.1 * (γ T).2.2.2).im := by
    rw [(kepler_angular_const a c hγd T).2, hγ0]; exact hℓv
  obtain ⟨ρ₁, hρ₁, hcone⟩ := coneGood_near a c (hfree T hTmem).1 (hfree T hTmem).2.1 hre
    (hneg T ⟨hT, le_rfl⟩) hlt hLuT hLvT
  have hstart : ccW (γ 0) < 0 ∨ ccR (γ 0) < 0 := by
    have h0 : ccW (γ 0) = (star u₀ * v₀).im := by rw [hγ0]; rfl
    rcases hw.lt_or_eq with h | h
    · exact Or.inl (by rw [h0]; exact h)
    · right
      rw [hγ0]
      exact ccR_neg_of_opposite u₀ du₀ v₀ dv₀ hu h hwr hℓu hℓv
  obtain ⟨r, hr, hnosyz⟩ := no_syzygy_near_start a c hγc hT (fun t ht => hneg t ht) hstart
  obtain ⟨δ₀, hδ₀, hcomp⟩ := helio_comparison a c hT hη γ
    (fun t ht => ⟨hγd t, hfree t ht⟩) (ρ := min ρ₁ r) (lt_min hρ₁ hr)
  refine ⟨min δ₀ ρ₁, lt_min hδ₀ hρ₁, ?_⟩
  intro ε hε0 hεδ o s t₂ l hl hst hdom harea hzero hW hdist
  have hεδ₀ : |ε| < δ₀ := by
    rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ (min_le_left _ _)
  have hερ : |ε| < ρ₁ := by
    rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ (min_le_right _ _)
  have hdist0 : dist (relScaled o s l) (γ 0) < δ₀ := by
    rw [hγ0]; exact lt_of_lt_of_le hdist (min_le_left _ _)
  obtain ⟨ζ, hζ0, hζd, -, hζp, huniq⟩ := hcomp ε hεδ₀ (relScaled o s l) hdist0
  have hk := simKappa_pos hl
  have hs₂ : 0 < (t₂-s)*simKappa l := mul_pos (by linarith) hk
  have hmem : ∀ τ ∈ Icc 0 ((t₂-s)*simKappa l), s + τ/simKappa l ∈ o.domain := by
    intro τ hτ
    apply hdom
    constructor
    · have := div_nonneg hτ.1 hk.le
      linarith
    · have h := div_le_div_of_nonneg_right hτ.2 hk.le
      rw [mul_div_assoc, div_self hk.ne', mul_one] at h
      linarith
  have hZ0 : relScaled o (s + 0/simKappa l) l = relScaled o s l := by simp
  have harea0 : 0 ≤ area (o.q s) := by
    have := ccW_relState o s
    linarith
  have hW0 : ccW (ζ 0) ≤ 0 := by
    rw [hζ0, ccW_relScaled]
    have := mul_nonneg (sq_nonneg l) harea0
    linarith
  have hnosy : ∀ t ∈ Ioc 0 T, ccW (ζ t) < 0 :=
    hnosyz ε ζ hζd hW0 (fun t ht => lt_of_lt_of_le (hζp t ht) (min_le_right _ _))
  have hTs₂ : T < (t₂-s)*simKappa l := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have heq := huniq _ hs₂ hcon (fun τ => relScaled o (s + τ/simKappa l) l) hZ0
      (fun τ hτ => relScaled_hasDerivAt o hl s (hmem τ hτ))
      (fun τ hτ => relScaled_free o hl (hmem τ hτ))
    have h1 : relScaled o (s + ((t₂-s)*simKappa l)/simKappa l) l = ζ ((t₂-s)*simKappa l) :=
      heq ⟨hs₂.le, le_rfl⟩
    have h3 := hnosy _ ⟨hs₂, hcon⟩
    have h4 : s + ((t₂-s)*simKappa l)/simKappa l = t₂ := by field_simp; ring
    rw [← h1, ccW_relScaled, h4, hzero] at h3
    simp at h3
  have heqT := huniq T hT le_rfl (fun τ => relScaled o (s + τ/simKappa l) l)
    hZ0
    (fun τ hτ => relScaled_hasDerivAt o hl s (hmem τ ⟨hτ.1, hτ.2.trans hTs₂.le⟩))
    (fun τ hτ => relScaled_free o hl (hmem τ ⟨hτ.1, hτ.2.trans hTs₂.le⟩))
  have hST : relScaled o (s + T/simKappa l) l = ζ T := heqT ⟨hT.le, le_rfl⟩
  have hgoodT : coneGood a c ε (ζ T) :=
    hcone ε hερ (ζ T) (lt_of_lt_of_le (hζp T ⟨hT.le, le_rfl⟩) (min_le_left _ _))
  rw [← hST] at hgoodT
  have ha4 := hgoodT.2.2.2.2.2.2.1
  have hc4 := hgoodT.2.2.2.2.2.2.2
  have hTk : 0 < T / simKappa l := div_pos hT hk
  have hlt' : s + T / simKappa l < t₂ := by
    have h := div_lt_div_of_pos_right hTs₂ hk
    rw [mul_div_assoc, div_self hk.ne', mul_one] at h
    linarith
  intro hmid
  exact cone_exclusion_scaled o (dominantMass_positive a c ε ha hc hε0) ha4 hc4 hl hk hlt'
    (fun t ht => hdom ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => harea t ⟨by linarith [ht.1], ht.2⟩) hgoodT hmid

theorem cone_orbit_general (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (u₀ du₀ v₀ dv₀ : ℂ)
    (hu : u₀ ≠ 0) (hv : v₀ ≠ 0)
    (hℓu : (star u₀ * du₀).im < 0) (hℓv : 0 < (star v₀ * dv₀).im)
    (hgood : ‖du₀‖^2/2 - 1/‖u₀‖ < 0 ∨ ‖dv₀‖^2/2 - 1/‖v₀‖ < 0 ∨
      (‖du₀‖^2/2 - 1/‖u₀‖ = 0 ∧ (star u₀ * du₀).re ≤ 0) ∨
      (‖dv₀‖^2/2 - 1/‖v₀‖ = 0 ∧ (star v₀ * dv₀).re ≤ 0))
    (hw : (star u₀ * v₀).im ≤ 0) (hwr : (star u₀ * v₀).re < 0) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (s t₂ l : ℝ) (ω : ℂ), 0 < l → ‖ω‖ = 1 → s < t₂ →
      Set.Icc s t₂ ⊆ o.domain → (∀ t ∈ Set.Ioo s t₂, area (o.q t) ≠ 0) → area (o.q t₂) = 0 →
      (star (relState o s).1 * (relState o s).2.2.1).im ≤ 0 →
      dist (relRS o s l ω) (u₀, du₀, v₀, dv₀) < δ → ¬ Middle (o.q t₂) 1 := by
  obtain ⟨δ, hδ, hcore⟩ := cone_orbit_core a c ha hc u₀ du₀ v₀ dv₀ hu hv hℓu hℓv hgood hw hwr
  refine ⟨δ, hδ, fun ε hε0 hεδ o s t₂ l ω hl hω hst hdom harea hzero hW hdist => ?_⟩
  have hω0 : ω ≠ 0 := by intro h; rw [h] at hω; simp at hω
  rw [relRS_eq o s l ω hω] at hdist
  have hmid := hcore ε hε0 hεδ (o.rotate ω hω) s t₂ l hl hst hdom
    (fun t ht => by
      have := harea t ht
      show area (fun i => ω * o.q t i) ≠ 0
      rwa [area_rotate ω hω])
    (by show area (fun i => ω * o.q t₂ i) = 0
        rw [area_rotate ω hω]; exact hzero)
    (by
      have h1 := ccW_relState (o.rotate ω hω) s
      have h2 := ccW_relState o s
      have h3 : area ((o.rotate ω hω).q s) = area (o.q s) := area_rotate ω hω _
      have : ccW (relState o s) ≤ 0 := hW
      linarith)
    hdist
  intro hM
  exact hmid ((middle_rotate_iff ω hω0 (o.q t₂) 1).2 hM)

end ACS4
