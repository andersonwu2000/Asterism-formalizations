import ACS4.KeplerPairEntry

noncomputable section
namespace ACS4
open Filter Topology Set

/-- General start: `conj u₀ * v₀` in the closed lower-left quadrant (re < 0, im ≤ 0),
opposite senses, and at least one leg elliptic or parabolic-inbound. -/
theorem kepler_pair_cone_entry_general_good (a c : ℝ) (u₀ du₀ v₀ dv₀ : ℂ)
    (hu : u₀ ≠ 0) (hv : v₀ ≠ 0)
    (hℓu : (star u₀ * du₀).im < 0) (hℓv : 0 < (star v₀ * dv₀).im)
    (hgood : ‖du₀‖^2/2 - 1/‖u₀‖ < 0 ∨ ‖dv₀‖^2/2 - 1/‖v₀‖ < 0 ∨
      (‖du₀‖^2/2 - 1/‖u₀‖ = 0 ∧ (star u₀ * du₀).re ≤ 0) ∨
      (‖dv₀‖^2/2 - 1/‖v₀‖ = 0 ∧ (star v₀ * dv₀).re ≤ 0))
    (hw : (star u₀ * v₀).im ≤ 0) (hwr : (star u₀ * v₀).re < 0) :
    ∃ γ : ℝ → HState, γ 0 = (u₀, du₀, v₀, dv₀) ∧
      (∀ t, HasDerivAt γ (helioField a c 0 (γ t)) t) ∧
      ∃ T > (0 : ℝ), ∃ η > (0 : ℝ),
        (∀ t ∈ Set.Ioo (-η) (T+η), HelioFree (γ t)) ∧
        (∀ t ∈ Set.Ioc 0 T, (star (γ t).1 * (γ t).2.2.1).im < 0) ∧
        0 < (star (γ T).1 * (γ T).2.2.1).re ∧
        -(star (γ T).1 * (γ T).2.2.1).im <
          Real.tan (Real.pi/24) * (star (γ T).1 * (γ T).2.2.1).re := by
  obtain ⟨u, u', Gu, hu0, hu0', hGu0, hu', hreachu⟩ := kpe_body _ _ hu hℓu.ne
  obtain ⟨v, v', Gv, hv0, hv0', hGv0, hv', hreachv⟩ := kpe_body _ _ hv hℓv.ne'
  have hGu : ∀ t, HasDerivAt Gu (-(star u₀ * du₀).im / ‖u t‖^2) t := fun t => by
    have := (hu' t).2.2.2.2
    rwa [abs_of_neg hℓu] at this
  have hGv : ∀ t, HasDerivAt Gv ((star v₀ * dv₀).im / ‖v t‖^2) t := fun t => by
    have := (hv' t).2.2.2.2
    rwa [abs_of_pos hℓv] at this
  have hune : ∀ t, 0 < ‖u t‖ := fun t => norm_pos_iff.mpr (hu' t).1
  have hvne : ∀ t, 0 < ‖v t‖ := fun t => norm_pos_iff.mpr (hv' t).1
  have hGum := kpe_strictMono Gu _ hGu (fun t => by
    have := hune t; have : 0 < -(star u₀ * du₀).im := by linarith
    positivity)
  have hGvm := kpe_strictMono Gv _ hGv (fun t => by have := hvne t; positivity)
  set S : ℝ → ℝ := fun t => Gu t + Gv t with hS
  have hSd : ∀ t, HasDerivAt S (-(star u₀ * du₀).im / ‖u t‖^2 + (star v₀ * dv₀).im / ‖v t‖^2) t :=
    fun t => (hGu t).add (hGv t)
  have hSm : StrictMono S := kpe_strictMono S _ hSd (fun t => by
    have := hune t; have := hvne t; have : 0 < -(star u₀ * du₀).im := by linarith
    positivity)
  have hS0 : S 0 = 0 := by simp [hS, hGu0, hGv0]
  have hSc : Continuous S := continuous_iff_continuousAt.mpr fun t => (hSd t).continuousAt
  -- initial angle
  set w₀ : ℂ := star u₀ * v₀ with hw₀
  have hw0ne : w₀ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hu) hv
  set φ : ℝ := Complex.arg (-w₀) with hφ
  have hφ0 : 0 ≤ φ := Complex.arg_nonneg_iff.mpr (by simp [hw₀] at hw ⊢; linarith)
  have hφ1 : φ < Real.pi/2 := by
    have := (Complex.abs_arg_lt_pi_div_two_iff (z := -w₀)).mpr (Or.inl (by simp [hw₀] at hwr ⊢; linarith))
    exact (abs_lt.mp this).2
  have hpi := Real.pi_pos
  set Θ₀ : ℝ := φ - Real.pi with hΘ₀
  have hpi48 : 0 < Real.pi / 48 := by positivity
  obtain ⟨t₁, ht₁, hSt₁⟩ : ∃ t₁ > (0:ℝ), -(Real.pi/48) - Θ₀ < S t₁ := by
    have hθ : -(Real.pi/48) - Θ₀ < Real.pi := by simp only [hΘ₀]; linarith
    rcases hgood with h | h | h | h
    · obtain ⟨t, ht, hlt⟩ := hreachu (Or.inl h) _ hθ
      refine ⟨t, ht, ?_⟩
      have := hGvm ht
      simp only [hS]; rw [hGv0] at this; linarith
    · obtain ⟨t, ht, hlt⟩ := hreachv (Or.inl h) _ hθ
      refine ⟨t, ht, ?_⟩
      have := hGum ht
      simp only [hS]; rw [hGu0] at this; linarith
    · obtain ⟨t, ht, hlt⟩ := hreachu (Or.inr h) _ hθ
      refine ⟨t, ht, ?_⟩
      have := hGvm ht
      simp only [hS]; rw [hGv0] at this; linarith
    · obtain ⟨t, ht, hlt⟩ := hreachv (Or.inr h) _ hθ
      refine ⟨t, ht, ?_⟩
      have := hGum ht
      simp only [hS]; rw [hGu0] at this; linarith
  have hpos0 : 0 < -(Real.pi/48) - Θ₀ := by simp only [hΘ₀]; linarith
  obtain ⟨T, hT, hTS⟩ := intermediate_value_Icc ht₁.le hSc.continuousOn
    (show -(Real.pi/48) - Θ₀ ∈ Icc (S 0) (S t₁) from ⟨by rw [hS0]; linarith, hSt₁.le⟩)
  have hTpos : 0 < T := by
    rcases hT.1.eq_or_lt with h | h
    · rw [← h, hS0] at hTS; linarith
    · exact h
  set Θ : ℝ → ℝ := fun t => Θ₀ + S t with hΘdef
  have hΘ : ∀ t, HasDerivAt Θ (-(star u₀ * du₀).im / ‖u t‖^2 + (star v₀ * dv₀).im / ‖v t‖^2) t :=
    fun t => (hSd t).const_add Θ₀
  have hpolar := kpe_polar u v u' v' Θ _ (fun t => (hu' t).2.1) (fun t => (hv' t).2.1)
    (fun t => (hu' t).1) (fun t => (hv' t).1) hΘ
    (fun t => by
      rw [(hu' t).2.2.2.1, (hv' t).2.2.2.1]
      have := hune t; have := hvne t
      field_simp)
    (by
      have hw0 : star (u 0) * v 0 = w₀ := by rw [hu0, hv0]
      rw [hw0]
      have : Θ 0 = Θ₀ := by simp [hΘdef, hS0]
      rw [this]
      have hn : ‖-w₀‖ = ‖w₀‖ := norm_neg _
      have h1 := Complex.norm_mul_exp_arg_mul_I (-w₀)
      rw [hn, ← hφ] at h1
      have h2 : w₀ = -(((‖w₀‖ : ℝ) : ℂ) * Complex.exp ((φ : ℝ) * Complex.I)) := by
        rw [h1]; ring
      rw [h2, hΘ₀]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      simp [norm_neg]
      ring)
  have hΘT : Θ T = -(Real.pi/48) := by simp only [hΘdef]; rw [hTS]; ring
  have hΘrange : ∀ t ∈ Ioc 0 T, -Real.pi < Θ t ∧ Θ t ≤ -(Real.pi/48) := by
    intro t ht
    have h1 : S 0 < S t := hSm ht.1
    have h2 : S t ≤ S T := hSm.monotone ht.2
    simp only [hΘdef]; rw [hS0] at h1
    have : -Real.pi ≤ Θ₀ := by simp only [hΘ₀]; linarith
    constructor <;> linarith
  have hwim : ∀ t, (star (u t) * v t).im = ‖star (u t) * v t‖ * Real.sin (Θ t) := fun t => by
    conv_lhs => rw [hpolar t]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hwre : ∀ t, (star (u t) * v t).re = ‖star (u t) * v t‖ * Real.cos (Θ t) := fun t => by
    conv_lhs => rw [hpolar t]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hwn : ∀ t, 0 < ‖star (u t) * v t‖ := fun t => by
    rw [norm_mul, norm_star]; exact mul_pos (hune t) (hvne t)
  have hneg : ∀ t ∈ Ioc 0 T, (star (u t) * v t).im < 0 := fun t ht => by
    rw [hwim]
    obtain ⟨h1, h2⟩ := hΘrange t ht
    exact mul_neg_of_pos_of_neg (hwn t) (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h1)
  -- collision-freeness
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu' t).2.1.continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv' t).2.1.continuousAt
  have hO : IsOpen {t : ℝ | v t ≠ u t} := isOpen_ne_fun hvc huc
  have hO0 : (0:ℝ) ∈ {t : ℝ | v t ≠ u t} := by
    show v 0 ≠ u 0
    rw [hu0, hv0]
    intro h
    have hwv : w₀ = star v₀ * v₀ := by rw [hw₀, h]
    rw [hwv] at hwr
    have : (star v₀ * v₀).re = ‖v₀‖^2 := by
      rw [kepler_star_mul_self, Complex.ofReal_re]
    have := sq_nonneg ‖v₀‖
    linarith
  have hOpos : ∀ t ∈ Ioc 0 T, t ∈ {t : ℝ | v t ≠ u t} := fun t ht h => by
    have h1 := hneg t ht
    have h2 : star (u t) * v t = ((‖u t‖^2 : ℝ) : ℂ) := by
      have : v t = u t := h
      rw [this]; exact kepler_star_mul_self _
    rw [h2, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  have hOT := hOpos T ⟨hTpos, le_rfl⟩
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.1 hO 0 hO0
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hO T hOT
  have hfreeO : ∀ t ∈ Ioo (-(min ε₀ ε₁)) (T + min ε₀ ε₁), v t ≠ u t := by
    intro t ht
    have m0 := min_le_left ε₀ ε₁
    have m1 := min_le_right ε₀ ε₁
    rcases lt_or_ge t 0 with h | h
    · exact hb₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
    · rcases le_or_gt t T with h' | h'
      · rcases h.eq_or_lt with h'' | h''
        · rw [← h'']; exact hO0
        · exact hOpos t ⟨h'', h'⟩
      · exact hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  refine ⟨fun t => (u t, u' t, v t, v' t), ?_, ?_, T, hTpos, min ε₀ ε₁, lt_min hε₀ hε₁,
    ?_, ?_, ?_, ?_⟩
  · simp only [hu0, hu0', hv0, hv0']
  · intro t
    exact kepler_pair_hasDerivAt a c u u' v v' t (hu' t).2.1 (hu' t).2.2.1 (hv' t).2.1 (hv' t).2.2.1
  · intro t ht
    exact ⟨(hu' t).1, (hv' t).1, hfreeO t ht⟩
  · intro t ht
    exact hneg t ht
  · show 0 < (star (u T) * v T).re
    rw [hwre, hΘT]
    refine mul_pos (hwn T) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · show -(star (u T) * v T).im < Real.tan (Real.pi/24) * (star (u T) * v T).re
    rw [hwre, hwim, hΘT, Real.sin_neg, Real.cos_neg]
    have hc : 0 < Real.cos (Real.pi/48) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have htan : Real.tan (Real.pi/48) < Real.tan (Real.pi/24) :=
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    have hsin : Real.sin (Real.pi/48) < Real.tan (Real.pi/24) * Real.cos (Real.pi/48) := by
      rw [← Real.tan_mul_cos hc.ne']
      exact mul_lt_mul_of_pos_right htan hc
    have := hwn T
    nlinarith

/-- Both legs parabolic and strictly inbound. -/
theorem kepler_pair_cone_entry_general (a c : ℝ) (u₀ du₀ v₀ dv₀ : ℂ) (hu : u₀ ≠ 0) (hv : v₀ ≠ 0)
    (hℓu : (star u₀ * du₀).im < 0) (hℓv : 0 < (star v₀ * dv₀).im)
    (hEu : ‖du₀‖^2/2 - 1/‖u₀‖ = 0) (hEv : ‖dv₀‖^2/2 - 1/‖v₀‖ = 0)
    (hinu : (star u₀ * du₀).re < 0) (hinv : (star v₀ * dv₀).re < 0)
    (hw : (star u₀ * v₀).im ≤ 0) (hwr : (star u₀ * v₀).re < 0) :
    ∃ γ : ℝ → HState, γ 0 = (u₀, du₀, v₀, dv₀) ∧
      (∀ t, HasDerivAt γ (helioField a c 0 (γ t)) t) ∧
      ∃ T > (0 : ℝ), ∃ η > (0 : ℝ),
        (∀ t ∈ Set.Ioo (-η) (T+η), HelioFree (γ t)) ∧
        (∀ t ∈ Set.Ioc 0 T, (star (γ t).1 * (γ t).2.2.1).im < 0) ∧
        0 < (star (γ T).1 * (γ T).2.2.1).re ∧
        -(star (γ T).1 * (γ T).2.2.1).im <
          Real.tan (Real.pi/24) * (star (γ T).1 * (γ T).2.2.1).re :=
  kepler_pair_cone_entry_general_good a c u₀ du₀ v₀ dv₀ hu hv hℓu hℓv
    (Or.inr (Or.inr (Or.inl ⟨hEu, hinu.le⟩))) hw hwr

end ACS4
