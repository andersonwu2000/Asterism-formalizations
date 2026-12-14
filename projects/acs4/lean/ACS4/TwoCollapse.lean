import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The homothetic fall `ρ̈ = -λ/ρ²` from rest (Section 5.4), through the cycloid
parametrization `cycTau`. -/

noncomputable section
open Filter Topology Set
namespace ACS4.Two

/-- A homothetic radial reference: `R > 0`, `R̈ = -λ/R²`, energy integral `Ṙ²/2 - λ/R = -e`,
and `R → 0` at both ends of the finite interval `(t₀, t₁)`. -/
def IsHomRef (lam e t₀ t₁ : ℝ) (R R' : ℝ → ℝ) : Prop :=
  t₀ < t₁ ∧
    (∀ t ∈ Ioo t₀ t₁, 0 < R t ∧ HasDerivAt R (R' t) t ∧
      HasDerivAt R' (-lam / R t ^ 2) t ∧ R' t ^ 2 / 2 - lam / R t = -e) ∧
    Tendsto R (𝓝[>] t₀) (𝓝 0) ∧ Tendsto R (𝓝[<] t₁) (𝓝 0)

/-- The cycloid clock `τ(θ) = c (θ - sin θ)`. -/
def cycTau (c θ : ℝ) : ℝ := c * (θ - Real.sin θ)

theorem cycTau_hasDerivAt (c θ : ℝ) : HasDerivAt (cycTau c) (c * (1 - Real.cos θ)) θ := by
  have h := ((hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)).const_mul c
  have h2 : HasDerivAt (fun y : ℝ => c * (y - Real.sin y)) (c * (1 - Real.cos θ)) θ := by
    simpa using h
  exact h2

theorem cycTau_continuous (c : ℝ) : Continuous (cycTau c) := by
  unfold cycTau; fun_prop

theorem cycTau_strictMonoOn {c : ℝ} (hc : 0 < c) : StrictMonoOn (cycTau c) (Icc 0 (2 * Real.pi)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cycTau_continuous c).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(cycTau_hasDerivAt c x).deriv]
  have h1 : Real.cos x < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one x) (fun h => ?_)
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1, Real.pi_pos]) hx.2).1 h
    linarith [hx.1]
  exact mul_pos hc (by linarith)

theorem cyc_exists {lam e : ℝ} (hlam : 0 < lam) (he : 0 < e) :
    ∃ t₀ t₁ : ℝ, ∃ R R' : ℝ → ℝ, IsHomRef lam e t₀ t₁ R R' := by
  set a : ℝ := lam / (2 * e) with hadef
  have ha : 0 < a := by positivity
  set c : ℝ := Real.sqrt (a ^ 3 / lam) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 * lam = a ^ 3 := by
    rw [hcdef, Real.sq_sqrt (by positivity)]; field_simp
  set τ := cycTau c with hτ
  have hpi := Real.pi_pos
  have hsm : StrictMonoOn τ (Icc 0 (2 * Real.pi)) := cycTau_strictMonoOn hc
  have hτ0 : τ 0 = 0 := by simp [hτ, cycTau]
  have hτ2 : τ (2 * Real.pi) = c * (2 * Real.pi) := by
    simp [hτ, cycTau, Real.sin_two_pi]
  set T := c * (2 * Real.pi) with hT
  have hTpos : 0 < T := by positivity
  set θ : ℝ → ℝ := fun t => Function.invFunOn τ (Icc 0 (2 * Real.pi)) t with hθdef
  have hmem : ∀ t ∈ Icc 0 T, θ t ∈ Icc 0 (2 * Real.pi) ∧ τ (θ t) = t := by
    intro t ht
    have := intermediate_value_Icc (by positivity : (0:ℝ) ≤ 2 * Real.pi)
      (cycTau_continuous c).continuousOn (show t ∈ Icc (τ 0) (τ (2 * Real.pi)) by
        rw [hτ0, hτ2]; exact ht)
    obtain ⟨φ, hφ, hφt⟩ := this
    exact Function.invFunOn_pos ⟨φ, hφ, hφt⟩
  have hθτ : ∀ φ ∈ Icc 0 (2 * Real.pi), θ (τ φ) = φ := by
    intro φ hφ
    have hτφ : τ φ ∈ Icc 0 T := by
      have h1 := hsm.monotoneOn ⟨le_refl 0, by positivity⟩ hφ hφ.1
      have h2 := hsm.monotoneOn hφ ⟨by positivity, le_refl _⟩ hφ.2
      rw [hτ0] at h1; rw [hτ2] at h2
      exact ⟨h1, h2⟩
    obtain ⟨h1, h2⟩ := hmem _ hτφ
    exact hsm.injOn h1 hφ h2
  have hθ0 : θ 0 = 0 := by
    have := hθτ 0 ⟨le_refl 0, by positivity⟩
    rwa [hτ0] at this
  have hθT : θ T = 2 * Real.pi := by
    have := hθτ (2 * Real.pi) ⟨by positivity, le_refl _⟩
    rwa [hτ2] at this
  have hθmono : MonotoneOn θ (Icc 0 T) := by
    intro t1 h1 t2 h2 h12
    by_contra hlt
    have hlt := not_le.1 hlt
    have := hsm (hmem t2 h2).1 (hmem t1 h1).1 hlt
    rw [(hmem t1 h1).2, (hmem t2 h2).2] at this
    linarith
  have hθint : ∀ t ∈ Ioo 0 T, θ t ∈ Ioo 0 (2 * Real.pi) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmem t ⟨ht.1.le, ht.2.le⟩
    refine ⟨lt_of_le_of_ne h1.1 (fun h => ?_), lt_of_le_of_ne h1.2 (fun h => ?_)⟩
    · rw [← h, hτ0] at h2; linarith [ht.1]
    · rw [h, hτ2] at h2; linarith [ht.2]
  have hτint : ∀ φ ∈ Ioo 0 (2 * Real.pi), τ φ ∈ Ioo 0 T := by
    intro φ hφ
    have h1 := hsm ⟨le_refl 0, by positivity⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1
    have h2 := hsm ⟨hφ.1.le, hφ.2.le⟩ ⟨by positivity, le_refl _⟩ hφ.2
    rw [hτ0] at h1; rw [hτ2] at h2
    exact ⟨h1, h2⟩
  have himg : θ '' Icc 0 T = Icc 0 (2 * Real.pi) := by
    ext φ
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (hmem t ht).1
    · intro hφ
      refine ⟨τ φ, ?_, hθτ φ hφ⟩
      have h1 := hsm.monotoneOn ⟨le_refl 0, by positivity⟩ hφ hφ.1
      have h2 := hsm.monotoneOn hφ ⟨by positivity, le_refl _⟩ hφ.2
      rw [hτ0] at h1; rw [hτ2] at h2
      exact ⟨h1, h2⟩
  have himg' : θ '' Ioo 0 T = Ioo 0 (2 * Real.pi) := by
    ext φ
    constructor
    · rintro ⟨t, ht, rfl⟩; exact hθint t ht
    · intro hφ
      exact ⟨τ φ, hτint φ hφ, hθτ φ ⟨hφ.1.le, hφ.2.le⟩⟩
  have hcont : ∀ t ∈ Ioo 0 T, ContinuousAt θ t := by
    intro t ht
    apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := Ioo 0 T)
      (hθmono.mono Ioo_subset_Icc_self) (Ioo_mem_nhds ht.1 ht.2)
    rw [himg']
    exact Ioo_mem_nhds (hθint t ht).1 (hθint t ht).2
  have hθd : ∀ t ∈ Ioo 0 T,
      HasDerivAt θ (c * (1 - Real.cos (θ t)))⁻¹ t := by
    intro t ht
    apply HasDerivAt.of_local_left_inverse (f := τ) (hcont t ht)
    · exact cycTau_hasDerivAt c (θ t)
    · have := (hθint t ht)
      have h1 : Real.cos (θ t) < 1 := by
        refine lt_of_le_of_ne (Real.cos_le_one _) (fun h => ?_)
        have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [this.1]) this.2).1 h
        linarith [(hθint t ht).1]
      exact (mul_pos hc (by linarith)).ne'
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact (hmem y ⟨hy.1.le, hy.2.le⟩).2
  have hcosθ : ∀ t ∈ Ioo 0 T, 0 < 1 - Real.cos (θ t) := by
    intro t ht
    have h := hθint t ht
    have h1 : Real.cos (θ t) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) (fun h' => ?_)
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1]) h.2).1 h'
      linarith [h.1]
    linarith
  refine ⟨0, T, fun t => a * (1 - Real.cos (θ t)),
    fun t => a * Real.sin (θ t) / (c * (1 - Real.cos (θ t))), hTpos, ?_, ?_, ?_⟩
  · intro t ht
    have hu := hcosθ t ht
    have hd := hθd t ht
    have hcu : c * (1 - Real.cos (θ t)) ≠ 0 := (mul_pos hc hu).ne'
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    refine ⟨mul_pos ha hu, ?_, ?_, ?_⟩
    · have h := ((hd.cos).const_sub 1).const_mul a
      convert h using 1
      field_simp
    · have h1 : HasDerivAt (fun t => a * Real.sin (θ t))
          (a * (Real.cos (θ t) * (c * (1 - Real.cos (θ t)))⁻¹)) t :=
        (hd.sin).const_mul a
      have h2 : HasDerivAt (fun t => c * (1 - Real.cos (θ t)))
          (c * (-(-Real.sin (θ t) * (c * (1 - Real.cos (θ t)))⁻¹))) t :=
        ((hd.cos).const_sub 1).const_mul c
      have h3 := h1.div h2 hcu
      convert h3 using 1
      have hu0 : (1 - Real.cos (θ t)) ≠ 0 := hu.ne'
      have hc0 : c ≠ 0 := hc.ne'
      have ha0 : a ≠ 0 := ha.ne'
      have hl0 : lam ≠ 0 := hlam.ne'
      field_simp
      linear_combination (-(1 - Real.cos (θ t))) * hc2 + a ^ 3 * hsc
    · have he' : e = lam / (2 * a) := by
        rw [hadef]; field_simp
      have hu0 : (1 - Real.cos (θ t)) ≠ 0 := hu.ne'
      have hc0 : c ≠ 0 := hc.ne'
      have ha0 : a ≠ 0 := ha.ne'
      have hl0 : lam ≠ 0 := hlam.ne'
      rw [he']
      field_simp
      linear_combination (-(Real.sin (θ t) ^ 2)) * hc2 + (c ^ 2 * lam) * hsc
  · have hcw : ContinuousWithinAt θ (Ici 0) 0 :=
      continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin hθmono
        (Icc_mem_nhdsGE hTpos) (by rw [himg, hθ0]; exact Icc_mem_nhdsGE (by positivity))
    have h1 : Tendsto θ (𝓝[>] 0) (𝓝 0) := by
      have := (hcw.mono Ioi_subset_Ici_self).tendsto
      rwa [hθ0] at this
    have hg : Continuous (fun x : ℝ => a * (1 - Real.cos x)) := by fun_prop
    have := (hg.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  · have hcw : ContinuousWithinAt θ (Iic T) T :=
      continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin hθmono
        (Icc_mem_nhdsLE hTpos) (by rw [himg, hθT]; exact Icc_mem_nhdsLE (by positivity))
    have h1 : Tendsto θ (𝓝[<] T) (𝓝 (2 * Real.pi)) := by
      have := (hcw.mono Iio_subset_Iic_self).tendsto
      rwa [hθT] at this
    have hg : Continuous (fun x : ℝ => a * (1 - Real.cos x)) := by fun_prop
    have := (hg.tendsto (2 * Real.pi)).comp h1
    simpa [Function.comp_def] using this


/-- The fall from rest (Section 5.4): `ρ(0)=1`, `ρ̇(0)=0`, `ρ̈ = -λ/ρ²` on
`(-t₋, t_c)`, `0 < ρ ≤ 1`, `ρ̇ ≤ 0` on `[0,t_c)`, and `ρ̇ → -∞` as `t ↑ t_c`.
Proof: `cyc_exists lam lam`; Rolle (`exists_hasDerivAt_eq_zero'`) gives an apex `t_m` with
`R' t_m = 0`, hence `R t_m = 1` by the energy identity; shift time by `t_m`;
`R'² = 2λ(1/R - 1)` with `R → 0` and `R' < 0` after the apex gives `R' → -∞`. -/
theorem collapse {lam : ℝ} (hlam : 0 < lam) :
    ∃ tm tc : ℝ, 0 < tm ∧ 0 < tc ∧ ∃ ρ ρ' : ℝ → ℝ, ρ 0 = 1 ∧ ρ' 0 = 0 ∧
      (∀ t ∈ Ioo (-tm) tc, 0 < ρ t ∧ ρ t ≤ 1 ∧ HasDerivAt ρ (ρ' t) t ∧
        HasDerivAt ρ' (-lam / ρ t ^ 2) t) ∧
      (∀ t ∈ Ico 0 tc, ρ' t ≤ 0) ∧
      Tendsto ρ' (𝓝[<] tc) atBot := by
  obtain ⟨t₀, t₁, R, R', h01, hR, hR0, hR1⟩ := cyc_exists hlam hlam
  obtain ⟨m, hm, hm0⟩ := exists_hasDerivAt_eq_zero' h01 hR0 hR1 (fun x hx => (hR x hx).2.1)
  have hRm : R m = 1 := by
    have h := (hR m hm).2.2.2
    rw [hm0] at h
    have hp := (hR m hm).1
    field_simp at h
    nlinarith
  have hle : ∀ t ∈ Ioo t₀ t₁, R t ≤ 1 := by
    intro t ht
    obtain ⟨hp, -, -, he⟩ := hR t ht
    by_contra hgt
    have h1 : 1 < R t := not_le.1 hgt
    have h2 : lam / R t < lam := by
      rw [div_lt_iff₀ hp]; nlinarith
    nlinarith [sq_nonneg (R' t)]
  have hanti : AntitoneOn R' (Ico m t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro x hx
      exact (hR x ⟨lt_of_lt_of_le hm.1 hx.1, hx.2⟩).2.2.1.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hR x ⟨lt_trans hm.1 hx.1, hx.2⟩).2.2.1.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx' := hR x ⟨lt_trans hm.1 hx.1, hx.2⟩
      rw [hx'.2.2.1.deriv]
      have : 0 < R x ^ 2 := by have := hx'.1; positivity
      have : -lam / R x ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) this
      exact this.le
  have hneg : ∀ t ∈ Ico m t₁, R' t ≤ 0 := by
    intro t ht
    have := hanti (show m ∈ Ico m t₁ from ⟨le_refl _, hm.2⟩) ht ht.1
    rwa [hm0] at this
  have hlim : Tendsto R' (𝓝[<] t₁) atBot := by
    rw [tendsto_atBot]
    intro M
    set N : ℝ := |M| with hN
    have hN0 : 0 ≤ N := abs_nonneg M
    set δ : ℝ := 1 / (N ^ 2 / (2 * lam) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    have e1 : ∀ᶠ t in 𝓝[<] t₁, R t < δ := (hR1.eventually (gt_mem_nhds hδpos))
    have e2 : ∀ᶠ t in 𝓝[<] t₁, t ∈ Ioo m t₁ := Ioo_mem_nhdsLT hm.2
    filter_upwards [e1, e2] with t ht1 ht2
    have hti : t ∈ Ioo t₀ t₁ := ⟨lt_trans hm.1 ht2.1, ht2.2⟩
    obtain ⟨hp, -, -, he⟩ := hR t hti
    have hng := hneg t ⟨ht2.1.le, ht2.2⟩
    have hinv : N ^ 2 / (2 * lam) + 1 < 1 / R t := by
      rw [lt_div_iff₀ hp]
      rw [hδ, lt_div_iff₀ (by positivity)] at ht1
      nlinarith
    have hsq : R' t ^ 2 = 2 * lam * (1 / R t - 1) := by
      have : lam / R t = lam * (1 / R t) := by ring
      nlinarith
    have hbig : N ^ 2 < R' t ^ 2 := by
      rw [hsq]
      have : N ^ 2 / (2 * lam) < 1 / R t - 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
    have : N < -R' t := by
      by_contra hc
      have hc := not_lt.1 hc
      nlinarith
    have hMN : -N ≤ M := neg_abs_le M
    linarith
  have hshift : ∀ t, t ∈ Ioo (t₀ - m) (t₁ - m) → t + m ∈ Ioo t₀ t₁ := by
    intro t ht; constructor <;> linarith [ht.1, ht.2]
  refine ⟨m - t₀, t₁ - m, by linarith [hm.1], by linarith [hm.2], fun t => R (t + m),
    fun t => R' (t + m), by simpa using hRm, by simpa using hm0, ?_, ?_, ?_⟩
  · intro t ht
    have hti : t + m ∈ Ioo t₀ t₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hp, hd1, hd2, -⟩ := hR _ hti
    exact ⟨hp, hle _ hti, hd1.comp_add_const t m, hd2.comp_add_const t m⟩
  · intro t ht
    exact hneg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hc : Tendsto (fun t : ℝ => t + m) (𝓝[<] (t₁ - m)) (𝓝[<] t₁) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun t : ℝ => t + m) (𝓝 (t₁ - m)) (𝓝 t₁) := by
          have hcont : Continuous (fun t : ℝ => t + m) := by fun_prop
          simpa using hcont.tendsto (t₁ - m)
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [mem_Iio] at ht ⊢
        linarith
    exact hlim.comp hc

end ACS4.Two
