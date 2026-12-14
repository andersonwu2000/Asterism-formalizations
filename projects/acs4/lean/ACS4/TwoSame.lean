import ACS4.TwoOrbit
import ACS4.TwoFlow
import ACS4.TwoReal
import ACS4.TwoCollapse
import ACS4.TwoEuler

/-! The word `BB` (Section 5.4). -/

noncomputable section
open Filter Topology Set
namespace ACS4.Two
open ACS4.Short

/-- Homothetic Jacobi state on the real axis: `u = -r`, `u̇ = -r'`, `Y = Y₀ r`, `Ẏ = Y₀ r'`. -/
def homS (Y₀ r r' : ℝ) : HS :=
  (((-r : ℝ) : ℂ), ((-r' : ℝ) : ℂ), ((Y₀ * r : ℝ) : ℂ), ((Y₀ * r' : ℝ) : ℂ))

private theorem smul_cast (a x : ℝ) : a • ((x : ℝ) : ℂ) = ((a * x : ℝ) : ℂ) := by
  rw [Complex.real_smul]; push_cast; ring

private theorem K_ofReal (x : ℝ) : K (x : ℂ) = ((x / |x| ^ 3 : ℝ) : ℂ) := by
  simp only [K, Complex.norm_real, Real.norm_eq_abs, Complex.real_smul]
  push_cast
  ring

private theorem jf_homS {m : Mass} (hm : PositiveMass m) {s r r' : ℝ} (hs : 0 < s) (hr : 0 < r) :
    jf m (homS (s + al m) r r') =
      (((-r' : ℝ) : ℂ), (((mu m + m 2 / (1 + s) ^ 2 - m 2 / s ^ 2) / r ^ 2 : ℝ) : ℂ),
       (((s + al m) * r' : ℝ) : ℂ),
       ((-(Mt m * (al m / (1 + s) ^ 2 + be m / s ^ 2)) / r ^ 2 : ℝ) : ℂ)) := by
  have hab := al_add_be hm
  have e1 : (((s + al m) * r : ℝ) : ℂ) - be m • ((-r : ℝ) : ℂ) = (((1 + s) * r : ℝ) : ℂ) := by
    rw [smul_cast, ← Complex.ofReal_sub]; congr 1; linear_combination r * hab
  have e2 : (((s + al m) * r : ℝ) : ℂ) + al m • ((-r : ℝ) : ℂ) = ((s * r : ℝ) : ℂ) := by
    rw [smul_cast, ← Complex.ofReal_add]; congr 1; ring
  have hp1 : 0 < (1 + s) * r := by positivity
  have hp2 : 0 < s * r := by positivity
  dsimp only [jf, homS]
  rw [e1, e2, K_ofReal, K_ofReal, K_ofReal]
  simp only [abs_neg, abs_of_pos hr, abs_of_pos hp1, abs_of_pos hp2]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · dsimp only
    simp only [smul_cast, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    congr 1
    field_simp
    ring
  · dsimp only
    simp only [smul_cast, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    congr 1
    field_simp

private theorem al_pos {m : Mass} (hm : PositiveMass m) : 0 < al m := by
  unfold al mu; have := hm 0; have := hm 1; positivity

private theorem be_pos {m : Mass} (hm : PositiveMass m) : 0 < be m := by
  unfold be mu; have := hm 0; have := hm 1; positivity

/-- The homothetic fall solves (11): `K(ρw) = K(w)/ρ²` and the CC equations. -/
theorem homS_solves {m : Mass} (hm : PositiveMass m) {s lam : ℝ} (hs : 0 < s)
    (h1 : mu m + m 2 / (1 + s) ^ 2 - m 2 / s ^ 2 = lam)
    (h2 : Mt m * (al m / (1 + s) ^ 2 + be m / s ^ 2) = lam * (s + al m))
    {ρ ρ' : ℝ → ℝ} {t : ℝ} (hρ : 0 < ρ t) (hd : HasDerivAt ρ (ρ' t) t)
    (hd' : HasDerivAt ρ' (-lam / ρ t ^ 2) t) :
    HasDerivAt (fun t => homS (s + al m) (ρ t) (ρ' t))
        (jf m (homS (s + al m) (ρ t) (ρ' t))) t ∧
      JFree m (homS (s + al m) (ρ t) (ρ' t)) ∧
      al m * ‖(homS (s + al m) (ρ t) (ρ' t)).1‖ < ‖(homS (s + al m) (ρ t) (ρ' t)).2.2.1‖ := by
  have hal := al_pos hm
  have hab := al_add_be hm
  have hY : 0 < s + al m := by positivity
  rw [jf_homS hm hs hρ, h1]
  have h2' : -(Mt m * (al m / (1 + s) ^ 2 + be m / s ^ 2)) / ρ t ^ 2 = -(lam * (s + al m)) / ρ t ^ 2 := by
    rw [h2]
  rw [h2']
  refine ⟨?_, ?_, ?_⟩
  · have a1 : HasDerivAt (fun t => ((-ρ t : ℝ) : ℂ)) ((-(ρ' t) : ℝ) : ℂ) t := hd.neg.ofReal_comp
    have a2 : HasDerivAt (fun t => ((-ρ' t : ℝ) : ℂ)) ((-(-lam / ρ t ^ 2) : ℝ) : ℂ) t :=
      hd'.neg.ofReal_comp
    have a3 : HasDerivAt (fun t => (((s + al m) * ρ t : ℝ) : ℂ)) (((s + al m) * ρ' t : ℝ) : ℂ) t :=
      (hd.const_mul (s + al m)).ofReal_comp
    have a4 : HasDerivAt (fun t => (((s + al m) * ρ' t : ℝ) : ℂ))
        (((s + al m) * (-lam / ρ t ^ 2) : ℝ) : ℂ) t :=
      (hd'.const_mul (s + al m)).ofReal_comp
    have := a1.prodMk (a2.prodMk (a3.prodMk a4))
    refine this.congr_deriv ?_
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · dsimp only; congr 1; ring
    · dsimp only; congr 1; ring
  · have hr := hρ
    refine ⟨?_, ?_, ?_⟩
    · simp only [homS]; rw [Complex.ofReal_ne_zero]; linarith
    · simp only [homS]
      rw [smul_cast, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      have : (s + al m) * ρ t - be m * -ρ t = (1 + s) * ρ t := by linear_combination ρ t * hab
      rw [this]; positivity
    · simp only [homS]
      rw [smul_cast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
      have : (s + al m) * ρ t + al m * -ρ t = s * ρ t := by ring
      rw [this]; positivity
  · simp only [homS, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    rw [abs_of_pos hρ, abs_of_pos (by positivity)]
    nlinarith

private theorem dt_ofReal (x y : ℝ) : dt (x : ℂ) (y : ℂ) = x * y := by
  simp [dt]

private theorem norm_homS_u {Y₀ r r' : ℝ} (hr : 0 < r) : ‖(homS Y₀ r r').1‖ = r := by
  simp only [homS, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr]

private theorem norm_homS_Y {Y₀ r r' : ℝ} (hr : 0 < r) (hY : 0 < Y₀) :
    ‖(homS Y₀ r r').2.2.1‖ = Y₀ * r := by
  simp only [homS, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hY hr)]

private theorem norm_homS_YA {m : Mass} (hm : PositiveMass m) {s r r' : ℝ} (hs : 0 < s)
    (hr : 0 < r) :
    ‖(homS (s + al m) r r').2.2.1 - be m • (homS (s + al m) r r').1‖ = (s + 1) * r := by
  have hab := al_add_be hm
  simp only [homS]
  rw [smul_cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have : (s + al m) * r - be m * -r = (s + 1) * r := by linear_combination r * hab
  rw [this, abs_of_pos (by positivity)]

private theorem norm_homS_YB {m : Mass} {s r r' : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ‖(homS (s + al m) r r').2.2.1 + al m • (homS (s + al m) r r').1‖ = s * r := by
  simp only [homS]
  rw [smul_cast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have : (s + al m) * r + al m * -r = s * r := by ring
  rw [this, abs_of_pos (by positivity)]

/-- `W(t) = W(0)/ρ²` (`Γ°` in Section 5.4) with `W(0) = 1 + ν/(η Y₀²)`. -/
theorem homS_WA {m : Mass} (hm : PositiveMass m) {s r r' : ℝ} (hs : 0 < s) (hr : 0 < r) :
    WA m (homS (s + al m) r r') = (1 + nu m / (eta m * (s + al m) ^ 2)) / r ^ 2 := by
  have hal := al_pos hm
  have hY : 0 < s + al m := by positivity
  have hg : gA (homS (s + al m) r r') = -1 := by
    have : dt (homS (s + al m) r r').2.2.1 (homS (s + al m) r r').1 = -((s + al m) * r * r) := by
      simp only [homS, dt_ofReal]; ring
    unfold gA
    rw [this, norm_homS_u hr, norm_homS_Y hr hY]
    field_simp
  unfold WA
  rw [hg, norm_homS_u hr, norm_homS_Y hr hY]
  field_simp

/-- `D(t) = D(0)/ρ` with `D(0) = c Y₀ (s⁻³ - (s+1)⁻³) > 0`. -/
theorem homS_DA {m : Mass} (hm : PositiveMass m) {s r r' : ℝ} (hs : 0 < s) (hr : 0 < r) :
    DA m (homS (s + al m) r r') = m 2 * (s + al m) * (1 / s ^ 3 - 1 / (s + 1) ^ 3) / r := by
  have hal := al_pos hm
  have hY : 0 < s + al m := by positivity
  unfold DA
  rw [norm_homS_u hr, norm_homS_Y hr hY, norm_homS_YA hm hs hr, norm_homS_YB hs hr]
  field_simp

/-- The perturbed datum: `u` rotated slightly clockwise from `-1`, `Y` on the positive axis. -/
private def datum (m : Mass) (s e : ℝ) : HS :=
  ((-1 : ℂ) + (e : ℂ) * Complex.I, 0, ((s + al m : ℝ) : ℂ), 0)

private theorem datum_rev (m : Mass) (s e : ℝ) : revS (datum m s e) = datum m s e := by
  simp [revS, datum]

private theorem datum_Jang (m : Mass) (s e : ℝ) : Jang m (datum m s e) = 0 := by
  simp [Jang, datum, cr]

private theorem datum_u_ne (m : Mass) (s e : ℝ) : (datum m s e).1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [datum] at this

private theorem datum_energy {m : Mass} (hm : PositiveMass m) (s e : ℝ) :
    energyJ m (datum m s e) < 0 := by
  have hu : 0 < ‖(datum m s e).1‖ := norm_pos_iff.2 (datum_u_ne m s e)
  have h01 := hm 0
  have h02 := hm 1
  have h03 := hm 2
  unfold energyJ
  have : (nu m * ‖(datum m s e).2.1‖ ^ 2 + eta m * ‖(datum m s e).2.2.2‖ ^ 2) / 2 = 0 := by
    simp [datum]
  rw [this]
  have t1 : 0 < m 0 * m 1 / ‖(datum m s e).1‖ := by positivity
  have t2 : 0 ≤ m 0 * m 2 / ‖(datum m s e).2.2.1 - be m • (datum m s e).1‖ := by positivity
  have t3 : 0 ≤ m 1 * m 2 / ‖(datum m s e).2.2.1 + al m • (datum m s e).1‖ := by positivity
  linarith

private theorem datum_fA {m : Mass} (hm : PositiveMass m) {s : ℝ} (hs : 0 < s) {e : ℝ}
    (he : 0 < e) : 0 < fA (datum m s e) := by
  have hal := al_pos hm
  have hu : 0 < ‖(datum m s e).1‖ := norm_pos_iff.2 (datum_u_ne m s e)
  have hY : 0 < ‖(datum m s e).2.2.1‖ := by
    simp only [datum, Complex.norm_real, Real.norm_eq_abs]
    exact abs_pos.2 (by positivity)
  unfold fA
  apply div_pos _ (mul_pos hY hu)
  simp [cr, datum]
  positivity

private theorem datum_dist (m : Mass) (s e : ℝ) (he : 0 < e) :
    dist (datum m s e) (homS (s + al m) 1 0) = e := by
  simp [datum, homS, Prod.dist_eq, abs_of_pos he, he.le]

set_option maxHeartbeats 1600000 in
/-- Forward half: the perturbed release from rest crosses first at `σ` with `B` in the
middle (Section 5.4 and Lemma 5.3). Proof: `cc_exists`,
`collapse lam`, choose `τ = tc/2`, `Dlow = D₀/2`, `Pw = -W₀ ρ'/(2λ)`, `Wl = W₀/(2ρ²)`, pick
`T < tc` with `1 < Dlow τ (Pw T - Pw τ)` from `ρ' → -∞`; reference `γ t = homS Y₀ (ρ t) (ρ' t)`
on `(-η, T+η)`; datum `((-1 : ℂ) + ε * I, 0, Y₀, 0)`; `reference_finite_continuation`,
`reference_observable_close` for `WA`, `DA` with `κ = W₀/2`, `D₀/2`,
`reference_all_solution_open_condition` for `α r < R`; `Jang_const`; `fdot_eq`, `hasDerivAt_fA`,
`hasDerivAt_hA`; `cross_test`. -/
theorem bb_forward {m : Mass} (hm : PositiveMass m) :
    ∃ ε T : ℝ, 0 < ε ∧ ε ≤ T ∧ ∃ ζ : ℝ → HS,
      (∀ t ∈ Ioo (-ε) T, HasDerivAt ζ (jf m (ζ t)) t ∧ JFree m (ζ t) ∧ (ζ t).2.2.1 ≠ 0) ∧
      revS (ζ 0) = ζ 0 ∧ Jang m (ζ 0) = 0 ∧ energyJ m (ζ 0) < 0 ∧
      ∃ σ ∈ Ioo 0 T, fA (ζ σ) = 0 ∧ (∀ t ∈ Ico 0 σ, 0 < fA (ζ t)) ∧ fdot (ζ σ) < 0 ∧
        gA (ζ σ) < 0 ∧ al m * ‖(ζ σ).1‖ < ‖(ζ σ).2.2.1‖ := by
  have hal := al_pos hm
  have h01 := hm 0
  have h02 := hm 1
  have h03 := hm 2
  obtain ⟨s, lam, hs, hlam, hc1, hc2⟩ := cc_exists (hm 0) (hm 1) (hm 2)
  have h1 : mu m + m 2 / (1 + s) ^ 2 - m 2 / s ^ 2 = lam := hc1
  have h2 : Mt m * (al m / (1 + s) ^ 2 + be m / s ^ 2) = lam * (s + al m) := hc2
  obtain ⟨tm, tc, htm, htc, ρ, ρ', hρ0, hρ'0, hρ, hρ'neg, hρ'lim⟩ := collapse hlam
  have hY₀ : 0 < s + al m := by positivity
  have hnu : 0 < nu m := by unfold nu mu; positivity
  have heta : 0 < eta m := by unfold eta mu Mt; positivity
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = 1 + nu m / (eta m * (s + al m) ^ 2) := ⟨_, rfl⟩
  have hW₀pos : 0 < W₀ := by rw [hW₀]; positivity
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = m 2 * (s + al m) * (1 / s ^ 3 - 1 / (s + 1) ^ 3) :=
    ⟨_, rfl⟩
  have hD₀pos : 0 < D₀ := by
    rw [hD₀]
    have : 1 / (s + 1) ^ 3 < 1 / s ^ 3 :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ (by linarith) hs.le (by norm_num))
    have : 0 < 1 / s ^ 3 - 1 / (s + 1) ^ 3 := by linarith
    positivity
  obtain ⟨Pw, hPw⟩ : ∃ Pw : ℝ → ℝ, ∀ t, Pw t = -W₀ * ρ' t / (2 * lam) := ⟨_, fun _ => rfl⟩
  obtain ⟨Wl, hWl⟩ : ∃ Wl : ℝ → ℝ, ∀ t, Wl t = W₀ / (2 * ρ t ^ 2) := ⟨_, fun _ => rfl⟩
  -- the time `T`
  have hτ : 0 < tc / 2 := by positivity
  obtain ⟨T, hτT, hTtc, hprod⟩ : ∃ T, tc / 2 < T ∧ T < tc ∧
      1 < D₀ / 2 * (tc / 2) * (Pw T - Pw (tc / 2)) := by
    have hDt : 0 < D₀ / 2 * (tc / 2) := by positivity
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = -(2 * lam / W₀) * (Pw (tc / 2) + 1 / (D₀ / 2 * (tc / 2))) - 1 :=
      ⟨_, rfl⟩
    have ev1 : ∀ᶠ T in 𝓝[<] tc, ρ' T ≤ B := hρ'lim.eventually (Filter.eventually_le_atBot B)
    have ev2 : ∀ᶠ T in 𝓝[<] tc, T ∈ Ioo (tc / 2) tc :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨T, hT1, hT2⟩ := (ev1.and ev2).exists
    refine ⟨T, hT2.1, hT2.2, ?_⟩
    have e1 : W₀ * B = -(2 * lam) * (Pw (tc / 2) + 1 / (D₀ / 2 * (tc / 2))) - W₀ := by
      rw [hB]; field_simp
    have e2 : W₀ * ρ' T ≤ W₀ * B := mul_le_mul_of_nonneg_left hT1 hW₀pos.le
    have e3 : Pw T - Pw (tc / 2) - 1 / (D₀ / 2 * (tc / 2)) =
        (-(W₀ * ρ' T) - 2 * lam * (Pw (tc / 2) + 1 / (D₀ / 2 * (tc / 2)))) / (2 * lam) := by
      rw [hPw T]; field_simp; ring
    have e4 : 0 < Pw T - Pw (tc / 2) - 1 / (D₀ / 2 * (tc / 2)) := by
      rw [e3]; apply div_pos _ (by positivity); nlinarith
    have e5 : 1 / (D₀ / 2 * (tc / 2)) < Pw T - Pw (tc / 2) := by linarith
    rw [div_lt_iff₀ hDt] at e5
    nlinarith
  have hT : 0 < T := by linarith
  have hTtc' : 0 < tc - T := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min tm ((tc - T) / 2) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; exact lt_min htm (by positivity)
  have hη1 : η ≤ tm := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ (tc - T) / 2 := by rw [hη]; exact min_le_right _ _
  -- the reference
  set γ : ℝ → HS := fun t => homS (s + al m) (ρ t) (ρ' t) with hγ
  set U : Set HS := {x : HS | JFree m x ∧ x.2.2.1 ≠ 0} with hUdef
  have hU : IsOpen U :=
    (isOpen_JFree m).inter (isOpen_compl_singleton.preimage (by fun_prop : Continuous fun x : HS => x.2.2.1))
  have hF : ∀ z ∈ U, ContDiffAt ℝ 1 (jf m) z := fun z hz => contDiffAt_jf m hz.1
  have hρmem : ∀ t ∈ Ioo (-η) (T + η), t ∈ Ioo (-tm) tc := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hρT : ∀ t ∈ Icc 0 T, t ∈ Ioo (-tm) tc := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsol : ∀ t ∈ Ioo (-tm) tc, HasDerivAt γ (jf m (γ t)) t ∧ JFree m (γ t) ∧
      al m * ‖(γ t).1‖ < ‖(γ t).2.2.1‖ := by
    intro t ht
    obtain ⟨hpos, -, hd, hd'⟩ := hρ t ht
    exact homS_solves hm hs h1 h2 hpos hd hd'
  have hγY : ∀ t ∈ Ioo (-tm) tc, (γ t).2.2.1 ≠ 0 := by
    intro t ht
    obtain ⟨hpos, -, -, -⟩ := hρ t ht
    exact norm_pos_iff.1 (by rw [show γ t = homS (s + al m) (ρ t) (ρ' t) from rfl,
      norm_homS_Y hpos hY₀]; positivity)
  have hγU : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt γ (jf m (γ t)) t ∧ γ t ∈ U := fun t ht =>
    ⟨(hsol t (hρmem t ht)).1, (hsol t (hρmem t ht)).2.1, hγY t (hρmem t ht)⟩
  obtain ⟨δc, hδc, εc, hεc, Ξ, hΞ, -⟩ :=
    reference_finite_continuation (jf m) U hU hF γ hT hηpos hγU
  obtain ⟨δ1, hδ1, H1⟩ := reference_observable_close (jf m) U hU hF γ hT hηpos hγU
    (φ := WA m) (continuousOn_WA m) (κ := W₀ / 2) (by positivity)
  obtain ⟨δ2, hδ2, H2⟩ := reference_observable_close (jf m) U hU hF γ hT hηpos hγU
    (φ := DA m) ((continuousOn_DA m).mono (fun x hx => hx.1)) (κ := D₀ / 2) (by positivity)
  obtain ⟨δ3, hδ3, H3⟩ := reference_all_solution_open_condition (jf m) U hU hF γ hT hηpos hγU
    (J := Icc 0 T) isCompact_Icc le_rfl
    (O := {x : HS | al m * ‖x.1‖ < ‖x.2.2.1‖})
    (isOpen_lt (by fun_prop) (by fun_prop)) (fun t ht => (hsol t (hρT t ht)).2.2)
  -- the datum
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min δc (min δ1 (min δ2 δ3)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min hδc (lt_min hδ1 (lt_min hδ2 hδ3))
  have hδc' : δ ≤ δc := by rw [hδ]; exact min_le_left _ _
  have hδ1' : δ ≤ δ1 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ2' : δ ≤ δ2 := by
    rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3' : δ ≤ δ3 := by
    rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = δ / 2 := ⟨_, rfl⟩
  have hepos : 0 < e := by rw [he]; positivity
  have hγ0 : γ 0 = homS (s + al m) 1 0 := by
    show homS (s + al m) (ρ 0) (ρ' 0) = _
    rw [hρ0, hρ'0]
  have hdist : dist (datum m s e) (γ 0) = e := by rw [hγ0]; exact datum_dist m s e hepos
  have hball : ∀ d, δ ≤ d → datum m s e ∈ Metric.ball (γ 0) d := by
    intro d hd; rw [Metric.mem_ball, hdist]; rw [he]; linarith
  obtain ⟨hζ0, hζ⟩ := hΞ (datum m s e) (hball δc hδc')
  set ζ : ℝ → HS := Ξ (datum m s e) with hζdef
  have hder' : ∀ t ∈ Ioo (-εc) (T + εc), HasDerivAt ζ (jf m (ζ t)) t := fun t ht => (hζ t ht).2
  have hmem : ∀ t ∈ Ioo (-εc) (T + εc), ζ t ∈ U := fun t ht => (hζ t ht).1
  have hTI : ∀ t ∈ Icc 0 T, t ∈ Ioo (-εc) (T + εc) := by
    intro t ht; constructor <;> linarith [ht.1, ht.2]
  have hder : ∀ t ∈ Icc 0 T, HasDerivAt ζ (jf m (ζ t)) t := fun t ht => hder' t (hTI t ht)
  have hJ : ∀ t ∈ Ioo (-εc) (T + εc), Jang m (ζ t) = 0 := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Ioo (-εc) (T + εc) := ⟨by linarith, by linarith⟩
    rw [Jang_const hm hder' t ht 0 h0, hζ0, datum_Jang]
  have hobsW := H1 ζ (by rw [hζ0]; exact hball δ1 hδ1') hder
  have hobsD := H2 ζ (by rw [hζ0]; exact hball δ2 hδ2') hder
  have hobsO := H3 ζ (by rw [hζ0]; exact hball δ3 hδ3') hder
  -- bounds along the solution
  have hρbd : ∀ t ∈ Icc 0 T, 0 < ρ t ∧ ρ t ≤ 1 := fun t ht =>
    ⟨(hρ t (hρT t ht)).1, (hρ t (hρT t ht)).2.1⟩
  have hWA : ∀ t ∈ Icc 0 T, Wl t ≤ WA m (ζ t) := by
    intro t ht
    obtain ⟨hpos, hle⟩ := hρbd t ht
    have := (abs_lt.1 (hobsW t ht).2).1
    have hg : WA m (γ t) = W₀ / ρ t ^ 2 := by
      rw [show γ t = homS (s + al m) (ρ t) (ρ' t) from rfl, homS_WA hm hs hpos, hW₀]
    rw [hg] at this
    have hρ2 : ρ t ^ 2 ≤ 1 := by nlinarith
    have h3 : W₀ / 2 ≤ W₀ / (2 * ρ t ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have h4 : W₀ / ρ t ^ 2 = 2 * (W₀ / (2 * ρ t ^ 2)) := by field_simp
    rw [hWl]; linarith
  have hWpos : ∀ t ∈ Icc 0 T, 0 < WA m (ζ t) := by
    intro t ht
    have := hWA t ht
    rw [hWl] at this
    have hpos := (hρbd t ht).1
    have : 0 < W₀ / (2 * ρ t ^ 2) := by positivity
    linarith [hWA t ht, hWl t]
  have hDA : ∀ t ∈ Icc 0 T, D₀ / 2 ≤ DA m (ζ t) := by
    intro t ht
    obtain ⟨hpos, hle⟩ := hρbd t ht
    have := (abs_lt.1 (hobsD t ht).2).1
    have hg : DA m (γ t) = D₀ / ρ t := by
      rw [show γ t = homS (s + al m) (ρ t) (ρ' t) from rfl, homS_DA hm hs hpos, hD₀]
    rw [hg] at this
    have h3 : D₀ ≤ D₀ / ρ t := by rw [le_div_iff₀ hpos]; nlinarith
    linarith
  have hfree : ∀ t ∈ Icc 0 T, JFree m (ζ t) := fun t ht => (hmem t (hTI t ht)).1
  have hYne : ∀ t ∈ Icc 0 T, (ζ t).2.2.1 ≠ 0 := fun t ht => (hmem t (hTI t ht)).2
  have hune : ∀ t ∈ Icc 0 T, (ζ t).1 ≠ 0 := fun t ht => (hfree t ht).1
  have hζ0' : ζ 0 = datum m s e := hζ0
  -- crossing test
  have hcross := cross_test (f := fun t => fA (ζ t)) (h := fun t => hA (ζ t))
    (W := fun t => WA m (ζ t)) (D := fun t => DA m (ζ t)) (Wl := Wl) (Pw := Pw)
    (τ := tc / 2) (T := T) (Dlow := D₀ / 2) hτ hτT
    (by rw [hζ0']; exact datum_fA hm hs hepos)
    (by rw [hζ0']; simp [hA, datum, cr])
    (by positivity)
    (fun t ht => by
      have h := hasDerivAt_fA (hder t ht) rfl rfl (hune t ht) (hYne t ht)
      rwa [fdot_eq hm (hune t ht) (hYne t ht) (hJ t (hTI t ht))] at h)
    (fun t ht => hasDerivAt_hA (hder t ht) (hfree t ht) (hYne t ht))
    hWpos
    (fun t ht => lt_of_lt_of_le (by positivity) (hDA t ht))
    (fun t ht => hDA t ⟨ht.1, ht.2.trans hτT.le⟩)
    (fun t ht => by
      have ht' : t ∈ Icc 0 T := ⟨by linarith [ht.1], ht.2⟩
      exact ⟨by rw [hWl]; have := (hρbd t ht').1; positivity, hWA t ht'⟩)
    (fun t ht => by
      have h : t ∈ Ioo (-tm) tc := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hpos, -, hd, hd'⟩ := hρ t h
      have h3 : HasDerivAt (fun t => -W₀ * ρ' t / (2 * lam))
          (-W₀ * (-lam / ρ t ^ 2) / (2 * lam)) t := (hd'.const_mul (-W₀)).div_const (2 * lam)
      have hPwf : Pw = fun t => -W₀ * ρ' t / (2 * lam) := funext hPw
      rw [hPwf, hWl]
      refine h3.congr_deriv ?_
      field_simp)
    hprod
  obtain ⟨σ, hσ, hf0, hfpos, hhσ⟩ := hcross
  have hσI : σ ∈ Icc 0 T := ⟨hσ.1.le, hσ.2.le⟩
  have hmin : min εc T ≤ εc := min_le_left _ _
  refine ⟨min εc T, T, lt_min hεc hT, min_le_right _ _, ζ, ?_, ?_, ?_, ?_, σ, hσ, hf0, hfpos,
    ?_, ?_, hobsO σ hσI⟩
  · intro t ht
    have ht' : t ∈ Ioo (-εc) (T + εc) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hder' t ht', (hmem t ht').1, (hmem t ht').2⟩
  · rw [hζ0']; exact datum_rev m s e
  · exact hJ 0 ⟨by linarith, by linarith⟩
  · rw [hζ0']; exact datum_energy hm s e
  · rw [fdot_eq hm (hune σ hσI) (hYne σ hσI) (hJ σ (hTI σ hσI))]
    exact neg_neg_of_pos (mul_pos (hWpos σ hσI) hhσ)
  · have hW := hWpos σ hσI
    have hu : 0 < ‖(ζ σ).1‖ := norm_pos_iff.2 (hune σ hσI)
    have hY : 0 < ‖(ζ σ).2.2.1‖ := norm_pos_iff.2 (hYne σ hσI)
    have hpos : 0 < 1 / ‖(ζ σ).1‖ ^ 2 + nu m / (eta m * ‖(ζ σ).2.2.1‖ ^ 2) := by positivity
    unfold WA at hW
    by_contra hg
    replace hg := not_lt.1 hg
    nlinarith [mul_nonneg hg hpos.le]

private theorem cr_neg_l (a b : ℂ) : cr (-a) b = -cr a b := by simp [cr]
private theorem cr_neg_r (a b : ℂ) : cr a (-b) = -cr a b := by simp [cr]

/-- Even extension and the symmetric window `[-b₀, b₀]` with exactly the zeros `±σ`
(`even_extension` with `revL`, `neg_right_of_simple_zero`, `area_rate_at_zero`). -/
theorem bb_core {m : Mass} (hm : PositiveMass m) :
    ∃ T' > (0:ℝ), ∃ ζ : ℝ → HS,
      (∀ t ∈ Ioo (-T') T', HasDerivAt ζ (jf m (ζ t)) t ∧ JFree m (ζ t)) ∧
      Jang m (ζ 0) = 0 ∧ energyJ m (ζ 0) < 0 ∧
      ∃ σ b₀ : ℝ, 0 < σ ∧ σ < b₀ ∧ b₀ < T' ∧
        (∀ t ∈ Icc (-b₀) b₀, cr (ζ t).2.2.1 (ζ t).1 = 0 ↔ t = -σ ∨ t = σ) ∧
        Middle (jq m (ζ (-σ))) 1 ∧ Middle (jq m (ζ σ)) 1 ∧
        (∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => cr (ζ t).2.2.1 (ζ t).1) d (-σ)) ∧
        (∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => cr (ζ t).2.2.1 (ζ t).1) d σ) := by
  obtain ⟨ε, T, hε, hεT, ζ, hζ, hrev, hJ0, hH0, σ, hσ, hf0, hfpos, hfd, hg, hR⟩ :=
    bb_forward hm
  have hT : 0 < T := by linarith
  have hσ0 := hσ.1
  have hσT := hσ.2
  have hσε : σ ∈ Ioo (-ε) T := ⟨by linarith, hσT⟩
  have hR' : ∀ x, jf m (revL x) = -revL (jf m x) := by
    intro x; rw [revL_apply, revL_apply, jf_revS]
  have h0 : revL (ζ 0) = ζ 0 := by rw [revL_apply]; exact hrev
  have hext := even_extension (jf m) revL hR' hε hεT (fun t ht => (hζ t ht).1)
    (fun t ht => contDiffAt_jf m (hζ t ht).2.1) h0
  set ζe : ℝ → HS := fun t => if 0 ≤ t then ζ t else revL (ζ (-t)) with hζe
  have hpos : ∀ t, 0 ≤ t → ζe t = ζ t := fun t ht => by simp [hζe, ht]
  have hneg : ∀ t, t < 0 → ζe t = revS (ζ (-t)) := fun t ht => by
    simp [hζe, not_le.2 ht, revL_apply]
  have hfreeE : ∀ t ∈ Ioo (-T) T, JFree m (ζe t) := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · rw [hpos t h]; exact (hζ t ⟨by linarith [ht.1], ht.2⟩).2.1
    · rw [hneg t h, JFree_revS]; exact (hζ (-t) ⟨by linarith [ht.1], by linarith [ht.1]⟩).2.1
  -- the area along the original solution
  have hnorm : ∀ t ∈ Ioo (-ε) T, 0 < ‖(ζ t).1‖ * ‖(ζ t).2.2.1‖ := fun t ht =>
    mul_pos (norm_pos_iff.2 (hζ t ht).2.1.1) (norm_pos_iff.2 (hζ t ht).2.2)
  have hcrσ : cr (ζ σ).2.2.1 (ζ σ).1 = 0 := by
    rw [cr_eq_fA, hf0, mul_zero]
  have hdA : HasDerivAt (fun t => cr (ζ t).2.2.1 (ζ t).1)
      (‖(ζ σ).2.2.1‖ * ‖(ζ σ).1‖ * fdot (ζ σ)) σ := by
    have := hasDerivAt_area (hζ σ hσε).1 rfl rfl
    rwa [area_rate_at_zero (hζ σ hσε).2.1.1 (hζ σ hσε).2.2 hcrσ] at this
  have hdneg : ‖(ζ σ).2.2.1‖ * ‖(ζ σ).1‖ * fdot (ζ σ) < 0 := by
    have := hnorm σ hσε
    nlinarith
  obtain ⟨b, hb, hbneg⟩ := neg_right_of_simple_zero hσT hdA hdneg hcrσ
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = (σ + b) / 2 := ⟨_, rfl⟩
  have hσb₀ : σ < b₀ := by rw [hb₀]; linarith [hb.1]
  have hb₀b : b₀ < b := by rw [hb₀]; linarith [hb.1]
  have hb₀T : b₀ < T := by linarith [hb.2]
  have hzp : ∀ t, 0 ≤ t → t ≤ b₀ → (cr (ζ t).2.2.1 (ζ t).1 = 0 ↔ t = σ) := by
    intro t ht0 htb
    rcases lt_trichotomy t σ with h | h | h
    · have := hnorm t ⟨by linarith, by linarith⟩
      have h2 := hfpos t ⟨ht0, h⟩
      rw [cr_eq_fA]
      constructor
      · intro hh; exfalso; nlinarith
      · intro hh; exact absurd hh h.ne
    · subst h; exact ⟨fun _ => rfl, fun _ => hcrσ⟩
    · have := hbneg t ⟨h, by linarith⟩
      constructor
      · intro hh; linarith
      · intro hh; exact absurd hh h.ne'
  have hcE : ∀ t, t < 0 → cr (ζe t).2.2.1 (ζe t).1 = cr (ζ (-t)).2.2.1 (ζ (-t)).1 := by
    intro t ht; rw [hneg t ht]; rfl
  have hMid : Middle (jq m (ζ σ)) 1 := by
    apply middle_one_jq hm (hζ σ hσε).2.1 hcrσ _ hR
    rw [dt_eq_gA]
    exact mul_neg_of_pos_of_neg (by simpa [mul_comm] using hnorm σ hσε) hg
  refine ⟨T, hT, ζe, fun t ht => ⟨hext t ht, hfreeE t ht⟩, ?_, ?_, σ, b₀, hσ0, hσb₀, hb₀T, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hpos 0 le_rfl]; exact hJ0
  · rw [hpos 0 le_rfl]; exact hH0
  · intro t ht
    rcases le_or_gt 0 t with h | h
    · rw [hpos t h, hzp t h ht.2]
      constructor
      · intro e; exact Or.inr e
      · rintro (e | e) <;> linarith
    · rw [hcE t h]
      have := hzp (-t) (by linarith) (by linarith [ht.1])
      rw [this]
      constructor
      · intro e; exact Or.inl (by linarith)
      · rintro (e | e) <;> linarith
  · rw [hneg (-σ) (by linarith), neg_neg]; exact hMid
  · rw [hpos σ hσ0.le]; exact hMid
  · refine ⟨cr (ζe (-σ)).2.2.2 (ζe (-σ)).1 + cr (ζe (-σ)).2.2.1 (ζe (-σ)).2.1, ?_,
      hasDerivAt_area (hext (-σ) ⟨by linarith, by linarith⟩) rfl rfl⟩
    rw [hneg (-σ) (by linarith), neg_neg]
    show cr (-(ζ σ).2.2.2) (ζ σ).1 + cr (ζ σ).2.2.1 (-(ζ σ).2.1) ≠ 0
    rw [cr_neg_l, cr_neg_r, ← neg_add,
      area_rate_at_zero (hζ σ hσε).2.1.1 (hζ σ hσε).2.2 hcrσ]
    have := hdneg
    intro hh; linarith
  · refine ⟨cr (ζe σ).2.2.2 (ζe σ).1 + cr (ζe σ).2.2.1 (ζe σ).2.1, ?_,
      hasDerivAt_area (hext σ ⟨by linarith, hσT⟩) rfl rfl⟩
    rw [hpos σ hσ0.le, area_rate_at_zero (hζ σ hσε).2.1.1 (hζ σ hσε).2.2 hcrσ]
    exact hdneg.ne

/-- The word `BB` (`wordRealizable_of_jac` with `times = ![-σ, σ]`). -/
theorem same_word_one (m : Mass) (hm : PositiveMass m) : WordRealizable m ![1, 1] := by
  obtain ⟨T, hT, ζ, hζ, hJ, hH, σ, b₀, hσ, hσb, hbT, hz, hm1, hm2, hd1, hd2⟩ := bb_core hm
  have hb0 : 0 < b₀ := by linarith
  refine wordRealizable_of_jac hm (a := -T) (b := T) (fun t ht => (hζ t ht).1)
    (fun t ht => (hζ t ht).2) (t₁ := 0) ⟨by linarith, hT⟩ hJ hH (n := 2) ![1, 1]
    (lo := -b₀) (hi := b₀) (by linarith) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ?_ ?_ ![-σ, σ] ?_ ?_ ?_ ?_ ?_
  · intro h
    have := (hz (-b₀) ⟨le_rfl, by linarith⟩).1 h
    rcases this with e | e <;> linarith
  · intro h
    have := (hz b₀ ⟨by linarith, le_rfl⟩).1 h
    rcases this with e | e <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  · intro t ht
    rw [hz t ht, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rintro (e | e) <;> simp [e]
  · intro i
    fin_cases i
    · simpa using hm1
    · simpa using hm2
  · intro i
    fin_cases i
    · simpa using hd1
    · simpa using hd2

end ACS4.Two
