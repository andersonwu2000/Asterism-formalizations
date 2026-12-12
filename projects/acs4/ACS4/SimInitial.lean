import ACS4.GenericOdd
import ACS4.McGehee
import ACS4.RadialKepler

/-!
# Simultaneous radial fall: reference, transverse variation, initial segment

Reference `γ(t) = (-r, -ṙ, r, ṙ)` (real parts of a unit radial Kepler solution `r` with
`r 0 = 1/2`, `ṙ 0 = -A`), transverse (imaginary) variation, divided observables, and the
initial-segment theorem for nearby solutions of `helioField a c ε`.
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-! ### Line derivatives -/

theorem hasDerivAt_line_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (h : E)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f x h) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • h) h 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const h).const_add x
    simpa using this
  have hx : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • h) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  have := HasFDerivAt.comp_hasDerivAt (0:ℝ) hx hl
  exact this

theorem fderiv_eq_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x h : E} {D : F}
    (hf : DifferentiableAt ℝ f x) (hD : HasDerivAt (fun s : ℝ => f (x + s • h)) D 0) :
    fderiv ℝ f x h = D :=
  (hasDerivAt_line_fderiv h hf).unique hD

/-! ### Joint `C²` regularity and the parameter-augmented field -/

theorem contDiffAt_helioField_two (a c : ℝ) (x : ℝ × HState) (h : HelioFree x.2) :
    ContDiffAt ℝ 2 (fun x : ℝ × HState => helioField a c x.1 x.2) x := by
  have cu : ContDiff ℝ 2 (fun x : ℝ × HState => x.2.1) := by fun_prop
  have cdu : ContDiff ℝ 2 (fun x : ℝ × HState => x.2.2.1) := by fun_prop
  have cv : ContDiff ℝ 2 (fun x : ℝ × HState => x.2.2.2.1) := by fun_prop
  have cdv : ContDiff ℝ 2 (fun x : ℝ × HState => x.2.2.2.2) := by fun_prop
  have ce : ContDiff ℝ 2 (fun x : ℝ × HState => x.1) := by fun_prop
  have ku := contDiffAt_kern_n (cu.contDiffAt (x := x)) h.1
  have kv := contDiffAt_kern_n (cv.contDiffAt (x := x)) h.2.1
  have kvu := contDiffAt_kern_n ((cv.sub cu).contDiffAt (x := x)) (sub_ne_zero.2 h.2.2)
  have kuv := contDiffAt_kern_n ((cu.sub cv).contDiffAt (x := x))
    (sub_ne_zero.2 (Ne.symm h.2.2))
  have hA : ContDiffAt ℝ 2 (fun x : ℝ × HState => 1 + x.1 * a) x :=
    (contDiffAt_const.add (ce.mul contDiff_const).contDiffAt)
  have hC : ContDiffAt ℝ 2 (fun x : ℝ × HState => 1 + x.1 * c) x :=
    (contDiffAt_const.add (ce.mul contDiff_const).contDiffAt)
  have hA' : ContDiffAt ℝ 2 (fun x : ℝ × HState => x.1 * a) x :=
    (ce.mul contDiff_const).contDiffAt
  have hC' : ContDiffAt ℝ 2 (fun x : ℝ × HState => x.1 * c) x :=
    (ce.mul contDiff_const).contDiffAt
  unfold helioField
  refine ContDiffAt.prodMk cdu.contDiffAt (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk
    cdv.contDiffAt ?_))
  · exact (hA.neg.smul ku).add (hC'.smul (kvu.sub kv))
  · exact (hC.neg.smul kv).add (hA'.smul (kuv.sub ku))

/-- The field with the parameter `ε` as a frozen extra coordinate. -/
def simAugField (a c : ℝ) (z : ℝ × HState) : ℝ × HState := (0, helioField a c z.1 z.2)

/-- Reflection acting on the state only. -/
def simAugReflect : (ℝ × HState) →L[ℝ] (ℝ × HState) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap helioReflect

theorem simAugReflect_apply (z : ℝ × HState) :
    simAugReflect z = (z.1, helioReflect z.2) := rfl

theorem simAugReflect_norm (z : ℝ × HState) : ‖simAugReflect z‖ = ‖z‖ := by
  rw [simAugReflect_apply, Prod.norm_def (z.1, helioReflect z.2), Prod.norm_def z]
  simp only [helioReflect_norm]

theorem simAugField_reflect (a c : ℝ) (z : ℝ × HState) :
    simAugField a c (simAugReflect z) = simAugReflect (simAugField a c z) := by
  simp [simAugReflect_apply, simAugField, helioField_reflect]

theorem simAug_fderiv (a c : ℝ) {s h : HState} (hs : HelioFree s) :
    fderiv ℝ (simAugField a c) ((0:ℝ), s) ((0:ℝ), h) =
      ((0:ℝ), fderiv ℝ (helioField a c 0) s h) := by
  have hd : DifferentiableAt ℝ (simAugField a c) ((0:ℝ), s) :=
    (contDiffAt_const.prodMk (contDiffAt_helioField_two a c ((0:ℝ), s) hs)).differentiableAt
      (by norm_num)
  apply fderiv_eq_of_line hd
  have e : (fun τ : ℝ => simAugField a c (((0:ℝ), s) + τ • ((0:ℝ), h))) =
      fun τ => ((0:ℝ), helioField a c 0 (s + τ • h)) := by
    funext τ; simp [simAugField]
  rw [e]
  exact (hasDerivAt_const _ _).prodMk (hasDerivAt_line_fderiv h
    ((contDiffAt_helioField_fixed_two a c 0 s hs).differentiableAt (by norm_num)))

/-- **Parameterized odd divided approximation.**  For `ε` small, solutions of
`helioField a c ε` launched from `x` with `helioReflect x` also near the reference
(`ε = 0`, fixed by the reflection) have their divided odd observables uniformly close to the
linearization along the variation `v`. -/
theorem helio_param_odd_divided (a c : ℝ) (γ v : ℝ → HState)
    {T η σ : ℝ} (hT : 0 < T) (hη : 0 < η) (hσ : 0 < σ)
    (hγ : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt γ (helioField a c 0 (γ t)) t ∧ HelioFree (γ t))
    (hRγ : ∀ t ∈ Icc (0:ℝ) T, helioReflect (γ t) = γ t)
    (hv : ContinuousOn v (Icc 0 T))
    (dv : ∀ t ∈ Ico 0 T,
      HasDerivAt v ((fderiv ℝ (helioField a c 0) (γ t)) (v t)) t)
    (φ : HState → ℝ) {O : Set HState} (hO : IsOpen O) (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z)
    (hodd : ∀ z ∈ O, φ (helioReflect z) = -φ z) (hmem : ∀ t ∈ Icc (0:ℝ) T, γ t ∈ O) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ε : ℝ, |ε| < δ → ∀ x : HState,
      x ∈ Metric.ball (γ 0) δ → helioReflect x ∈ Metric.ball (γ 0) δ → ∀ p : ℝ, p ≠ 0 →
      ‖(2 * p)⁻¹ • (x - helioReflect x) - v 0‖ ≤ κ → ∀ ζ : ℝ → HState,
      (∀ t ∈ Icc 0 T, HasDerivAt ζ (helioField a c ε (ζ t)) t) → ζ 0 = x →
      ∀ t ∈ Icc 0 T, |φ (ζ t) / p - (fderiv ℝ φ (γ t)) (v t)| < σ := by
  have hIoo : ∀ t ∈ Icc (0:ℝ) T, t ∈ Ioo (-η) (T + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF : ∀ z ∈ {z : ℝ × HState | HelioFree z.2}, ContDiffAt ℝ 2 (simAugField a c) z :=
    fun z hz => contDiffAt_const.prodMk (contDiffAt_helioField_two a c z hz)
  have hU : IsOpen {z : ℝ × HState | HelioFree z.2} := isOpen_helioFree.preimage continuous_snd
  obtain ⟨κ, hκ, δ, hδ, H⟩ := Generic.odd_divided_approximation (simAugField a c)
    {z : ℝ × HState | HelioFree z.2} hU hF simAugReflect simAugReflect_norm
    (fun z _ => simAugField_reflect a c z) (fun t => ((0:ℝ), γ t)) (fun t => ((0:ℝ), v t))
    hT hη hσ
    (fun t ht => ⟨(hasDerivAt_const t (0:ℝ)).prodMk (hγ t ht).1, (hγ t ht).2⟩)
    (fun t ht => by simp [simAugReflect_apply, hRγ t ht])
    (continuousOn_const.prodMk hv)
    (fun t ht => by
      have h1 := (hasDerivAt_const t (0:ℝ)).prodMk (dv t ht)
      have h2 := simAug_fderiv a c (s := γ t) (h := v t) (hγ t (hIoo t (Ico_subset_Icc_self ht))).2
      rw [h2]
      exact h1)
    (fun z => φ z.2) (O := {z : ℝ × HState | z.2 ∈ O}) (hO.preimage continuous_snd)
    (fun z hz => (hφ z.2 hz).comp z contDiffAt_snd)
    (fun z hz => by simpa [simAugReflect_apply] using hodd z.2 hz)
    (fun t ht => hmem t ht)
  refine ⟨κ, hκ, δ, hδ, ?_⟩
  intro ε hε x hx hRx p hp hk ζ hζ hζ0 t ht
  have hball : ∀ y : HState, y ∈ Metric.ball (γ 0) δ →
      ((ε, y) : ℝ × HState) ∈ Metric.ball (((0:ℝ), γ 0) : ℝ × HState) δ := by
    intro y hy
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hε, Metric.mem_ball.1 hy⟩
  have key := H (ε, x) (hball x hx) (by simpa [simAugReflect_apply] using hball _ hRx) p hp
    (by
      have : (2 * p)⁻¹ • (((ε, x) : ℝ × HState) - simAugReflect (ε, x)) - ((0:ℝ), v 0) =
          ((0:ℝ), (2 * p)⁻¹ • (x - helioReflect x) - v 0) := by
        simp [simAugReflect_apply]
      rw [this, Prod.norm_def]
      simpa using hk)
    (fun s => (ε, ζ s))
    (fun s hs => (hasDerivAt_const s ε).prodMk (hζ s hs))
    (by simp [hζ0]) t ht
  have hfd : fderiv ℝ (fun z : ℝ × HState => φ z.2) ((0:ℝ), γ t) ((0:ℝ), v t) =
      fderiv ℝ φ (γ t) (v t) := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ (γ t)) (((0:ℝ), γ t).2) :=
      ((hφ _ (hmem t ht)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := h1.comp ((0:ℝ), γ t) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := HState))
    rw [show (fun z : ℝ × HState => φ z.2) = φ ∘ Prod.snd from rfl, h2.fderiv]
    rfl
  simpa [hfd] using key

/-! ### The radial reference -/

/-- A unit radial Kepler solution with `r 0 = 1/2`, `ṙ 0 = -A`, positive on `(-η, T+η)`. -/
def SimRef (A T η : ℝ) (r rv : ℝ → ℝ) : Prop :=
  r 0 = 1 / 2 ∧ rv 0 = -A ∧ ∀ t ∈ Ioo (-η) (T + η), 0 < r t ∧ HasDerivAt r (rv t) t ∧
    HasDerivAt rv (-1 / (r t) ^ 2) t ∧ rv t ^ 2 / 2 - 1 / r t = A ^ 2 / 2 - 2

/-- The radial fall collides in finite time (negative energy, or zero energy and `A > 0`). -/
theorem sim_collision_exists {A : ℝ} (hE : A ^ 2 / 2 - 2 ≤ 0)
    (hE0 : A ^ 2 / 2 - 2 = 0 → 0 < A) :
    ∃ l, RadialForwardCollision 1 (1 / 2) (-A) l := by
  refine radial_forward_collision_of_zero 1 (1 / 2) (-A) one_pos (by norm_num)
    (radial_forward_zero_exists 1 (1 / 2) (-A) one_pos (by norm_num) ?_)
  rcases hE.lt_or_eq with h | h
  · left; nlinarith
  · right
    refine ⟨by nlinarith, by linarith [hE0 h]⟩

theorem simRef_exists {A : ℝ} {T : ℝ} (hT : 0 < T)
    (hlt : T < radialCollisionTime 1 (1 / 2) (-A)) :
    ∃ η > (0 : ℝ), ∃ r rv : ℝ → ℝ, SimRef A T η r rv := by
  obtain ⟨η, hη, R, Rv, h0, h1, h2⟩ := radial_kepler_exists_before_collision 1 (1 / 2) (-A)
    one_pos (by norm_num) hT (fun _ => hlt)
  refine ⟨η, hη, R, Rv, h0, h1, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h2 t ht
  refine ⟨a1, a2, a3, ?_⟩
  rw [a4]; ring

section Ref

variable {A T η : ℝ} {r rv : ℝ → ℝ}

theorem simRef_continuousOn (h : SimRef A T η r rv) :
    ContinuousOn r (Ioo (-η) (T + η)) ∧ ContinuousOn rv (Ioo (-η) (T + η)) :=
  ⟨fun t ht => (h.2.2 t ht).2.1.continuousAt.continuousWithinAt,
   fun t ht => (h.2.2 t ht).2.2.1.continuousAt.continuousWithinAt⟩

/-- Inward speed: `ṙ < 0` for `t > 0`. -/
theorem simRef_rv_neg (h : SimRef A T η r rv) (hA : 0 ≤ A) (hT : 0 < T) (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) (ht0 : 0 < t) : rv t < 0 := by
  have h0 : (0:ℝ) ∈ Ioo (-η) (T + η) := ⟨by linarith, by linarith⟩
  have hanti : StrictAntiOn rv (Ioo (-η) (T + η)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (simRef_continuousOn h).2
    intro x hx
    rw [interior_Ioo] at hx
    rw [(h.2.2 x hx).2.2.1.deriv]
    have := (h.2.2 x hx).1
    have : 0 < (r x) ^ 2 := by positivity
    rw [neg_div]; exact neg_neg_of_pos (div_pos one_pos this)
  have := hanti h0 ht ht0
  rw [h.2.1] at this
  linarith

/-- Energy: `r ṙ² = 2 + 2 E r`, `E = A²/2 - 2`. -/
theorem simRef_energy (h : SimRef A T η r rv) {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) :
    r t * rv t ^ 2 = 2 + 2 * (A ^ 2 / 2 - 2) * r t := by
  obtain ⟨hr, -, -, he⟩ := h.2.2 t ht
  have hr' : r t ≠ 0 := hr.ne'
  field_simp at he
  nlinarith [he]

/-- The radial speed variable `ν = √r · (-ṙ)`. -/
def simNu (r rv : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (r t) * (-rv t)

theorem simNu_sq (h : SimRef A T η r rv) {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) :
    simNu r rv t ^ 2 = 2 + 2 * (A ^ 2 / 2 - 2) * r t := by
  unfold simNu
  rw [mul_pow, Real.sq_sqrt (h.2.2 t ht).1.le, neg_sq]
  exact simRef_energy h ht

theorem simNu_gt_one (h : SimRef A T η r rv) (hA : 0 ≤ A) (hT : 0 < T) (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) (ht0 : 0 < t) (hE : 1 < 2 + 2 * (A ^ 2 / 2 - 2) * r t) :
    1 < simNu r rv t := by
  have hpos : 0 < simNu r rv t :=
    mul_pos (Real.sqrt_pos.2 (h.2.2 t ht).1) (neg_pos.2 (simRef_rv_neg h hA hT hη ht ht0))
  have := simNu_sq h ht
  by_contra hc
  rw [not_lt] at hc
  nlinarith

end Ref

/-! ### The reference `γ` and the transverse variation -/

theorem helioField_zero_eps (a c : ℝ) (s : HState) :
    helioField a c 0 s = (s.2.1, -kern s.1, s.2.2.2, -kern s.2.2.1) := by
  simp [helioField]

theorem kern_ofReal_pos {x : ℝ} (hx : 0 < x) : kern (x : ℂ) = (((x ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp only [kern, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, Complex.real_smul]
  push_cast
  field_simp

/-- The reference `γ t = (-r, -ṙ, r, ṙ)`. -/
def simGamma (r rv : ℝ → ℝ) (t : ℝ) : HState :=
  (((-r t : ℝ) : ℂ), ((-rv t : ℝ) : ℂ), ((r t : ℝ) : ℂ), ((rv t : ℝ) : ℂ))

theorem simGamma_free {r rv : ℝ → ℝ} {t : ℝ} (hr : 0 < r t) : HelioFree (simGamma r rv t) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [simGamma, hr.ne']
  · simp [simGamma, hr.ne']
  · intro h
    have h' := congrArg Complex.re h
    simp [simGamma] at h'
    linarith

theorem simGamma_reflect (r rv : ℝ → ℝ) (t : ℝ) :
    helioReflect (simGamma r rv t) = simGamma r rv t := by
  simp [helioReflect_apply, simGamma, Complex.conj_ofReal]

theorem simGamma_hasDerivAt (a c : ℝ) {A T η : ℝ} {r rv : ℝ → ℝ} (h : SimRef A T η r rv) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) :
    HasDerivAt (simGamma r rv) (helioField a c 0 (simGamma r rv t)) t := by
  obtain ⟨hr, h1, h2, -⟩ := h.2.2 t ht
  have d1 := h1.neg.ofReal_comp
  have d2 := h2.neg.ofReal_comp
  have d3 := h1.ofReal_comp
  have d4 := h2.ofReal_comp
  have key := d1.prodMk (d2.prodMk (d3.prodMk d4))
  refine HasDerivAt.congr_deriv (f := simGamma r rv) key ?_
  have e1 : kern ((r t : ℝ) : ℂ) = (((r t ^ 2)⁻¹ : ℝ) : ℂ) := kern_ofReal_pos hr
  have e2 : kern (((-r t : ℝ)) : ℂ) = -(((r t ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, kern_neg, e1]
  rw [helioField_zero_eps]
  simp only [simGamma]
  rw [e1, e2]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · simp only [neg_neg]
    congr 1; rw [neg_div, neg_neg, one_div]
  · rw [← Complex.ofReal_neg]; congr 1; rw [neg_div, one_div]

theorem hasDerivAt_kern_line {z w : ℂ} (hz : z ≠ 0) (hw : (star z * w).re = 0) :
    HasDerivAt (fun τ : ℝ => kern (z + τ • w)) (((‖z‖ ^ 3)⁻¹ : ℝ) • w) 0 := by
  have hf : HasDerivAt (fun τ : ℝ => z + τ • w) w 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
    simpa using this
  have hz' : (z + (0:ℝ) • w) ≠ 0 := by simpa using hz
  have hn := hasDerivAt_norm_cplx hf hz'
  have h0 : (star (z + (0:ℝ) • w) * w).re / ‖z + (0:ℝ) • w‖ = 0 := by
    rw [zero_smul, add_zero, hw, zero_div]
  have hn' : HasDerivAt (fun τ : ℝ => ‖z + τ • w‖) 0 0 := hn.congr_deriv h0
  have hz3 : ‖z + (0:ℝ) • w‖ ^ 3 ≠ 0 := by
    simpa using pow_ne_zero 3 (norm_ne_zero_iff.2 hz)
  have hp := (hn'.pow 3).inv hz3
  have hs := hp.smul hf
  refine HasDerivAt.congr_deriv hs ?_
  simp

/-- The transverse (imaginary) variation `(i p, i p', i q, i q')`. -/
def tVar (p dp q dq : ℝ → ℝ) (t : ℝ) : HState :=
  (((p t : ℝ) : ℂ) * Complex.I, ((dp t : ℝ) : ℂ) * Complex.I, ((q t : ℝ) : ℂ) * Complex.I,
    ((dq t : ℝ) : ℂ) * Complex.I)

section Variation

variable {A T η : ℝ} {r rv : ℝ → ℝ}

theorem tVar_variational (a c : ℝ) (h : SimRef A T η r rv) {p dp q dq : ℝ → ℝ}
    (hp : ∀ t ∈ Ioo (-η) (T + η), HasDerivAt p (dp t) t ∧ HasDerivAt dp (-(p t) / (r t) ^ 3) t)
    (hq : ∀ t ∈ Ioo (-η) (T + η), HasDerivAt q (dq t) t ∧ HasDerivAt dq (-(q t) / (r t) ^ 3) t)
    {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) :
    HasDerivAt (tVar p dp q dq)
      ((fderiv ℝ (helioField a c 0) (simGamma r rv t)) (tVar p dp q dq t)) t := by
  have hr := (h.2.2 t ht).1
  obtain ⟨p1, p2⟩ := hp t ht
  obtain ⟨q1, q2⟩ := hq t ht
  have hfree := simGamma_free (r := r) (rv := rv) hr
  -- derivative of the variation
  have key := ((p1.ofReal_comp.mul_const Complex.I).prodMk
    ((p2.ofReal_comp.mul_const Complex.I).prodMk
    ((q1.ofReal_comp.mul_const Complex.I).prodMk (q2.ofReal_comp.mul_const Complex.I))))
  -- derivative along the line
  set x := simGamma r rv t with hx
  set hv := tVar p dp q dq t with hhv
  have hline : HasDerivAt (fun τ : ℝ => helioField a c 0 (x + τ • hv))
      (hv.2.1, -(((‖x.1‖ ^ 3)⁻¹ : ℝ) • hv.1), hv.2.2.2, -(((‖x.2.2.1‖ ^ 3)⁻¹ : ℝ) • hv.2.2.1)) 0 := by
    have e : (fun τ : ℝ => helioField a c 0 (x + τ • hv)) = fun τ : ℝ =>
        ((x.2.1 + τ • hv.2.1), -kern (x.1 + τ • hv.1), (x.2.2.2 + τ • hv.2.2.2),
          -kern (x.2.2.1 + τ • hv.2.2.1)) := by
      funext τ; rw [helioField_zero_eps]; rfl
    rw [e]
    have l1 : HasDerivAt (fun τ : ℝ => x.2.1 + τ • hv.2.1) hv.2.1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const hv.2.1).const_add x.2.1
    have l2 : HasDerivAt (fun τ : ℝ => x.2.2.2 + τ • hv.2.2.2) hv.2.2.2 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const hv.2.2.2).const_add x.2.2.2
    have k1 := hasDerivAt_kern_line (z := x.1) (w := hv.1) hfree.1 (by
      simp [hx, hhv, simGamma, tVar, Complex.mul_re, Complex.mul_im])
    have k2 := hasDerivAt_kern_line (z := x.2.2.1) (w := hv.2.2.1) hfree.2.1 (by
      simp [hx, hhv, simGamma, tVar, Complex.mul_re, Complex.mul_im])
    exact l1.prodMk (k1.neg.prodMk (l2.prodMk k2.neg))
  have hd : DifferentiableAt ℝ (helioField a c 0) x :=
    (contDiffAt_helioField_fixed_two a c 0 x hfree).differentiableAt (by norm_num)
  have hfd := fderiv_eq_of_line hd hline
  rw [hfd]
  refine HasDerivAt.congr_deriv (f := tVar p dp q dq) key ?_
  have n1 : ‖x.1‖ = r t := by simp [hx, simGamma, abs_of_pos hr]
  have n2 : ‖x.2.2.1‖ = r t := by simp [hx, simGamma, abs_of_pos hr]
  rw [n1, n2]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · simp only [hhv, tVar, Complex.real_smul]
    push_cast
    ring
  · simp only [hhv, tVar, Complex.real_smul]
    push_cast
    ring

end Variation

/-! ### The transverse solution `w = r ℓ ∫ r⁻²` -/

/-- `∫₀ᵗ r⁻²`. -/
def simI (r : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, ((r s) ^ 2)⁻¹

/-- The solution of `w'' = -w/r³` with `w 0 = 0`, `w' 0 = 1`: `w = r ℓ ∫ r⁻²`, `ℓ = r 0 = 1/2`. -/
def simW (r : ℝ → ℝ) (t : ℝ) : ℝ := (1 / 2) * r t * simI r t

/-- Its derivative. -/
def simWd (r rv : ℝ → ℝ) (t : ℝ) : ℝ := (1 / 2) * (rv t * simI r t + (r t)⁻¹)

section Transverse

variable {A T η : ℝ} {r rv : ℝ → ℝ}

theorem simI_hasDerivAt (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) : HasDerivAt (simI r) (((r t) ^ 2)⁻¹) t := by
  have h0 : (0:ℝ) ∈ Ioo (-η) (T + η) := ⟨by linarith, by linarith⟩
  have hc : ContinuousOn (fun s => ((r s) ^ 2)⁻¹) (Ioo (-η) (T + η)) := by
    apply ContinuousOn.inv₀ ((simRef_continuousOn h).1.pow 2)
    intro s hs
    exact pow_ne_zero 2 (h.2.2 s hs).1.ne'
  have hint : IntervalIntegrable (fun s => ((r s) ^ 2)⁻¹) MeasureTheory.volume 0 t :=
    (hc.mono (Set.OrdConnected.uIcc_subset (Set.ordConnected_Ioo) h0 ht)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem simI_pos (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) (ht0 : 0 < t) : 0 < simI r t := by
  have h0 : (0:ℝ) ∈ Ioo (-η) (T + η) := ⟨by linarith, by linarith⟩
  have hc : ContinuousOn (fun s => ((r s) ^ 2)⁻¹) (Ioo (-η) (T + η)) := by
    apply ContinuousOn.inv₀ ((simRef_continuousOn h).1.pow 2)
    intro s hs
    exact pow_ne_zero 2 (h.2.2 s hs).1.ne'
  have hint : IntervalIntegrable (fun s => ((r s) ^ 2)⁻¹) MeasureTheory.volume 0 t :=
    (hc.mono (Set.OrdConnected.uIcc_subset (Set.ordConnected_Ioo) h0 ht)).intervalIntegrable
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun s hs => ?_) ht0
  have hs' : s ∈ Ioo (-η) (T + η) := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  exact inv_pos.2 (pow_pos (h.2.2 s hs').1 2)

theorem simW_hasDerivAt (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) :
    HasDerivAt (simW r) (simWd r rv t) t ∧
      HasDerivAt (simWd r rv) (-(simW r t) / (r t) ^ 3) t := by
  obtain ⟨hr, h1, h2, -⟩ := h.2.2 t ht
  have hI := simI_hasDerivAt h hT hη ht
  have hr0 : r t ≠ 0 := hr.ne'
  constructor
  · have := ((h1.const_mul (1 / 2 : ℝ)).mul hI)
    refine HasDerivAt.congr_deriv (f := simW r) this ?_
    simp only [simWd]
    field_simp
  · have h3 := (h2.mul hI)
    have h4 := h1.inv hr0
    have := ((h3.add h4).const_mul (1 / 2 : ℝ))
    refine HasDerivAt.congr_deriv (f := simWd r rv) this ?_
    simp only [simW]
    field_simp
    ring

theorem simW_zero : simW r 0 = 0 := by
  simp [simW, simI]

theorem simWd_zero (h : SimRef A T η r rv) : simWd r rv 0 = 1 := by
  simp [simWd, simI, h.1]

theorem simW_pos (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) (ht0 : 0 < t) : 0 < simW r t := by
  have := (h.2.2 t ht).1
  have := simI_pos h hT hη ht ht0
  unfold simW; positivity

/-- The Wronskian-type constant: `r w' - w ṙ = 1/2`. -/
theorem simW_wronskian (h : SimRef A T η r rv) {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) :
    r t * simWd r rv t - simW r t * rv t = 1 / 2 := by
  have hr0 : r t ≠ 0 := (h.2.2 t ht).1.ne'
  simp only [simW, simWd]
  field_simp
  ring

/-- The variation `(i w, i w', i s₀ w, i s₀ w')`. -/
def simVar (r rv : ℝ → ℝ) (s₀ : ℝ) : ℝ → HState :=
  tVar (simW r) (simWd r rv) (fun t => s₀ * simW r t) (fun t => s₀ * simWd r rv t)

theorem simVar_zero (h : SimRef A T η r rv) (s₀ : ℝ) :
    simVar r rv s₀ 0 = (0, Complex.I, 0, (s₀ : ℂ) * Complex.I) := by
  simp [simVar, tVar, simW_zero, simWd_zero h]

theorem simVar_hasDerivAt (a c : ℝ) (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η)
    (s₀ : ℝ) {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) :
    HasDerivAt (simVar r rv s₀)
      ((fderiv ℝ (helioField a c 0) (simGamma r rv t)) (simVar r rv s₀ t)) t := by
  refine tVar_variational a c h (fun t ht => simW_hasDerivAt h hT hη ht)
    (fun t ht => ?_) ht
  obtain ⟨d1, d2⟩ := simW_hasDerivAt h hT hη ht
  refine ⟨d1.const_mul s₀, ?_⟩
  refine HasDerivAt.congr_deriv (d2.const_mul s₀) ?_
  ring

end Transverse

/-! ### Observables -/

/-- Coordinate projections of a heliocentric state. -/
def prU : HState →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ)
def prDU : HState →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ))
def prV : HState →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ)))
def prDV : HState →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ)))

theorem prU_apply (s : HState) : prU s = s.1 := rfl
theorem prDU_apply (s : HState) : prDU s = s.2.1 := rfl
theorem prV_apply (s : HState) : prV s = s.2.2.1 := rfl
theorem prDV_apply (s : HState) : prDV s = s.2.2.2 := rfl

/-- `Im (conj (L₁ s) · L₂ s)`. -/
def crossObs (L₁ L₂ : HState →L[ℝ] ℂ) (s : HState) : ℝ := (star (L₁ s) * L₂ s).im

theorem contDiff_crossObs (L₁ L₂ : HState →L[ℝ] ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (crossObs L₁ L₂) := by
  unfold crossObs
  have h1 : ContDiff ℝ n (fun s => L₁ s) := L₁.contDiff
  have h2 : ContDiff ℝ n (fun s => L₂ s) := L₂.contDiff
  have h3 : ContDiff ℝ n (fun s => star (L₁ s)) := Complex.conjCLE.contDiff.comp h1
  exact Complex.imCLM.contDiff.comp (h3.mul h2)

theorem hasDerivAt_crossObs_line (L₁ L₂ : HState →L[ℝ] ℂ) (x h : HState) :
    HasDerivAt (fun τ : ℝ => crossObs L₁ L₂ (x + τ • h))
      ((star (L₁ h) * L₂ x + star (L₁ x) * L₂ h).im) 0 := by
  have l1 : HasDerivAt (fun τ : ℝ => L₁ (x + τ • h)) (L₁ h) 0 := by
    have e : (fun τ : ℝ => L₁ (x + τ • h)) = fun τ : ℝ => L₁ x + τ • L₁ h := by
      funext τ; simp
    rw [e]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (L₁ h)).const_add (L₁ x)
  have l2 : HasDerivAt (fun τ : ℝ => L₂ (x + τ • h)) (L₂ h) 0 := by
    have e : (fun τ : ℝ => L₂ (x + τ • h)) = fun τ : ℝ => L₂ x + τ • L₂ h := by
      funext τ; simp
    rw [e]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (L₂ h)).const_add (L₂ x)
  have := hasDerivAt_cross l1 l2
  refine HasDerivAt.congr_deriv this ?_
  simp

theorem fderiv_crossObs (L₁ L₂ : HState →L[ℝ] ℂ) (x h : HState) :
    fderiv ℝ (crossObs L₁ L₂) x h = (star (L₁ h) * L₂ x + star (L₁ x) * L₂ h).im :=
  fderiv_eq_of_line ((contDiff_crossObs L₁ L₂ (n := 1)).differentiable (by simp) x)
    (hasDerivAt_crossObs_line L₁ L₂ x h)

/-- `φ₁ = Im (conj u · v)`. -/
def obsT (s : HState) : ℝ := (star s.1 * s.2.2.1).im
/-- `ψ₁ = Im (conj du · v + conj u · dv)`, the rate of `φ₁`. -/
def obsTRate (s : HState) : ℝ := (star s.2.1 * s.2.2.1 + star s.1 * s.2.2.2).im

theorem obsT_eq : obsT = crossObs prU prV := rfl
theorem ell1_eq : ell1 = crossObs prU prDU := rfl
theorem ell2_eq : ell2 = crossObs prV prDV := rfl
theorem obsTRate_eq : obsTRate = fun s => crossObs prDU prV s + crossObs prU prDV s := by
  funext s; simp [obsTRate, crossObs, prU_apply, prDU_apply, prV_apply, prDV_apply]

theorem contDiff_obsT {n : WithTop ℕ∞} : ContDiff ℝ n obsT := by
  rw [obsT_eq]; exact contDiff_crossObs _ _
theorem contDiff_ell1 {n : WithTop ℕ∞} : ContDiff ℝ n ell1 := by
  rw [ell1_eq]; exact contDiff_crossObs _ _
theorem contDiff_ell2 {n : WithTop ℕ∞} : ContDiff ℝ n ell2 := by
  rw [ell2_eq]; exact contDiff_crossObs _ _
theorem contDiff_obsTRate {n : WithTop ℕ∞} : ContDiff ℝ n obsTRate := by
  rw [obsTRate_eq]; exact (contDiff_crossObs _ _).add (contDiff_crossObs _ _)

theorem fderiv_obsT (x h : HState) :
    fderiv ℝ obsT x h = (star h.1 * x.2.2.1 + star x.1 * h.2.2.1).im := by
  rw [obsT_eq, fderiv_crossObs]; rfl

theorem fderiv_obsTRate (x h : HState) :
    fderiv ℝ obsTRate x h =
      (star h.2.1 * x.2.2.1 + star x.2.1 * h.2.2.1).im +
        (star h.1 * x.2.2.2 + star x.1 * h.2.2.2).im := by
  rw [obsTRate_eq]
  have d1 := (contDiff_crossObs prDU prV (n := 1)).differentiable (by simp) x
  have d2 := (contDiff_crossObs prU prDV (n := 1)).differentiable (by simp) x
  have := fderiv_add (f := crossObs prDU prV) (g := crossObs prU prDV) d1 d2
  rw [show (fun s => crossObs prDU prV s + crossObs prU prDV s) =
    crossObs prDU prV + crossObs prU prDV from rfl, this]
  simp only [add_apply, fderiv_crossObs, prU_apply, prDU_apply, prV_apply, prDV_apply]

theorem obsT_reflect (z : HState) : obsT (helioReflect z) = -obsT z := by
  simp [obsT, helioReflect_apply, Complex.mul_im]; ring

theorem obsTRate_reflect (z : HState) : obsTRate (helioReflect z) = -obsTRate z := by
  simp [obsTRate, helioReflect_apply, Complex.mul_im]; ring

theorem ell1_reflect (z : HState) : ell1 (helioReflect z) = -ell1 z := by
  simp [ell1, helioReflect_apply, Complex.mul_im]; ring

theorem ell2_reflect (z : HState) : ell2 (helioReflect z) = -ell2 z := by
  simp [ell2, helioReflect_apply, Complex.mul_im]; ring

/-- `J = (-a ℓ₁ + c ℓ₂)/√‖u‖`. -/
def obsJ (a c : ℝ) (s : HState) : ℝ := (-a * ell1 s + c * ell2 s) / Real.sqrt ‖s.1‖

theorem obsJ_reflect (a c : ℝ) (z : HState) : obsJ a c (helioReflect z) = -obsJ a c z := by
  unfold obsJ
  rw [ell1_reflect, ell2_reflect, show ‖(helioReflect z).1‖ = ‖z.1‖ by simp [helioReflect_apply]]
  rw [← neg_div]; congr 1; ring

theorem contDiffAt_obsJ (a c : ℝ) {x : HState} (hx : x.1 ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (obsJ a c) x := by
  have hN : ContDiffAt ℝ n (fun s => -a * ell1 s + c * ell2 s) x :=
    (contDiff_ell1.const_smul (-a) |>.add (contDiff_ell2.const_smul c)).contDiffAt
  have hn : ContDiffAt ℝ n (fun s : HState => ‖s.1‖) x :=
    (contDiffAt_norm ℝ hx).comp x (contDiff_fst.contDiffAt)
  have hsq : ContDiffAt ℝ n (fun s : HState => Real.sqrt ‖s.1‖) x :=
    hn.sqrt (norm_ne_zero_iff.2 hx)
  exact hN.div hsq (Real.sqrt_pos.2 (norm_pos_iff.2 hx)).ne'

theorem fderiv_obsJ (a c : ℝ) {x : HState} (hx : x.1 ≠ 0) (h : HState)
    (hN : -a * ell1 x + c * ell2 x = 0) :
    fderiv ℝ (obsJ a c) x h =
      (-a * (star h.1 * x.2.1 + star x.1 * h.2.1).im +
        c * (star h.2.2.1 * x.2.2.2 + star x.2.2.1 * h.2.2.2).im) / Real.sqrt ‖x.1‖ := by
  apply fderiv_eq_of_line ((contDiffAt_obsJ a c hx (n := 1)).differentiableAt (by simp))
  obtain ⟨d₁, hn⟩ : ∃ d₁, HasDerivAt (fun τ : ℝ => ‖x.1 + τ • h.1‖) d₁ 0 := by
    have hf : HasDerivAt (fun τ : ℝ => x.1 + τ • h.1) h.1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const h.1).const_add x.1
    exact ⟨_, hasDerivAt_norm_cplx hf (by simpa using hx)⟩
  have hd := hn.sqrt (by simpa using norm_ne_zero_iff.2 hx)
  have h1 := hasDerivAt_crossObs_line prU prDU x h
  have h2 := hasDerivAt_crossObs_line prV prDV x h
  have hNd := (h1.const_mul (-a)).add (h2.const_mul c)
  have hdiv := hNd.div hd (by simpa using (Real.sqrt_pos.2 (norm_pos_iff.2 hx)).ne')
  refine HasDerivAt.congr_deriv hdiv ?_
  have hc0 : -a * crossObs prU prDU x + c * crossObs prV prDV x = 0 := hN
  simp only [Pi.add_apply, zero_smul, add_zero]
  rw [hc0]
  have hq : (0:ℝ) < Real.sqrt ‖x.1‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hx)
  simp only [prU_apply, prDU_apply, prV_apply, prDV_apply, zero_mul, sub_zero]
  field_simp

/-! ### The anti-alignment angle -/

/-- Region where the anti-alignment angle is smooth. -/
def antiDomain : Set HState := {s | -(star s.1 * s.2.2.1) ∈ Complex.slitPlane}

theorem isOpen_antiDomain : IsOpen antiDomain := by
  have hc : Continuous (fun s : HState => -(star s.1 * s.2.2.1)) := by fun_prop
  exact Complex.isOpen_slitPlane.preimage hc

theorem contDiffAt_antiAngle {x : HState} (hx : x ∈ antiDomain) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n antiAngle x := by
  have h1 : ContDiff ℝ n (fun s : HState => prU s) := prU.contDiff
  have h2 : ContDiff ℝ n (fun s : HState => prV s) := prV.contDiff
  have h3 : ContDiff ℝ n (fun s : HState => star (prU s)) := Complex.conjCLE.contDiff.comp h1
  have fc : ContDiff ℝ n (fun s : HState => -(star (prU s) * prV s)) := (h3.mul h2).neg
  have hlog : ContDiffAt ℝ n (Complex.log ∘ fun s : HState => -(star (prU s) * prV s)) x :=
    ((Complex.contDiffAt_log (n := n) hx).restrict_scalars ℝ).comp x fc.contDiffAt
  have hi := Complex.imCLM.contDiff.contDiffAt.comp x hlog
  have e : antiAngle = Complex.imCLM ∘ (Complex.log ∘ fun s : HState => -(star (prU s) * prV s)) := by
    funext s; simp [antiAngle, Complex.log_im, prU_apply, prV_apply]
  rw [e]; exact hi

theorem antiAngle_reflect {z : HState} (hz : z ∈ antiDomain) :
    antiAngle (helioReflect z) = -antiAngle z := by
  have hz' : (-(star z.1 * z.2.2.1)).arg ≠ Real.pi :=
    (Complex.mem_slitPlane_iff_arg.1 hz).1
  have e : -(star (helioReflect z).1 * (helioReflect z).2.2.1) =
      (starRingEnd ℂ) (-(star z.1 * z.2.2.1)) := by
    simp [helioReflect_apply]
  unfold antiAngle
  rw [e, Complex.arg_conj]
  exact ite_eq_right_iff.2 fun h => absurd h hz'

theorem hasDerivAt_antiAngle_line (x h : HState) (hw : x ∈ antiDomain) :
    HasDerivAt (fun τ : ℝ => antiAngle (x + τ • h))
      ((-(star h.1 * x.2.2.1 + star x.1 * h.2.2.1)) / (-(star x.1 * x.2.2.1))).im 0 := by
  have l1 : HasDerivAt (fun τ : ℝ => x.1 + τ • h.1) h.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const h.1).const_add x.1
  have l3 : HasDerivAt (fun τ : ℝ => x.2.2.1 + τ • h.2.2.1) h.2.2.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const h.2.2.1).const_add x.2.2.1
  have H := ((HasDerivAt.star l1).mul l3).neg
  have hw' : -(star (x.1 + (0:ℝ) • h.1) * (x.2.2.1 + (0:ℝ) • h.2.2.1)) ∈ Complex.slitPlane := by
    have hw0 : -(star x.1 * x.2.2.1) ∈ Complex.slitPlane := hw
    simpa using hw0
  have L := H.clog_real hw'
  have I := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) L
  have e : (fun τ : ℝ => antiAngle (x + τ • h)) =
      (Complex.imCLM ∘ fun τ : ℝ =>
        Complex.log (-(star (x.1 + τ • h.1) * (x.2.2.1 + τ • h.2.2.1)))) := by
    funext τ; simp [antiAngle, Complex.log_im]
  rw [e]
  refine HasDerivAt.congr_deriv I ?_
  simp

theorem fderiv_antiAngle {x : HState} (hx : x ∈ antiDomain) (h : HState) :
    fderiv ℝ antiAngle x h =
      ((-(star h.1 * x.2.2.1 + star x.1 * h.2.2.1)) / (-(star x.1 * x.2.2.1))).im :=
  fderiv_eq_of_line ((contDiffAt_antiAngle hx (n := 1)).differentiableAt (by simp))
    (hasDerivAt_antiAngle_line x h hx)

/-! ### Linearizations of the observables along the reference -/

section Values

variable {r rv p dp q dq : ℝ → ℝ} {t : ℝ}

theorem fderiv_obsT_ref :
    fderiv ℝ obsT (simGamma r rv t) (tVar p dp q dq t) = -(r t * (p t + q t)) := by
  rw [fderiv_obsT]
  simp [simGamma, tVar, Complex.mul_im, Complex.mul_re]
  ring

theorem fderiv_obsTRate_ref :
    fderiv ℝ obsTRate (simGamma r rv t) (tVar p dp q dq t) =
      -(r t * (dp t + dq t)) - rv t * (p t + q t) := by
  rw [fderiv_obsTRate]
  simp [simGamma, tVar, Complex.mul_im, Complex.mul_re]
  ring

theorem simGamma_antiDomain (hr : 0 < r t) : simGamma r rv t ∈ antiDomain := by
  have e : -(star (simGamma r rv t).1 * (simGamma r rv t).2.2.1) = (((r t ^ 2 : ℝ)) : ℂ) := by
    simp [simGamma]; ring
  show -(star (simGamma r rv t).1 * (simGamma r rv t).2.2.1) ∈ Complex.slitPlane
  rw [e, Complex.ofReal_mem_slitPlane]
  positivity

theorem fderiv_antiAngle_ref (hr : 0 < r t) :
    fderiv ℝ antiAngle (simGamma r rv t) (tVar p dp q dq t) = (p t + q t) / r t := by
  rw [fderiv_antiAngle (simGamma_antiDomain hr)]
  have hr0 : r t ≠ 0 := hr.ne'
  have e : (-(star (tVar p dp q dq t).1 * (simGamma r rv t).2.2.1 +
      star (simGamma r rv t).1 * (tVar p dp q dq t).2.2.1)) /
      (-(star (simGamma r rv t).1 * (simGamma r rv t).2.2.1)) =
      (((p t + q t) / r t : ℝ) : ℂ) * Complex.I := by
    simp [simGamma, tVar]
    field_simp
    ring_nf
  rw [e]
  simp

theorem ell_ref (t : ℝ) (r rv : ℝ → ℝ) : -(0:ℝ) * ell1 (simGamma r rv t) +
    0 * ell2 (simGamma r rv t) = 0 := by simp

theorem fderiv_obsJ_ref (a c : ℝ) (hr : 0 < r t) :
    fderiv ℝ (obsJ a c) (simGamma r rv t) (tVar p dp q dq t) =
      (-a * (p t * rv t - r t * dp t) + c * (-(q t * rv t) + r t * dq t)) / Real.sqrt (r t) := by
  have hN : -a * ell1 (simGamma r rv t) + c * ell2 (simGamma r rv t) = 0 := by
    have h1 : ell1 (simGamma r rv t) = 0 := by simp [ell1, simGamma, Complex.mul_im]
    have h2 : ell2 (simGamma r rv t) = 0 := by simp [ell2, simGamma, Complex.mul_im]
    rw [h1, h2]; ring
  have hx : (simGamma r rv t).1 ≠ 0 := by simp [simGamma, hr.ne']
  rw [fderiv_obsJ a c hx _ hN]
  have n1 : ‖(simGamma r rv t).1‖ = r t := by simp [simGamma, abs_of_pos hr]
  rw [n1]
  have d1 : (star (tVar p dp q dq t).1 * (simGamma r rv t).2.1 +
      star (simGamma r rv t).1 * (tVar p dp q dq t).2.1).im = p t * rv t - r t * dp t := by
    simp [simGamma, tVar, Complex.mul_im, Complex.mul_re]
    ring
  have d2 : (star (tVar p dp q dq t).2.2.1 * (simGamma r rv t).2.2.2 +
      star (simGamma r rv t).2.2.1 * (tVar p dp q dq t).2.2.2).im =
      -(q t * rv t) + r t * dq t := by
    simp [simGamma, tVar, Complex.mul_im, Complex.mul_re]
  rw [d1, d2]


end Values

/-! ### Divided limits along the simultaneous-fall reference -/

section Limits

variable {A T η : ℝ} {r rv : ℝ → ℝ}

theorem simVar_fderiv_obsT (s₀ : ℝ) (t : ℝ) :
    fderiv ℝ obsT (simGamma r rv t) (simVar r rv s₀ t) = -(r t * (1 + s₀) * simW r t) := by
  unfold simVar
  rw [fderiv_obsT_ref]
  ring

theorem simVar_fderiv_obsTRate (s₀ : ℝ) (t : ℝ) :
    fderiv ℝ obsTRate (simGamma r rv t) (simVar r rv s₀ t) =
      -(r t * (1 + s₀) * simWd r rv t) - rv t * (1 + s₀) * simW r t := by
  unfold simVar
  rw [fderiv_obsTRate_ref]
  ring

theorem simVar_fderiv_antiAngle (s₀ : ℝ) {t : ℝ} (hr : 0 < r t) :
    fderiv ℝ antiAngle (simGamma r rv t) (simVar r rv s₀ t) = (1 + s₀) * simW r t / r t := by
  unfold simVar
  rw [fderiv_antiAngle_ref hr]
  ring

theorem simVar_fderiv_obsJ (a c : ℝ) (h : SimRef A T η r rv) (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) :
    fderiv ℝ (obsJ a c) (simGamma r rv t) (simVar r rv (a / c) t) = a / Real.sqrt (r t) := by
  have hr := (h.2.2 t ht).1
  unfold simVar
  rw [fderiv_obsJ_ref a c hr]
  have hw := simW_wronskian h ht
  have hcs : c * (a / c) = a := by field_simp
  congr 1
  linear_combination (a + c * (a / c)) * hw + (1 / 2 : ℝ) * hcs

/-- Goal 2: the divided limit of the anti-alignment angle is positive. -/
theorem simDelta_pos (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) (ht0 : 0 < t) :
    0 < (1 + a / c) * simW r t / r t := by
  have := simW_pos h hT hη ht ht0
  have := (h.2.2 t ht).1
  positivity

/-- Goal 2: the divided limit of `J` is positive. -/
theorem simJ_pos (h : SimRef A T η r rv) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : t ∈ Ioo (-η) (T + η)) : 0 < a / Real.sqrt (r t) := by
  have := (h.2.2 t ht).1
  positivity

/-- Goal 2: `Dφ₁(γ t)(v t) < 0` for `t > 0`. -/
theorem simVar_fderiv_obsT_neg (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) {t : ℝ} (ht : t ∈ Ioo (-η) (T + η)) (ht0 : 0 < t) :
    fderiv ℝ obsT (simGamma r rv t) (simVar r rv (a / c) t) < 0 := by
  rw [simVar_fderiv_obsT]
  have := simW_pos h hT hη ht ht0
  have := (h.2.2 t ht).1
  have : 0 < a / c := by positivity
  have : 0 < r t * (1 + a / c) * simW r t := by positivity
  linarith

/-- Goal 2: `Dψ₁(γ 0)(v 0) = -(1+s₀)/2 < 0`. -/
theorem simVar_fderiv_obsTRate_zero (h : SimRef A T η r rv) (s₀ : ℝ) :
    fderiv ℝ obsTRate (simGamma r rv 0) (simVar r rv s₀ 0) = -((1 + s₀) / 2) := by
  rw [simVar_fderiv_obsTRate, simWd_zero h, simW_zero, h.1]
  ring

end Limits

/-! ### The initial segment theorem -/

theorem hasDerivAt_obsT_comp {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) :
    HasDerivAt (fun s => obsT (ζ s)) (obsTRate (ζ t)) t := by
  obtain ⟨h1, -, h3, -⟩ := helio_comp h
  exact hasDerivAt_cross h1 h3

/-- **Initial segment.**  For solutions of `helioField a c ε` (small `ε`) started near the
reference `γ 0` with `obsT = 0`, with `helioReflect x` also near and the odd-difference
`(2p)⁻¹ (x - Rx)` near `v 0`: (i) `Im(conj u v)(ζ t)` has the sign of `-p` on `(0, t₀]`;
(ii) the divided anti-alignment angle and `J` at `t₀` are within `ρ` of
`(1 + a/c) w(t₀)/r(t₀)` and `a/√r(t₀)`; (iii) `ζ t₀` is within `ρ` of `γ t₀`.  Also the actual
solution exists on `[0,t₀]`. -/
theorem sim_initial_segment {a c A T η : ℝ} {r rv : ℝ → ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : SimRef A T η r rv) (hT : 0 < T) (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∀ ε : ℝ, |ε| < δ → ∀ x : HState, dist x (simGamma r rv 0) < δ →
      dist (helioReflect x) (simGamma r rv 0) < δ →
      (∃ ζ : ℝ → HState, ζ 0 = x ∧
        (∀ t ∈ Icc (0:ℝ) t₀, HasDerivAt ζ (helioField a c ε (ζ t)) t) ∧
        (∀ t ∈ Icc (0:ℝ) t₀, HelioFree (ζ t))) ∧
      ∀ p : ℝ, p ≠ 0 →
        ‖(2 * p)⁻¹ • (x - helioReflect x) - simVar r rv (a / c) 0‖ ≤ δ →
        ∀ ζ : ℝ → HState, (∀ t ∈ Icc (0:ℝ) t₀, HasDerivAt ζ (helioField a c ε (ζ t)) t) →
        ζ 0 = x → obsT x = 0 →
        (∀ t ∈ Ioc (0:ℝ) t₀, obsT (ζ t) / p < 0) ∧
        |antiAngle (ζ t₀) / p - (1 + a / c) * simW r t₀ / r t₀| < ρ ∧
        |obsJ a c (ζ t₀) / p - a / Real.sqrt (r t₀)| < ρ ∧
        dist (ζ t₀) (simGamma r rv t₀) < ρ := by
  set s₀ : ℝ := a / c with hs₀
  have hs0 : 0 < s₀ := div_pos ha hc
  set γ := simGamma r rv with hγdef
  set v := simVar r rv s₀ with hvdef
  have hIoo : ∀ t, t ∈ Ioo (-η) (t₀ + η) → t ∈ Ioo (-η) (T + η) := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  have hIcc : ∀ t ∈ Icc (0:ℝ) t₀, t ∈ Ioo (-η) (t₀ + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ : ∀ t ∈ Ioo (-η) (t₀ + η),
      HasDerivAt γ (helioField a c 0 (γ t)) t ∧ HelioFree (γ t) := fun t ht =>
    ⟨simGamma_hasDerivAt a c h (hIoo t ht), simGamma_free (h.2.2 t (hIoo t ht)).1⟩
  have hRγ : ∀ t ∈ Icc (0:ℝ) t₀, helioReflect (γ t) = γ t := fun t _ => simGamma_reflect r rv t
  have hvd : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt v ((fderiv ℝ (helioField a c 0) (γ t)) (v t)) t := fun t ht =>
    simVar_hasDerivAt a c h hT hη s₀ ht
  have hvc : ContinuousOn v (Icc 0 t₀) := fun t ht =>
    (hvd t (hIoo t (hIcc t ht))).continuousAt.continuousWithinAt
  have hdv : ∀ t ∈ Ico 0 t₀, HasDerivAt v ((fderiv ℝ (helioField a c 0) (γ t)) (v t)) t :=
    fun t ht => hvd t (hIoo t (hIcc t (Ico_subset_Icc_self ht)))
  have h0I : (0:ℝ) ∈ Ioo (-η) (T + η) := ⟨by linarith, by linarith⟩
  -- explicit rate of the rate observable
  set g₂ : ℝ → ℝ := fun t => -(r t * (1 + s₀) * simWd r rv t) - rv t * (1 + s₀) * simW r t
    with hg₂
  have hg₂eq : ∀ t, fderiv ℝ obsTRate (γ t) (v t) = g₂ t := fun t =>
    simVar_fderiv_obsTRate s₀ t
  have hg₂0 : g₂ 0 = -((1 + s₀) / 2) := by
    rw [← hg₂eq]; exact simVar_fderiv_obsTRate_zero h s₀
  have hg₂neg : g₂ 0 < 0 := by rw [hg₂0]; linarith
  have hg₂c : ContinuousAt g₂ 0 := by
    have c1 : ContinuousAt r 0 := (h.2.2 0 h0I).2.1.continuousAt
    have c2 : ContinuousAt rv 0 := (h.2.2 0 h0I).2.2.1.continuousAt
    have c3 : ContinuousAt (simW r) 0 := (simW_hasDerivAt h hT hη h0I).1.continuousAt
    have c4 : ContinuousAt (simWd r rv) 0 := (simW_hasDerivAt h hT hη h0I).2.continuousAt
    exact ((c1.mul continuousAt_const).mul c4).neg.sub ((c2.mul continuousAt_const).mul c3)
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), g₂ t < g₂ 0 / 2 :=
    hg₂c.eventually (gt_mem_nhds (by linarith))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η' : ℝ := min t₀ (e / 2) with hη'
  have hη'pos : 0 < η' := lt_min ht₀ (half_pos he)
  have hη'le : η' ≤ t₀ := min_le_left _ _
  have hψ : ∀ t ∈ Icc 0 η', g₂ t < g₂ 0 / 2 := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self he)
  -- the response on `[η', t₀]`
  have hIcc' : ∀ t ∈ Icc η' t₀, t ∈ Ioo (-η) (t₀ + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg1c : ContinuousOn (fun t => r t * (1 + s₀) * simW r t) (Icc η' t₀) := by
    intro t ht
    have ht' := hIoo t (hIcc' t ht)
    have c1 : ContinuousAt r t := (h.2.2 t ht').2.1.continuousAt
    have c3 : ContinuousAt (simW r) t := (simW_hasDerivAt h hT hη ht').1.continuousAt
    exact ((c1.mul continuousAt_const).mul c3).continuousWithinAt
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hη'le) hg1c
  have htm' : tm ∈ Ioo (-η) (T + η) := hIoo tm (hIcc' tm htm)
  have hm₁ : 0 < r tm * (1 + s₀) * simW r tm := by
    have := (h.2.2 tm htm').1
    have := simW_pos h hT hη htm' (lt_of_lt_of_le hη'pos htm.1)
    positivity
  set m₁ : ℝ := r tm * (1 + s₀) * simW r tm with hm₁def
  have hmin' : ∀ t ∈ Icc η' t₀, m₁ ≤ r t * (1 + s₀) * simW r t := fun t ht => hmin ht
  -- odd divided approximations
  obtain ⟨κ₁, hκ₁, δ₁, hδ₁, H₁⟩ := helio_param_odd_divided a c γ v ht₀ hη (half_pos hm₁) hγ hRγ
    hvc hdv obsT isOpen_univ (fun z _ => contDiff_obsT.contDiffAt) (fun z _ => obsT_reflect z)
    (fun t _ => mem_univ _)
  have hσ₂ : 0 < -(g₂ 0) / 4 := by linarith
  obtain ⟨κ₂, hκ₂, δ₂, hδ₂, H₂⟩ := helio_param_odd_divided a c γ v ht₀ hη hσ₂ hγ hRγ
    hvc hdv obsTRate isOpen_univ (fun z _ => contDiff_obsTRate.contDiffAt)
    (fun z _ => obsTRate_reflect z) (fun t _ => mem_univ _)
  obtain ⟨κ₃, hκ₃, δ₃, hδ₃, H₃⟩ := helio_param_odd_divided a c γ v ht₀ hη hρ hγ hRγ
    hvc hdv antiAngle isOpen_antiDomain (fun z hz => contDiffAt_antiAngle hz)
    (fun z hz => antiAngle_reflect hz)
    (fun t ht => simGamma_antiDomain (h.2.2 t (hIoo t (hIcc t ht))).1)
  have hOJ : IsOpen {s : HState | s.1 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨κ₄, hκ₄, δ₄, hδ₄, H₄⟩ := helio_param_odd_divided a c γ v ht₀ hη hρ hγ hRγ
    hvc hdv (obsJ a c) hOJ (fun z hz => contDiffAt_obsJ a c hz)
    (fun z _ => obsJ_reflect a c z)
    (fun t ht => by
      have := (h.2.2 t (hIoo t (hIcc t ht))).1
      simp [γ, simGamma, this.ne'])
  -- proximity and existence
  have hf : ∀ x ∈ helioDomain,
      ContDiffAt ℝ 1 (fun x : ℝ × HState => helioField a c x.1 x.2) x :=
    fun x hx => contDiffAt_helioField a c x hx.1 hx.2.1 hx.2.2
  have hγ' : ∀ t ∈ Ioo (-η) (t₀ + η),
      HasDerivAt γ (helioField a c 0 (γ t)) t ∧ ((0:ℝ), γ t) ∈ helioDomain :=
    fun t ht => ⟨(hγ t ht).1, (hγ t ht).2⟩
  obtain ⟨δ₅, hδ₅, hprox⟩ := Generic.parameterized_all_solution_proximity
    (fun ε s => helioField a c ε s) helioDomain isOpen_helioDomain hf 0 γ ht₀ hη hγ' hρ
  obtain ⟨δ₆, hδ₆, hcomp⟩ := helio_comparison a c ht₀ hη γ hγ one_pos
  -- the common radius
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ δ₅ ∧
      δ ≤ δ₆ ∧ δ ≤ κ₁ ∧ δ ≤ κ₂ ∧ δ ≤ κ₃ ∧ δ ≤ κ₄ := by
    refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ (min δ₆ (min κ₁ (min κ₂ (min κ₃ κ₄)))))))),
      lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ (lt_min hδ₅ (lt_min hδ₆ (lt_min hκ₁
        (lt_min hκ₂ (lt_min hκ₃ hκ₄)))))))), ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hk1, hk2, hk3, hk4⟩ := hδs
  refine ⟨δ, hδ, fun ε hε x hx hRx => ⟨?_, fun p hp hk ζ hζ hζ0 hobs => ?_⟩⟩
  · obtain ⟨ζ, hζ0, hζd, hζf, -, -⟩ := hcomp ε (lt_of_lt_of_le hε hd6) x (lt_of_lt_of_le hx hd6)
    exact ⟨ζ, hζ0, hζd, hζf⟩
  have bx : ∀ d, δ ≤ d → x ∈ Metric.ball (γ 0) d := fun d hd =>
    Metric.mem_ball.2 (lt_of_lt_of_le hx hd)
  have bRx : ∀ d, δ ≤ d → helioReflect x ∈ Metric.ball (γ 0) d := fun d hd =>
    Metric.mem_ball.2 (lt_of_lt_of_le hRx hd)
  have hεd : ∀ d, δ ≤ d → |ε| < d := fun d hd => lt_of_lt_of_le hε hd
  have R1 := H₁ ε (hεd _ hd1) x (bx _ hd1) (bRx _ hd1) p hp (hk.trans hk1) ζ hζ hζ0
  have R2 := H₂ ε (hεd _ hd2) x (bx _ hd2) (bRx _ hd2) p hp (hk.trans hk2) ζ hζ hζ0
  have R3 := H₃ ε (hεd _ hd3) x (bx _ hd3) (bRx _ hd3) p hp (hk.trans hk3) ζ hζ hζ0
  have R4 := H₄ ε (hεd _ hd4) x (bx _ hd4) (bRx _ hd4) p hp (hk.trans hk4) ζ hζ hζ0
  have hI0 : ∀ t ∈ Icc (0:ℝ) t₀, t ∈ Ioo (-η) (T + η) := fun t ht => hIoo t (hIcc t ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases htη : t ≤ η'
    · -- near the start: monotonicity through the rate observable
      have hq : ∀ s ∈ Icc (0:ℝ) η', HasDerivAt (fun s => obsT (ζ s) / p)
          (obsTRate (ζ s) / p) s := fun s hs =>
        (hasDerivAt_obsT_comp (hζ s ⟨hs.1, hs.2.trans hη'le⟩)).div_const p
      have hneg : ∀ s ∈ Icc (0:ℝ) η', obsTRate (ζ s) / p < 0 := by
        intro s hs
        have hs' : s ∈ Icc (0:ℝ) t₀ := ⟨hs.1, hs.2.trans hη'le⟩
        have := R2 s hs'
        rw [hg₂eq] at this
        have h1 := (abs_lt.1 this).2
        have h2 := hψ s hs
        linarith
      have hanti : StrictAntiOn (fun s => obsT (ζ s) / p) (Icc 0 η') := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 η')
        · exact fun s hs => (hq s hs).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hq s ⟨hs.1.le, hs.2.le⟩).deriv]
          exact hneg s ⟨hs.1.le, hs.2.le⟩
      have := hanti ⟨le_rfl, hη'pos.le⟩ ⟨ht.1.le, htη⟩ ht.1
      simp only [hζ0, hobs, zero_div] at this
      exact this
    · rw [not_le] at htη
      have ht' : t ∈ Icc η' t₀ := ⟨htη.le, ht.2⟩
      have := R1 t ⟨ht.1.le, ht.2⟩
      rw [simVar_fderiv_obsT] at this
      have h1 := (abs_lt.1 this).2
      have h2 := hmin' t ht'
      linarith
  · have := R3 t₀ ⟨ht₀.le, le_rfl⟩
    rwa [simVar_fderiv_antiAngle s₀ (h.2.2 t₀ (hI0 t₀ ⟨ht₀.le, le_rfl⟩)).1] at this
  · have := R4 t₀ ⟨ht₀.le, le_rfl⟩
    rwa [simVar_fderiv_obsJ a c h hc (hI0 t₀ ⟨ht₀.le, le_rfl⟩)] at this
  · have hm := hprox ε (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hεd _ hd5) ζ
      (by rw [hζ0]; exact bx _ hd5) hζ t₀ ⟨ht₀.le, le_rfl⟩
    exact hm.2

end ACS4
