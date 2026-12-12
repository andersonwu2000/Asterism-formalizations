import ACS4.FirstEventGeneral
import ACS4.RadialKepler

noncomputable section
namespace ACS4
open Filter Topology

/-- Field of the separated model (masses (0,1,0)): the inner motion is the exact LC Kepler
oscillator and the exterior is a radial Kepler motion. -/
theorem lcThreeBodyField_zero_one_zero (σ : ℝ) (Z W : ℂ) (h : ℝ) (Y P : ℂ) :
    lcThreeBodyField 0 1 0 σ (Z,W,h,Y,P) =
      (W,(h/2) • Z,0,‖Z‖^2 • P,(σ^3*‖Z‖^2) • (-newtonKernel Y)) := by
  simp [lcThreeBodyField, jacobiInnerPerturbation, jacobiOuterAcceleration,
    lcAcceleration, lcEnergyRate]

theorem newtonKernel_real {r : ℝ} (hr : 0 < r) :
    newtonKernel (r : ℂ) = ((r^2)⁻¹ : ℝ) := by
  simp [newtonKernel, abs_of_pos hr, Complex.real_smul]
  field_simp

/-- The clock `S t = ∫₀ᵗ ζ²` of the inner Kepler motion. -/
def sepClock (ζ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, (ζ x)^2

/-- Inner reference: `ζ' = ζ_t`, `ζ'' = (h/2) ζ`. -/
structure SepInner (h : ℝ) (ζ ζ' : ℝ → ℝ) : Prop where
  d1 : ∀ t, HasDerivAt ζ (ζ' t) t
  d2 : ∀ t, HasDerivAt ζ' (h/2 * ζ t) t

/-- Exterior radial Kepler solution on the open interval `(sa,sb)` in the clock `s`. -/
structure SepExterior (σ : ℝ) (R Rv : ℝ → ℝ) (sa sb : ℝ) : Prop where
  pos : ∀ s ∈ Set.Ioo sa sb, 0 < R s
  d1 : ∀ s ∈ Set.Ioo sa sb, HasDerivAt R (Rv s) s
  d2 : ∀ s ∈ Set.Ioo sa sb, HasDerivAt Rv (-(σ^3)/(R s)^2) s

theorem sepClock_hasDerivAt {h : ℝ} {ζ ζ' : ℝ → ℝ} (hin : SepInner h ζ ζ') (t : ℝ) :
    HasDerivAt (sepClock ζ) ((ζ t)^2) t := by
  have hc : Continuous (fun x => (ζ x)^2) :=
    (continuous_iff_continuousAt.2 fun x => (hin.d1 x).continuousAt).pow 2
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem sepClock_zero (ζ : ℝ → ℝ) : sepClock ζ 0 = 0 := by simp [sepClock]

/-- The reference curve. -/
def sepRefState (σ h : ℝ) (ζ ζ' R Rv : ℝ → ℝ) (t : ℝ) : LCParameterState :=
  ((0,1,0,σ),((ζ t : ℂ)*Complex.I,(ζ' t : ℂ)*Complex.I,h,
    (R (sepClock ζ t) : ℂ),(Rv (sepClock ζ t) : ℂ)))

theorem sepRef_field {σ h : ℝ} {ζ ζ' R Rv : ℝ → ℝ} (t : ℝ) (hR : 0 < R (sepClock ζ t)) :
    lcAugmentedField (sepRefState σ h ζ ζ' R Rv t) =
      ((0 : LCParameters),((ζ' t : ℂ)*Complex.I,(h/2) • ((ζ t : ℂ)*Complex.I),(0 : ℝ),
        (((ζ t)^2 * Rv (sepClock ζ t) : ℝ) : ℂ),
        ((-(σ^3*(ζ t)^2/(R (sepClock ζ t))^2) : ℝ) : ℂ))) := by
  simp only [lcAugmentedField, lcParameterizedField, sepRefState,
    lcThreeBodyField_zero_one_zero, newtonKernel_real hR]
  have hn : ‖(ζ t : ℂ)*Complex.I‖^2 = (ζ t)^2 := by
    simp [Complex.norm_real, sq_abs]
  rw [hn]
  ext <;> simp [Complex.real_smul]; field_simp

theorem sepRef_hasDerivAt {σ h : ℝ} {ζ ζ' R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hin : SepInner h ζ ζ') (hex : SepExterior σ R Rv sa sb) {t : ℝ}
    (ht : sepClock ζ t ∈ Set.Ioo sa sb) :
    HasDerivAt (sepRefState σ h ζ ζ' R Rv) (lcAugmentedField (sepRefState σ h ζ ζ' R Rv t)) t := by
  rw [sepRef_field t (hex.pos _ ht)]
  have hS := sepClock_hasDerivAt hin t
  have hR : HasDerivAt (fun x => R (sepClock ζ x)) ((ζ t)^2 * Rv (sepClock ζ t)) t := by
    have := (hex.d1 _ ht).comp t hS
    rw [mul_comm] at this
    exact this
  have hRv : HasDerivAt (fun x => Rv (sepClock ζ x))
      (-(σ^3*(ζ t)^2/(R (sepClock ζ t))^2)) t := by
    have := (hex.d2 _ ht).comp t hS
    have he : -(σ^3*(ζ t)^2/(R (sepClock ζ t))^2) =
        -σ^3/(R (sepClock ζ t))^2 * (ζ t)^2 := by ring
    rw [he]
    exact this
  have hZ := (hin.d1 t).ofReal_comp.mul_const Complex.I
  have hW := (hin.d2 t).ofReal_comp.mul_const Complex.I
  have hW' : HasDerivAt (fun x => (ζ' x : ℂ)*Complex.I) ((h/2) • ((ζ t : ℂ)*Complex.I)) t := by
    convert hW using 1
    simp [Complex.real_smul]
    ring
  exact (hasDerivAt_const t (0,1,0,σ)).prodMk (hZ.prodMk (hW'.prodMk ((hasDerivAt_const t h).prodMk
    (hR.ofReal_comp.prodMk hRv.ofReal_comp))))

theorem sepRef_admissible {σ h : ℝ} {ζ ζ' R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hσ : 0 ≤ σ) (hex : SepExterior σ R Rv sa sb) {t : ℝ}
    (ht : sepClock ζ t ∈ Set.Ioo sa sb) :
    LCAdmissible (sepRefState σ h ζ ζ' R Rv t) := by
  have hR := hex.pos _ ht
  have hpos : 0 < R (sepClock ζ t) + σ * (ζ t)^2 := by positivity
  simp only [LCAdmissible, sepRefState]
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [hR.ne']
  · intro h0
    have := congrArg Complex.re h0
    simp [Complex.real_smul, pow_two] at this
    nlinarith

theorem sepRef_initial {σ h A Y₀ B k₀ : ℝ} {ζ ζ' R Rv : ℝ → ℝ}
    (hζ : ζ 0 = 1) (hζ' : ζ' 0 = -A/2) (hh : h = A^2/2-1)
    (hR : R 0 = Y₀) (hRv : Rv 0 = B) :
    sepRefState σ h ζ ζ' R Rv 0 = lcAugmentedLaunch (0,1,0,σ) A Y₀ B k₀ 0 := by
  simp only [sepRefState, lcAugmentedLaunch, lcLaunchState, sepClock_zero, hζ, hζ', hR, hRv, hh]
  ext <;> simp <;> ring

/-! ### The transverse variation -/

/-- `Φ(s) = Y₀ k₀ ∫₀ˢ 1/R²`. -/
def sepPhi (Y₀ k₀ : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := Y₀*k₀*∫ x in (0:ℝ)..s, ((R x)^2)⁻¹

/-- `w(s) = R(s) Φ(s)`: the exterior transverse displacement. -/
def sepW (Y₀ k₀ : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := R s * sepPhi Y₀ k₀ R s

/-- `π(s) = Rv(s) Φ(s) + Y₀ k₀ / R(s)` `= w'(s)`. -/
def sepPi (Y₀ k₀ : ℝ) (R Rv : ℝ → ℝ) (s : ℝ) : ℝ :=
  Rv s * sepPhi Y₀ k₀ R s + Y₀*k₀/R s

theorem sepPhi_hasDerivAt {σ Y₀ k₀ : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {s : ℝ}
    (hs : s ∈ Set.Ioo sa sb) :
    HasDerivAt (sepPhi Y₀ k₀ R) (Y₀*k₀/(R s)^2) s := by
  have hcont : ContinuousOn (fun x => ((R x)^2)⁻¹) (Set.Ioo sa sb) := by
    intro x hx
    have hc : ContinuousAt (fun x => ((R x)^2)⁻¹) x :=
      ((hex.d1 x hx).continuousAt.pow 2).inv₀ (pow_ne_zero 2 (hex.pos x hx).ne')
    exact hc.continuousWithinAt
  have hsub : Set.uIcc 0 s ⊆ Set.Ioo sa sb := Set.ordConnected_Ioo.uIcc_subset h0 hs
  have hint : IntervalIntegrable (fun x => ((R x)^2)⁻¹) MeasureTheory.volume 0 s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas := hcont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo s hs
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hs))
  have := hd.const_mul (Y₀*k₀)
  exact HasDerivAt.congr_deriv this (by rw [div_eq_mul_inv])

theorem sepW_hasDerivAt {σ Y₀ k₀ : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {s : ℝ}
    (hs : s ∈ Set.Ioo sa sb) :
    HasDerivAt (sepW Y₀ k₀ R) (sepPi Y₀ k₀ R Rv s) s := by
  have hΦ := sepPhi_hasDerivAt (Y₀ := Y₀) (k₀ := k₀) hex h0 hs
  have := (hex.d1 s hs).mul hΦ
  have hR := (hex.pos s hs).ne'
  refine HasDerivAt.congr_deriv this ?_
  unfold sepPi
  field_simp

theorem sepPi_hasDerivAt {σ Y₀ k₀ : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {s : ℝ}
    (hs : s ∈ Set.Ioo sa sb) :
    HasDerivAt (sepPi Y₀ k₀ R Rv) (-(σ^3)*sepW Y₀ k₀ R s/(R s)^3) s := by
  have hΦ := sepPhi_hasDerivAt (Y₀ := Y₀) (k₀ := k₀) hex h0 hs
  have hR := (hex.pos s hs).ne'
  have hinv : HasDerivAt (fun x => Y₀*k₀/R x) (-(Y₀*k₀*Rv s/(R s)^2)) s := by
    have := ((hex.d1 s hs).inv hR).const_mul (Y₀*k₀)
    convert this using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp
  have := ((hex.d2 s hs).mul hΦ).add hinv
  refine HasDerivAt.congr_deriv this ?_
  unfold sepW
  field_simp
  ring

theorem sep_admissible_aux {σ ζt r : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (W : ℂ) (h : ℝ) (P : ℂ) :
    LCAdmissible ((0,1,0,σ),((ζt : ℂ)*Complex.I,W,h,(r : ℂ),P)) := by
  have hpos : 0 < r + σ * ζt^2 := by positivity
  simp only [LCAdmissible]
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [hr.ne']
  · intro h0
    have := congrArg Complex.re h0
    simp [Complex.real_smul, pow_two] at this
    nlinarith

/-- The full augmented field acts on the exterior transverse variation. -/
theorem sep_fderiv_apply {σ ζt ζt' h r rv d e w p : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) :
    (fderiv ℝ lcAugmentedField
      ((0,1,0,σ),((ζt : ℂ)*Complex.I,(ζt' : ℂ)*Complex.I,h,(r : ℂ),(rv : ℂ))))
      ((0 : LCParameters),((d : ℂ),(e : ℂ),(0 : ℝ),(w : ℂ)*Complex.I,(p : ℂ)*Complex.I)) =
    ((0 : LCParameters),((e : ℂ),(h/2) • (d : ℂ),(0 : ℝ),((ζt^2*p : ℝ) : ℂ)*Complex.I,
      ((-(σ^3*ζt^2*w/r^3) : ℝ) : ℂ)*Complex.I)) := by
  let q : ℝ → LCParameterState := fun P =>
    ((0,1,0,σ),(((P*d : ℝ) : ℂ)+(ζt : ℂ)*Complex.I,((P*e : ℝ) : ℂ)+(ζt' : ℂ)*Complex.I,h,
      (r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I,(rv : ℂ)+((P*p : ℝ) : ℂ)*Complex.I))
  have hlin : ∀ c : ℝ, HasDerivAt (fun P : ℝ => ((P*c : ℝ) : ℂ)) (c : ℂ) 0 := by
    intro c
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).ofReal_comp
  have h1 : HasDerivAt (fun P : ℝ => ((P*d : ℝ) : ℂ)+(ζt : ℂ)*Complex.I) (d : ℂ) 0 := by
    simpa using (hlin d).add_const ((ζt : ℂ)*Complex.I)
  have h2 : HasDerivAt (fun P : ℝ => ((P*e : ℝ) : ℂ)+(ζt' : ℂ)*Complex.I) (e : ℂ) 0 := by
    simpa using (hlin e).add_const ((ζt' : ℂ)*Complex.I)
  have h3 : HasDerivAt (fun P : ℝ => (r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I)
      ((w : ℂ)*Complex.I) 0 := by
    simpa using ((hlin w).mul_const Complex.I).const_add (r : ℂ)
  have h4 : HasDerivAt (fun P : ℝ => (rv : ℂ)+((P*p : ℝ) : ℂ)*Complex.I)
      ((p : ℂ)*Complex.I) 0 := by
    simpa using ((hlin p).mul_const Complex.I).const_add (rv : ℂ)
  have hq : HasDerivAt q ((0 : LCParameters),((d : ℂ),(e : ℂ),(0 : ℝ),(w : ℂ)*Complex.I,
      (p : ℂ)*Complex.I)) 0 := by
    exact (hasDerivAt_const (0 : ℝ) ((0,1,0,σ) : LCParameters)).prodMk
      (h1.prodMk (h2.prodMk ((hasDerivAt_const (0 : ℝ) h).prodMk (h3.prodMk h4))))
  have hq0 : q 0 = ((0,1,0,σ),((ζt : ℂ)*Complex.I,(ζt' : ℂ)*Complex.I,h,(r : ℂ),(rv : ℂ))) := by
    simp [q]
  have hadm : LCAdmissible (q 0) := by
    rw [hq0]; exact sep_admissible_aux hσ hr _ _ _
  have hf := ((contDiffAt_lcAugmentedField hadm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 hq
  have hZn : ∀ P : ℝ, ‖((P*d : ℝ) : ℂ)+(ζt : ℂ)*Complex.I‖^2 = ζt^2+P^2*d^2 := by
    intro P
    rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    ring
  have hYn : ∀ P : ℝ, ‖(r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I‖ = Real.sqrt (r^2+P^2*w^2) := by
    intro P
    rw [Complex.norm_add_mul_I]
    congr 1
    ring
  have hg : HasDerivAt (fun P : ℝ => σ^3*(ζt^2+P^2*d^2)) 0 0 := by
    have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (d^2)).const_add (ζt^2)).const_mul (σ^3)
    simpa using this
  have hnorm : HasDerivAt (fun P : ℝ => Real.sqrt (r^2+P^2*w^2)) 0 0 := by
    have h1 := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (w^2)).const_add (r^2)).sqrt
      (by simp; exact hr.ne')
    simpa using h1
  have hinv : HasDerivAt (fun P : ℝ => (Real.sqrt (r^2+P^2*w^2)^3)⁻¹) 0 0 := by
    have h1 := (hnorm.pow 3).inv (by simp [Real.sqrt_sq hr.le]; exact hr.ne')
    exact HasDerivAt.congr_deriv h1 (by simp)
  have hY : HasDerivAt (fun P : ℝ => (r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I) ((w : ℂ)*Complex.I) 0 := by
    simpa using ((hlin w).mul_const Complex.I).const_add (r : ℂ)
  have hK : HasDerivAt (fun P : ℝ => newtonKernel ((r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I))
      (((r^3)⁻¹ : ℝ) • ((w : ℂ)*Complex.I)) 0 := by
    have h1 := hinv.smul hY
    simp only [newtonKernel, hYn]
    convert h1 using 1
    simp [Real.sqrt_sq hr.le]
  have hexp : HasDerivAt (fun P => lcAugmentedField (q P))
      ((0 : LCParameters),((e : ℂ),(h/2) • (d : ℂ),(0 : ℝ),((ζt^2*p : ℝ) : ℂ)*Complex.I,
      ((-(σ^3*ζt^2*w/r^3) : ℝ) : ℂ)*Complex.I)) 0 := by
    have hfield : ∀ P : ℝ, lcAugmentedField (q P) =
        ((0 : LCParameters),(((P*e : ℝ) : ℂ)+(ζt' : ℂ)*Complex.I,
          (h/2) • (((P*d : ℝ) : ℂ)+(ζt : ℂ)*Complex.I),(0 : ℝ),
          (ζt^2+P^2*d^2) • ((rv : ℂ)+((P*p : ℝ) : ℂ)*Complex.I),
          (σ^3*(ζt^2+P^2*d^2)) • (-newtonKernel ((r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I)))) := by
      intro P
      simp only [lcAugmentedField, lcParameterizedField, q, lcThreeBodyField_zero_one_zero, hZn]
    simp only [hfield]
    have c2 := h2
    have c3 := h1.const_smul (h/2)
    have c4 := (show HasDerivAt (fun P : ℝ => ζt^2+P^2*d^2) 0 0 by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (d^2)).const_add (ζt^2)).smul h4
    have c5 := hg.smul hK.neg
    refine (hasDerivAt_const (0 : ℝ) (0 : LCParameters)).prodMk
      (c2.prodMk (c3.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (c4.prodMk c5)))) |>.congr_deriv ?_
    ext <;> simp [Complex.real_smul] <;> field_simp
  have := hf.unique hexp
  rw [hq0] at this
  exact this

/-- The variation curve `v`. -/
def sepVar (Y₀ k₀ : ℝ) (ζ R Rv d e : ℝ → ℝ) (t : ℝ) : LCParameterState :=
  ((0 : LCParameters),((d t : ℂ),(e t : ℂ),(0 : ℝ),
    (sepW Y₀ k₀ R (sepClock ζ t) : ℂ)*Complex.I,
    (sepPi Y₀ k₀ R Rv (sepClock ζ t) : ℂ)*Complex.I))

theorem sepVar_hasDerivAt {σ h Y₀ k₀ : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb : ℝ}
    (hσ : 0 ≤ σ) (hin : SepInner h ζ ζ') (hdin : SepInner h d e)
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) {t : ℝ}
    (ht : sepClock ζ t ∈ Set.Ioo sa sb) :
    HasDerivAt (sepVar Y₀ k₀ ζ R Rv d e)
      ((fderiv ℝ lcAugmentedField (sepRefState σ h ζ ζ' R Rv t))
        (sepVar Y₀ k₀ ζ R Rv d e t)) t := by
  have hR := hex.pos _ ht
  have hfd := sep_fderiv_apply (σ := σ) (ζt := ζ t) (ζt' := ζ' t) (h := h)
    (r := R (sepClock ζ t)) (rv := Rv (sepClock ζ t)) (d := d t) (e := e t)
    (w := sepW Y₀ k₀ R (sepClock ζ t)) (p := sepPi Y₀ k₀ R Rv (sepClock ζ t)) hσ hR
  have hfd' : (fderiv ℝ lcAugmentedField (sepRefState σ h ζ ζ' R Rv t))
        (sepVar Y₀ k₀ ζ R Rv d e t) = _ := hfd
  rw [hfd']
  have hS := sepClock_hasDerivAt hin t
  have hZ := (hdin.d1 t).ofReal_comp
  have hW : HasDerivAt (fun x => (e x : ℂ)) ((h/2) • (d t : ℂ)) t := by
    convert (hdin.d2 t).ofReal_comp using 1
    simp [Complex.real_smul]
  have hw : HasDerivAt (fun x => sepW Y₀ k₀ R (sepClock ζ x))
      ((sepPi Y₀ k₀ R Rv (sepClock ζ t)) * (ζ t)^2) t :=
    (sepW_hasDerivAt hex h0 ht).comp t hS
  have hp : HasDerivAt (fun x => sepPi Y₀ k₀ R Rv (sepClock ζ x))
      ((-(σ^3)*sepW Y₀ k₀ R (sepClock ζ t)/(R (sepClock ζ t))^3) * (ζ t)^2) t :=
    (sepPi_hasDerivAt hex h0 ht).comp t hS
  have hw' := hw.ofReal_comp.mul_const Complex.I
  have hp' := hp.ofReal_comp.mul_const Complex.I
  refine (hasDerivAt_const t (0 : LCParameters)).prodMk (hZ.prodMk (hW.prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hw'.prodMk hp')))) |>.congr_deriv ?_
  ext <;> simp <;> ring

theorem sepVar_initial {Y₀ k₀ : ℝ} {ζ R Rv d e : ℝ → ℝ} (hY : Y₀ ≠ 0) (hR : R 0 = Y₀)
    (hd : d 0 = 0) (he : e 0 = 1/2) :
    sepVar Y₀ k₀ ζ R Rv d e 0 = ((0 : LCParameters),lcLaunchDerivative k₀ 0) := by
  simp only [sepVar, lcLaunchDerivative, sepClock_zero, sepW, sepPi, sepPhi, hd, he, hR]
  simp
  have hY' : (Y₀ : ℂ) ≠ 0 := by exact_mod_cast hY
  field_simp

theorem real_aligned_hasDerivAt (a a' b b' c c' d d' : ℝ) (hc : 0 < c) :
    HasDerivAt (fun P : ℝ => (a+P*a') + (b+P*b')*(d+P*d')/
        (Real.sqrt ((c+P*c')^2+(d+P*d')^2)+(c+P*c')))
      (a' + (b'*d+b*d')/(Real.sqrt (c^2+d^2)+c) -
        b*d*((c*c'+d*d')/Real.sqrt (c^2+d^2)+c')/(Real.sqrt (c^2+d^2)+c)^2) 0 := by
  have hl : ∀ x x' : ℝ, HasDerivAt (fun P : ℝ => x+P*x') x' 0 := by
    intro x x'
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
  have hs0 : 0 < Real.sqrt (c^2+d^2) := Real.sqrt_pos.2 (by positivity)
  have hg : HasDerivAt (fun P : ℝ => (c+P*c')^2+(d+P*d')^2) (2*c*c'+2*d*d') 0 := by
    have := ((hl c c').pow 2).add ((hl d d').pow 2)
    refine HasDerivAt.congr_deriv this ?_
    simp
  have hsq := hg.sqrt (by simp; positivity)
  have hN := hsq.add (hl c c')
  have hnum := (hl b b').mul (hl d d')
  have hq := hnum.div hN (by simp; positivity)
  have := (hl a a').add hq
  refine HasDerivAt.congr_deriv this ?_
  simp
  field_simp
  ring

theorem complex_norm_eq_sqrt (y : ℂ) : ‖y‖ = Real.sqrt (y.re^2+y.im^2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  ring

/-- Explicit derivative of the aligned real coordinate. -/
theorem fderiv_aligned_real_apply {z δ : LCParameterState} (hz : 0 < z.2.2.2.2.1.re) :
    (fderiv ℝ lcAlignedRealCoordinate z) δ =
      δ.2.1.re + (δ.2.1.im*z.2.2.2.2.1.im + z.2.1.im*δ.2.2.2.2.1.im)/
          (‖z.2.2.2.2.1‖+z.2.2.2.2.1.re) -
        z.2.1.im*z.2.2.2.2.1.im*((z.2.2.2.2.1.re*δ.2.2.2.2.1.re+
          z.2.2.2.2.1.im*δ.2.2.2.2.1.im)/‖z.2.2.2.2.1‖+δ.2.2.2.2.1.re)/
          (‖z.2.2.2.2.1‖+z.2.2.2.2.1.re)^2 := by
  have hdiff : DifferentiableAt ℝ lcAlignedRealCoordinate z :=
    (lc_aligned_real_contDiffAt hz).differentiableAt (by simp)
  have hℓ : HasDerivAt (fun P : ℝ => z+P • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add z
  have hfd : HasFDerivAt lcAlignedRealCoordinate (fderiv ℝ lcAlignedRealCoordinate z)
      (z+(0 : ℝ) • δ) := by
    rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
  have hf := hfd.comp_hasDerivAt 0 hℓ
  have hexp := real_aligned_hasDerivAt z.2.1.re δ.2.1.re z.2.1.im δ.2.1.im
    z.2.2.2.2.1.re δ.2.2.2.2.1.re z.2.2.2.2.1.im δ.2.2.2.2.1.im hz
  have hfun : (lcAlignedRealCoordinate ∘ fun P : ℝ => z+P • δ) = fun P : ℝ =>
      (z.2.1.re+P*δ.2.1.re) + (z.2.1.im+P*δ.2.1.im)*(z.2.2.2.2.1.im+P*δ.2.2.2.2.1.im)/
        (Real.sqrt ((z.2.2.2.2.1.re+P*δ.2.2.2.2.1.re)^2+(z.2.2.2.2.1.im+P*δ.2.2.2.2.1.im)^2)+
          (z.2.2.2.2.1.re+P*δ.2.2.2.2.1.re)) := by
    funext P
    simp only [Function.comp, lcAlignedRealCoordinate, lcAlignedReal, complex_norm_eq_sqrt]
    simp [mul_comm]
  rw [hfun] at hf
  have := hf.unique hexp
  rw [this, complex_norm_eq_sqrt]

theorem lcAlignedRealRate_formula {z : LCParameterState} (hz : 0 < z.2.2.2.2.1.re) :
    lcAlignedRealRate z =
      z.2.2.1.re + (z.2.2.1.im*z.2.2.2.2.1.im + z.2.1.im*(‖z.2.1‖^2*z.2.2.2.2.2.im))/
          (‖z.2.2.2.2.1‖+z.2.2.2.2.1.re) -
        z.2.1.im*z.2.2.2.2.1.im*((z.2.2.2.2.1.re*(‖z.2.1‖^2*z.2.2.2.2.2.re)+
          z.2.2.2.2.1.im*(‖z.2.1‖^2*z.2.2.2.2.2.im))/‖z.2.2.2.2.1‖+
          ‖z.2.1‖^2*z.2.2.2.2.2.re)/(‖z.2.2.2.2.1‖+z.2.2.2.2.1.re)^2 := by
  unfold lcAlignedRealRate
  rw [fderiv_aligned_real_apply hz]
  simp [lcAugmentedField, lcParameterizedField, lcThreeBodyField, Complex.real_smul,
    ← Complex.ofReal_pow]

theorem sep_aligned_real_apply {σ ζt ζt' h r rv d e w p : ℝ} (hr : 0 < r) :
    (fderiv ℝ lcAlignedRealCoordinate
      ((0,1,0,σ),((ζt : ℂ)*Complex.I,(ζt' : ℂ)*Complex.I,h,(r : ℂ),(rv : ℂ))))
      ((0 : LCParameters),((d : ℂ),(e : ℂ),(0 : ℝ),(w : ℂ)*Complex.I,(p : ℂ)*Complex.I)) =
    d + ζt*w/(2*r) := by
  rw [fderiv_aligned_real_apply (by simpa using hr)]
  simp [Complex.norm_real, abs_of_pos hr]
  field_simp
  ring

/-- Linearized aligned rate on the separated reference (closed form). -/
theorem sep_aligned_rate_apply {σ ζt ζt' h r rv d e w p : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) :
    (fderiv ℝ lcAlignedRealRate
      ((0,1,0,σ),((ζt : ℂ)*Complex.I,(ζt' : ℂ)*Complex.I,h,(r : ℂ),(rv : ℂ))))
      ((0 : LCParameters),((d : ℂ),(e : ℂ),(0 : ℝ),(w : ℂ)*Complex.I,(p : ℂ)*Complex.I)) =
    e + ζt'*w/(2*r) + ζt^3*p/(2*r) - ζt^3*rv*w/(2*r^2) := by
  let q : ℝ → LCParameterState := fun P =>
    ((0,1,0,σ),(((P*d : ℝ) : ℂ)+(ζt : ℂ)*Complex.I,((P*e : ℝ) : ℂ)+(ζt' : ℂ)*Complex.I,h,
      (r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I,(rv : ℂ)+((P*p : ℝ) : ℂ)*Complex.I))
  have hlin : ∀ c : ℝ, HasDerivAt (fun P : ℝ => ((P*c : ℝ) : ℂ)) (c : ℂ) 0 := by
    intro c
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).ofReal_comp
  have hlinR : ∀ c : ℝ, HasDerivAt (fun P : ℝ => P*c) c 0 := by
    intro c
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have h1 : HasDerivAt (fun P : ℝ => ((P*d : ℝ) : ℂ)+(ζt : ℂ)*Complex.I) (d : ℂ) 0 := by
    simpa using (hlin d).add_const ((ζt : ℂ)*Complex.I)
  have h2 : HasDerivAt (fun P : ℝ => ((P*e : ℝ) : ℂ)+(ζt' : ℂ)*Complex.I) (e : ℂ) 0 := by
    simpa using (hlin e).add_const ((ζt' : ℂ)*Complex.I)
  have h3 : HasDerivAt (fun P : ℝ => (r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I)
      ((w : ℂ)*Complex.I) 0 := by
    simpa using ((hlin w).mul_const Complex.I).const_add (r : ℂ)
  have h4 : HasDerivAt (fun P : ℝ => (rv : ℂ)+((P*p : ℝ) : ℂ)*Complex.I)
      ((p : ℂ)*Complex.I) 0 := by
    simpa using ((hlin p).mul_const Complex.I).const_add (rv : ℂ)
  have hq : HasDerivAt q ((0 : LCParameters),((d : ℂ),(e : ℂ),(0 : ℝ),(w : ℂ)*Complex.I,
      (p : ℂ)*Complex.I)) 0 :=
    (hasDerivAt_const (0 : ℝ) ((0,1,0,σ) : LCParameters)).prodMk
      (h1.prodMk (h2.prodMk ((hasDerivAt_const (0 : ℝ) h).prodMk (h3.prodMk h4))))
  have hq0 : q 0 = ((0,1,0,σ),((ζt : ℂ)*Complex.I,(ζt' : ℂ)*Complex.I,h,(r : ℂ),(rv : ℂ))) := by
    simp [q]
  have hadm : LCAdmissible (q 0) := by
    rw [hq0]; exact sep_admissible_aux hσ hr _ _ _
  have hz : 0 < (q 0).2.2.2.2.1.re := by simp [q, hr]
  have hdiff : DifferentiableAt ℝ lcAlignedRealRate (q 0) :=
    (lcAlignedRealRate_contDiffAt hadm hz).differentiableAt (by simp)
  have hf := hdiff.hasFDerivAt.comp_hasDerivAt 0 hq
  have hZn : ∀ P : ℝ, ‖((P*d : ℝ) : ℂ)+(ζt : ℂ)*Complex.I‖^2 = ζt^2+P^2*d^2 := by
    intro P
    rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    ring
  have hYn : ∀ P : ℝ, ‖(r : ℂ)+((P*w : ℝ) : ℂ)*Complex.I‖ = Real.sqrt (r^2+P^2*w^2) := by
    intro P
    rw [Complex.norm_add_mul_I]
    congr 1
    ring
  have hqd : HasDerivAt (fun P : ℝ => ζt^2+P^2*d^2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (d^2)).const_add (ζt^2)
  have hn : HasDerivAt (fun P : ℝ => Real.sqrt (r^2+P^2*w^2)) 0 0 := by
    have h1 := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (w^2)).const_add (r^2)).sqrt
      (by simp; exact hr.ne')
    simpa using h1
  have hn0 : Real.sqrt (r^2+(0:ℝ)^2*w^2) = r := by simpa using Real.sqrt_sq hr.le
  have hnpos : 0 < Real.sqrt (r^2+(0:ℝ)^2*w^2) := by rw [hn0]; exact hr
  have hN : HasDerivAt (fun P : ℝ => Real.sqrt (r^2+P^2*w^2)+r) 0 0 := hn.add_const r
  have hN0 : Real.sqrt (r^2+(0:ℝ)^2*w^2)+r ≠ 0 := by rw [hn0]; positivity
  -- numerator pieces
  have hnum2 : HasDerivAt (fun P : ℝ => ζt'*(P*w)+ζt*((ζt^2+P^2*d^2)*(P*p)))
      (ζt'*w+ζt*(ζt^2*p)) 0 := by
    have := ((hlinR w).const_mul ζt').add ((hqd.mul (hlinR p)).const_mul ζt)
    refine HasDerivAt.congr_deriv this ?_
    simp
  have hT2 := hnum2.div hN hN0
  have hnumA : HasDerivAt (fun P : ℝ => r*((ζt^2+P^2*d^2)*rv)+(P*w)*((ζt^2+P^2*d^2)*(P*p)))
      (r*(0*rv)) 0 := by
    have h5 := ((hqd.mul_const rv).const_mul r)
    have h6 := (hlinR w).mul (hqd.mul (hlinR p))
    refine HasDerivAt.congr_deriv (h5.add h6) ?_
    simp
  have hD3 := hnumA.div hn hnpos.ne'
  have hE3 := hD3.add (hqd.mul_const rv)
  have hF3 := (((hlinR w).const_mul ζt).mul hE3).div ((hN.pow 2)) (by simpa using pow_ne_zero 2 hN0)
  have hall := (((hlinR e).add hT2).sub hF3)
  have hfun : (lcAlignedRealRate ∘ q) = fun P : ℝ =>
      P*e + (ζt'*(P*w)+ζt*((ζt^2+P^2*d^2)*(P*p)))/(Real.sqrt (r^2+P^2*w^2)+r) -
      ζt*(P*w)*(((r*((ζt^2+P^2*d^2)*rv)+(P*w)*((ζt^2+P^2*d^2)*(P*p)))/Real.sqrt (r^2+P^2*w^2))+
        (ζt^2+P^2*d^2)*rv)/(Real.sqrt (r^2+P^2*w^2)+r)^2 := by
    funext P
    have hzP : 0 < (q P).2.2.2.2.1.re := by simp [q, hr]
    simp only [Function.comp, lcAlignedRealRate_formula hzP]
    simp only [q, hZn, hYn]
    simp [mul_comm, mul_left_comm, mul_assoc]
  rw [hfun] at hf
  have key := hf.unique hall
  rw [hq0] at key
  rw [key]
  simp
  simp only [Real.sqrt_sq hr.le]
  field_simp
  ring

/-! ### Aligned response on the reference -/

/-- Linearized aligned real coordinate and rate on the separated reference. The rate has
the extra term `-ζ³ Rv w/(2R²)` (from the denominator `‖Y‖+Re Y`); equivalently the last two
terms combine to `ζ³ Y₀ k₀/(2R²)` since `π - Rv w/R = Y₀k₀/R`. -/
theorem sepRef_aligned {σ h Y₀ k₀ : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb : ℝ}
    (hσ : 0 ≤ σ) (hex : SepExterior σ R Rv sa sb) {t : ℝ}
    (ht : sepClock ζ t ∈ Set.Ioo sa sb) :
    (fderiv ℝ lcAlignedRealCoordinate (sepRefState σ h ζ ζ' R Rv t))
        (sepVar Y₀ k₀ ζ R Rv d e t) =
      d t + ζ t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) ∧
    (fderiv ℝ lcAlignedRealRate (sepRefState σ h ζ ζ' R Rv t))
        (sepVar Y₀ k₀ ζ R Rv d e t) =
      e t + ζ' t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) +
        ζ t ^ 3 * sepPi Y₀ k₀ R Rv (sepClock ζ t) / (2 * R (sepClock ζ t)) -
        ζ t ^ 3 * Rv (sepClock ζ t) * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t) ^ 2) ∧
    (fderiv ℝ lcAlignedRealRate (sepRefState σ h ζ ζ' R Rv t))
        (sepVar Y₀ k₀ ζ R Rv d e t) =
      e t + ζ' t * sepW Y₀ k₀ R (sepClock ζ t) / (2 * R (sepClock ζ t)) +
        ζ t ^ 3 * (Y₀ * k₀) / (2 * R (sepClock ζ t) ^ 2) := by
  have hR := hex.pos _ ht
  have h1 := sep_aligned_real_apply (σ := σ) (ζt := ζ t) (ζt' := ζ' t) (h := h)
    (r := R (sepClock ζ t)) (rv := Rv (sepClock ζ t)) (d := d t) (e := e t)
    (w := sepW Y₀ k₀ R (sepClock ζ t)) (p := sepPi Y₀ k₀ R Rv (sepClock ζ t)) hR
  have h2 := sep_aligned_rate_apply (σ := σ) (ζt := ζ t) (ζt' := ζ' t) (h := h)
    (r := R (sepClock ζ t)) (rv := Rv (sepClock ζ t)) (d := d t) (e := e t)
    (w := sepW Y₀ k₀ R (sepClock ζ t)) (p := sepPi Y₀ k₀ R Rv (sepClock ζ t)) hσ hR
  have h1' : (fderiv ℝ lcAlignedRealCoordinate (sepRefState σ h ζ ζ' R Rv t))
        (sepVar Y₀ k₀ ζ R Rv d e t) = _ := h1
  have h2' : (fderiv ℝ lcAlignedRealRate (sepRefState σ h ζ ζ' R Rv t))
        (sepVar Y₀ k₀ ζ R Rv d e t) = _ := h2
  refine ⟨h1', h2', ?_⟩
  rw [h2']
  unfold sepW sepPi
  field_simp
  ring

theorem sepRef_window {σ h : ℝ} {ζ ζ' R Rv : ℝ → ℝ} {sa sb t₀ t₁ : ℝ}
    (hσ : 0 ≤ σ) (hin : SepInner h ζ ζ') (hex : SepExterior σ R Rv sa sb)
    (hwin : ∀ t ∈ Set.Ioo (-t₀) t₁, sepClock ζ t ∈ Set.Ioo sa sb) :
    ∀ t ∈ Set.Ioo (-t₀) t₁,
      HasDerivAt (sepRefState σ h ζ ζ' R Rv) (lcAugmentedField (sepRefState σ h ζ ζ' R Rv t)) t ∧
      LCAdmissible (sepRefState σ h ζ ζ' R Rv t) :=
  fun t ht => ⟨sepRef_hasDerivAt hin hex (hwin t ht), sepRef_admissible hσ hex (hwin t ht)⟩

theorem sepVar_window {σ h Y₀ k₀ : ℝ} {ζ ζ' R Rv d e : ℝ → ℝ} {sa sb t₀ t₁ : ℝ}
    (hσ : 0 ≤ σ) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hin : SepInner h ζ ζ')
    (hdin : SepInner h d e) (hex : SepExterior σ R Rv sa sb)
    (hwin : ∀ t ∈ Set.Ioo (-t₀) t₁, sepClock ζ t ∈ Set.Ioo sa sb) :
    ∀ t ∈ Set.Ioo (-t₀) t₁,
      HasDerivAt (sepVar Y₀ k₀ ζ R Rv d e)
        ((fderiv ℝ lcAugmentedField (sepRefState σ h ζ ζ' R Rv t))
          (sepVar Y₀ k₀ ζ R Rv d e t)) t := by
  have h0 : (0:ℝ) ∈ Set.Ioo sa sb := by
    have := hwin 0 ⟨by linarith, ht₁⟩
    rwa [sepClock_zero] at this
  exact fun t ht => sepVar_hasDerivAt hσ hin hdin hex h0 (hwin t ht)

/-! ### Signs -/

theorem sepPhi_zero (Y₀ k₀ : ℝ) (R : ℝ → ℝ) : sepPhi Y₀ k₀ R 0 = 0 := by simp [sepPhi]

theorem sepW_zero (Y₀ k₀ : ℝ) (R : ℝ → ℝ) : sepW Y₀ k₀ R 0 = 0 := by simp [sepW, sepPhi_zero]

theorem sepPi_zero {Y₀ k₀ : ℝ} {R Rv : ℝ → ℝ} (hY : Y₀ ≠ 0) (hR : R 0 = Y₀) :
    sepPi Y₀ k₀ R Rv 0 = k₀ := by
  simp [sepPi, sepPhi_zero, hR]
  field_simp

/-- `Φ` is strictly increasing on the exterior window when `Y₀ k₀ > 0`. -/
theorem sepPhi_strictMonoOn {σ Y₀ k₀ : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) (hYk : 0 < Y₀*k₀) :
    StrictMonoOn (sepPhi Y₀ k₀ R) (Set.Ioo sa sb) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo sa sb)
  · intro x hx
    exact (sepPhi_hasDerivAt (Y₀ := Y₀) (k₀ := k₀) hex h0 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(sepPhi_hasDerivAt (Y₀ := Y₀) (k₀ := k₀) hex h0 hx).deriv]
    have := hex.pos x hx
    positivity

theorem sepPhi_pos {σ Y₀ k₀ : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) (hYk : 0 < Y₀*k₀)
    {s : ℝ} (hs : s ∈ Set.Ioo sa sb) (hs0 : 0 < s) : 0 < sepPhi Y₀ k₀ R s := by
  have := sepPhi_strictMonoOn hex h0 hYk h0 hs hs0
  rwa [sepPhi_zero] at this

/-- `w(s) > 0` for `s > 0` when `k₀ > 0` (and `Y₀ > 0`). -/
theorem sepW_pos {σ Y₀ k₀ : ℝ} {R Rv : ℝ → ℝ} {sa sb : ℝ}
    (hex : SepExterior σ R Rv sa sb) (h0 : (0:ℝ) ∈ Set.Ioo sa sb) (hY : 0 < Y₀) (hk : 0 < k₀)
    {s : ℝ} (hs : s ∈ Set.Ioo sa sb) (hs0 : 0 < s) : 0 < sepW Y₀ k₀ R s :=
  mul_pos (hex.pos s hs) (sepPhi_pos hex h0 (mul_pos hY hk) hs hs0)

/-- The clock is positive for positive time when `ζ 0 = 1`. -/
theorem sepClock_pos {h : ℝ} {ζ ζ' : ℝ → ℝ} (hin : SepInner h ζ ζ') (hζ : ζ 0 = 1)
    {t : ℝ} (ht : 0 < t) : 0 < sepClock ζ t := by
  have hcont : Continuous ζ := continuous_iff_continuousAt.2 fun x => (hin.d1 x).continuousAt
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), 0 < ζ x :=
    hcont.continuousAt.eventually (lt_mem_nhds (by rw [hζ]; norm_num))
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hev
  set m := min t (ε/2) with hm
  have hm0 : 0 < m := lt_min ht (by linarith)
  have hmt : m ≤ t := min_le_left _ _
  have hsq : Continuous fun x => (ζ x)^2 := hcont.pow 2
  have hpos : 0 < ∫ x in (0:ℝ)..m, (ζ x)^2 := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hsq.intervalIntegrable (μ := MeasureTheory.volume) 0 m)
    · intro x hx
      have : dist x 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        have : m ≤ ε/2 := min_le_right _ _
        linarith [hx.2]
      exact pow_pos (hεp this) 2
    · exact hm0
  have hrest : 0 ≤ ∫ x in m..t, (ζ x)^2 :=
    intervalIntegral.integral_nonneg hmt fun x _ => sq_nonneg _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hsq.intervalIntegrable (μ := MeasureTheory.volume) 0 m)
    (hsq.intervalIntegrable (μ := MeasureTheory.volume) m t)
  unfold sepClock
  linarith

/-! ### Instances -/

theorem sepInner_oscillator (A k : ℝ) (hk : k ≠ 0) :
    SepInner (-(2*k^2)) (radialOscillator A k) (radialOscillatorVelocity A k) where
  d1 t := radialOscillator_hasDerivAt A k t hk
  d2 t := by
    convert radialOscillatorVelocity_hasDerivAt A k t hk using 1
    ring

theorem sepInner_transverse (k : ℝ) (hk : k ≠ 0) :
    SepInner (-(2*k^2)) (radialTransverse k) (radialTransverseVelocity k) where
  d1 t := (radialTransverse_equations k t hk).1
  d2 t := by
    convert (radialTransverse_equations k t hk).2 using 1
    ring

theorem sepInner_parabolic (A : ℝ) :
    SepInner 0 (radialParabolic A) (fun _ => -A/2) where
  d1 t := radialParabolic_hasDerivAt A t
  d2 t := by simpa using hasDerivAt_const t (-A/2)

theorem sepInner_parabolic_transverse :
    SepInner 0 (fun s : ℝ => s/2) (fun _ => (1/2 : ℝ)) where
  d1 t := by simpa using (hasDerivAt_id t).div_const 2
  d2 t := by simpa using hasDerivAt_const t (1/2 : ℝ)

theorem sepRef_initial_oscillator {σ A k Y₀ B k₀ : ℝ} {R Rv : ℝ → ℝ}
    (hμ : A^2/2+2*k^2 = 1) (hR : R 0 = Y₀) (hRv : Rv 0 = B) :
    sepRefState σ (-(2*k^2)) (radialOscillator A k) (radialOscillatorVelocity A k) R Rv 0 =
      lcAugmentedLaunch (0,1,0,σ) A Y₀ B k₀ 0 :=
  sepRef_initial (by simp [radialOscillator]) (by simp [radialOscillatorVelocity]; ring)
    (by linarith) hR hRv

theorem sepRef_initial_parabolic {σ A Y₀ B k₀ : ℝ} {R Rv : ℝ → ℝ}
    (hμ : A^2/2 = 1) (hR : R 0 = Y₀) (hRv : Rv 0 = B) :
    sepRefState σ 0 (radialParabolic A) (fun _ => -A/2) R Rv 0 =
      lcAugmentedLaunch (0,1,0,σ) A Y₀ B k₀ 0 :=
  sepRef_initial (by simp [radialParabolic]) rfl (by linarith) hR hRv

end ACS4
