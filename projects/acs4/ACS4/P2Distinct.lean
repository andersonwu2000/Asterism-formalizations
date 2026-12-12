import ACS4.P2Field
import ACS4.CoreSeparated
import ACS4.LCFinite

/-!
# Universal `P₂`: the distinct-letter word `01`

Reference: a binary collision of bodies `0, 1` at LC time `0` with exterior body `2` on the
positive real axis and inner LC velocity `w₀ (1 + i)`.  The perturbed data have `Z = η` real
(small, negative), `h = 0`, `Y = 1` and `Im P` proportional to `η` so that the angular momentum
vanishes exactly.
-/

noncomputable section

open Filter Topology Set

namespace ACS4
namespace P2D

/-! ### Explicit data -/

def w0 (a b : ℝ) : ℝ := Real.sqrt (a + b) / 2

theorem w0_pos {a b : ℝ} (h : 0 < a + b) : 0 < w0 a b := by
  unfold w0; have := Real.sqrt_pos.2 h; positivity

theorem w0_sq {a b : ℝ} (h : 0 ≤ a + b) : w0 a b ^ 2 = (a + b) / 4 := by
  unfold w0; rw [div_pow, Real.sq_sqrt h]; norm_num

def Lam (a b c : ℝ) : ℝ := -(2 * a * b * (a + b + c) * w0 a b) / (c * (a + b) ^ 2)

def W0 (a b : ℝ) : ℂ := ⟨w0 a b, w0 a b⟩

/-- The perturbed initial LC state: `Z = η`, `W = w₀(1+i)`, `h = 0`, `Y = 1`, `P = i Λ η`. -/
def zdat (a b c η : ℝ) : LCParameterState :=
  ((a, b, c, 1), ((η : ℂ), W0 a b, (0 : ℝ), (1 : ℂ), (⟨0, Lam a b c * η⟩ : ℂ)))

theorem norm_sq_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem zdat_constraint {a b : ℝ} (c η : ℝ) (h : 0 < a + b) :
    2 * ‖(zdat a b c η).2.2.1‖ ^ 2 - (a + b) = (zdat a b c η).2.2.2.1 * ‖(zdat a b c η).2.1‖ ^ 2 := by
  simp only [zdat, W0, norm_sq_mk, zero_mul]
  have := w0_sq h.le
  nlinarith

theorem zdat_admissible {a b : ℝ} (c η : ℝ) (ha : 0 < a) (hb : 0 < b) (hη : η ^ 2 < 1) :
    LCAdmissible (zdat a b c η) := by
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨hab.ne', ?_, ?_⟩
  · have e : (zdat a b c η).2.2.2.2.1 + ((zdat a b c η).1.1 / ((zdat a b c η).1.1 + (zdat a b c η).1.2.1)) •
        ((zdat a b c η).1.2.2.2 • (zdat a b c η).2.1 ^ 2) = ((1 + a / (a + b) * η ^ 2 : ℝ) : ℂ) := by
      simp [zdat, Complex.real_smul]
    rw [e]
    have : 0 < 1 + a / (a + b) * η ^ 2 := by positivity
    exact_mod_cast this.ne'
  · have e : (zdat a b c η).2.2.2.2.1 - ((zdat a b c η).1.2.1 / ((zdat a b c η).1.1 + (zdat a b c η).1.2.1)) •
        ((zdat a b c η).1.2.2.2 • (zdat a b c η).2.1 ^ 2) = ((1 - b / (a + b) * η ^ 2 : ℝ) : ℂ) := by
      simp [zdat, Complex.real_smul]
    rw [e]
    have hb1 : b / (a + b) < 1 := by rw [div_lt_one hab]; linarith
    have h0 : 0 ≤ η ^ 2 := sq_nonneg _
    have : 0 < 1 - b / (a + b) * η ^ 2 := by
      nlinarith [div_pos hb hab]
    exact_mod_cast this.ne'

/-! ### Angular momentum of a centered configuration in relative coordinates -/

theorem angMom_cRS (a b c : ℝ) (hM : a + b + c ≠ 0) (u v du dv : ℂ) :
    angularMomentum (![a, b, c] : Mass) (centeredRelativeState a b c u v)
        (centeredRelativeState a b c du dv) =
      a * (u.re * du.im - u.im * du.re) + c * (v.re * dv.im - v.im * dv.re) -
        ((a * u.re + c * v.re) * (a * du.im + c * dv.im) -
          (a * u.im + c * v.im) * (a * du.re + c * dv.re)) / (a + b + c) := by
  rw [angularMomentum_eq]
  simp only [Fin.sum_univ_three, centeredRelativeState, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.neg_re, Complex.neg_im]
  field_simp
  ring


/-! ### The physical state at the explicit time -/

/-- Inner position at the explicit state. -/
theorem expl_u (η : ℝ) : (1 : ℝ) • (η : ℂ) ^ 2 = ((η ^ 2 : ℝ) : ℂ) := by
  simp [Complex.real_smul]

theorem expl_du {a b : ℝ} (η : ℝ) (hη : η ≠ 0) :
    ((1 : ℝ) / 1) • ((‖(η : ℂ)‖ ^ 2)⁻¹ • (2 * (η : ℂ) * W0 a b)) =
      (⟨2 * w0 a b / η, 2 * w0 a b / η⟩ : ℂ) := by
  have h : ‖(η : ℂ)‖ ^ 2 = η ^ 2 := by simp
  have e1 : ((η : ℂ) ^ 2).re = η ^ 2 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have e2 : ((η : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  apply Complex.ext <;>
  simp [W0, h, e1, e2, Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im] <;>
    field_simp

/-- Physical positions at the explicit state. -/
def explQ (a b c η : ℝ) : State :=
  jacobiPositions a b c ((1 : ℝ) • (zdat a b c η).2.1 ^ 2) (zdat a b c η).2.2.2.2.1

def explV (a b c η : ℝ) : State :=
  jacobiPositions a b c
    (((1 : ℝ) / 1) • ((‖(zdat a b c η).2.1‖ ^ 2)⁻¹ • (2 * (zdat a b c η).2.1 * (zdat a b c η).2.2.1)))
    ((1 : ℝ)⁻¹ • (zdat a b c η).2.2.2.2.2)

theorem explQ_eq (a b c η : ℝ) :
    explQ a b c η = centeredRelativeState a b c ((η ^ 2 : ℝ) : ℂ)
      (((1 + a / (a + b) * η ^ 2 : ℝ)) : ℂ) := by
  unfold explQ jacobiPositions
  simp only [zdat]
  rw [expl_u]
  congr 1
  simp [Complex.real_smul]

theorem explV_eq {a b : ℝ} (c η : ℝ) (hη : η ≠ 0) :
    explV a b c η = centeredRelativeState a b c (⟨2 * w0 a b / η, 2 * w0 a b / η⟩ : ℂ)
      (⟨a / (a + b) * (2 * w0 a b / η), Lam a b c * η + a / (a + b) * (2 * w0 a b / η)⟩ : ℂ) := by
  unfold explV jacobiPositions
  simp only [zdat]
  rw [expl_du η hη]
  congr 1
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      inv_one, one_mul] <;> ring

theorem expl_angular {a b : ℝ} (c η : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hη : η ≠ 0) :
    angularMomentum (![a, b, c] : Mass) (explQ a b c η) (explV a b c η) = 0 := by
  have hM : a + b + c ≠ 0 := by positivity
  rw [explQ_eq, explV_eq c η hη, angMom_cRS a b c hM]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  unfold Lam
  have hab : a + b ≠ 0 := by positivity
  field_simp
  ring


theorem norm_ofReal_sq (x : ℝ) : ‖(x : ℂ)‖ = |x| := by simp

theorem expl_energy {a b : ℝ} (c η : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hη : η ≠ 0)
    (h1 : η ^ 2 ≤ 1)
    (h2 : (c * (a + b) / (a + b + c) * (Lam a b c) ^ 2 / 2 + 1) * η ^ 2 < b * c / 2) :
    energy (![a, b, c] : Mass) (explQ a b c η) (explV a b c η) < 0 := by
  have hm : PositiveMass (![a, b, c] : Mass) := by
    intro i; fin_cases i <;> simp [ha, hb, hc]
  have hM : a + b + c ≠ 0 := by positivity
  have hab : 0 < a + b := add_pos ha hb
  have hcen := (centeredRelativeState_centered a b c
    (⟨2 * w0 a b / η, 2 * w0 a b / η⟩ : ℂ)
    (⟨a / (a + b) * (2 * w0 a b / η), Lam a b c * η + a / (a + b) * (2 * w0 a b / η)⟩ : ℂ) hM)
  have hp : ∑ i : Body, (![a, b, c] : Mass) i • explV a b c η i = 0 := by
    rw [explV_eq c η hη]; exact hcen
  have hs := energy_split (![a, b, c] : Mass) hm (explQ a b c η) (explV a b c η) hp
  rw [explQ_eq, explV_eq c η hη] at hs
  have dq := centeredRelativeState_differences a b c ((η ^ 2 : ℝ) : ℂ)
    (((1 + a / (a + b) * η ^ 2 : ℝ)) : ℂ)
  have dw := centeredRelativeState_differences a b c (⟨2 * w0 a b / η, 2 * w0 a b / η⟩ : ℂ)
    (⟨a / (a + b) * (2 * w0 a b / η), Lam a b c * η + a / (a + b) * (2 * w0 a b / η)⟩ : ℂ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hs
  rw [dq.1, dq.2, dw.1, dw.2] at hs
  have hα : 0 ≤ a / (a + b) := by positivity
  have hβ : b / (a + b) < 1 := by rw [div_lt_one hab]; linarith
  have hη2 : 0 < η ^ 2 := by positivity
  have n1 : ‖((η ^ 2 : ℝ) : ℂ)‖ = η ^ 2 := by rw [norm_ofReal_sq, abs_of_pos hη2]
  have hv0 : 0 < 1 + a / (a + b) * η ^ 2 := by positivity
  have n2 : ‖(((1 + a / (a + b) * η ^ 2 : ℝ)) : ℂ)‖ = 1 + a / (a + b) * η ^ 2 := by
    rw [norm_ofReal_sq, abs_of_pos hv0]
  have hd0 : 0 < 1 + a / (a + b) * η ^ 2 - η ^ 2 := by
    have : a / (a + b) = 1 - b / (a + b) := by field_simp; ring
    nlinarith [mul_pos (sub_pos.2 hβ) hη2]
  have n3 : ‖(((1 + a / (a + b) * η ^ 2 : ℝ)) : ℂ) - ((η ^ 2 : ℝ) : ℂ)‖ =
      1 + a / (a + b) * η ^ 2 - η ^ 2 := by
    rw [← Complex.ofReal_sub, norm_ofReal_sq, abs_of_pos hd0]
  have n4 : ‖(⟨2 * w0 a b / η, 2 * w0 a b / η⟩ : ℂ)‖ ^ 2 = 2 * (a + b) / η ^ 2 := by
    rw [norm_sq_mk]
    have := w0_sq hab.le
    field_simp
    nlinarith
  have e5 : (⟨a / (a + b) * (2 * w0 a b / η), Lam a b c * η + a / (a + b) * (2 * w0 a b / η)⟩ : ℂ)
      - ((a / (a + b) : ℝ) : ℂ) * (⟨2 * w0 a b / η, 2 * w0 a b / η⟩ : ℂ) = ⟨0, Lam a b c * η⟩ := by
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_im, Complex.mul_im] <;> ring
  have n5 : ‖(⟨a / (a + b) * (2 * w0 a b / η), Lam a b c * η + a / (a + b) * (2 * w0 a b / η)⟩ : ℂ)
      - ((a / (a + b) : ℝ) : ℂ) * (⟨2 * w0 a b / η, 2 * w0 a b / η⟩ : ℂ)‖ ^ 2 =
      (Lam a b c * η) ^ 2 := by
    rw [e5, norm_sq_mk]; ring
  rw [n1, n2, n3, n4, n5] at hs
  rw [explQ_eq, explV_eq c η hη, hs]
  have hK : 0 ≤ c * (a + b) / (a + b + c) * (Lam a b c) ^ 2 / 2 := by positivity
  have hfac : η ^ 2 ≤ 1 := h1
  have t1 : b * c / (1 + a / (a + b) * η ^ 2) ≥ b * c / 2 := by
    apply div_le_div_of_nonneg_left (by positivity) hv0
    have : a / (a + b) ≤ 1 := by rw [div_le_one hab]; linarith
    nlinarith [mul_nonneg hα hη2.le]
  have t2 : a * c / (1 + a / (a + b) * η ^ 2 - η ^ 2) ≥ 0 := by positivity
  have t3 : c * (a + b) / (a + b + c) * (Lam a b c * η) ^ 2 / 2 <
      b * c / 2 := by
    have : c * (a + b) / (a + b + c) * (Lam a b c * η) ^ 2 / 2 =
        (c * (a + b) / (a + b + c) * (Lam a b c) ^ 2 / 2) * η ^ 2 := by ring
    rw [this]; nlinarith
  have t4 : a * b / (a + b) * (2 * (a + b) / η ^ 2) / 2 - a * b / η ^ 2 = 0 := by
    field_simp; ring
  linarith [t1, t2, t3, t4]


/-! ### Real-variable helpers -/

theorem lin_lower {f g : ℝ → ℝ} {C x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) (hg : ∀ t ∈ Icc x y, C < g t) :
    C * (y - x) ≤ f y - f x := by
  have hc : ContinuousOn f (Icc x y) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdf : DifferentiableOn ℝ f (interior (Icc x y)) := fun t ht =>
    ((hd t (interior_subset ht)).differentiableAt).differentiableWithinAt
  exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hc hdf
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hg t (interior_subset ht)).le)
    x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy

theorem strictMono_of_rate {f g : ℝ → ℝ} {x y : ℝ}
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) (hg : ∀ t ∈ Icc x y, 0 < g t) :
    StrictMonoOn f (Icc x y) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc x y)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hg t (interior_subset ht)

/-! ### Body 1 in the middle at the real-aligned zero -/

theorem mid1_algebra (x y p q α : ℝ) (hy : 0 < p) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : x + y * q / (Real.sqrt (p ^ 2 + q ^ 2) + p) = 0) (hZ : 0 < x ^ 2 + y ^ 2)
    (hp : 1 / 2 < p) (hxy : x ^ 2 + y ^ 2 < 1 / 2) :
    ((x * x - y * y) * q - 2 * x * y * p) = 0 ∧
      ((x * x - y * y) * p + 2 * x * y * q) + α * ((x * x - y * y) ^ 2 + (2 * x * y) ^ 2) < 0 := by
  set N := Real.sqrt (p ^ 2 + q ^ 2) with hNdef
  have hN2 : N ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hpN : p ≤ N := by
    rw [hNdef]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg q]
  have hD : 0 < N + p := by linarith
  have hx : x * (N + p) = -(y * q) := by
    field_simp at hA; linarith
  have h1 : ((x * x - y * y) * q - 2 * x * y * p) = 0 := by
    have : (N + p) ^ 2 * ((x * x - y * y) * q - 2 * x * y * p) = 0 := by
      have e : (N + p) ^ 2 * ((x * x - y * y) * q - 2 * x * y * p) =
          (x * (N + p)) ^ 2 * q - (N + p) ^ 2 * y ^ 2 * q - 2 * (x * (N + p)) * y * p * (N + p) := by ring
      rw [e, hx]
      linear_combination (-(y ^ 2 * q)) * hN2
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have h2 : (x * x - y * y) * p + 2 * x * y * q = -((x ^ 2 + y ^ 2) * N) := by
    have : (N + p) ^ 2 * ((x * x - y * y) * p + 2 * x * y * q + (x ^ 2 + y ^ 2) * N) = 0 := by
      have e : (N + p) ^ 2 * ((x * x - y * y) * p + 2 * x * y * q + (x ^ 2 + y ^ 2) * N) =
          (x * (N + p)) ^ 2 * (p + N) - (N + p) ^ 2 * y ^ 2 * p + 2 * (x * (N + p)) * y * q * (N + p)
            + (N + p) ^ 2 * y ^ 2 * N := by ring
      rw [e, hx]
      linear_combination (y ^ 2 * (N + p)) * hN2
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  refine ⟨h1, ?_⟩
  rw [h2]
  have e3 : (x * x - y * y) ^ 2 + (2 * x * y) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by ring
  rw [e3]
  have hN : 1 / 2 < N := by linarith
  nlinarith [mul_pos hZ (show 0 < N - (x^2+y^2) from by linarith),
    mul_nonneg hα0 (sq_nonneg (x^2+y^2)), mul_pos hZ hZ]


/-- Transversality at a zero of the aligned real factor (mirror of `lc_aligned_area_transverse`). -/
theorem area_transverse_real (Z Y : ℝ → ℂ) {s d : ℝ}
    (hZ : DifferentiableAt ℝ Z s) (hY : DifferentiableAt ℝ Y s)
    (hy : 0 < (Y s).re) (hI : lcAlignedImag (Z s) (Y s) ≠ 0)
    (hz : lcAlignedReal (Z s) (Y s) = 0)
    (hd : HasDerivAt (fun t => lcAlignedReal (Z t) (Y t)) d s) (hne : d ≠ 0) :
    ∃ e : ℝ, e ≠ 0 ∧ HasDerivAt (fun t => (star (Y t) * (Z t) ^ 2).im) e s := by
  have hYn : Y s ≠ 0 := by intro h; rw [h] at hy; simp at hy
  have hD : ‖Y s‖ + (Y s).re ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hy)
  have hZr := Complex.reCLM.differentiableAt.comp s hZ
  have hZi := Complex.imCLM.differentiableAt.comp s hZ
  have hYr := Complex.reCLM.differentiableAt.comp s hY
  have hYi := Complex.imCLM.differentiableAt.comp s hY
  have hnorm := hY.norm ℂ hYn
  have hB : DifferentiableAt ℝ (fun t => lcAlignedImag (Z t) (Y t)) s :=
    hZi.sub ((hZr.mul hYi).div (hnorm.add hYr) hD)
  let C : ℝ → ℝ := fun t => (‖Y t‖ + (Y t).re) * lcAlignedImag (Z t) (Y t)
  have hC : DifferentiableAt ℝ C s := (hnorm.add hYr).mul hB
  have he : C s * d ≠ 0 := mul_ne_zero (mul_ne_zero hD hI) hne
  have hprod : HasDerivAt (fun t => C t * lcAlignedReal (Z t) (Y t)) (C s * d) s := by
    convert hC.hasDerivAt.mul hd using 1
    simp only [hz, mul_zero, zero_add]
  have hnear : ∀ᶠ t in 𝓝 s, 0 < (Y t).re := hYr.continuousAt (lt_mem_nhds hy)
  refine ⟨C s * d, he, ?_⟩
  apply hprod.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  rw [lc_aligned_collinearity_factorization (Z t) (Y t) ht]
  ring

/-! ### Reconstruction of a centered configuration -/

theorem reconAt_eq_cRS (a b c : ℝ) (hM : a + b + c ≠ 0) (u v : ℂ) :
    reconAt (![a, b, c] : Mass) u v = centeredRelativeState a b c u v := by
  have hMc : ((a : ℂ) + b + c) ≠ 0 := by exact_mod_cast hM
  have hs : ((a + b + c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM
  ext i <;> fin_cases i <;>
  simp [reconAt, reconCenter, centeredRelativeState, Complex.real_smul] <;>
  field_simp <;> ring

theorem recon_rel_eq (a b c : ℝ) (hM : a + b + c ≠ 0) (q v : State)
    (hq : ∑ i : Body, (![a, b, c] : Mass) i • q i = 0)
    (hv : ∑ i : Body, (![a, b, c] : Mass) i • v i = 0) :
    recon (![a, b, c] : Mass)
      ((q 0 - q 1, v 0 - v 1, q 2 - q 1, v 2 - v 1) : HState) = (q, v) := by
  unfold recon
  simp only
  rw [reconAt_eq_cRS a b c hM, reconAt_eq_cRS a b c hM]
  have := centeredRelativeState_recover (![a, b, c] : Mass) q hM hq
  have h2 := centeredRelativeState_recover (![a, b, c] : Mass) v hM hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at this h2
  rw [this, h2]


/-! ### Zero structure on the LC window -/

theorem zdat_aligned (a b c η : ℝ) :
    lcAlignedRealCoordinate (zdat a b c η) = η ∧ lcAlignedImagCoordinate (zdat a b c η) = 0 := by
  simp [lcAlignedRealCoordinate, lcAlignedImagCoordinate, lcAlignedReal, lcAlignedImag, zdat]

theorem lc_zero_structure (a b c η r w : ℝ) (hw : 0 < w) (hη : η < 0) (hr : 0 < r)
    (ζ : ℝ → LCParameterState)
    (hζ : ∀ t ∈ Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hY : ∀ s ∈ Icc 0 r, 0 < (ζ s).2.2.2.2.1.re)
    (hrate : ∀ s ∈ Icc 0 r, w / 2 < lcAlignedRealRate (ζ s) ∧ w / 2 < lcAlignedImagRate (ζ s))
    (h1 : ζ (r / 2) = zdat a b c η) (hη3 : -η < w / 2 * (r / 4)) :
    ∃ s', r / 2 < s' ∧ s' < 3 * r / 4 ∧ lcAlignedRealCoordinate (ζ s') = 0 ∧
      (∀ s ∈ Icc 0 r, (ζ s).2.1 ≠ 0) ∧
      (∀ s ∈ Icc 0 r, lcAlignedRealCoordinate (ζ s) = 0 ↔ s = s') ∧
      (∀ s ∈ Icc 0 r, lcAlignedImagCoordinate (ζ s) = 0 ↔ s = r / 2) ∧
      (∀ s ∈ Icc 0 r, (star (ζ s).2.2.2.2.1 * (ζ s).2.1 ^ 2).im = 0 ↔ s = r / 2 ∨ s = s') ∧
      StrictMonoOn (fun s => lcAlignedRealCoordinate (ζ s)) (Icc 0 r) ∧
      StrictMonoOn (fun s => lcAlignedImagCoordinate (ζ s)) (Icc 0 r) := by
  have hA' : ∀ s ∈ Icc 0 r, HasDerivAt (fun s => lcAlignedRealCoordinate (ζ s))
      (lcAlignedRealRate (ζ s)) s := fun s hs =>
    lc_aligned_real_trajectory_derivative ζ s (hY s hs) (hζ s hs)
  have hB' : ∀ s ∈ Icc 0 r, HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
      (lcAlignedImagRate (ζ s)) s := fun s hs =>
    lc_aligned_imag_trajectory_derivative ζ s (hY s hs) (hζ s hs)
  have hAm : StrictMonoOn (fun s => lcAlignedRealCoordinate (ζ s)) (Icc 0 r) :=
    strictMono_of_rate hA' (fun s hs => lt_trans (half_pos hw) (hrate s hs).1)
  have hBm : StrictMonoOn (fun s => lcAlignedImagCoordinate (ζ s)) (Icc 0 r) :=
    strictMono_of_rate hB' (fun s hs => lt_trans (half_pos hw) (hrate s hs).2)
  obtain ⟨hA0, hB0⟩ := zdat_aligned a b c η
  rw [← h1] at hA0 hB0
  have hmem : ∀ x, 0 ≤ x → x ≤ r → x ∈ Icc 0 r := fun x h1 h2 => ⟨h1, h2⟩
  have hq : r / 2 ∈ Icc 0 r := hmem _ (by linarith) (by linarith)
  have hq1 : r / 4 ∈ Icc 0 r := hmem _ (by linarith) (by linarith)
  have hq3 : 3 * r / 4 ∈ Icc 0 r := hmem _ (by linarith) (by linarith)
  -- quantitative growth of the real aligned coordinate
  have hlow : (w / 2) * (r / 4) ≤ lcAlignedRealCoordinate (ζ (r / 2)) - lcAlignedRealCoordinate (ζ (r / 4)) := by
    have := lin_lower (f := fun s => lcAlignedRealCoordinate (ζ s)) (g := fun s => lcAlignedRealRate (ζ s))
      (C := w / 2) (x := r / 4) (y := r / 2) (by linarith)
      (fun t ht => hA' t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => (hrate t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
    have e : r / 2 - r / 4 = r / 4 := by ring
    rw [e] at this; exact this
  have hhigh : (w / 2) * (r / 4) ≤ lcAlignedRealCoordinate (ζ (3 * r / 4)) - lcAlignedRealCoordinate (ζ (r / 2)) := by
    have := lin_lower (f := fun s => lcAlignedRealCoordinate (ζ s)) (g := fun s => lcAlignedRealRate (ζ s))
      (C := w / 2) (x := r / 2) (y := 3 * r / 4) (by linarith)
      (fun t ht => hA' t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => (hrate t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
    have e : 3 * r / 4 - r / 2 = r / 4 := by ring
    rw [e] at this; exact this
  have hlo : lcAlignedRealCoordinate (ζ (r / 4)) < 0 := by rw [hA0] at hlow; nlinarith
  have hhi : 0 < lcAlignedRealCoordinate (ζ (3 * r / 4)) := by rw [hA0] at hhigh; nlinarith
  have hcont : ContinuousOn (fun s => lcAlignedRealCoordinate (ζ s)) (Icc (r / 4) (3 * r / 4)) :=
    fun t ht => (hA' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨s', hs', hAs'⟩ := intermediate_value_Icc (by linarith : r / 4 ≤ 3 * r / 4) hcont
    (show (0 : ℝ) ∈ Icc (lcAlignedRealCoordinate (ζ (r / 4))) (lcAlignedRealCoordinate (ζ (3 * r / 4))) from
      ⟨hlo.le, hhi.le⟩)
  have hAs'' : lcAlignedRealCoordinate (ζ s') = 0 := hAs'
  clear hAs'
  have hAs' := hAs''
  have hs'I : s' ∈ Icc 0 r := hmem _ (by linarith [hs'.1]) (by linarith [hs'.2])
  have hgt : r / 2 < s' := by
    by_contra h
    have hle : s' ≤ r / 2 := not_lt.1 h
    have := hAm.monotoneOn hs'I hq hle
    rw [hAs', hA0] at this
    linarith
  have hlt : s' < 3 * r / 4 := by
    rcases lt_or_eq_of_le hs'.2 with h | h
    · exact h
    · exfalso; rw [h] at hAs'; linarith
  have hAeq : ∀ s ∈ Icc 0 r, lcAlignedRealCoordinate (ζ s) = 0 ↔ s = s' := by
    intro s hs
    constructor
    · intro h; exact hAm.injOn hs hs'I (by show lcAlignedRealCoordinate (ζ s) = lcAlignedRealCoordinate (ζ s'); rw [h, hAs'])
    · rintro rfl; exact hAs'
  have hBeq : ∀ s ∈ Icc 0 r, lcAlignedImagCoordinate (ζ s) = 0 ↔ s = r / 2 := by
    intro s hs
    constructor
    · intro h; exact hBm.injOn hs hq (by show lcAlignedImagCoordinate (ζ s) = lcAlignedImagCoordinate (ζ (r / 2)); rw [h, hB0])
    · rintro rfl; exact hB0
  have hne : ∀ s ∈ Icc 0 r, (ζ s).2.1 ≠ 0 := by
    intro s hs hz
    have h1 : lcAlignedRealCoordinate (ζ s) = 0 := by simp [lcAlignedRealCoordinate, lcAlignedReal, hz]
    have h2 : lcAlignedImagCoordinate (ζ s) = 0 := by simp [lcAlignedImagCoordinate, lcAlignedImag, hz]
    have := (hAeq s hs).1 h1
    have := (hBeq s hs).1 h2
    linarith
  refine ⟨s', hgt, hlt, hAs', hne, hAeq, hBeq, ?_, hAm, hBm⟩
  intro s hs
  rw [lc_aligned_collinearity_factorization _ _ (hY s hs)]
  have hD : 0 < ‖(ζ s).2.2.2.2.1‖ + (ζ s).2.2.2.2.1.re :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (hY s hs)
  have : (‖(ζ s).2.2.2.2.1‖ + (ζ s).2.2.2.2.1.re) * lcAlignedReal (ζ s).2.1 (ζ s).2.2.2.2.1 *
      lcAlignedImag (ζ s).2.1 (ζ s).2.2.2.2.1 = 0 ↔
      lcAlignedRealCoordinate (ζ s) = 0 ∨ lcAlignedImagCoordinate (ζ s) = 0 := by
    rw [mul_assoc, mul_eq_zero, or_iff_right hD.ne', mul_eq_zero]; rfl
  rw [this, hAeq s hs, hBeq s hs, or_comm]


/-! ### Middle bodies -/

theorem lcPositions_diffs {a b c : ℝ} (z : LCParameterState) (hp : z.1 = (a, b, c, 1)) :
    lcPositions z 0 - lcPositions z 1 = (1 : ℝ) • z.2.1 ^ 2 ∧
    lcPositions z 2 - lcPositions z 1 =
      z.2.2.2.2.1 + (a / (a + b)) • ((1 : ℝ) • z.2.1 ^ 2) := by
  have hh := centeredRelativeState_differences a b c ((1 : ℝ) • z.2.1 ^ 2)
    (z.2.2.2.2.1 + (a / (a + b)) • ((1 : ℝ) • z.2.1 ^ 2))
  have e : lcPositions z = centeredRelativeState a b c ((1 : ℝ) • z.2.1 ^ 2)
      (z.2.2.2.2.1 + (a / (a + b)) • ((1 : ℝ) • z.2.1 ^ 2)) := by
    simp only [lcPositions, hp]
  rw [e]; exact hh

theorem star_re_mul (x y : ℝ) : star (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) := by
  simp [Complex.star_def]

theorem middle_one_lc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Z Y : ℂ) (q : State)
    (hq0 : q 0 - q 1 = (1 : ℝ) • Z ^ 2)
    (hq2 : q 2 - q 1 = Y + (a / (a + b)) • ((1 : ℝ) • Z ^ 2))
    (hA : lcAlignedReal Z Y = 0) (hZ : Z ≠ 0) (hZs : ‖Z‖ ^ 2 < 1 / 2) (hY : 1 / 2 < Y.re) :
    Middle q 1 := by
  have hab : 0 < a + b := add_pos ha hb
  have hα0 : 0 ≤ a / (a + b) := by positivity
  have hα1 : a / (a + b) ≤ 1 := by rw [div_le_one hab]; linarith
  have hN : ‖Y‖ = Real.sqrt (Y.re ^ 2 + Y.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  have hA' : Z.re + Z.im * Y.im / (Real.sqrt (Y.re ^ 2 + Y.im ^ 2) + Y.re) = 0 := by
    have := hA; unfold lcAlignedReal at this; rw [hN] at this; exact this
  have hZ2 : 0 < Z.re ^ 2 + Z.im ^ 2 := by
    have : 0 < ‖Z‖ ^ 2 := by positivity
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hZ3 : Z.re ^ 2 + Z.im ^ 2 < 1 / 2 := by
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hZs
  obtain ⟨h1, h2⟩ := mid1_algebra Z.re Z.im Y.re Y.im (a / (a + b)) (by linarith) hα0 hα1 hA' hZ2
    hY hZ3
  have hu : (1 : ℝ) • Z ^ 2 ≠ 0 := by simpa using hZ
  apply middle_one_of_re_neg hq0 hq2 hu
  · rw [star_mul_im]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      one_mul, pow_two, Complex.mul_re, Complex.mul_im]
    linear_combination h1
  · rw [star_mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      one_mul, pow_two, Complex.mul_re, Complex.mul_im]
    nlinarith [h2]


/-! ### Assembly: from an LC solution window to a realized word -/

set_option maxHeartbeats 3200000 in
theorem assembly (a b c η r : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hη : η < 0)
    (hr : 0 < r) (ζ : ℝ → LCParameterState)
    (hζ : ∀ t ∈ Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hp0 : (ζ 0).1 = (a, b, c, 1))
    (hcon : 2 * ‖(ζ 0).2.2.1‖ ^ 2 - (a + b) = (ζ 0).2.2.2.1 * ‖(ζ 0).2.1‖ ^ 2)
    (hadm : ∀ s ∈ Icc 0 r, LCAdmissible (ζ s))
    (hsm : ∀ s ∈ Icc 0 r, ‖(ζ s).2.1‖ ^ 2 < 1 / 2 ∧ 1 / 2 < (ζ s).2.2.2.2.1.re)
    (hrate : ∀ s ∈ Icc 0 r, w0 a b / 2 < lcAlignedRealRate (ζ s) ∧
      w0 a b / 2 < lcAlignedImagRate (ζ s))
    (h1 : ζ (r / 2) = zdat a b c η) (hη1 : η ^ 2 ≤ 1)
    (hη2 : (c * (a + b) / (a + b + c) * (Lam a b c) ^ 2 / 2 + 1) * η ^ 2 < b * c / 2)
    (hη3 : -η < w0 a b / 2 * (r / 4)) :
    WordRealizable (![a, b, c] : Mass) ![0, 1] := by
  have hab : 0 < a + b := add_pos ha hb
  have hM : a + b + c ≠ 0 := by positivity
  have hm : PositiveMass (![a, b, c] : Mass) := by
    intro i; fin_cases i <;> simp [ha, hb, hc]
  have hw := w0_pos hab
  have hY : ∀ s ∈ Icc 0 r, 0 < (ζ s).2.2.2.2.1.re := fun s hs => by linarith [(hsm s hs).2]
  obtain ⟨s', hgt, hlt, hAs', hne, hAeq, hBeq, hFiff, hAm, hBm⟩ :=
    lc_zero_structure a b c η r (w0 a b) hw hη hr ζ hζ hY hrate h1 hη3
  have hneI : ∀ s ∈ Ioo 0 r, (ζ s).2.1 ≠ 0 := fun s hs => hne s (Ioo_subset_Icc_self hs)
  have hpar : ∀ s ∈ Icc 0 r, (ζ s).1 = (a, b, c, 1) := fun s hs => by
    rw [lc_augmented_parameters_constant ζ hζ s hs, hp0]
  set T := lcClock (fun t => (ζ t).2.1) 0 with hTdef
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Icc 0 r) := lc_integral_clock_continuousOn _ hr.le hcZ
  have hTm : StrictMonoOn T (Icc 0 r) := lc_actual_integral_clock_strictMono ζ hr.le hζ hneI
  have hT0 : T 0 = 0 := by simp [hTdef, lcClock]
  have hinv := lc_window_inverse T hr.le hTc hTm
  set τ := lcWindowInverse T 0 r with hτdef
  have hphys : ∀ t ∈ Ioo (1 * T 0) (1 * T r), ∀ i : Body,
      HasDerivAt (fun u => lcPhysicalPositions ζ a b c 1 1 τ u i)
        (lcPhysicalVelocities ζ a b c 1 1 τ t i) t ∧
      HasDerivAt (fun u => lcPhysicalVelocities ζ a b c 1 1 τ u i)
        (force (![a, b, c] : Mass) (lcPhysicalPositions ζ a b c 1 1 τ t) i) t :=
    lcG_physical_interval ζ a b c 1 1 hab.ne' hM one_pos one_pos (by norm_num) hr.le hζ hp0 hcon hneI
  have hcoll : ∀ t ∈ Ioo (1 * T 0) (1 * T r),
      CollisionFree (lcPhysicalPositions ζ a b c 1 1 τ t) :=
    lcG_collisionFree ζ a b c 1 1 hr.le one_ne_zero one_pos hζ hp0 hneI
      (fun s hs => hadm s (Ioo_subset_Icc_self hs))
  have hr0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hrr : r ∈ Icc 0 r := ⟨hr.le, le_rfl⟩
  have hTr : 0 < T r := by
    have h := hTm hr0 hrr hr; rwa [hT0] at h
  have hmemI : ∀ x, 0 < x → x < r → x ∈ Icc 0 r := fun x h1 h2 => ⟨h1.le, h2.le⟩
  have hTpos : ∀ s ∈ Ioo 0 r, 0 < T s ∧ T s < T r := by
    intro s hs
    have h1 := hTm hr0 (Ioo_subset_Icc_self hs) hs.1
    have h2 := hTm (Ioo_subset_Icc_self hs) hrr hs.2
    rw [hT0] at h1; exact ⟨h1, h2⟩
  set m : Mass := ![a, b, c] with hmdef
  set Q := lcPhysicalPositions ζ a b c 1 1 τ with hQdef
  set V := lcPhysicalVelocities ζ a b c 1 1 τ with hVdef
  let ζr : ℝ → HState := fun t => (Q t 0 - Q t 1, V t 0 - V t 1, Q t 2 - Q t 1, V t 2 - V t 1)
  have hζr : ∀ t ∈ Ioo 0 (T r), HasDerivAt ζr (relField m (ζr t)) t := by
    intro t ht
    have ht' : t ∈ Ioo (1 * T 0) (1 * T r) := by simpa [hT0] using ht
    exact hasDerivAt_rel_of_newton m Q V t (fun i => (hphys t ht' i).1) (fun i => (hphys t ht' i).2)
  have hfree : ∀ t ∈ Ioo 0 (T r), HelioFree (ζr t) := by
    intro t ht
    have ht' : t ∈ Ioo (1 * T 0) (1 * T r) := by simpa [hT0] using ht
    have hcf := hcoll t ht'
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : Q t 0 = Q t 1 := sub_eq_zero.1 h
      exact absurd (hcf this) (by decide)
    · intro h
      have : Q t 2 = Q t 1 := sub_eq_zero.1 h
      exact absurd (hcf this) (by decide)
    · intro h
      have : Q t 2 = Q t 0 := sub_left_inj.1 h
      exact absurd (hcf this) (by decide)
  have hrecon : ∀ t, recon m (ζr t) = (Q t, V t) := fun t =>
    recon_rel_eq a b c hM (Q t) (V t) (lcPhysical_centered ζ a b c 1 1 τ t hM).1
      (lcPhysical_centered ζ a b c 1 1 τ t hM).2
  have hr2 : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  have ht₁ : T (r / 2) ∈ Ioo 0 (T r) := hTpos _ hr2
  have hτ1 : τ (T (r / 2)) = r / 2 := hinv.1 _ hr2
  have hQ1 : Q (T (r / 2)) = explQ a b c η := by
    simp only [hQdef, lcPhysicalPositions, explQ, div_one, hτ1, h1]
  have hV1 : V (T (r / 2)) = explV a b c η := by
    simp only [hVdef, lcPhysicalVelocities, explV, div_one, hτ1, h1]
  have hL : angularMomentum m (recon m (ζr (T (r / 2)))).1 (recon m (ζr (T (r / 2)))).2 = 0 := by
    rw [hrecon]; simp only; rw [hQ1, hV1]; exact expl_angular c η ha hb hc hη.ne
  have hE : energy m (recon m (ζr (T (r / 2)))).1 (recon m (ζr (T (r / 2)))).2 < 0 := by
    rw [hrecon]; simp only; rw [hQ1, hV1]; exact expl_energy c η ha hb hc hη.ne hη1 hη2
  let o : NegOrbit m := NegOrbit.ofRel hm hζr hfree ht₁ hL hE
  have hodom : o.domain = Ioo 0 (T r) := rfl
  have hoq : ∀ t, o.q t = Q t := fun t => by
    show (recon m (ζr t)).1 = Q t
    rw [hrecon]
  set F : ℝ → ℝ := fun s => (star (ζ s).2.2.2.2.1 * (ζ s).2.1 ^ 2).im with hFdef
  have hQs : ∀ s ∈ Ioo 0 r, Q (T s) = lcPositions (ζ s) := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hτs : τ (T s) = s := hinv.1 s hs
    simp only [hQdef]
    rw [lcPhysicalPositions_eq_chart ζ a b c 1 1 τ (T s) (by rw [div_one, hτs]; exact hpar s hsI),
      div_one, hτs]
  have hArea : ∀ s ∈ Ioo 0 r, area (o.q (T s)) = F s := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    rw [hoq, hQs s hs, lcPositions_area, hpar s hsI]
    simp [hFdef]
  have hq1 : r / 4 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  have hq3 : 3 * r / 4 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  have hs'm : s' ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  have hdom : ∀ t ∈ Icc (T (r / 4)) (T (3 * r / 4)), t ∈ Ioo 0 (T r) := fun t ht =>
    ⟨lt_of_lt_of_le (hTpos _ hq1).1 ht.1, lt_of_le_of_lt ht.2 (hTpos _ hq3).2⟩
  have hTlt : ∀ x ∈ Ioo 0 r, ∀ y ∈ Ioo 0 r, x < y → T x < T y := fun x hx y hy h =>
    hTm (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h
  -- derivative transfer to physical time
  have hder : ∀ s ∈ Ioo 0 r, ∀ e : ℝ, e ≠ 0 → HasDerivAt F e s →
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => area (o.q t)) d (T s) := by
    intro s hs e he hF
    have hsI := Ioo_subset_Icc_self hs
    have hZc' : HasDerivAt (fun u => (ζ u).2.1) (ζ s).2.2.1 s := (hζ s hsI).snd.fst
    have hZc : ContinuousAt (fun t => (ζ t).2.1) s := hZc'.continuousAt
    have hτd := lc_window_inverse_hasDerivAt (fun t => (ζ t).2.1) T hTm hs hZc (hneI s hs)
      (lc_actual_clock_derivative ζ hζ hs)
    have hτs : τ (T s) = s := hinv.1 s hs
    have hF' : HasDerivAt F e (τ (T s)) := by rw [hτs]; exact hF
    have hc := hF'.comp (T s) hτd
    refine ⟨e * (‖(ζ s).2.1‖ ^ 2)⁻¹, mul_ne_zero he
      (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hneI s hs)))), ?_⟩
    apply hc.congr_of_eventuallyEq
    have hmem : Ioo 0 (T r) ∈ 𝓝 (T s) := isOpen_Ioo.mem_nhds (hTpos s hs)
    filter_upwards [hmem] with t ht
    obtain ⟨hs2, hTs2⟩ := hinv.2 t (by rw [hT0]; exact ht)
    have := hArea (τ t) hs2
    rw [hTs2] at this
    exact this
  have hZd : ∀ s ∈ Icc 0 r, DifferentiableAt ℝ (fun u => (ζ u).2.1) s := fun s hs => by
    have h : HasDerivAt (fun u => (ζ u).2.1) (ζ s).2.2.1 s := (hζ s hs).snd.fst
    exact h.differentiableAt
  have hYd : ∀ s ∈ Icc 0 r, DifferentiableAt ℝ (fun u => (ζ u).2.2.2.2.1) s := fun s hs => by
    have h : HasDerivAt (fun u => (ζ u).2.2.2.2.1)
      (lcAugmentedField (ζ s)).2.2.2.2.1 s := (hζ s hs).snd.snd.snd.snd.fst
    exact h.differentiableAt
  have hr2I : r / 2 ∈ Icc 0 r := Ioo_subset_Icc_self hr2
  have hs'I : s' ∈ Icc 0 r := Ioo_subset_Icc_self hs'm
  obtain ⟨hA0, hB0⟩ := zdat_aligned a b c η
  rw [← h1] at hA0 hB0
  have hFr2 : ∃ e, e ≠ 0 ∧ HasDerivAt F e (r / 2) := by
    have hB' := lc_aligned_imag_trajectory_derivative ζ (r / 2) (hY _ hr2I) (hζ _ hr2I)
    have hreal : lcAlignedReal (ζ (r / 2)).2.1 (ζ (r / 2)).2.2.2.2.1 ≠ 0 := by
      have : lcAlignedRealCoordinate (ζ (r / 2)) ≠ 0 := by rw [hA0]; exact hη.ne
      exact this
    obtain ⟨e, he, -, hd⟩ := lc_aligned_area_transverse (fun t => (ζ t).2.1)
      (fun t => (ζ t).2.2.2.2.1) (hZd _ hr2I) (hYd _ hr2I) (hY _ hr2I) hreal hB0 hB'
      (by have := (hrate _ hr2I).2; linarith)
    exact ⟨e, he, hd⟩
  have hFs' : ∃ e, e ≠ 0 ∧ HasDerivAt F e s' := by
    have hA' := lc_aligned_real_trajectory_derivative ζ s' (hY _ hs'I) (hζ _ hs'I)
    have hI : lcAlignedImag (ζ s').2.1 (ζ s').2.2.2.2.1 ≠ 0 := by
      have : lcAlignedImagCoordinate (ζ s') ≠ 0 := fun h => by
        have := (hBeq s' hs'I).1 h; linarith
      exact this
    obtain ⟨e, he, hd⟩ := area_transverse_real (fun t => (ζ t).2.1)
      (fun t => (ζ t).2.2.2.2.1) (hZd _ hs'I) (hYd _ hs'I) (hY _ hs'I) hI hAs' hA'
      (by have := (hrate _ hs'I).1; linarith)
    exact ⟨e, he, hd⟩
  -- Middle bodies
  have hα : 0 < a / (a + b) := by positivity
  have hα1 : a / (a + b) < 1 := by rw [div_lt_one hab]; linarith
  have hmid0 : Middle (o.q (T (r / 2))) 0 := by
    rw [hoq, hQ1, explQ_eq]
    have hd := centeredRelativeState_differences a b c ((η ^ 2 : ℝ) : ℂ)
      ((1 + a / (a + b) * η ^ 2 : ℝ) : ℂ)
    have hη2pos : 0 < η ^ 2 := by have := hη.ne; positivity
    have hv0 : 0 < 1 + a / (a + b) * η ^ 2 := by positivity
    apply middle_zero_of_re_pos hd.1 hd.2
    · exact_mod_cast hη2pos.ne'
    · rw [star_re_mul, Complex.ofReal_im]
    · rw [star_re_mul, Complex.ofReal_re]; positivity
    · rw [norm_ofReal_sq, norm_ofReal_sq, abs_of_pos hη2pos, abs_of_pos hv0]
      nlinarith [mul_pos (sub_pos.2 hα1) hη2pos]
  have hmid1 : Middle (o.q (T s')) 1 := by
    rw [hoq, hQs s' hs'm]
    have hd := lcPositions_diffs (ζ s') (hpar s' hs'I)
    exact middle_one_lc ha hb _ _ _ hd.1 hd.2 hAs' (hne s' hs'I) (hsm s' hs'I).1 (hsm s' hs'I).2
  -- the word
  have hTinj : ∀ x ∈ Ioo 0 r, ∀ y ∈ Ioo 0 r, T x = T y → x = y := fun x hx y hy h =>
    hTm.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h
  have hFne : ∀ s ∈ Ioo 0 r, s ≠ r / 2 → s ≠ s' → F s ≠ 0 := by
    intro s hs h1 h2 h
    have := (hFiff s (Ioo_subset_Icc_self hs)).1 h
    rcases this with h | h
    · exact h1 h
    · exact h2 h
  refine wordRealizable_of_neg_window hm o ![0, 1] (lo := T (r / 4)) (hi := T (3 * r / 4))
    (hTlt _ hq1 _ hq3 (by linarith)) ?_ ?_ ?_ ![T (r / 2), T s'] ?_ ?_ ?_ ?_ ?_
  · intro t ht; exact hdom t ht
  · rw [hArea _ hq1]; exact hFne _ hq1 (by linarith) (by linarith)
  · rw [hArea _ hq3]; exact hFne _ hq3 (by linarith) (by linarith)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact hTlt _ hr2 _ hs'm (by linarith)
  · intro i
    fin_cases i
    · exact ⟨hTlt _ hq1 _ hr2 (by linarith), hTlt _ hr2 _ hq3 (by linarith)⟩
    · exact ⟨hTlt _ hq1 _ hs'm (by linarith), hTlt _ hs'm _ hq3 (by linarith)⟩
  · intro t ht
    obtain ⟨hs2, hTs2⟩ := hinv.2 t (by rw [hT0]; exact hdom t ht)
    have hsI2 := Ioo_subset_Icc_self hs2
    have harea := hArea (τ t) hs2
    rw [hTs2] at harea
    rw [harea]
    constructor
    · intro h0
      rcases (hFiff _ hsI2).1 h0 with h | h
      · exact ⟨0, by show T (r / 2) = t; rw [← hTs2, h]⟩
      · exact ⟨1, by show T s' = t; rw [← hTs2, h]⟩
    · rintro ⟨i, hi⟩
      rw [hFdef]
      show (star (ζ (τ t)).2.2.2.2.1 * (ζ (τ t)).2.1 ^ 2).im = 0
      rw [hFiff _ hsI2]
      fin_cases i
      · left
        have hi' : T (r / 2) = t := hi
        exact hTinj _ hs2 _ hr2 (by rw [hTs2, hi'])
      · right
        have hi' : T s' = t := hi
        exact hTinj _ hs2 _ hs'm (by rw [hTs2, hi'])
  · intro i
    fin_cases i
    · exact hmid0
    · exact hmid1
  · intro i
    fin_cases i
    · obtain ⟨e, he, hd⟩ := hFr2
      exact hder _ hr2 e he hd
    · obtain ⟨e, he, hd⟩ := hFs'
      exact hder _ hs'm e he hd


/-! ### The reference rates -/

theorem continuous_zdat (a b c : ℝ) : Continuous (zdat a b c) := by
  have h : (fun η : ℝ => (⟨0, Lam a b c * η⟩ : ℂ)) =
      fun η => Complex.I * ((Lam a b c * η : ℝ) : ℂ) := by
    funext η; apply Complex.ext <;> simp
  unfold zdat
  refine continuous_const.prodMk (Complex.continuous_ofReal.prodMk
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk ?_))))
  rw [h]; fun_prop

theorem rate_at_ref (a b c : ℝ) :
    lcAlignedRealRate (zdat a b c 0) = w0 a b ∧ lcAlignedImagRate (zdat a b c 0) = w0 a b := by
  set z₀ := zdat a b c 0 with hz₀
  have hY : 0 < z₀.2.2.2.2.1.re := by simp [hz₀, zdat]
  have hγ : HasDerivAt (fun s : ℝ => z₀ + s • lcAugmentedField z₀) (lcAugmentedField z₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (lcAugmentedField z₀)).const_add z₀
  have hZ : ∀ s : ℝ, (z₀ + s • lcAugmentedField z₀).2.1 = ⟨s * w0 a b, s * w0 a b⟩ := by
    intro s
    apply Complex.ext <;>
      simp [hz₀, zdat, lcAugmentedField, lcParameterizedField, lcThreeBodyField, W0]
  have hYs : ∀ s : ℝ, (z₀ + s • lcAugmentedField z₀).2.2.2.2.1 = 1 := by
    intro s
    simp [hz₀, zdat, lcAugmentedField, lcParameterizedField, lcThreeBodyField]
  have hy0 : z₀ = z₀ + (0 : ℝ) • lcAugmentedField z₀ := by simp
  constructor
  · have hf := ((lc_aligned_real_contDiffAt hY).differentiableAt (by simp)).hasFDerivAt
    have hd := hf.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hc : (lcAlignedRealCoordinate ∘ fun s : ℝ => z₀ + s • lcAugmentedField z₀) =
        fun s => s * w0 a b := by
      funext s
      simp only [Function.comp, lcAlignedRealCoordinate, hZ, hYs, lcAlignedReal]
      simp
    rw [hc] at hd
    have := hd.unique (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w0 a b))
    exact this
  · have hf := ((lc_aligned_imag_contDiffAt hY).differentiableAt (by simp)).hasFDerivAt
    have hd := hf.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hc : (lcAlignedImagCoordinate ∘ fun s : ℝ => z₀ + s • lcAugmentedField z₀) =
        fun s => s * w0 a b := by
      funext s
      simp only [Function.comp, lcAlignedImagCoordinate, hZ, hYs, lcAlignedImag]
      simp
    rw [hc] at hd
    have := hd.unique (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w0 a b))
    exact this


/-! ### Constraint propagation from an interior time -/

theorem lc_constraint_mid (ζ : ℝ → LCParameterState) {a b x μ : ℝ} (hx : x ∈ Icc a b)
    (hζ : ∀ t ∈ Icc a b, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hinit : 2 * ‖(ζ x).2.2.1‖ ^ 2 - μ = (ζ x).2.2.2.1 * ‖(ζ x).2.1‖ ^ 2) :
    ∀ t ∈ Icc a b, 2 * ‖(ζ t).2.2.1‖ ^ 2 - μ = (ζ t).2.2.2.1 * ‖(ζ t).2.1‖ ^ 2 := by
  intro t ht
  let F := fun t => (ζ t).1.2.2.2 ^ 2 •
    jacobiInnerPerturbation (ζ t).1.1 (ζ t).1.2.1 (ζ t).1.2.2.1
      ((ζ t).1.2.2.2 • (ζ t).2.1 ^ 2) (ζ t).2.2.2.2.1
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt
      (fun r => 2 * ‖(ζ r).2.2.1‖ ^ 2 - μ - (ζ r).2.2.2.1 * ‖(ζ r).2.1‖ ^ 2) 0 (Icc a b) s := by
    intro s hs
    exact (lc_constraint_hasDerivAt (fun t => (ζ t).2.1) (fun t => (ζ t).2.2.1)
      (fun t => (ζ t).2.2.2.1) μ s (F s) (hζ s hs).snd.fst (hζ s hs).snd.snd.fst
      (hζ s hs).snd.snd.snd.fst).hasDerivWithinAt
  have hbnd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun s hs => (le_refl ‖(0 : ℝ)‖)) hx ht
  simp only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hbnd
  have h := hinit
  linarith

/-! ### The window of nearby solutions -/

theorem exists_window (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ η : ℝ, -ρ < η → η < 0 →
      ∃ ζ : ℝ → LCParameterState,
        (∀ t ∈ Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t) ∧
        (ζ 0).1 = (a, b, c, 1) ∧
        (2 * ‖(ζ 0).2.2.1‖ ^ 2 - (a + b) = (ζ 0).2.2.2.1 * ‖(ζ 0).2.1‖ ^ 2) ∧
        (∀ s ∈ Icc 0 r, LCAdmissible (ζ s)) ∧
        (∀ s ∈ Icc 0 r, ‖(ζ s).2.1‖ ^ 2 < 1 / 2 ∧ 1 / 2 < (ζ s).2.2.2.2.1.re) ∧
        (∀ s ∈ Icc 0 r, w0 a b / 2 < lcAlignedRealRate (ζ s) ∧
          w0 a b / 2 < lcAlignedImagRate (ζ s)) ∧
        ζ (r / 2) = zdat a b c η := by
  have hab : 0 < a + b := add_pos ha hb
  have hw := w0_pos hab
  have hadm₀ : LCAdmissible (zdat a b c 0) := zdat_admissible c 0 ha hb (by norm_num)
  obtain ⟨Φ, hΦc, -, hev⟩ := lc_joint_flow_time_derivative_control hadm₀
  set z₀ := zdat a b c 0 with hz₀
  let g : LCParameterState × ℝ → LCParameterState := fun zt => (zt.1.1, Φ zt)
  have hg : ContinuousAt g (z₀, 0) := continuousAt_fst.fst.prodMk hΦc
  have hg0 : g (z₀, 0) = z₀ := by
    have := hev.self_of_nhds
    simp only [g]
    rw [this.1]
  -- the open condition
  have hY0 : 0 < z₀.2.2.2.2.1.re := by simp [hz₀, zdat]
  obtain ⟨hR0, hI0⟩ := rate_at_ref a b c
  have hP : ∀ᶠ y in 𝓝 z₀, LCAdmissible y ∧ ‖y.2.1‖ ^ 2 < 1 / 2 ∧ 1 / 2 < y.2.2.2.2.1.re ∧
      w0 a b / 2 < lcAlignedRealRate y ∧ w0 a b / 2 < lcAlignedImagRate y := by
    have e1 : ∀ᶠ y in 𝓝 z₀, LCAdmissible y := isOpen_lcAdmissible.mem_nhds hadm₀
    have c2 : ContinuousAt (fun y : LCParameterState => ‖y.2.1‖ ^ 2) z₀ := by fun_prop
    have e2 : ∀ᶠ y in 𝓝 z₀, ‖y.2.1‖ ^ 2 < 1 / 2 :=
      c2.eventually_lt continuousAt_const (by simp [hz₀, zdat])
    have c3 : ContinuousAt (fun y : LCParameterState => y.2.2.2.2.1.re) z₀ := by fun_prop
    have e3 : ∀ᶠ y in 𝓝 z₀, 1 / 2 < y.2.2.2.2.1.re :=
      continuousAt_const.eventually_lt c3 (by simp [hz₀, zdat]; norm_num)
    have e4 : ∀ᶠ y in 𝓝 z₀, w0 a b / 2 < lcAlignedRealRate y :=
      continuousAt_const.eventually_lt (lc_aligned_real_rate_continuousAt hadm₀ hY0)
        (by rw [hR0]; linarith)
    have e5 : ∀ᶠ y in 𝓝 z₀, w0 a b / 2 < lcAlignedImagRate y :=
      continuousAt_const.eventually_lt (lc_aligned_imag_rate_continuousAt hadm₀ hY0)
        (by rw [hI0]; linarith)
    exact e1.and (e2.and (e3.and (e4.and e5)))
  have hP' : ∀ᶠ y in 𝓝 (g (z₀, 0)), LCAdmissible y ∧ ‖y.2.1‖ ^ 2 < 1 / 2 ∧
      1 / 2 < y.2.2.2.2.1.re ∧ w0 a b / 2 < lcAlignedRealRate y ∧
      w0 a b / 2 < lcAlignedImagRate y := by rw [hg0]; exact hP
  have hall := hev.and (hg.tendsto.eventually hP')
  obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff.1 hall
  -- the initial states are close to the reference
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousAt_iff.1 (continuous_zdat a b c).continuousAt ε hε
  refine ⟨ε, hε, ρ, hρ, ?_⟩
  intro η hη1 hη2
  have hdist : dist (zdat a b c η) z₀ < ε := by
    have := hρ' (x := η) (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
    simpa [hz₀] using this
  let ζ : ℝ → LCParameterState := fun s => g (zdat a b c η, s - ε / 2)
  have hQ : ∀ s ∈ Icc 0 ε, ((Φ (zdat a b c η, 0) = (zdat a b c η).2 ∧
      LCAdmissible ((zdat a b c η).1, Φ (zdat a b c η, s - ε / 2)) ∧
      HasDerivAt (fun t => Φ (zdat a b c η, t))
        (lcParameterizedField (zdat a b c η).1 (Φ (zdat a b c η, s - ε / 2))) (s - ε / 2)) ∧
      (LCAdmissible (ζ s) ∧ ‖(ζ s).2.1‖ ^ 2 < 1 / 2 ∧ 1 / 2 < (ζ s).2.2.2.2.1.re ∧
        w0 a b / 2 < lcAlignedRealRate (ζ s) ∧ w0 a b / 2 < lcAlignedImagRate (ζ s))) := by
    intro s hs
    refine hεQ (y := (zdat a b c η, s - ε / 2)) ?_
    rw [Prod.dist_eq]
    refine max_lt hdist ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hζ : ∀ t ∈ Icc 0 ε, HasDerivAt ζ (lcAugmentedField (ζ t)) t := by
    intro t ht
    have hd := ((hQ t ht).1.2.2).comp_sub_const t (ε / 2)
    exact (hasDerivAt_const t (zdat a b c η).1).prodMk hd
  have h1 : ζ (ε / 2) = zdat a b c η := by
    have := (hQ (ε / 2) ⟨by linarith, by linarith⟩).1.1
    simp only [ζ, g, sub_self]
    rw [this]
  refine ⟨ζ, hζ, rfl, ?_, fun s hs => (hQ s hs).2.1, fun s hs => ⟨(hQ s hs).2.2.1, (hQ s hs).2.2.2.1⟩,
    fun s hs => ⟨(hQ s hs).2.2.2.2.1, (hQ s hs).2.2.2.2.2⟩, h1⟩
  have hmid : ε / 2 ∈ Icc 0 ε := ⟨by linarith, by linarith⟩
  have hc := lc_constraint_mid ζ hmid hζ (μ := a + b) (by rw [h1]; exact zdat_constraint c η hab)
  exact hc 0 ⟨le_rfl, hε.le⟩


theorem word_01_of_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    WordRealizable (![a, b, c] : Mass) ![0, 1] := by
  have hab : 0 < a + b := add_pos ha hb
  have hw := w0_pos hab
  obtain ⟨r, hr, ρ, hρ, hwin⟩ := exists_window a b c ha hb
  set K : ℝ := c * (a + b) / (a + b + c) * (Lam a b c) ^ 2 / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set t : ℝ := min (min (ρ / 2) 1) (min (w0 a b / 2 * (r / 4) / 2) (b * c / (4 * (K + 1)))) with ht
  have ht0 : 0 < t := by
    apply lt_min (lt_min (by positivity) one_pos) (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t ≤ w0 a b / 2 * (r / 4) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht4 : t ≤ b * c / (4 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ζ, hζ, hp0, hcon, hadm, hsm, hrate, h1⟩ := hwin (-t) (by linarith) (by linarith)
  refine assembly a b c (-t) r ha hb hc (by linarith) hr ζ hζ hp0 hcon hadm hsm hrate h1 ?_ ?_ ?_
  · nlinarith
  · have h5 : (K + 1) * t ≤ b * c / 4 := by
      calc (K + 1) * t ≤ (K + 1) * (b * c / (4 * (K + 1))) :=
            mul_le_mul_of_nonneg_left ht4 (by linarith)
        _ = b * c / 4 := by field_simp
    have h6 : (K + 1) * (-t) ^ 2 ≤ (K + 1) * t := by
      have : (-t) ^ 2 ≤ t := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have : 0 < b * c := by positivity
    show (c * (a + b) / (a + b + c) * (Lam a b c) ^ 2 / 2 + 1) * (-t) ^ 2 < b * c / 2
    rw [← hK]; linarith
  · have : 0 < w0 a b / 2 * (r / 4) := by positivity
    linarith

/-- **Distinct-letter case of universal `P₂`:** the raw word `01` is realizable for every
positive mass triple. -/
theorem distinct_word_01 (m : Mass) (hm : PositiveMass m) : WordRealizable m ![0, 1] := by
  have hmeq : m = ![m 0, m 1, m 2] := by ext i; fin_cases i <;> rfl
  have := word_01_of_pos (m 0) (m 1) (m 2) (hm 0) (hm 1) (hm 2)
  rwa [← hmeq] at this

end P2D

theorem distinct_word_01 (m : Mass) (hm : PositiveMass m) : WordRealizable m ![0, 1] :=
  P2D.distinct_word_01 m hm

end ACS4
