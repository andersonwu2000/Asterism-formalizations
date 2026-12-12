import ACS4.McGehee
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The McGehee strip: static estimates and the cone barrier

State `s = (u, du, v, dv)` of the heliocentric field.  With `s₁ = ‖u‖`, `s₂ = ‖v‖`,
`r = (s₁+s₂)/2`, `δ = antiAngle s`, `νᵢ = -√r · radᵢ`, `A = -ℓ₁/√r`, `C = ℓ₂/√r`,
`J = aA + cC`, `Δ = -aA + cC`, we prove the estimates on the strip needed for the
`δ`-cone barrier.
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-! ### Definitions -/

/-- `r = (‖u‖ + ‖v‖)/2`. -/
def rr (s : HState) : ℝ := (‖s.1‖ + ‖s.2.2.1‖) / 2
/-- `ν₁ = -√r · rad₁`. -/
def nu1 (s : HState) : ℝ := -Real.sqrt (rr s) * rad1 s
/-- `ν₂ = -√r · rad₂`. -/
def nu2 (s : HState) : ℝ := -Real.sqrt (rr s) * rad2 s
/-- `A = -ℓ₁/√r`. -/
def Aq (s : HState) : ℝ := -ell1 s / Real.sqrt (rr s)
/-- `C = ℓ₂/√r`. -/
def Cq (s : HState) : ℝ := ell2 s / Real.sqrt (rr s)
/-- `J = aA + cC`. -/
def Jq (a c : ℝ) (s : HState) : ℝ := a * Aq s + c * Cq s
/-- `Δ = -aA + cC`. -/
def Dq (a c : ℝ) (s : HState) : ℝ := -a * Aq s + c * Cq s

/-- The strip. -/
def Strip (νmax : ℝ) (s : HState) : Prop :=
  s.1 ≠ 0 ∧ s.2.2.1 ≠ 0 ∧ 1 / 2 ≤ ‖s.1‖ / ‖s.2.2.1‖ ∧ ‖s.1‖ / ‖s.2.2.1‖ ≤ 2 ∧
    0 ≤ antiAngle s ∧ antiAngle s ≤ 1 / 10 ∧
    1 / 2 ≤ nu1 s ∧ nu1 s ≤ νmax ∧ 1 / 2 ≤ nu2 s ∧ nu2 s ≤ νmax

/-- Zero-angular-momentum balance in relative variables. -/
def Balance (a c ε : ℝ) (s : HState) : Prop :=
  a * ell1 s + c * ell2 s =
    (ε / (1 + ε * (a + c))) *
      (star (a • s.1 + c • s.2.2.1) * (a • s.2.1 + c • s.2.2.2)).im

/-! ### Polar facts -/

theorem polar_re_im (u v : ℂ) :
    (star u * v).re = -(‖u‖ * ‖v‖ * Real.cos (Complex.arg (-(star u * v)))) ∧
    (star u * v).im = -(‖u‖ * ‖v‖ * Real.sin (Complex.arg (-(star u * v)))) := by
  have hn : ‖-(star u * v)‖ = ‖u‖ * ‖v‖ := by simp
  have h1 := Complex.norm_mul_cos_arg (-(star u * v))
  have h2 := Complex.norm_mul_sin_arg (-(star u * v))
  rw [hn] at h1 h2
  simp only [Complex.neg_re, Complex.neg_im] at h1 h2
  constructor <;> linarith

theorem cross_raw {u du v dv : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (star u * dv).im + (star v * du).im =
      (‖v‖ * ((star u * du).re / ‖u‖) - ‖u‖ * ((star v * dv).re / ‖v‖)) *
          Real.sin (Complex.arg (-(star u * v))) -
        Real.cos (Complex.arg (-(star u * v))) *
          ((‖u‖ / ‖v‖) * (star v * dv).im + (‖v‖ / ‖u‖) * (star u * du).im) := by
  obtain ⟨hre, him⟩ := polar_re_im u v
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have e1 : (star u * dv).im * ‖v‖ ^ 2 =
      (star u * v).im * (star v * dv).re + (star u * v).re * (star v * dv).im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have e2 : (star v * du).im * ‖u‖ ^ 2 =
      -((star u * v).im * (star u * du).re) + (star u * v).re * (star u * du).im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre, him] at e1 e2
  generalize Complex.arg (-(star u * v)) = δ at *
  have f1 : (star u * dv).im = ((-(‖u‖ * ‖v‖ * Real.sin δ)) * (star v * dv).re +
      (-(‖u‖ * ‖v‖ * Real.cos δ)) * (star v * dv).im) / ‖v‖ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hv0)]; exact e1
  have f2 : (star v * du).im = (-(-(‖u‖ * ‖v‖ * Real.sin δ) * (star u * du).re) +
      (-(‖u‖ * ‖v‖ * Real.cos δ)) * (star u * du).im) / ‖u‖ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hu0)]; exact e2
  rw [f1, f2]
  field_simp
  ring

/-! ### Strip bookkeeping -/

theorem strip_norms {νmax : ℝ} {s : HState} (h : Strip νmax s) :
    0 < ‖s.1‖ ∧ 0 < ‖s.2.2.1‖ ∧ 0 < rr s ∧ 2 / 3 * rr s ≤ ‖s.1‖ ∧ ‖s.1‖ ≤ 4 / 3 * rr s ∧
      2 / 3 * rr s ≤ ‖s.2.2.1‖ ∧ ‖s.2.2.1‖ ≤ 4 / 3 * rr s := by
  obtain ⟨hu, hv, h1, h2, -⟩ := h
  have p1 : 0 < ‖s.1‖ := norm_pos_iff.2 hu
  have p2 : 0 < ‖s.2.2.1‖ := norm_pos_iff.2 hv
  rw [div_le_iff₀ p2] at h2
  rw [le_div_iff₀ p2] at h1
  unfold rr
  refine ⟨p1, p2, by positivity, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem ell_rad_eq {s : HState} (hr : 0 < rr s) :
    ell1 s = -Real.sqrt (rr s) * Aq s ∧ ell2 s = Real.sqrt (rr s) * Cq s ∧
    rad1 s = -nu1 s / Real.sqrt (rr s) ∧ rad2 s = -nu2 s / Real.sqrt (rr s) ∧
    Real.sqrt (rr s) ^ 2 = rr s ∧ 0 < Real.sqrt (rr s) := by
  have hp : 0 < Real.sqrt (rr s) := Real.sqrt_pos.2 hr
  have hp' : Real.sqrt (rr s) ≠ 0 := hp.ne'
  refine ⟨?_, ?_, ?_, ?_, Real.sq_sqrt hr.le, hp⟩
  · unfold Aq; field_simp
  · unfold Cq; field_simp
  · unfold nu1; field_simp
  · unfold nu2; field_simp

theorem cross_state {s : HState} (hu : s.1 ≠ 0) (hv : s.2.2.1 ≠ 0) :
    (star s.1 * s.2.2.2).im + (star s.2.2.1 * s.2.1).im =
      (‖s.2.2.1‖ * rad1 s - ‖s.1‖ * rad2 s) * Real.sin (antiAngle s) -
        Real.cos (antiAngle s) * ((‖s.1‖ / ‖s.2.2.1‖) * ell2 s + (‖s.2.2.1‖ / ‖s.1‖) * ell1 s) :=
  cross_raw hu hv

theorem im_expand (a c : ℝ) (u du v dv : ℂ) :
    (star (a • u + c • v) * (a • du + c • dv)).im =
      a ^ 2 * (star u * du).im + c ^ 2 * (star v * dv).im +
        a * c * ((star u * dv).im + (star v * du).im) := by
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- `|cross / √r| ≤ 3 ν_max δ + 2|A| + 2|C|` on the strip. -/
theorem cross_bound {νmax : ℝ} {s : HState} (h : Strip νmax s) :
    |((star s.1 * s.2.2.2).im + (star s.2.2.1 * s.2.1).im) / Real.sqrt (rr s)| ≤
      3 * νmax * antiAngle s + 2 * |Aq s| + 2 * |Cq s| := by
  obtain ⟨p1, p2, hr, l1, u1, l2, u2⟩ := strip_norms h
  obtain ⟨hu, hv, h1, h2, hδ0, hδ1, hn1, hn1', hn2, hn2'⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, hp⟩ := ell_rad_eq hr
  rw [cross_state hu hv, e1, e2, e3, e4]
  set ρ := Real.sqrt (rr s)
  set δ := antiAngle s
  set s1 := ‖s.1‖
  set s2 := ‖s.2.2.1‖
  have hsin0 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_gt_three])
  have hsin1 : Real.sin δ ≤ δ := Real.sin_le hδ0
  have hcos : |Real.cos δ| ≤ 1 := Real.abs_cos_le_one δ
  have hr' : rr s = (s1 + s2) / 2 := rfl
  -- rewrite the quantity
  have key : ((s2 * (-nu1 s / ρ) - s1 * (-nu2 s / ρ)) * Real.sin δ -
        Real.cos δ * ((s1 / s2) * (ρ * Cq s) + (s2 / s1) * (-ρ * Aq s))) / ρ =
      ((s1 * nu2 s - s2 * nu1 s) / rr s) * Real.sin δ -
        Real.cos δ * ((s1 / s2) * Cq s - (s2 / s1) * Aq s) := by
    have hp' : ρ ≠ 0 := hp.ne'
    rw [← e5]
    field_simp
    ring
  rw [key]
  have b1 : |(s1 * nu2 s - s2 * nu1 s) / rr s| ≤ 8 / 3 * νmax := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hr]; nlinarith
    · rw [div_le_iff₀ hr]; nlinarith
  have b2 : |s1 / s2| ≤ 2 := by
    rw [abs_of_pos (div_pos p1 p2)]; exact h2
  have b3 : |s2 / s1| ≤ 2 := by
    rw [abs_of_pos (div_pos p2 p1), div_le_iff₀ p1]
    rw [le_div_iff₀ p2] at h1; linarith
  have t1 : |((s1 * nu2 s - s2 * nu1 s) / rr s) * Real.sin δ| ≤ 8 / 3 * νmax * δ := by
    rw [abs_mul, abs_of_nonneg hsin0]
    exact mul_le_mul b1 hsin1 hsin0 (by linarith)
  have t2 : |Real.cos δ * ((s1 / s2) * Cq s - (s2 / s1) * Aq s)| ≤ 2 * |Aq s| + 2 * |Cq s| := by
    rw [abs_mul]
    have : |(s1 / s2) * Cq s - (s2 / s1) * Aq s| ≤ 2 * |Cq s| + 2 * |Aq s| := by
      calc _ ≤ |(s1 / s2) * Cq s| + |(s2 / s1) * Aq s| := abs_sub _ _
        _ ≤ 2 * |Cq s| + 2 * |Aq s| := by
          rw [abs_mul, abs_mul]
          have := abs_nonneg (Cq s); have := abs_nonneg (Aq s)
          nlinarith
    calc _ ≤ 1 * (2 * |Cq s| + 2 * |Aq s|) :=
          mul_le_mul hcos this (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  calc _ ≤ |((s1 * nu2 s - s2 * nu1 s) / rr s) * Real.sin δ| +
        |Real.cos δ * ((s1 / s2) * Cq s - (s2 / s1) * Aq s)| := abs_sub _ _
    _ ≤ _ := by nlinarith

/-! ### 1. The `Δ` estimate -/

theorem Dq_formula {a c ε νmax : ℝ} {s : HState} (ha : 0 < a) (hc : 0 < c) (hε : 0 ≤ ε)
    (h : Strip νmax s) (hb : Balance a c ε s) :
    Dq a c s = (ε / (1 + ε * (a + c))) *
      (-a ^ 2 * Aq s + c ^ 2 * Cq s + a * c *
        (((star s.1 * s.2.2.2).im + (star s.2.2.1 * s.2.1).im) / Real.sqrt (rr s))) := by
  obtain ⟨-, -, hr, -⟩ := strip_norms h
  obtain ⟨e1, e2, -, -, -, hp⟩ := ell_rad_eq hr
  have hM : 1 + ε * (a + c) ≠ 0 := by positivity
  have hb' : a * ell1 s + c * ell2 s = (ε / (1 + ε * (a + c))) *
      (a ^ 2 * ell1 s + c ^ 2 * ell2 s + a * c *
        ((star s.1 * s.2.2.2).im + (star s.2.2.1 * s.2.1).im)) := by
    have := hb
    unfold Balance at this
    rw [im_expand] at this
    exact this
  rw [e1, e2] at hb'
  apply mul_left_cancel₀ hp.ne'
  calc Real.sqrt (rr s) * Dq a c s = a * (-Real.sqrt (rr s) * Aq s) + c * (Real.sqrt (rr s) * Cq s) := by
        unfold Dq; ring
    _ = _ := hb'
    _ = _ := by field_simp

theorem delta_estimate (a c νmax : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ D > (0 : ℝ), ∀ (ε : ℝ) (s : HState), 0 ≤ ε → Strip νmax s → Balance a c ε s →
      |Dq a c s| ≤ D * ε * (antiAngle s + |Aq s| + |Cq s|) := by
  refine ⟨a ^ 2 + c ^ 2 + 2 * a * c + 3 * a * c * |νmax| + 1, by positivity, ?_⟩
  intro ε s hε h hb
  rw [Dq_formula ha hc hε h hb]
  have hM : 1 ≤ 1 + ε * (a + c) := by nlinarith [mul_nonneg hε (add_pos ha hc).le]
  have hM0 : 0 < 1 + ε * (a + c) := by linarith
  have hq : 0 ≤ ε / (1 + ε * (a + c)) := div_nonneg hε hM0.le
  have hq' : ε / (1 + ε * (a + c)) ≤ ε := div_le_self hε hM
  have hcb := cross_bound h
  have hδ0 : 0 ≤ antiAngle s := h.2.2.2.2.1
  have hν : νmax ≤ |νmax| := le_abs_self _
  have hA := abs_nonneg (Aq s)
  have hC := abs_nonneg (Cq s)
  set Y := -a ^ 2 * Aq s + c ^ 2 * Cq s + a * c *
        (((star s.1 * s.2.2.2).im + (star s.2.2.1 * s.2.1).im) / Real.sqrt (rr s)) with hY
  set E := ((star s.1 * s.2.2.2).im + (star s.2.2.1 * s.2.1).im) / Real.sqrt (rr s)
  have hY1 : |Y| ≤ a ^ 2 * |Aq s| + c ^ 2 * |Cq s| + a * c * |E| := by
    have t1 : |-a ^ 2 * Aq s| = a ^ 2 * |Aq s| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a ^ 2)]
    have t2 : |c ^ 2 * Cq s| = c ^ 2 * |Cq s| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2)]
    have t3 : |a * c * E| = a * c * |E| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * c)]
    calc |Y| ≤ |-a ^ 2 * Aq s + c ^ 2 * Cq s| + |a * c * E| := abs_add_le _ _
      _ ≤ |-a ^ 2 * Aq s| + |c ^ 2 * Cq s| + |a * c * E| := by
          have := abs_add_le (-a ^ 2 * Aq s) (c ^ 2 * Cq s); linarith
      _ = _ := by rw [t1, t2, t3]
  have hac : 0 < a * c := mul_pos ha hc
  have hY2 : |Y| ≤ (a ^ 2 + c ^ 2 + 2 * a * c + 3 * a * c * |νmax| + 1) *
      (antiAngle s + |Aq s| + |Cq s|) := by
    have hδν : 3 * νmax * antiAngle s ≤ 3 * |νmax| * antiAngle s := by nlinarith
    have : a * c * |E| ≤ a * c * (3 * |νmax| * antiAngle s + 2 * |Aq s| + 2 * |Cq s|) :=
      mul_le_mul_of_nonneg_left (by linarith) hac.le
    have hδm : 0 ≤ 3 * a * c * |νmax| * antiAngle s :=
      mul_nonneg (by positivity) hδ0
    have hk : 0 ≤ a * c * |νmax| := mul_nonneg hac.le (abs_nonneg _)
    nlinarith [mul_nonneg hA (sq_nonneg a), mul_nonneg hC (sq_nonneg c),
      mul_nonneg hA (sq_nonneg c), mul_nonneg hC (sq_nonneg a), mul_nonneg hA hac.le,
      mul_nonneg hC hac.le, mul_nonneg hδ0 (sq_nonneg a), mul_nonneg hδ0 (sq_nonneg c),
      mul_nonneg hδ0 hac.le, mul_nonneg hA hk, mul_nonneg hC hk, mul_nonneg hδ0 hk]
  rw [abs_mul, abs_of_nonneg hq]
  calc ε / (1 + ε * (a + c)) * |Y| ≤ ε * |Y| :=
        mul_le_mul hq' le_rfl (abs_nonneg _) hε
    _ ≤ ε * ((a ^ 2 + c ^ 2 + 2 * a * c + 3 * a * c * |νmax| + 1) *
          (antiAngle s + |Aq s| + |Cq s|)) := mul_le_mul_of_nonneg_left hY2 hε
    _ = _ := by ring

theorem AC_abs_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (s : HState) :
    |Aq s| + |Cq s| ≤ (1 / (2 * a) + 1 / (2 * c)) * (|Jq a c s| + |Dq a c s|) := by
  have hA : 2 * a * |Aq s| ≤ |Jq a c s| + |Dq a c s| := by
    have e : 2 * a * Aq s = Jq a c s - Dq a c s := by unfold Jq Dq; ring
    calc 2 * a * |Aq s| = |2 * a * Aq s| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
      _ = |Jq a c s - Dq a c s| := by rw [e]
      _ ≤ _ := abs_sub _ _
  have hC : 2 * c * |Cq s| ≤ |Jq a c s| + |Dq a c s| := by
    have e : 2 * c * Cq s = Jq a c s + Dq a c s := by unfold Jq Dq; ring
    calc 2 * c * |Cq s| = |2 * c * Cq s| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
      _ = |Jq a c s + Dq a c s| := by rw [e]
      _ ≤ _ := abs_add_le _ _
  have h1 : |Aq s| ≤ (1 / (2 * a)) * (|Jq a c s| + |Dq a c s|) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
  have h2 : |Cq s| ≤ (1 / (2 * c)) * (|Jq a c s| + |Dq a c s|) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
  linarith

theorem delta_consequence (a c νmax : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ D' > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ (ε : ℝ) (s : HState), 0 ≤ ε → ε ≤ ε₀ →
      Strip νmax s → Balance a c ε s →
      |Dq a c s| ≤ D' * ε * (antiAngle s + |Jq a c s|) := by
  obtain ⟨D, hD, hDe⟩ := delta_estimate a c νmax ha hc
  set q : ℝ := 1 / (2 * a) + 1 / (2 * c) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨2 * D * (1 + q), by positivity, 1 / (2 * D * q), by positivity, ?_⟩
  intro ε s hε hε0 h hb
  have h1 := hDe ε s hε h hb
  have h2 := AC_abs_le ha hc s
  have hδ0 : 0 ≤ antiAngle s := h.2.2.2.2.1
  set x := |Dq a c s| with hx
  set j := |Jq a c s| with hj
  have hx0 : 0 ≤ x := abs_nonneg _
  have hj0 : 0 ≤ j := abs_nonneg _
  set w := D * ε * q with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 2 := by
    have : ε * (2 * D * q) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hε0
    rw [hw]; nlinarith
  have hDε : 0 ≤ D * ε := by positivity
  have h3 : x ≤ D * ε * antiAngle s + w * j + w * x := by
    have : D * ε * (|Aq s| + |Cq s|) ≤ D * ε * (q * (j + x)) :=
      mul_le_mul_of_nonneg_left h2 hDε
    nlinarith
  have h4 : x ≤ 2 * (D * ε * antiAngle s + w * j) := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hw1)]
  have h5 : 2 * (D * ε * antiAngle s + w * j) ≤ 2 * D * (1 + q) * ε * (antiAngle s + j) := by
    have hDεδ : 0 ≤ D * ε * antiAngle s := mul_nonneg hDε hδ0
    have hDεq : 0 ≤ D * ε * q * antiAngle s := mul_nonneg hw0 hδ0
    have : w * j = D * ε * q * j := rfl
    nlinarith
  linarith

theorem cone_AC (a c νmax k : ℝ) (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) :
    ∃ ε₁ > (0 : ℝ), ∀ (ε : ℝ) (s : HState), 0 ≤ ε → ε ≤ ε₁ → Strip νmax s → Balance a c ε s →
      0 < antiAngle s → k * antiAngle s ≤ Jq a c s →
      |Dq a c s| ≤ Jq a c s / 2 ∧
      Jq a c s / 4 ≤ a * Aq s ∧ a * Aq s ≤ 3 * Jq a c s / 4 ∧
      Jq a c s / 4 ≤ c * Cq s ∧ c * Cq s ≤ 3 * Jq a c s / 4 ∧ 0 < Aq s ∧ 0 < Cq s := by
  obtain ⟨D', hD', ε₀, hε₀, hcon⟩ := delta_consequence a c νmax ha hc
  refine ⟨min ε₀ (1 / (2 * D' * (1 / k + 1))), lt_min hε₀ (by positivity), ?_⟩
  intro ε s hε hεm h hb hδ hJ
  have hε1 : ε ≤ ε₀ := hεm.trans (min_le_left _ _)
  have hε2 : ε * (2 * D' * (1 / k + 1)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact hεm.trans (min_le_right _ _)
  have h1 := hcon ε s hε hε1 h hb
  have hJ0 : 0 < Jq a c s := lt_of_lt_of_le (mul_pos hk hδ) hJ
  have hδJ : antiAngle s ≤ Jq a c s / k := by rw [le_div_iff₀ hk]; linarith
  rw [abs_of_pos hJ0] at h1
  have h2 : antiAngle s + Jq a c s ≤ (1 / k + 1) * Jq a c s := by
    have : Jq a c s / k = 1 / k * Jq a c s := by ring
    nlinarith
  have hD'ε : 0 ≤ D' * ε := by positivity
  have h3 : |Dq a c s| ≤ Jq a c s / 2 := by
    calc |Dq a c s| ≤ D' * ε * (antiAngle s + Jq a c s) := h1
      _ ≤ D' * ε * ((1 / k + 1) * Jq a c s) := mul_le_mul_of_nonneg_left h2 hD'ε
      _ ≤ Jq a c s / 2 := by
        have : D' * ε * (1 / k + 1) * Jq a c s ≤ (1 / 2) * Jq a c s := by
          apply mul_le_mul_of_nonneg_right _ hJ0.le
          nlinarith
        nlinarith
  obtain ⟨hl, hu⟩ := abs_le.1 h3
  have eA : a * Aq s = (Jq a c s - Dq a c s) / 2 := by unfold Jq Dq; ring
  have eC : c * Cq s = (Jq a c s + Dq a c s) / 2 := by unfold Jq Dq; ring
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eA]; linarith
  · rw [eA]; linarith
  · rw [eC]; linarith
  · rw [eC]; linarith
  · have : 0 < a * Aq s := by rw [eA]; linarith
    exact pos_of_mul_pos_right this ha.le
  · have : 0 < c * Cq s := by rw [eC]; linarith
    exact pos_of_mul_pos_right this hc.le

/-! ### 2. Angle rate -/

theorem strip_cos_pos {νmax : ℝ} {s : HState} (h : Strip νmax s) : 0 < Real.cos (antiAngle s) := by
  have h0 : 0 ≤ antiAngle s := h.2.2.2.2.1
  have h1 : antiAngle s ≤ 1 / 10 := h.2.2.2.2.2.1
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_gt_three]

theorem strip_slit {νmax : ℝ} {s : HState} (h : Strip νmax s) :
    -(star s.1 * s.2.2.1) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  obtain ⟨hre, -⟩ := polar_re_im s.1 s.2.2.1
  have hc : 0 < Real.cos (Complex.arg (-(star s.1 * s.2.2.1))) := strip_cos_pos h
  obtain ⟨p1, p2, -⟩ := strip_norms h
  rw [Complex.neg_re, hre]
  have : 0 < ‖s.1‖ * ‖s.2.2.1‖ * Real.cos (Complex.arg (-(star s.1 * s.2.2.1))) := by positivity
  linarith

/-- The angle rate, `δ' = ℓ₂/s₂² - ℓ₁/s₁²`. -/
def angleRate (s : HState) : ℝ := ell2 s / ‖s.2.2.1‖ ^ 2 - ell1 s / ‖s.1‖ ^ 2

theorem hasDerivAt_angle_strip {a c ε νmax : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hs : Strip νmax (ζ t)) :
    HasDerivAt (antiAngle ∘ ζ) (angleRate (ζ t)) t :=
  hasDerivAt_antiAngle h hs.1 hs.2.1 (strip_slit hs)

theorem angleRate_eq {νmax : ℝ} {s : HState} (h : Strip νmax s) :
    angleRate s = Real.sqrt (rr s) * (Cq s / ‖s.2.2.1‖ ^ 2 + Aq s / ‖s.1‖ ^ 2) := by
  obtain ⟨-, -, hr, -⟩ := strip_norms h
  obtain ⟨e1, e2, -⟩ := ell_rad_eq hr
  unfold angleRate
  rw [e1, e2]
  ring

theorem angle_rate_bounds (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ d₀ > (0 : ℝ), ∃ D₀ > (0 : ℝ), ∀ (νmax k : ℝ), 0 < k →
      ∃ ε₁ > (0 : ℝ), ∀ (ε : ℝ) (s : HState), 0 ≤ ε → ε ≤ ε₁ → Strip νmax s →
        Balance a c ε s → 0 < antiAngle s → k * antiAngle s ≤ Jq a c s →
        d₀ * Jq a c s / (rr s * Real.sqrt (rr s)) ≤ angleRate s ∧
        angleRate s ≤ D₀ * Jq a c s / (rr s * Real.sqrt (rr s)) := by
  refine ⟨9 / 64 * (1 / a + 1 / c), by positivity, 27 / 16 * (1 / a + 1 / c), by positivity, ?_⟩
  intro νmax k hk
  obtain ⟨ε₁, hε₁, hcone⟩ := cone_AC a c νmax k ha hc hk
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε s hε hεe h hb hδ hJ
  obtain ⟨-, hCA, hAA, hCC1, hCC2, hApos, hCpos⟩ := hcone ε s hε hεe h hb hδ hJ
  have hJ0 : 0 < Jq a c s := lt_of_lt_of_le (mul_pos hk hδ) hJ
  obtain ⟨p1, p2, hr, l1, u1, l2, u2⟩ := strip_norms h
  obtain ⟨-, -, -, -, hp, hρ⟩ := ell_rad_eq hr
  rw [angleRate_eq h]
  have ha' : Jq a c s / (4 * a) ≤ Aq s := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have ha'' : Aq s ≤ 3 * Jq a c s / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc' : Jq a c s / (4 * c) ≤ Cq s := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc'' : Cq s ≤ 3 * Jq a c s / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have i1 : 9 / (16 * rr s ^ 2) ≤ 1 / ‖s.1‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have i2 : 9 / (16 * rr s ^ 2) ≤ 1 / ‖s.2.2.1‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have j1 : 1 / ‖s.1‖ ^ 2 ≤ 9 / (4 * rr s ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have j2 : 1 / ‖s.2.2.1‖ ^ 2 ≤ 9 / (4 * rr s ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hA0 : 0 ≤ Jq a c s / (4 * a) := by positivity
  have hC0 : 0 ≤ Jq a c s / (4 * c) := by positivity
  have k1 : Cq s / ‖s.2.2.1‖ ^ 2 + Aq s / ‖s.1‖ ^ 2 ≥
      Jq a c s / (4 * c) * (9 / (16 * rr s ^ 2)) + Jq a c s / (4 * a) * (9 / (16 * rr s ^ 2)) := by
    have t1 : Cq s / ‖s.2.2.1‖ ^ 2 = Cq s * (1 / ‖s.2.2.1‖ ^ 2) := by ring
    have t2 : Aq s / ‖s.1‖ ^ 2 = Aq s * (1 / ‖s.1‖ ^ 2) := by ring
    rw [t1, t2]
    have := mul_le_mul hc' i2 (by positivity) hCpos.le
    have := mul_le_mul ha' i1 (by positivity) hApos.le
    linarith
  have k2 : Cq s / ‖s.2.2.1‖ ^ 2 + Aq s / ‖s.1‖ ^ 2 ≤
      3 * Jq a c s / (4 * c) * (9 / (4 * rr s ^ 2)) + 3 * Jq a c s / (4 * a) * (9 / (4 * rr s ^ 2)) := by
    have t1 : Cq s / ‖s.2.2.1‖ ^ 2 = Cq s * (1 / ‖s.2.2.1‖ ^ 2) := by ring
    have t2 : Aq s / ‖s.1‖ ^ 2 = Aq s * (1 / ‖s.1‖ ^ 2) := by ring
    rw [t1, t2]
    have := mul_le_mul hc'' j2 (by positivity) (by positivity)
    have := mul_le_mul ha'' j1 (by positivity) (by positivity)
    linarith
  set ρ := Real.sqrt (rr s)
  have hr2 : rr s = ρ ^ 2 := hp.symm
  have eL : ρ * (Jq a c s / (4 * c) * (9 / (16 * rr s ^ 2)) +
      Jq a c s / (4 * a) * (9 / (16 * rr s ^ 2))) =
      9 / 64 * (1 / a + 1 / c) * Jq a c s / (rr s * ρ) := by
    rw [hr2]; field_simp; ring
  have eU : ρ * (3 * Jq a c s / (4 * c) * (9 / (4 * rr s ^ 2)) +
      3 * Jq a c s / (4 * a) * (9 / (4 * rr s ^ 2))) =
      27 / 16 * (1 / a + 1 / c) * Jq a c s / (rr s * ρ) := by
    rw [hr2]; field_simp; ring
  constructor
  · rw [← eL]; exact mul_le_mul_of_nonneg_left k1 hρ.le
  · rw [← eU]; exact mul_le_mul_of_nonneg_left k2 hρ.le

/-! ### 3. The `J` rate and the cone barrier -/

/-- The torque part of `d/dt (-a ℓ₁ + c ℓ₂)`, read off `hasDerivAt_ell1/2`. -/
def torque (a c ε : ℝ) (s : HState) : ℝ :=
  -a * (ε * c * (star s.1 * s.2.2.1).im * (‖s.2.2.1 - s.1‖⁻¹ ^ 3 - ‖s.2.2.1‖⁻¹ ^ 3)) +
    c * (-ε * a * (star s.1 * s.2.2.1).im * (‖s.1 - s.2.2.1‖⁻¹ ^ 3 - ‖s.1‖⁻¹ ^ 3))

/-- `d/dt r`. -/
def rDot (s : HState) : ℝ := (rad1 s + rad2 s) / 2

/-- `d/dt J = torque/√r - J ṙ/(2r)`. -/
def Jdot (a c ε : ℝ) (s : HState) : ℝ :=
  torque a c ε s / Real.sqrt (rr s) - Jq a c s * rDot s / (2 * rr s)

theorem Jq_eq (a c : ℝ) (s : HState) :
    Jq a c s = (-a * ell1 s + c * ell2 s) / Real.sqrt (rr s) := by
  unfold Jq Aq Cq; ring

theorem hasDerivAt_rr {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hu : (ζ t).1 ≠ 0) (hv : (ζ t).2.2.1 ≠ 0) :
    HasDerivAt (fun s => rr (ζ s)) (rDot (ζ t)) t :=
  ((hasDerivAt_norm_u h hu).add (hasDerivAt_norm_v h hv)).div_const 2

theorem rr_pos_of_ne {s : HState} (hu : s.1 ≠ 0) (hv : s.2.2.1 ≠ 0) : 0 < rr s := by
  have p1 : 0 < ‖s.1‖ := norm_pos_iff.2 hu
  have p2 : 0 < ‖s.2.2.1‖ := norm_pos_iff.2 hv
  unfold rr; positivity

theorem hasDerivAt_Jq {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hu : (ζ t).1 ≠ 0) (hv : (ζ t).2.2.1 ≠ 0) :
    HasDerivAt (fun s => Jq a c (ζ s)) (Jdot a c ε (ζ t)) t := by
  have hr := rr_pos_of_ne hu hv
  have hρ : 0 < Real.sqrt (rr (ζ t)) := Real.sqrt_pos.2 hr
  have hN := ((hasDerivAt_ell1 h hu).const_mul (-a)).add ((hasDerivAt_ell2 h hv).const_mul c)
  have hR := hasDerivAt_rr h hu hv
  have hS := hR.sqrt hr.ne'
  have hD := hN.div hS hρ.ne'
  have e : (fun s => Jq a c (ζ s)) =
      fun s => (-a * (ell1 ∘ ζ) s + c * (ell2 ∘ ζ) s) / Real.sqrt (rr (ζ s)) := by
    funext s; exact Jq_eq a c (ζ s)
  rw [e]
  refine HasDerivAt.congr_deriv hD ?_
  unfold Jdot torque rDot
  rw [Jq_eq]
  have h2 : Real.sqrt (rr (ζ t)) ^ 2 = rr (ζ t) := Real.sq_sqrt hr.le
  generalize Real.sqrt (rr (ζ t)) = ρ at *
  simp only [Function.comp, Pi.add_apply]
  rw [← h2]
  field_simp

theorem torque_lower {a c ε νmax : ℝ} {s : HState} (ha : 0 < a) (hc : 0 < c) (hε : 0 ≤ ε)
    (h : Strip νmax s) : -(6 * a * c * ε * antiAngle s / rr s) ≤ torque a c ε s := by
  obtain ⟨p1, p2, hr, l1, u1, l2, u2⟩ := strip_norms h
  have hδ0 : 0 ≤ antiAngle s := h.2.2.2.2.1
  have hδ1 : antiAngle s ≤ 1 / 10 := h.2.2.2.2.2.1
  obtain ⟨-, him⟩ := polar_re_im s.1 s.2.2.1
  have hsin0 : 0 ≤ Real.sin (antiAngle s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_gt_three])
  have hsin1 : Real.sin (antiAngle s) ≤ antiAngle s := Real.sin_le hδ0
  have him' : (star s.1 * s.2.2.1).im = -(‖s.1‖ * ‖s.2.2.1‖ * Real.sin (antiAngle s)) := him
  unfold torque
  rw [him']
  set s1 := ‖s.1‖
  set s2 := ‖s.2.2.1‖
  set X1 := ‖s.2.2.1 - s.1‖⁻¹ ^ 3
  set X2 := ‖s.1 - s.2.2.1‖⁻¹ ^ 3
  have hX1 : 0 ≤ X1 := by positivity
  have hX2 : 0 ≤ X2 := by positivity
  set P := s1 * s2 * Real.sin (antiAngle s) with hP
  have hP0 : 0 ≤ P := by positivity
  have e : -a * (ε * c * -P * (X1 - s2⁻¹ ^ 3)) + c * (-ε * a * -P * (X2 - s1⁻¹ ^ 3)) =
      ε * a * c * P * ((X1 + X2) - (s1⁻¹ ^ 3 + s2⁻¹ ^ 3)) := by ring
  rw [e]
  have hW1 : s1 / s2 ^ 2 ≤ 3 / rr s := by
    rw [div_le_div_iff₀ (by positivity) hr]; nlinarith
  have hW2 : s2 / s1 ^ 2 ≤ 3 / rr s := by
    rw [div_le_div_iff₀ (by positivity) hr]; nlinarith
  have hW : s1 * s2 * (s1⁻¹ ^ 3 + s2⁻¹ ^ 3) ≤ 6 / rr s := by
    have : s1 * s2 * (s1⁻¹ ^ 3 + s2⁻¹ ^ 3) = s1 / s2 ^ 2 + s2 / s1 ^ 2 := by
      field_simp
      ring
    rw [this]
    have : (6 : ℝ) / rr s = 3 / rr s + 3 / rr s := by ring
    linarith
  have hY0 : 0 ≤ s1⁻¹ ^ 3 + s2⁻¹ ^ 3 := by positivity
  have hPY : P * (s1⁻¹ ^ 3 + s2⁻¹ ^ 3) ≤ antiAngle s * (6 / rr s) := by
    have : P * (s1⁻¹ ^ 3 + s2⁻¹ ^ 3) = Real.sin (antiAngle s) * (s1 * s2 * (s1⁻¹ ^ 3 + s2⁻¹ ^ 3)) := by
      rw [hP]; ring
    rw [this]
    exact mul_le_mul hsin1 hW (by positivity) hδ0
  have hEac : 0 ≤ ε * a * c := by positivity
  have hXX : 0 ≤ P * (X1 + X2) := by positivity
  have : ε * a * c * P * ((X1 + X2) - (s1⁻¹ ^ 3 + s2⁻¹ ^ 3)) ≥
      -(ε * a * c * (P * (s1⁻¹ ^ 3 + s2⁻¹ ^ 3))) := by
    have : ε * a * c * (P * (X1 + X2)) ≥ 0 := by positivity
    nlinarith
  have h6 : ε * a * c * (P * (s1⁻¹ ^ 3 + s2⁻¹ ^ 3)) ≤ ε * a * c * (antiAngle s * (6 / rr s)) :=
    mul_le_mul_of_nonneg_left hPY hEac
  have h7 : 6 * a * c * ε * antiAngle s / rr s = ε * a * c * (antiAngle s * (6 / rr s)) := by ring
  rw [h7]
  linarith

theorem Jdot_eq {νmax : ℝ} {s : HState} (a c ε : ℝ) (h : Strip νmax s) :
    Jdot a c ε s = torque a c ε s / Real.sqrt (rr s) +
      Jq a c s * (nu1 s + nu2 s) / (4 * (rr s * Real.sqrt (rr s))) := by
  obtain ⟨-, -, hr, -⟩ := strip_norms h
  obtain ⟨-, -, e3, e4, e5, hp⟩ := ell_rad_eq hr
  unfold Jdot rDot
  rw [e3, e4]
  set ρ := Real.sqrt (rr s)
  rw [← e5]
  field_simp
  ring

theorem barrier_static (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ k₀ > (0 : ℝ), ∀ (νmax k : ℝ), 0 < k → k ≤ k₀ →
      ∃ ε₂ > (0 : ℝ), ∀ (ε : ℝ) (s : HState), 0 ≤ ε → ε ≤ ε₂ → Strip νmax s →
        Balance a c ε s → 0 < antiAngle s → Jq a c s = k * antiAngle s →
        k * antiAngle s / (16 * (rr s * Real.sqrt (rr s))) ≤
          Jdot a c ε s - k * angleRate s := by
  obtain ⟨d₀, hd₀, D₀, hD₀, hang⟩ := angle_rate_bounds a c ha hc
  refine ⟨1 / (8 * D₀), by positivity, ?_⟩
  intro νmax k hk hk0
  obtain ⟨ε₁, hε₁, hbd⟩ := hang νmax k hk
  refine ⟨min ε₁ (k / (96 * a * c)), lt_min hε₁ (by positivity), ?_⟩
  intro ε s hε hεm h hb hδ hJ
  have hε1 : ε ≤ ε₁ := hεm.trans (min_le_left _ _)
  have hε2 : ε ≤ k / (96 * a * c) := hεm.trans (min_le_right _ _)
  obtain ⟨-, hup⟩ := hbd ε s hε hε1 h hb hδ hJ.ge
  obtain ⟨p1, p2, hr, -⟩ := strip_norms h
  obtain ⟨-, -, -, -, -, hρ⟩ := ell_rad_eq hr
  have hn : 1 / 2 ≤ nu1 s ∧ 1 / 2 ≤ nu2 s := ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hT := torque_lower ha hc hε h
  rw [Jdot_eq a c ε h]
  set ρ := Real.sqrt (rr s)
  set r := rr s
  set δ := antiAngle s
  have hJ0 : 0 ≤ Jq a c s := by rw [hJ]; positivity
  have hm : 0 < (r * ρ)⁻¹ := by positivity
  have t1 : -(6 * a * c * ε * δ / r) / ρ ≤ torque a c ε s / ρ :=
    div_le_div_of_nonneg_right hT hρ.le
  have t1' : -(6 * a * c * ε * δ / r) / ρ = -(6 * a * c * ε * δ) * (r * ρ)⁻¹ := by
    field_simp
  have t2 : Jq a c s / (4 * (r * ρ)) ≤ Jq a c s * (nu1 s + nu2 s) / (4 * (r * ρ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have t2' : Jq a c s / (4 * (r * ρ)) = Jq a c s / 4 * (r * ρ)⁻¹ := by
    field_simp
  have t3 : k * angleRate s ≤ k * (D₀ * Jq a c s / (r * ρ)) :=
    mul_le_mul_of_nonneg_left hup hk.le
  have t3' : k * (D₀ * Jq a c s / (r * ρ)) = k * D₀ * Jq a c s * (r * ρ)⁻¹ := by ring
  have t4 : k * δ / (16 * (r * ρ)) = k * δ / 16 * (r * ρ)⁻¹ := by
    field_simp
  have hD : D₀ * k ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hk0
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)] at *
    nlinarith
  have hε3 : 6 * a * c * ε ≤ k / 16 := by
    rw [le_div_iff₀ (by positivity)] at hε2
    nlinarith
  rw [hJ] at t2' t3' t2 t3 ⊢
  -- everything is `m * δ * (...)`
  have hkδ : 0 ≤ k * δ := by positivity
  have key : k * δ / 16 * (r * ρ)⁻¹ ≤
      (-(6 * a * c * ε * δ) * (r * ρ)⁻¹ + k * δ / 4 * (r * ρ)⁻¹) -
        k * D₀ * (k * δ) * (r * ρ)⁻¹ := by
    rw [← sub_nonneg]
    have : (-(6 * a * c * ε * δ) * (r * ρ)⁻¹ + k * δ / 4 * (r * ρ)⁻¹) -
        k * D₀ * (k * δ) * (r * ρ)⁻¹ - k * δ / 16 * (r * ρ)⁻¹ =
        δ * (r * ρ)⁻¹ * (k * (3 / 16 - D₀ * k) - 6 * a * c * ε) := by ring
    rw [this]
    have : 0 ≤ k * (3 / 16 - D₀ * k) - 6 * a * c * ε := by nlinarith
    positivity
  rw [t4]
  linarith

/-- The barrier along a solution: `J - kδ` has derivative at least `kδ / (16 r^{3/2}) > 0`
when `J = kδ`, `δ > 0`, in the strip. -/
theorem cone_barrier (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ k₀ > (0 : ℝ), ∀ (νmax k : ℝ), 0 < k → k ≤ k₀ →
      ∃ ε₂ > (0 : ℝ), ∀ (ε : ℝ) (ζ : ℝ → HState) (t : ℝ), 0 ≤ ε → ε ≤ ε₂ →
        HasDerivAt ζ (helioField a c ε (ζ t)) t → Strip νmax (ζ t) →
        Balance a c ε (ζ t) → 0 < antiAngle (ζ t) → Jq a c (ζ t) = k * antiAngle (ζ t) →
        ∃ w : ℝ, k * antiAngle (ζ t) / (16 * (rr (ζ t) * Real.sqrt (rr (ζ t)))) ≤ w ∧
          0 < w ∧
          HasDerivAt (fun s => Jq a c (ζ s) - k * antiAngle (ζ s)) w t := by
  obtain ⟨k₀, hk₀, hbar⟩ := barrier_static a c ha hc
  refine ⟨k₀, hk₀, ?_⟩
  intro νmax k hk hkk
  obtain ⟨ε₂, hε₂, hs⟩ := hbar νmax k hk hkk
  refine ⟨ε₂, hε₂, ?_⟩
  intro ε ζ t hε hεe h hst hb hδ hJ
  have H1 := hasDerivAt_Jq h hst.1 hst.2.1
  have H2 := (hasDerivAt_angle_strip h hst).const_mul k
  have H := H1.sub H2
  have hlow := hs ε (ζ t) hε hεe hst hb hδ hJ
  obtain ⟨p1, p2, hr, -⟩ := strip_norms hst
  have hρ : 0 < Real.sqrt (rr (ζ t)) := Real.sqrt_pos.2 hr
  refine ⟨Jdot a c ε (ζ t) - k * angleRate (ζ t), hlow, lt_of_lt_of_le ?_ hlow, H⟩
  positivity

/-! ### 4. Tidal work -/

theorem kern_sub_le (x y : ℂ) (hy : y ≠ 0) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖kern x - kern y‖ ≤ 4 * ‖x - y‖ / ‖y‖ ^ 3 := by
  have hm : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hX : 0 < ‖x‖ := lt_of_lt_of_le hm hxy
  set m := ‖y‖ with hmdef
  set X := ‖x‖ with hXdef
  have hxy' : X - m ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y; simpa using this
  have e : kern x - kern y =
      (((X ^ 3)⁻¹ - (m ^ 3)⁻¹ : ℝ)) • x + ((m ^ 3)⁻¹ : ℝ) • (x - y) := by
    unfold kern; rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |(X ^ 3)⁻¹ - (m ^ 3)⁻¹| * X ≤ 3 * (X - m) / m ^ 3 := by
    have hle : (X ^ 3)⁻¹ ≤ (m ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hxy 3)
    rw [abs_of_nonpos (by linarith)]
    have : -((X ^ 3)⁻¹ - (m ^ 3)⁻¹) * X = (X ^ 3 - m ^ 3) / (m ^ 3 * X ^ 2) := by
      field_simp
      ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (X - m) ^ 2 * (2 * X + m) := by positivity
    nlinarith [pow_pos hm 3, pow_pos hX 2, mul_nonneg (pow_pos hm 3).le this]
  have h2 : |((m ^ 3)⁻¹ : ℝ)| = (m ^ 3)⁻¹ := abs_of_nonneg (by positivity)
  rw [h2]
  have h3 : 3 * (X - m) / m ^ 3 ≤ 3 * ‖x - y‖ / m ^ 3 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h4 : (m ^ 3)⁻¹ * ‖x - y‖ = ‖x - y‖ / m ^ 3 := by ring
  have h5 : 4 * ‖x - y‖ / m ^ 3 = 3 * ‖x - y‖ / m ^ 3 + ‖x - y‖ / m ^ 3 := by ring
  linarith

theorem sq_norm_sub_state (u v : ℂ) :
    ‖v - u‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem strip_norm_sub {νmax : ℝ} {s : HState} (h : Strip νmax s) :
    ‖s.2.2.1‖ ≤ ‖s.2.2.1 - s.1‖ ∧ ‖s.1‖ ≤ ‖s.1 - s.2.2.1‖ := by
  obtain ⟨p1, p2, -⟩ := strip_norms h
  have hc := strip_cos_pos h
  obtain ⟨hre, -⟩ := polar_re_im s.1 s.2.2.1
  have hc' : 0 < Real.cos (Complex.arg (-(star s.1 * s.2.2.1))) := hc
  have hq : ‖s.2.2.1 - s.1‖ ^ 2 = ‖s.1‖ ^ 2 + ‖s.2.2.1‖ ^ 2 +
      2 * (‖s.1‖ * ‖s.2.2.1‖ * Real.cos (Complex.arg (-(star s.1 * s.2.2.1)))) := by
    rw [sq_norm_sub_state, hre]; ring
  have hpos : 0 < ‖s.1‖ * ‖s.2.2.1‖ * Real.cos (Complex.arg (-(star s.1 * s.2.2.1))) := by
    positivity
  have hq' : ‖s.1 - s.2.2.1‖ = ‖s.2.2.1 - s.1‖ := norm_sub_rev _ _
  constructor
  · by_contra hlt
    replace hlt := not_le.1 hlt
    nlinarith [norm_nonneg (s.2.2.1 - s.1)]
  · rw [hq']
    by_contra hlt
    replace hlt := not_le.1 hlt
    nlinarith [norm_nonneg (s.2.2.1 - s.1)]

theorem norm_du_le {νmax : ℝ} {s : HState} (h : Strip νmax s) :
    ‖s.2.1‖ ≤ (νmax + 3 / 2 * |Aq s|) / Real.sqrt (rr s) ∧
    ‖s.2.2.2‖ ≤ (νmax + 3 / 2 * |Cq s|) / Real.sqrt (rr s) := by
  obtain ⟨p1, p2, hr, l1, u1, l2, u2⟩ := strip_norms h
  obtain ⟨e1, e2, e3, e4, e5, hρ⟩ := ell_rad_eq hr
  have key : ∀ (z w : ℂ), z ≠ 0 → ‖w‖ ≤ |(star z * w).re / ‖z‖| + |(star z * w).im| / ‖z‖ := by
    intro z w hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hsq : (‖z‖ * ‖w‖) ^ 2 = (star z * w).re ^ 2 + (star z * w).im ^ 2 := by
      have := Complex.sq_norm (star z * w)
      rw [Complex.normSq_apply, norm_mul, norm_star, mul_pow] at this
      rw [mul_pow, this]; ring
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hw := norm_nonneg w
    have habs : |(star z * w).re / ‖z‖| = |(star z * w).re| / ‖z‖ := by
      rw [abs_div, abs_of_pos hz0]
    rw [habs] at hlt
    have h1 : |(star z * w).re| + |(star z * w).im| < ‖z‖ * ‖w‖ := by
      have e : (|(star z * w).re| / ‖z‖ + |(star z * w).im| / ‖z‖) * ‖z‖ =
          |(star z * w).re| + |(star z * w).im| := by field_simp
      have := mul_lt_mul_of_pos_right hlt hz0
      rw [e] at this
      linarith
    nlinarith [sq_abs (star z * w).re, sq_abs (star z * w).im, abs_nonneg (star z * w).re,
      abs_nonneg (star z * w).im, mul_nonneg (abs_nonneg (star z * w).re)
        (abs_nonneg (star z * w).im)]
  have hν1 : |rad1 s| ≤ νmax / Real.sqrt (rr s) := by
    rw [e3, abs_div, abs_neg, abs_of_pos hρ, abs_of_nonneg (by linarith [h.2.2.2.2.2.2.1] : 0 ≤ nu1 s)]
    exact div_le_div_of_nonneg_right h.2.2.2.2.2.2.2.1 hρ.le
  have hν2 : |rad2 s| ≤ νmax / Real.sqrt (rr s) := by
    rw [e4, abs_div, abs_neg, abs_of_pos hρ,
      abs_of_nonneg (by linarith [h.2.2.2.2.2.2.2.2.1] : 0 ≤ nu2 s)]
    exact div_le_div_of_nonneg_right h.2.2.2.2.2.2.2.2.2 hρ.le
  have hell1 : |ell1 s| / ‖s.1‖ ≤ 3 / 2 * |Aq s| / Real.sqrt (rr s) := by
    rw [e1, abs_mul, abs_neg, abs_of_pos hρ, div_le_div_iff₀ p1 hρ]
    have : Real.sqrt (rr s) ^ 2 = rr s := e5
    have h3 : Real.sqrt (rr s) * |Aq s| * Real.sqrt (rr s) = rr s * |Aq s| := by
      have : Real.sqrt (rr s) * |Aq s| * Real.sqrt (rr s) = Real.sqrt (rr s) ^ 2 * |Aq s| := by ring
      rw [this, e5]
    rw [h3]
    have := abs_nonneg (Aq s)
    nlinarith
  have hell2 : |ell2 s| / ‖s.2.2.1‖ ≤ 3 / 2 * |Cq s| / Real.sqrt (rr s) := by
    rw [e2, abs_mul, abs_of_pos hρ, div_le_div_iff₀ p2 hρ]
    have : Real.sqrt (rr s) ^ 2 = rr s := e5
    have h3 : Real.sqrt (rr s) * |Cq s| * Real.sqrt (rr s) = rr s * |Cq s| := by
      have : Real.sqrt (rr s) * |Cq s| * Real.sqrt (rr s) = Real.sqrt (rr s) ^ 2 * |Cq s| := by ring
      rw [this, e5]
    rw [h3]
    have := abs_nonneg (Cq s)
    nlinarith
  constructor
  · have := key s.1 s.2.1 h.1
    have e : |(star s.1 * s.2.1).re / ‖s.1‖| = |rad1 s| := rfl
    rw [e] at this
    have e' : |(star s.1 * s.2.1).im| = |ell1 s| := rfl
    rw [e'] at this
    calc _ ≤ _ := this
      _ ≤ νmax / Real.sqrt (rr s) + 3 / 2 * |Aq s| / Real.sqrt (rr s) := add_le_add hν1 hell1
      _ = _ := by ring
  · have := key s.2.2.1 s.2.2.2 h.2.1
    have e : |(star s.2.2.1 * s.2.2.2).re / ‖s.2.2.1‖| = |rad2 s| := rfl
    rw [e] at this
    have e' : |(star s.2.2.1 * s.2.2.2).im| = |ell2 s| := rfl
    rw [e'] at this
    calc _ ≤ _ := this
      _ ≤ νmax / Real.sqrt (rr s) + 3 / 2 * |Cq s| / Real.sqrt (rr s) := add_le_add hν2 hell2
      _ = _ := by ring

/-- The tidal work rate of the first Kepler energy, read off `hasDerivAt_eKep1`. -/
def eDot1 (c ε : ℝ) (s : HState) : ℝ :=
  ε * c * (star s.2.1 * (kern (s.2.2.1 - s.1) - kern s.2.2.1)).re

/-- The tidal work rate of the second Kepler energy, read off `hasDerivAt_eKep2`. -/
def eDot2 (a ε : ℝ) (s : HState) : ℝ :=
  ε * a * (star s.2.2.2 * (kern (s.1 - s.2.2.1) - kern s.1)).re

theorem tidal_work (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ D₂ > (0 : ℝ), ∀ (νmax ε : ℝ) (s : HState), 0 ≤ ε → Strip νmax s →
      |eDot1 c ε s| ≤ D₂ * ε * (νmax + |Aq s| + |Cq s|) / (rr s ^ 2 * Real.sqrt (rr s)) ∧
      |eDot2 a ε s| ≤ D₂ * ε * (νmax + |Aq s| + |Cq s|) / (rr s ^ 2 * Real.sqrt (rr s)) := by
  refine ⟨27 * (a + c), by positivity, ?_⟩
  intro νmax ε s hε h
  obtain ⟨p1, p2, hr, l1, u1, l2, u2⟩ := strip_norms h
  obtain ⟨-, -, -, -, -, hρ⟩ := ell_rad_eq hr
  obtain ⟨hdu1, hdu2⟩ := norm_du_le h
  obtain ⟨hs1, hs2⟩ := strip_norm_sub h
  have hν : 1 / 2 ≤ νmax := h.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.1
  have hA := abs_nonneg (Aq s)
  have hC := abs_nonneg (Cq s)
  set ρ := Real.sqrt (rr s)
  set r := rr s
  have hK1 : ‖kern (s.2.2.1 - s.1) - kern s.2.2.1‖ ≤ 18 / r ^ 2 := by
    refine (kern_sub_le _ _ h.2.1 hs1).trans ?_
    have : ‖s.2.2.1 - s.1 - s.2.2.1‖ = ‖s.1‖ := by simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (2 / 3 * r) ^ 3 ≤ ‖s.2.2.1‖ ^ 3 := pow_le_pow_left₀ (by positivity) l2 3
    nlinarith [sq_nonneg r, mul_nonneg hr.le (sq_nonneg r)]
  have hK2 : ‖kern (s.1 - s.2.2.1) - kern s.1‖ ≤ 18 / r ^ 2 := by
    refine (kern_sub_le _ _ h.1 hs2).trans ?_
    have : ‖s.1 - s.2.2.1 - s.1‖ = ‖s.2.2.1‖ := by simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (2 / 3 * r) ^ 3 ≤ ‖s.1‖ ^ 3 := pow_le_pow_left₀ (by positivity) l1 3
    nlinarith [sq_nonneg r, mul_nonneg hr.le (sq_nonneg r)]
  have gen : ∀ (m : ℝ) (z K : ℂ) (B : ℝ), 0 < m → ‖z‖ ≤ B / ρ → ‖K‖ ≤ 18 / r ^ 2 →
      |ε * m * (star z * K).re| ≤ 18 * ε * m * B / (r ^ 2 * ρ) := by
    intro m z K B hm hz hK
    have h1 : |(star z * K).re| ≤ ‖z‖ * ‖K‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    have h2 : ‖z‖ * ‖K‖ ≤ B / ρ * (18 / r ^ 2) :=
      mul_le_mul hz hK (norm_nonneg _) (le_trans (norm_nonneg _) hz)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε * m)]
    calc ε * m * |(star z * K).re| ≤ ε * m * (B / ρ * (18 / r ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 18 * ε * m * B / (r ^ 2 * ρ) := by field_simp
  have hbound : ∀ (m : ℝ), (m = a ∨ m = c) → ∀ (Z : ℝ), 0 ≤ Z → (Z = |Aq s| ∨ Z = |Cq s|) →
      18 * ε * m * (νmax + 3 / 2 * Z) / (r ^ 2 * ρ) ≤
        27 * (a + c) * ε * (νmax + |Aq s| + |Cq s|) / (r ^ 2 * ρ) := by
    intro m hm Z hZ0 hZ
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hm0 : 0 < m := by rcases hm with rfl | rfl <;> assumption
    have hma : m ≤ a + c := by rcases hm with rfl | rfl <;> linarith
    have hZ' : Z ≤ |Aq s| + |Cq s| := by rcases hZ with rfl | rfl <;> linarith
    have hν0 : 0 ≤ νmax := by linarith
    have t1 : 0 ≤ ε * νmax * (a + c - m) := mul_nonneg (mul_nonneg hε hν0) (by linarith)
    have t2 : 0 ≤ ε * νmax * (a + c) := by positivity
    have t3 : 0 ≤ ε * (a + c - m) * Z := mul_nonneg (mul_nonneg hε (by linarith)) hZ0
    have t4 : 0 ≤ ε * (a + c) * (|Aq s| + |Cq s| - Z) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  constructor
  · refine (gen c _ _ _ hc hdu1 hK1).trans ?_
    exact hbound c (Or.inr rfl) |Aq s| hA (Or.inl rfl)
  · refine (gen a _ _ _ ha hdu2 hK2).trans ?_
    exact hbound a (Or.inl rfl) |Cq s| hC (Or.inr rfl)

theorem rDot_le {νmax : ℝ} {s : HState} (h : Strip νmax s) :
    rDot s ≤ -(1 / (2 * Real.sqrt (rr s))) := by
  obtain ⟨-, -, hr, -⟩ := strip_norms h
  obtain ⟨-, -, e3, e4, -, hρ⟩ := ell_rad_eq hr
  have h1 : 1 / 2 ≤ nu1 s := h.2.2.2.2.2.2.1
  have h2 : 1 / 2 ≤ nu2 s := h.2.2.2.2.2.2.2.2.1
  unfold rDot
  rw [e3, e4]
  have : (-nu1 s / Real.sqrt (rr s) + -nu2 s / Real.sqrt (rr s)) / 2 =
      -((nu1 s + nu2 s) / (2 * Real.sqrt (rr s))) := by field_simp; ring
  rw [this, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Tidal work along a solution in the strip, together with the radial rate. -/
theorem tidal_work_flow (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ D₂ > (0 : ℝ), ∀ (νmax ε : ℝ) (ζ : ℝ → HState) (t : ℝ), 0 ≤ ε →
      HasDerivAt ζ (helioField a c ε (ζ t)) t → Strip νmax (ζ t) →
      (HasDerivAt (eKep1 a ε ∘ ζ) (eDot1 c ε (ζ t)) t ∧
        |eDot1 c ε (ζ t)| ≤ D₂ * ε * (νmax + |Aq (ζ t)| + |Cq (ζ t)|) /
          (rr (ζ t) ^ 2 * Real.sqrt (rr (ζ t)))) ∧
      (HasDerivAt (eKep2 c ε ∘ ζ) (eDot2 a ε (ζ t)) t ∧
        |eDot2 a ε (ζ t)| ≤ D₂ * ε * (νmax + |Aq (ζ t)| + |Cq (ζ t)|) /
          (rr (ζ t) ^ 2 * Real.sqrt (rr (ζ t)))) ∧
      (HasDerivAt (fun s => rr (ζ s)) (rDot (ζ t)) t ∧
        rDot (ζ t) ≤ -(1 / (2 * Real.sqrt (rr (ζ t))))) := by
  obtain ⟨D₂, hD₂, hw⟩ := tidal_work a c ha hc
  refine ⟨D₂, hD₂, ?_⟩
  intro νmax ε ζ t hε h hs
  obtain ⟨w1, w2⟩ := hw νmax ε (ζ t) hε hs
  exact ⟨⟨hasDerivAt_eKep1 h hs.1, w1⟩, ⟨hasDerivAt_eKep2 h hs.2.1, w2⟩,
    hasDerivAt_rr h hs.1 hs.2.1, rDot_le hs⟩

end ACS4
