import ACS4.ShortDefs

/-!
# ShortReal: pure real/complex inequalities and numeric constants

The force bound `|f_i| ≤ 1.2 m_j/r_j²` of Lemma 3.4, the angle inequality in the proof of
Lemma 3.3, and the numerical inequalities `num_N1`–`num_N17` of Section 3.  No dynamics.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology


private lemma kdiff_poly1 {k : ℝ} (hk : 5 / 6 ≤ k) : k ^ 2 - 3 * k / 2 + 5 / 8 ≤ 11 / 25 * k ^ 4 := by
  nlinarith [sq_nonneg (k - 5 / 6), sq_nonneg (k ^ 2 - 25 / 36), mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk)) (sub_nonneg.2 hk)]

private lemma kdiff_poly {k p q : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hq : q ≤ p / 2)
    (hk2 : k ^ 2 = 1 + p ^ 2 - 2 * q) : 1 / k ^ 4 + 1 - 2 * (1 - q) / k ^ 3 ≤ 36 / 25 := by
  have hk34 : 3 / 4 ≤ k ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hk56 : 5 / 6 ≤ k := by nlinarith
  have hpp : p ^ 2 ≤ p + k ^ 2 - 1 := by nlinarith
  have hpk : k * (p - 1 / 2) ≤ k ^ 2 - 3 / 8 := by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ k ^ 2 - 3 / 8 := by linarith
    have h1 := mul_self_lt_mul_self h0 h
    have h2 : k ^ 2 * ((p - 1 / 2) ^ 2) ≤ k ^ 2 * (k ^ 2 - 3 / 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  have hkp2 : k * p ^ 2 ≤ k * (p + k ^ 2 - 1) := mul_le_mul_of_nonneg_left hpp hk.le
  have hq' : q = (1 + p ^ 2 - k ^ 2) / 2 := by linarith
  have key : 1 + k ^ 4 - 2 * (1 - q) * k ≤ 36 / 25 * k ^ 4 := by
    have := kdiff_poly1 hk56
    subst hq'
    nlinarith
  have hk4 : 0 < k ^ 4 := by positivity
  have : 1 / k ^ 4 + 1 - 2 * (1 - q) / k ^ 3 = (1 + k ^ 4 - 2 * (1 - q) * k) / k ^ 4 := by
    field_simp
  rw [this, div_le_iff₀ hk4]
  linarith

private lemma dt_eq_inner (z w : ℂ) : dt z w = inner ℝ z w := by
  simp [dt, Complex.inner, mul_comm]

/-- Lemma 3.4: `|f_i| ≤ 1.2 m_j / r_j²` when `cos φ ≥ -1/2` (vector form). -/
theorem kdiff_bound (a b : ℂ) (hb : b ≠ 0) (hab : b - a ≠ 0)
    (hcos : dt a b ≤ ‖a‖ * ‖b‖ / 2) : ‖K (b - a) - K b‖ ≤ (6 / 5) / ‖b‖ ^ 2 := by
  have hR : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hρ : 0 < ‖b - a‖ := norm_pos_iff.2 hab
  set R := ‖b‖ with hRdef
  set ρ := ‖b - a‖ with hρdef
  set r := ‖a‖ with hrdef
  set d := dt a b with hd
  have hρ2 : ρ ^ 2 = r ^ 2 + R ^ 2 - 2 * d := by
    have := norm_sub_sq_real b a
    rw [hd, dt_eq_inner, real_inner_comm] at *
    rw [hρdef, this]; simp only [hRdef, hrdef]; rw [real_inner_comm]; ring
  have hwb : dt (b - a) b = R ^ 2 - d := by
    rw [dt_eq_inner, inner_sub_left, real_inner_self_eq_norm_sq, hd, dt_eq_inner, real_inner_comm]
  have hS : ‖K (b - a) - K b‖ ^ 2 = (ρ ^ 3)⁻¹ ^ 2 * ρ ^ 2 - 2 * ((ρ ^ 3)⁻¹ * (R ^ 3)⁻¹ * (R ^ 2 - d))
      + ((R ^ 3)⁻¹) ^ 2 * R ^ 2 := by
    rw [norm_sub_sq_real]
    unfold K
    rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, ← dt_eq_inner, hwb]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring
  have hpoly := kdiff_poly (k := ρ / R) (p := r / R) (q := d / R ^ 2) (by positivity) (by positivity)
    (by
      have : d ≤ r * R / 2 := by simpa [hd, hrdef, hRdef] using hcos
      rw [div_le_iff₀ (by positivity)]
      have : r / R / 2 * R ^ 2 = r * R / 2 := by field_simp
      linarith)
    (by field_simp; linarith)
  have hS2 : ‖K (b - a) - K b‖ ^ 2 = (1 / R ^ 4) * (1 / (ρ / R) ^ 4 + 1 - 2 * (1 - d / R ^ 2) / (ρ / R) ^ 3) := by
    rw [hS]; field_simp; ring
  have hfin : ‖K (b - a) - K b‖ ^ 2 ≤ (6 / 5 / R ^ 2) ^ 2 := by
    rw [hS2]
    have : (6 / 5 / R ^ 2) ^ 2 = (1 / R ^ 4) * (36 / 25) := by field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  exact le_of_sq_le_sq hfin (by positivity)

private lemma num_N17_aux : Real.sqrt 3 < 1.7321 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma cos_two_pi_third_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    Real.cos (2 * Real.pi / 3 - s) ≤ -1 / 2 + s := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hs3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [Real.cos_sub, hc, hs3]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
  have h2 := Real.sin_le hs0
  have h3 := num_N17_aux
  have h4 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith [mul_nonneg h4 (sub_nonneg.2 h2), mul_nonneg hs0 (sub_nonneg.2 hs)]

theorem arcsin_sub_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1 / 100) :
    Real.arcsin a - Real.arcsin b ≤ 2 * (a - b) := by
  have hD : Convex ℝ (Set.Icc (0 : ℝ) (1 / 100)) := convex_Icc _ _
  have hint : interior (Set.Icc (0 : ℝ) (1 / 100)) = Set.Ioo 0 (1 / 100) := interior_Icc
  refine Convex.image_sub_le_mul_sub_of_deriv_le hD Real.continuous_arcsin.continuousOn ?_ ?_ b
    ⟨hb, hab.trans ha⟩ a ⟨hb.trans hab, ha⟩ hab
  · rw [hint]
    intro x hx
    exact (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  · rw [hint]
    intro x hx
    rw [Real.deriv_arcsin]
    simp only
    have h1 : 1 / 4 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 1 / 2 ≤ Real.sqrt (1 - x ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ (by linarith)]
    linarith

/-- the angle at a maximum. -/
theorem angle_real_bound {α p θ φ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1 / 100) (hp : 0 < p) (hp1 : p ≤ 1)
    (hθ : 0 ≤ θ) (hφ : φ ≤ Real.pi) (hφθ : φ = θ + Real.arcsin (α * p * Real.sin θ))
    (hcos : -(p / 2) ≤ Real.cos φ) : θ + Real.arcsin (α * Real.sin θ) ≤ 2 * Real.pi / 3 := by
  have hpi := Real.pi_gt_three
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rcases le_or_gt θ Real.pi with hθπ | hθπ
  · have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ hθπ
    have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hb0 : 0 ≤ α * p * Real.sin θ := by positivity
    have hba : α * p * Real.sin θ ≤ α * Real.sin θ := by
      have : 0 ≤ α * Real.sin θ := by positivity
      nlinarith
    have ha1 : α * Real.sin θ ≤ 1 / 100 := by nlinarith
    have hδ := arcsin_sub_le hb0 hba ha1
    set s := (1 - p) / 2 with hs
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have hs1 : s ≤ 1 / 2 := by rw [hs]; linarith
    have hδs : Real.arcsin (α * Real.sin θ) - Real.arcsin (α * p * Real.sin θ) ≤ s := by
      refine hδ.trans ?_
      have : α * Real.sin θ - α * p * Real.sin θ = α * Real.sin θ * (1 - p) := by ring
      rw [this, hs]
      have h1 : α * Real.sin θ ≤ 1 / 100 := ha1
      nlinarith [mul_nonneg (mul_nonneg hα hsin) (sub_nonneg.2 hp1)]
    have hφ0 : 0 ≤ φ := by
      rw [hφθ]; have := Real.arcsin_nonneg.2 hb0; linarith
    have hφs : φ ≤ 2 * Real.pi / 3 - s := by
      by_contra h
      push_neg at h
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi / 3 - s) (y := φ)
        (by linarith) hφ h
      have h2 := cos_two_pi_third_sub_le hs0 hs1
      have : -1 / 2 + s = -(p / 2) := by rw [hs]; ring
      linarith
    linarith
  · exfalso
    have hb : -(1 / 2) ≤ α * p * Real.sin θ := by
      have h1 := Real.neg_one_le_sin θ
      have h2 : 0 ≤ α * p := by positivity
      have h3 : α * p ≤ 1 / 100 := by nlinarith
      nlinarith
    have hb' : -(1 / 2) ≤ α * p * Real.sin θ := hb
    have harc : -(Real.pi / 6) ≤ Real.arcsin (α * p * Real.sin θ) := by
      rw [Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩]
      rw [Real.sin_neg, Real.sin_pi_div_six]; linarith
    have hφ1 : 2 * Real.pi / 3 < φ := by rw [hφθ]; linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi / 3) (y := φ) (by linarith) hφ hφ1
    rw [hc23] at this
    linarith

private lemma alpha_nonneg {mi : ℝ} (h0 : 0 ≤ mi) : 0 ≤ alpha mi := by
  unfold alpha; positivity

private lemma alpha_le {mi : ℝ} (h0 : 0 ≤ mi) (h1 : mi ≤ 1 / 100) : alpha mi ≤ 1 / 100 := by
  unfold alpha
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma sqrt_arg_pos {mi z : ℝ} (h0 : 0 ≤ mi) (h1 : mi ≤ 1 / 100) :
    0 < 1 - (alpha mi * Real.sin z) ^ 2 := by
  have a0 := alpha_nonneg h0
  have a1 := alpha_le h0 h1
  have := Real.sin_sq_le_one z
  have : (alpha mi * Real.sin z) ^ 2 ≤ (1 / 100) ^ 2 := by
    rw [mul_pow]
    have : alpha mi ^ 2 ≤ (1 / 100) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (alpha mi)]
  nlinarith

theorem hasDerivAt_Fz (mi z : ℝ) (h0 : 0 ≤ mi) (h1 : mi ≤ 1 / 100) :
    HasDerivAt (Fz mi) (Fd mi z) z := by
  have a0 := alpha_nonneg h0
  have a1 := alpha_le h0 h1
  have hsin := Real.sin_le_one z
  have hsin' := Real.neg_one_le_sin z
  have hprod : |alpha mi * Real.sin z| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_nonneg a0]
    have := Real.abs_sin_le_one z
    nlinarith [abs_nonneg (Real.sin z)]
  have hne1 : alpha mi * Real.sin z ≠ 1 := by
    intro h; have := hprod; rw [h] at this; norm_num at this
  have hne2 : alpha mi * Real.sin z ≠ -1 := by
    intro h; have := hprod; rw [h] at this; norm_num at this
  have hs : HasDerivAt (fun y => alpha mi * Real.sin y) (alpha mi * Real.cos z) z :=
    (Real.hasDerivAt_sin z).const_mul (alpha mi)
  have ha : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2))
      (alpha mi * Real.sin z) := Real.hasDerivAt_arcsin hne2 hne1
  have h' : HasDerivAt (fun y => Real.arcsin (alpha mi * Real.sin y))
      (1 / Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2) * (alpha mi * Real.cos z)) z :=
    HasDerivAt.comp (h₂ := Real.arcsin) (h := fun y => alpha mi * Real.sin y) z ha hs
  have h2 : HasDerivAt (fun y => y + Real.arcsin (alpha mi * Real.sin y))
      (1 + 1 / Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2) * (alpha mi * Real.cos z)) z :=
    (hasDerivAt_id' z).add h'
  have hd : Fd mi z = 1 + 1 / Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2) * (alpha mi * Real.cos z) := by
    unfold Fd; rw [div_eq_mul_inv, one_div]; ring
  rw [hd]
  have hF : Fz mi = fun y => y + Real.arcsin (alpha mi * Real.sin y) := rfl
  rw [hF]
  exact h2

theorem Fd_bounds {mi z : ℝ} (h0 : 0 ≤ mi) (h1 : mi ≤ 1 / 100) :
    1 - alpha mi ≤ Fd mi z ∧ Fd mi z ≤ 1 + alpha mi := by
  have a0 := alpha_nonneg h0
  have a1 := alpha_le h0 h1
  have hpos := sqrt_arg_pos (z := z) h0 h1
  have hsq : 0 < Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2) := Real.sqrt_pos.2 hpos
  have hcos : |Real.cos z| ≤ Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, Real.cos_sq']
    have : alpha mi ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.sin z)]
  have habs : |alpha mi * Real.cos z / Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2)| ≤ alpha mi := by
    rw [abs_div, abs_mul, abs_of_nonneg a0, abs_of_pos hsq, div_le_iff₀ hsq]
    nlinarith [abs_nonneg (Real.cos z)]
  unfold Fd
  constructor <;> linarith [abs_le.1 habs]

theorem Fz_strictMono {mi : ℝ} (h0 : 0 ≤ mi) (h1 : mi ≤ 1 / 100) : StrictMono (Fz mi) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(hasDerivAt_Fz mi z h0 h1).deriv]
  have := (Fd_bounds (z := z) h0 h1).1
  have := alpha_le h0 h1
  linarith

/-! ### Numeric facts; `m` is `x + y ≤ 1/100`. -/

theorem num_N1 {m : ℝ} (hm : m ≤ 1 / 100) : -1 + 1 / 4 + 6 / 5 * m ≤ -1 / 2 := by linarith
theorem num_N2 {m : ℝ} (hm : m ≤ 1 / 100) : 0 < 1 / 8 - 4 * m := by linarith
theorem num_N3 {m : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 100) : 63 ≤ 1 / (4 * Real.pi * m) ^ 2 := by
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have h1 : 4 * Real.pi * m < 4 * 3.1416 * (1/100) := by nlinarith
  have h2 : 0 < 4 * Real.pi * m := by positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith
theorem num_N4 {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) :
    2 * (1 + m) * (m + m ^ 2 / 2) ≤ 21 / 10 * m := by nlinarith
theorem num_N5 {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) : (1 + m) ^ 2 * (1 + 2 * m) ≤ 2 := by nlinarith
theorem num_N6 {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) :
    (1 + (2 * Real.pi / 3) / (1 - m)) / (1 - 6 / 5 * m) ≤ 16 / 5 := by
  have hp := Real.pi_lt_d4
  have h1 : 0 < 1 - m := by linarith
  have h2 : 0 < 1 - 6/5*m := by linarith
  rw [div_le_iff₀ h2]
  have : (2 * Real.pi / 3) / (1 - m) ≤ 2.0944/(1-m) := by
    apply div_le_div_of_nonneg_right _ h1.le; linarith
  have h3 : 2.0944/(1-m) ≤ 2.1157 := by rw [div_le_iff₀ h1]; nlinarith
  nlinarith
theorem num_N7 {m E W : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) (hE : 0 ≤ E) (hW : 0 ≤ W)
    (h : E ≤ 6 / 5 * m * 16 / 5 * (W + E)) : E ≤ W / 25 := by nlinarith
theorem num_N8 {m V : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) (hV : 0 < V)
    (h : 1 - 6 / 5 * m ≤ V ^ 2) : 16 * (max V (3 / 2) / 25) < V := by
  have hV1 : 0.99 < V := by nlinarith
  rcases le_total V (3/2) with h1 | h1
  · rw [max_eq_right h1]; linarith
  · rw [max_eq_left h1]; linarith
theorem num_N9 {q : ℝ} (hq : q ^ 2 ≤ 4 / 3) (hq0 : 0 ≤ q) : q ^ 3 - 1 ≤ 11 / 20 := by
  nlinarith [sq_nonneg (q - 1.1547), sq_nonneg q]
theorem num_N10 {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) :
    11 / 10 * m * 16 * (2 * Real.pi / 3) ≤ (25 / 144) * (3 / 2) ^ 2 := by
  have hp := Real.pi_lt_d4
  nlinarith
theorem num_N11 : (227 / 100 : ℝ) < 3 / (2 * (13 / 12) * (1 / 2 + 13 / 192 + 1 / 25)) := by
  rw [lt_div_iff₀ (by norm_num)]; norm_num
theorem num_N12 {m V : ℝ} (hm : m ≤ 1 / 100) (hV : 0 < V) (h : 227 / 100 < V ^ 2) :
    3 / 2 < V ∧ 1 / 2 < V - 100 * m := by
  have : 1.5 < V := by nlinarith
  constructor <;> nlinarith
theorem num_N13 {m : ℝ} (hm : m ≤ 1 / 100) :
    2 * (1 + m) + 1 / 50 < (24 / 25) ^ 2 * (227 / 100) := by nlinarith
theorem num_N14a {z : ℝ} (hz : 0 ≤ z) : z ^ 2 / 50 ≤ 1 - 2 / 25 * z + 13 / 500 * z ^ 2 := by
  nlinarith [sq_nonneg (z - 6.6)]
theorem num_N14b {m : ℝ} (hm : m ≤ 1 / 100) :
    13 / 500 ≤ 1 - 2 * (1 + m) / (227 / 100) - 2 * (1 / 25) * (26 / 25) := by
  have : 2 * (1 + m) / (227 / 100) ≤ 2 * (1 + 1/100) / (227/100) := by
    apply div_le_div_of_nonneg_right _ (by norm_num); linarith
  norm_num at this ⊢; linarith
theorem num_N15 {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) : 2 * (1 + m) * (1 + 2 * m) ≤ 4 := by nlinarith
theorem num_N16 : (183 / 10 : ℝ) * (1 + 6 * Real.log 2) < 100 := by
  have := Real.log_two_lt_d9; nlinarith
theorem num_N17 : Real.sqrt 3 < 1.7321 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

end ACS4.Short
