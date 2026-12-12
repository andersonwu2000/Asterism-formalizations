import ACS4.RadialKepler

noncomputable section
namespace ACS4
open Filter Topology Set

/-- Explicit solution of `ζ'' = kζ` for `k = -ω²`, by uniqueness. -/
theorem radialLC_explicit_neg {μ k : ℝ} {ζ v : ℝ → ℝ} (h : RadialLC μ k ζ v) {ω : ℝ}
    (hω : 0 < ω) (hω2 : ω * ω = -k) (hk : k < 0) (s : ℝ) :
    ζ s = ζ 0 * Real.cos (ω * s) + v 0 / ω * Real.sin (ω * s) := by
  obtain ⟨hμ, hζ, hv, hI⟩ := h
  set ze : ℝ → ℝ := fun s => ζ 0 * Real.cos (ω * s) + v 0 / ω * Real.sin (ω * s) with hze
  set ve : ℝ → ℝ := fun s => -(ω * ζ 0) * Real.sin (ω * s) + v 0 * Real.cos (ω * s) with hve
  have hlin : ∀ s, HasDerivAt (fun s : ℝ => ω * s) ω s := fun s => by
    simpa using (hasDerivAt_id s).const_mul ω
  have hzed : ∀ s, HasDerivAt ze (ve s) s := by
    intro s
    have := (((hlin s).cos).const_mul (ζ 0)).add (((hlin s).sin).const_mul (v 0 / ω))
    convert this using 1
    simp only [hve]
    field_simp
  have hved : ∀ s, HasDerivAt ve (k * ze s) s := by
    intro s
    have := ((((hlin s).sin).const_mul (-(ω * ζ 0)))).add (((hlin s).cos).const_mul (v 0))
    convert this using 1
    simp only [hze]
    field_simp
    rw [show k = -(ω * ω) by linarith]
    ring
  have hF : ∀ s, HasDerivAt (fun s => (v s - ve s) ^ 2 - k * (ζ s - ze s) ^ 2) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => (v s - ve s) ^ 2 - k * (ζ s - ze s) ^ 2) _ s :=
      (((hv s).sub (hved s)).pow 2).sub ((((hζ s).sub (hzed s)).pow 2).const_mul k)
    convert h1 using 1
    norm_num
    ring
  have hF0 : (v 0 - ve 0) ^ 2 - k * (ζ 0 - ze 0) ^ 2 = 0 := by
    simp [hve, hze]
  have hFc : ∀ s, (v s - ve s) ^ 2 - k * (ζ s - ze s) ^ 2 = 0 := by
    intro s
    have := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
      (fun s => (hF s).deriv) s 0
    rw [this]; exact hF0
  have h1 := hFc s
  have hq : (ζ s - ze s) ^ 2 = 0 := by
    by_contra hne
    have hp : 0 < (ζ s - ze s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos (neg_pos.mpr hk) hp, sq_nonneg (v s - ve s)]
  have := pow_eq_zero_iff (two_ne_zero) |>.mp hq
  linarith

/-- Phase form of the Levi-Civita coordinate for negative energy
(`w = -E`, `ω = √(w/2)`). -/
theorem radial_phase_zeta (R V : ℝ) (hR : 0 < R) {w ω : ℝ} (hw : w = 1 / R - V ^ 2 / 2)
    (hwpos : 0 < w) (hω : ω = Real.sqrt (w / 2)) (s : ℝ) :
    radialZeta 1 R V s = Real.sqrt R * Real.sqrt (1 + (V / (2 * ω)) ^ 2) *
      Real.cos (ω * s - Real.arctan (V / (2 * ω))) := by
  have hωpos : 0 < ω := by rw [hω]; exact Real.sqrt_pos.mpr (by positivity)
  have hω2 : ω * ω = w / 2 := by rw [hω]; exact Real.mul_self_sqrt (by positivity)
  have hk : radialK 1 R V = -(ω * ω) := by
    unfold radialK; rw [hω2, hw]; ring
  have hkneg : radialK 1 R V < 0 := by rw [hk]; nlinarith
  have h := radialLC_explicit_neg (radialZeta_lc 1 R V one_pos hR) hωpos
    (by rw [hk]; ring) hkneg s
  rw [h, radialZeta_zero, radialZetaV_zero]
  have hs1 : 0 < Real.sqrt (1 + (V / (2 * ω)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
  field_simp

theorem radial_phase_collision (R V : ℝ) (hR : 0 < R) {w ω : ℝ} (hw : w = 1 / R - V ^ 2 / 2)
    (hwpos : 0 < w) (hω : ω = Real.sqrt (w / 2)) :
    radialCollisionTime 1 R V = 1 / w / (2 * ω) *
      (Real.pi / 2 + Real.arctan (V / (2 * ω)) + Real.sin (2 * Real.arctan (V / (2 * ω))) / 2) := by
  have hωpos : 0 < ω := by rw [hω]; exact Real.sqrt_pos.mpr (by positivity)
  have hω2 : ω * ω = w / 2 := by rw [hω]; exact Real.mul_self_sqrt (by positivity)
  have hzeta := radial_phase_zeta R V hR hw hwpos hω
  set θ := Real.arctan (V / (2 * ω)) with hθ
  set ρ := Real.sqrt R * Real.sqrt (1 + (V / (2 * ω)) ^ 2) with hρ
  have hρpos : 0 < ρ := by
    rw [hρ]; exact mul_pos (Real.sqrt_pos.mpr hR) (Real.sqrt_pos.mpr (by positivity))
  have hρ2 : ρ ^ 2 = 1 / w := by
    rw [hρ, mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt (by positivity)]
    have : (V / (2 * ω)) ^ 2 = V ^ 2 / (2 * w) := by
      rw [div_pow, mul_pow]
      have : ω ^ 2 = w / 2 := by rw [sq]; exact hω2
      rw [this]; field_simp
    rw [this]
    have hV2 : V ^ 2 = 2 / R - 2 * w := by rw [hw]; ring
    rw [hV2]
    field_simp
    ring
  have hθ1 : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan _
  have hθ2 : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  set l := (θ + Real.pi / 2) / ω with hl
  have hl0 : 0 < l := by rw [hl]; apply div_pos _ hωpos; linarith
  have hωl : ω * l - θ = Real.pi / 2 := by rw [hl]; field_simp; ring
  have hzl : radialZeta 1 R V l = 0 := by
    rw [hzeta, hωl, Real.cos_pi_div_two, mul_zero]
  have hpos : ∀ s ∈ Ico 0 l, 0 < radialZeta 1 R V s := by
    intro s hs
    rw [hzeta]
    apply mul_pos hρpos
    apply Real.cos_pos_of_mem_Ioo
    have h1 : ω * s < ω * l := mul_lt_mul_of_pos_left hs.2 hωpos
    have h2 : 0 ≤ ω * s := mul_nonneg hωpos.le hs.1
    constructor <;> linarith
  have hleast : IsLeast (radialZeroSet 1 R V) l := by
    refine ⟨⟨hl0, hzl⟩, fun s hs => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have := hpos s ⟨hs.1.le, hlt⟩
    rw [hs.2] at this
    exact lt_irrefl _ this
  unfold radialCollisionTime
  rw [hleast.csInf_eq]
  unfold radialClock
  simp only [hzeta]
  have hF : ∀ x, HasDerivAt (fun x => ρ ^ 2 * ((ω * x - θ) / (2 * ω) +
      Real.sin (2 * (ω * x - θ)) / (4 * ω))) ((ρ * Real.cos (ω * x - θ)) ^ 2) x := by
    intro x
    have hu : HasDerivAt (fun x => ω * x - θ) ω x := by
      simpa using ((hasDerivAt_id' x).const_mul ω).sub_const θ
    have h1 := (hu.div_const (2 * ω)).add (((hu.const_mul 2).sin).div_const (4 * ω))
    have h2 := h1.const_mul (ρ ^ 2)
    convert h2 using 1
    rw [mul_pow, Real.cos_sq (ω * x - θ)]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((by fun_prop : Continuous fun x : ℝ => (ρ * Real.cos (ω * x - θ)) ^ 2).intervalIntegrable _ _)]
  simp only [hωl, mul_zero, zero_sub, mul_neg, Real.sin_neg,
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  rw [hρ2]
  field_simp
  ring

theorem two_theta_sin_inj {a b : ℝ} (ha : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hb : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (h : 2 * a + Real.sin (2 * a) = 2 * b + Real.sin (2 * b)) : a = b := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => 2 * x + Real.sin (2 * x))
      (2 + Real.cos (2 * x) * 2) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x => 2 * x + Real.sin (2 * x)) (2 + Real.cos (2 * x) * 2) x :=
      h1.add h1.sin
    exact h2
  have hm : StrictMonoOn (fun x : ℝ => 2 * x + Real.sin (2 * x)) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hd x).deriv]
      have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
      rw [Real.cos_two_mul]; nlinarith
  exact hm.injOn ha hb h

/-- Two negative-energy radial pairs with the same forward and backward collision times
coincide. -/
theorem radial_same_times (x y A B : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hEu : A ^ 2 / 2 - 1 / x < 0) (hEv : B ^ 2 / 2 - 1 / y < 0)
    (h1 : radialCollisionTime 1 x (-A) = radialCollisionTime 1 y B)
    (h2 : radialCollisionTime 1 x A = radialCollisionTime 1 y (-B)) : x = y ∧ B = -A := by
  obtain ⟨wu, hwu⟩ : ∃ w, w = 1 / x - A ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨wv, hwv⟩ : ∃ w, w = 1 / y - B ^ 2 / 2 := ⟨_, rfl⟩
  have hwu0 : 0 < wu := by rw [hwu]; linarith
  have hwv0 : 0 < wv := by rw [hwv]; linarith
  obtain ⟨ωu, hωu⟩ : ∃ ω, ω = Real.sqrt (wu / 2) := ⟨_, rfl⟩
  obtain ⟨ωv, hωv⟩ : ∃ ω, ω = Real.sqrt (wv / 2) := ⟨_, rfl⟩
  have hωu0 : 0 < ωu := by rw [hωu]; exact Real.sqrt_pos.mpr (by positivity)
  have hωv0 : 0 < ωv := by rw [hωv]; exact Real.sqrt_pos.mpr (by positivity)
  have hωu2 : ωu ^ 2 = wu / 2 := by rw [hωu]; exact Real.sq_sqrt (by positivity)
  have hωv2 : ωv ^ 2 = wv / 2 := by rw [hωv]; exact Real.sq_sqrt (by positivity)
  have pA := radial_phase_collision x A hx hwu hwu0 hωu
  have pnA := radial_phase_collision x (-A) hx (by rw [neg_sq]; exact hwu) hwu0 hωu
  have pB := radial_phase_collision y B hy hwv hwv0 hωv
  have pnB := radial_phase_collision y (-B) hy (by rw [neg_sq]; exact hwv) hwv0 hωv
  rw [neg_div, Real.arctan_neg, mul_neg, Real.sin_neg] at pnA pnB
  rw [pnA, pB] at h1
  rw [pA, pnB] at h2
  obtain ⟨θu, hθu⟩ : ∃ θ, θ = Real.arctan (A / (2 * ωu)) := ⟨_, rfl⟩
  obtain ⟨θv, hθv⟩ : ∃ θ, θ = Real.arctan (B / (2 * ωv)) := ⟨_, rfl⟩
  rw [← hθu] at h1 h2
  rw [← hθv] at h1 h2
  obtain ⟨cu, hcu⟩ : ∃ c, c = 1 / wu / (2 * ωu) := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ c, c = 1 / wv / (2 * ωv) := ⟨_, rfl⟩
  rw [← hcu, ← hcv] at h1 h2
  have hcu0 : 0 < cu := by rw [hcu]; positivity
  have hcc : cu = cv := by
    have : (cu - cv) * Real.pi = 0 := by linear_combination h1 + h2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h Real.pi_ne_zero
  rw [← hcc] at h1 h2
  have hdiff : 2 * θu + Real.sin (2 * θu) = 2 * (-θv) + Real.sin (2 * (-θv)) := by
    have key : cu * ((2 * θu + Real.sin (2 * θu)) + (2 * θv + Real.sin (2 * θv))) = 0 := by
      linear_combination h2 - h1
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · rw [mul_neg, Real.sin_neg]; linarith
  have hθu1 : θu ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by rw [hθu]; exact Real.neg_pi_div_two_lt_arctan _, by rw [hθu]; exact Real.arctan_lt_pi_div_two _⟩
  have hθv1 : -θv ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by have := Real.arctan_lt_pi_div_two (B / (2 * ωv)); rw [← hθv] at this; linarith,
     by have := Real.neg_pi_div_two_lt_arctan (B / (2 * ωv)); rw [← hθv] at this; linarith⟩
  have hθeq : θu = -θv := two_theta_sin_inj hθu1 hθv1 hdiff
  -- equal w
  have hcu2 : cu ^ 2 = 1 / (2 * wu ^ 3) := by
    rw [hcu, div_pow, div_pow, mul_pow, hωu2]; field_simp
  have hcv2 : cv ^ 2 = 1 / (2 * wv ^ 3) := by
    rw [hcv, div_pow, div_pow, mul_pow, hωv2]; field_simp
  have hw3 : wu ^ 3 = wv ^ 3 := by
    have h := hcu2
    rw [hcc, hcv2] at h
    field_simp at h
    linarith
  have hww : wu = wv := (pow_left_inj₀ hwu0.le hwv0.le (by norm_num)).mp hw3
  have hωω : ωu = ωv := by rw [hωu, hωv, hww]
  rw [← hωω] at hθv
  have hAB : A / (2 * ωu) = -(B / (2 * ωu)) := by
    apply Real.arctan_injective
    rw [Real.arctan_neg, ← hθu, ← hθv]
    exact hθeq
  have hBA : B = -A := by
    have h2ω : 2 * ωu ≠ 0 := by positivity
    field_simp at hAB
    linarith
  refine ⟨?_, hBA⟩
  subst hBA
  have h1xy : 1 / x = 1 / y := by
    rw [hww] at hwu
    rw [neg_sq] at hwv
    linarith
  have := inv_inj.mp (by simpa using h1xy : x⁻¹ = y⁻¹)
  exact this

/-! ### Wing cases -/

/-- A forward collision exists (`μ = 1`). -/
def radialFwd (R V : ℝ) : Prop := ∃ s > 0, radialZeta 1 R V s = 0

/-- Forward collision clock time (`μ = 1`). -/
def radialTc (R V : ℝ) : ℝ := radialCollisionTime 1 R V

def RadialSepAFwd (x₀ y₀ A B : ℝ) : Prop :=
  radialFwd x₀ (-A) ∧ (¬ radialFwd y₀ B ∨ radialTc x₀ (-A) < radialTc y₀ B)
def RadialSepABwd (x₀ y₀ A B : ℝ) : Prop :=
  radialFwd x₀ A ∧ (¬ radialFwd y₀ (-B) ∨ radialTc x₀ A < radialTc y₀ (-B))
def RadialSepCFwd (x₀ y₀ A B : ℝ) : Prop :=
  radialFwd y₀ B ∧ (¬ radialFwd x₀ (-A) ∨ radialTc y₀ B < radialTc x₀ (-A))
def RadialSepCBwd (x₀ y₀ A B : ℝ) : Prop :=
  radialFwd y₀ (-B) ∧ (¬ radialFwd x₀ A ∨ radialTc y₀ (-B) < radialTc x₀ A)
def RadialIdentical (x₀ y₀ A B : ℝ) : Prop := x₀ = y₀ ∧ B = -A

theorem radialFwd_of_neg (R V : ℝ) (hR : 0 < R) (hE : V ^ 2 / 2 - 1 / R < 0) : radialFwd R V :=
  radial_forward_zero_exists 1 R V one_pos hR (Or.inl hE)

theorem radialFwd_of_inbound (R V : ℝ) (hR : 0 < R) (hE : 0 ≤ V ^ 2 / 2 - 1 / R) (hV : V < 0) :
    radialFwd R V :=
  radial_forward_zero_exists 1 R V one_pos hR (Or.inr ⟨hE, hV⟩)

theorem not_radialFwd_of_outbound (R V : ℝ) (hR : 0 < R) (hE : 0 ≤ V ^ 2 / 2 - 1 / R)
    (hV : 0 ≤ V) : ¬ radialFwd R V := by
  rintro ⟨s, hs, hz⟩
  have h := (radial_no_forward_collision 1 R V one_pos hR hE hV).2.1
  have : s ∈ radialZeroSet 1 R V := ⟨hs, hz⟩
  rw [h] at this
  exact this

theorem radial_ne_zero_of_nonneg (R V : ℝ) (hR : 0 < R) (hE : 0 ≤ V ^ 2 / 2 - 1 / R) : V ≠ 0 := by
  rintro rfl
  have : 0 < 1 / R := by positivity
  nlinarith

theorem radial_para_eq (R W : ℝ) (hR : 0 < R) (hW : W < 0) (hE : W ^ 2 / 2 - 1 / R = 0) :
    W = -Real.sqrt (2 * 1 / R) := by
  have h2 : W ^ 2 = 2 * 1 / R := by
    have : 2 * 1 / R = 2 * (1 / R) := by ring
    rw [this]; linarith
  rw [← h2, Real.sqrt_sq_eq_abs, abs_of_neg hW]; ring

theorem radial_para_time (R W : ℝ) (hR : 0 < R) (hW : W < 0) (hE : W ^ 2 / 2 - 1 / R = 0) :
    radialCollisionTime 1 R W = Real.sqrt 2 / 3 * (R * Real.sqrt R) := by
  rw [radial_para_eq R W hR hW hE, (radial_parabolic_collision_time 1 R one_pos hR).2,
    Real.sqrt_one, div_one]

theorem radial_para_cmp (R₁ R₂ W₁ W₂ : ℝ) (h1 : 0 < R₁) (h2 : 0 < R₂) (hW₁ : W₁ < 0)
    (hW₂ : W₂ < 0) (hE₁ : W₁ ^ 2 / 2 - 1 / R₁ = 0) (hE₂ : W₂ ^ 2 / 2 - 1 / R₂ = 0) :
    (R₁ < R₂ ∧ radialTc R₁ W₁ < radialTc R₂ W₂) ∨
    (R₂ < R₁ ∧ radialTc R₂ W₂ < radialTc R₁ W₁) ∨ (R₁ = R₂ ∧ W₁ = W₂) := by
  unfold radialTc
  rw [radial_para_time R₁ W₁ h1 hW₁ hE₁, radial_para_time R₂ W₂ h2 hW₂ hE₂]
  have hp : 0 < Real.sqrt 2 / 3 := by positivity
  rcases lt_trichotomy R₁ R₂ with h | h | h
  · left
    refine ⟨h, mul_lt_mul_of_pos_left ?_ hp⟩
    exact mul_lt_mul'' h (Real.sqrt_lt_sqrt h1.le h) h1.le (Real.sqrt_nonneg _)
  · right; right
    refine ⟨h, ?_⟩
    rw [radial_para_eq R₁ W₁ h1 hW₁ hE₁, radial_para_eq R₂ W₂ h2 hW₂ hE₂, h]
  · right; left
    refine ⟨h, mul_lt_mul_of_pos_left ?_ hp⟩
    exact mul_lt_mul'' h (Real.sqrt_lt_sqrt h2.le h) h2.le (Real.sqrt_nonneg _)

/-- **Wing cases.** With `μ = 1`, two light bodies on opposite rays with radial data
`(x₀, -A)` and `(y₀, B)` and `a E_u + c E_v ≤ 0`: one body collides strictly first in some time
direction, or the data coincide. -/
theorem radial_wing_cases (x₀ y₀ A B a c : ℝ) (hx : 0 < x₀) (hy : 0 < y₀) (ha : 0 < a)
    (hc : 0 < c) (h : a * (A ^ 2 / 2 - 1 / x₀) + c * (B ^ 2 / 2 - 1 / y₀) ≤ 0) :
    RadialSepAFwd x₀ y₀ A B ∨ RadialSepABwd x₀ y₀ A B ∨ RadialSepCFwd x₀ y₀ A B ∨
      RadialSepCBwd x₀ y₀ A B ∨ RadialIdentical x₀ y₀ A B := by
  by_cases hu : A ^ 2 / 2 - 1 / x₀ < 0
  · by_cases hv : B ^ 2 / 2 - 1 / y₀ < 0
    · have f1 := radialFwd_of_neg x₀ (-A) hx (by rw [neg_sq]; exact hu)
      have f2 := radialFwd_of_neg x₀ A hx hu
      have f3 := radialFwd_of_neg y₀ B hy hv
      have f4 := radialFwd_of_neg y₀ (-B) hy (by rw [neg_sq]; exact hv)
      rcases lt_trichotomy (radialTc x₀ (-A)) (radialTc y₀ B) with l1 | e1 | g1
      · exact Or.inl ⟨f1, Or.inr l1⟩
      · rcases lt_trichotomy (radialTc x₀ A) (radialTc y₀ (-B)) with l2 | e2 | g2
        · exact Or.inr (Or.inl ⟨f2, Or.inr l2⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (radial_same_times x₀ y₀ A B hx hy hu hv e1 e2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f4, Or.inr g2⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨f3, Or.inr g1⟩))
    · have hv' := not_lt.mp hv
      have hB : B ≠ 0 := radial_ne_zero_of_nonneg y₀ B hy hv'
      rcases lt_or_gt_of_ne hB with hB | hB
      · exact Or.inr (Or.inl ⟨radialFwd_of_neg x₀ A hx hu,
          Or.inl (not_radialFwd_of_outbound y₀ (-B) hy (by rw [neg_sq]; exact hv') (by linarith))⟩)
      · exact Or.inl ⟨radialFwd_of_neg x₀ (-A) hx (by rw [neg_sq]; exact hu),
          Or.inl (not_radialFwd_of_outbound y₀ B hy hv' hB.le)⟩
  · have hu' := not_lt.mp hu
    have hA : A ≠ 0 := radial_ne_zero_of_nonneg x₀ A hx hu'
    by_cases hv : B ^ 2 / 2 - 1 / y₀ < 0
    · rcases lt_or_gt_of_ne hA with hA | hA
      · exact Or.inr (Or.inr (Or.inl ⟨radialFwd_of_neg y₀ B hy hv,
          Or.inl (not_radialFwd_of_outbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith))⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨radialFwd_of_neg y₀ (-B) hy (by rw [neg_sq]; exact hv),
          Or.inl (not_radialFwd_of_outbound x₀ A hx hu' hA.le)⟩)))
    · have hv' := not_lt.mp hv
      have hB : B ≠ 0 := radial_ne_zero_of_nonneg y₀ B hy hv'
      have hEu : A ^ 2 / 2 - 1 / x₀ = 0 := by
        nlinarith [mul_nonneg ha.le hu', mul_nonneg hc.le hv']
      have hEv : B ^ 2 / 2 - 1 / y₀ = 0 := by
        nlinarith [mul_nonneg ha.le hu', mul_nonneg hc.le hv']
      have hEnA : (-A) ^ 2 / 2 - 1 / x₀ = 0 := by rw [neg_sq]; exact hEu
      have hEnB : (-B) ^ 2 / 2 - 1 / y₀ = 0 := by rw [neg_sq]; exact hEv
      rcases lt_or_gt_of_ne hA with hA | hA <;> rcases lt_or_gt_of_ne hB with hB | hB
      · -- A < 0, B < 0
        exact Or.inr (Or.inr (Or.inl ⟨radialFwd_of_inbound y₀ B hy hv' hB,
          Or.inl (not_radialFwd_of_outbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith))⟩))
      · -- A < 0, B > 0 : backward comparison
        rcases radial_para_cmp x₀ y₀ A (-B) hx hy hA (by linarith) hEu hEnB with
          ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hxy, hAB⟩
        · exact Or.inr (Or.inl ⟨radialFwd_of_inbound x₀ A hx hu' hA, Or.inr ht⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨radialFwd_of_inbound y₀ (-B) hy
            (by rw [neg_sq]; exact hv') (by linarith), Or.inr ht⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxy, by linarith⟩)))
      · -- A > 0, B < 0 : forward comparison
        rcases radial_para_cmp x₀ y₀ (-A) B hx hy (by linarith) hB hEnA hEv with
          ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hxy, hAB⟩
        · exact Or.inl ⟨radialFwd_of_inbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith),
            Or.inr ht⟩
        · exact Or.inr (Or.inr (Or.inl ⟨radialFwd_of_inbound y₀ B hy hv' hB, Or.inr ht⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxy, by linarith⟩)))
      · -- A > 0, B > 0
        exact Or.inl ⟨radialFwd_of_inbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith),
          Or.inl (not_radialFwd_of_outbound y₀ B hy hv' hB.le)⟩

/-- Separation together with nonpositive energy of the colliding body. -/
def RadialSepAFwd' (x₀ y₀ A B : ℝ) : Prop :=
  RadialSepAFwd x₀ y₀ A B ∧ A ^ 2 / 2 - 1 / x₀ ≤ 0
def RadialSepABwd' (x₀ y₀ A B : ℝ) : Prop :=
  RadialSepABwd x₀ y₀ A B ∧ A ^ 2 / 2 - 1 / x₀ ≤ 0
def RadialSepCFwd' (x₀ y₀ A B : ℝ) : Prop :=
  RadialSepCFwd x₀ y₀ A B ∧ B ^ 2 / 2 - 1 / y₀ ≤ 0
def RadialSepCBwd' (x₀ y₀ A B : ℝ) : Prop :=
  RadialSepCBwd x₀ y₀ A B ∧ B ^ 2 / 2 - 1 / y₀ ≤ 0

/-- Wing cases, with the colliding body's energy recorded as nonpositive. -/
theorem radial_wing_cases' (x₀ y₀ A B a c : ℝ) (hx : 0 < x₀) (hy : 0 < y₀) (ha : 0 < a)
    (hc : 0 < c) (h : a * (A ^ 2 / 2 - 1 / x₀) + c * (B ^ 2 / 2 - 1 / y₀) ≤ 0) :
    RadialSepAFwd' x₀ y₀ A B ∨ RadialSepABwd' x₀ y₀ A B ∨ RadialSepCFwd' x₀ y₀ A B ∨
      RadialSepCBwd' x₀ y₀ A B ∨ RadialIdentical x₀ y₀ A B := by
  by_cases hu : A ^ 2 / 2 - 1 / x₀ < 0
  · by_cases hv : B ^ 2 / 2 - 1 / y₀ < 0
    · have f1 := radialFwd_of_neg x₀ (-A) hx (by rw [neg_sq]; exact hu)
      have f2 := radialFwd_of_neg x₀ A hx hu
      have f3 := radialFwd_of_neg y₀ B hy hv
      have f4 := radialFwd_of_neg y₀ (-B) hy (by rw [neg_sq]; exact hv)
      rcases lt_trichotomy (radialTc x₀ (-A)) (radialTc y₀ B) with l1 | e1 | g1
      · exact Or.inl ⟨⟨f1, Or.inr l1⟩, hu.le⟩
      · rcases lt_trichotomy (radialTc x₀ A) (radialTc y₀ (-B)) with l2 | e2 | g2
        · exact Or.inr (Or.inl ⟨⟨f2, Or.inr l2⟩, hu.le⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (radial_same_times x₀ y₀ A B hx hy hu hv e1 e2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨f4, Or.inr g2⟩, hv.le⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨⟨f3, Or.inr g1⟩, hv.le⟩))
    · have hv' := not_lt.mp hv
      have hB : B ≠ 0 := radial_ne_zero_of_nonneg y₀ B hy hv'
      rcases lt_or_gt_of_ne hB with hB | hB
      · exact Or.inr (Or.inl ⟨⟨radialFwd_of_neg x₀ A hx hu,
          Or.inl (not_radialFwd_of_outbound y₀ (-B) hy (by rw [neg_sq]; exact hv') (by linarith))⟩,
          hu.le⟩)
      · exact Or.inl ⟨⟨radialFwd_of_neg x₀ (-A) hx (by rw [neg_sq]; exact hu),
          Or.inl (not_radialFwd_of_outbound y₀ B hy hv' hB.le)⟩, hu.le⟩
  · have hu' := not_lt.mp hu
    have hA : A ≠ 0 := radial_ne_zero_of_nonneg x₀ A hx hu'
    by_cases hv : B ^ 2 / 2 - 1 / y₀ < 0
    · rcases lt_or_gt_of_ne hA with hA | hA
      · exact Or.inr (Or.inr (Or.inl ⟨⟨radialFwd_of_neg y₀ B hy hv,
          Or.inl (not_radialFwd_of_outbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith))⟩,
          hv.le⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨radialFwd_of_neg y₀ (-B) hy
          (by rw [neg_sq]; exact hv), Or.inl (not_radialFwd_of_outbound x₀ A hx hu' hA.le)⟩,
          hv.le⟩)))
    · have hv' := not_lt.mp hv
      have hB : B ≠ 0 := radial_ne_zero_of_nonneg y₀ B hy hv'
      have hEu : A ^ 2 / 2 - 1 / x₀ = 0 := by
        nlinarith [mul_nonneg ha.le hu', mul_nonneg hc.le hv']
      have hEv : B ^ 2 / 2 - 1 / y₀ = 0 := by
        nlinarith [mul_nonneg ha.le hu', mul_nonneg hc.le hv']
      have hEnA : (-A) ^ 2 / 2 - 1 / x₀ = 0 := by rw [neg_sq]; exact hEu
      have hEnB : (-B) ^ 2 / 2 - 1 / y₀ = 0 := by rw [neg_sq]; exact hEv
      rcases lt_or_gt_of_ne hA with hA | hA <;> rcases lt_or_gt_of_ne hB with hB | hB
      · exact Or.inr (Or.inr (Or.inl ⟨⟨radialFwd_of_inbound y₀ B hy hv' hB,
          Or.inl (not_radialFwd_of_outbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith))⟩,
          hEv.le⟩))
      · rcases radial_para_cmp x₀ y₀ A (-B) hx hy hA (by linarith) hEu hEnB with
          ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hxy, hAB⟩
        · exact Or.inr (Or.inl ⟨⟨radialFwd_of_inbound x₀ A hx hu' hA, Or.inr ht⟩, hEu.le⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨radialFwd_of_inbound y₀ (-B) hy
            (by rw [neg_sq]; exact hv') (by linarith), Or.inr ht⟩, hEv.le⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxy, by linarith⟩)))
      · rcases radial_para_cmp x₀ y₀ (-A) B hx hy (by linarith) hB hEnA hEv with
          ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hxy, hAB⟩
        · exact Or.inl ⟨⟨radialFwd_of_inbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith),
            Or.inr ht⟩, hEu.le⟩
        · exact Or.inr (Or.inr (Or.inl ⟨⟨radialFwd_of_inbound y₀ B hy hv' hB, Or.inr ht⟩, hEv.le⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxy, by linarith⟩)))
      · exact Or.inl ⟨⟨radialFwd_of_inbound x₀ (-A) hx (by rw [neg_sq]; exact hu') (by linarith),
          Or.inl (not_radialFwd_of_outbound y₀ B hy hv' hB.le)⟩, hEu.le⟩

end ACS4
