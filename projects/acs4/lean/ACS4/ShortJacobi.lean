import ACS4.ShortDefs
import ACS4.ShortCalc
import ACS4.ShortReal

/-!
# ShortJacobi: Jacobi-angle algebra, tie identity, endpoint signs

Lemmas 3.1, 3.2 and 3.6 of the paper: the identities
`F_i(θ_i) = φ` at equal radii, the tie identity for `P`, and `h_i(0) > 0 > h_i(b)` on a BB interval.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS} {s : HS}

private lemma sj_ratio {X B y N ρ : ℝ} (hXB : X ≤ B) (hN : N ^ 2 = B ^ 2 + y ^ 2)
    (hρ : ρ ^ 2 = X ^ 2 + y ^ 2) (hN0 : 0 < N) (hρ0 : 0 < ρ) : X * N ≤ B * ρ := by
  rcases le_total X 0 with hX | hX
  · rcases le_total 0 B with hB | hB
    · nlinarith [mul_nonneg hB hρ0.le, mul_nonneg (neg_nonneg.2 hX) hN0.le]
    · by_contra hc
      rw [not_le] at hc
      have h0 : 0 ≤ -X * N := mul_nonneg (by linarith) hN0.le
      have h1 : -X * N < -B * ρ := by linarith
      have h2 := mul_self_lt_mul_self h0 h1
      nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ X ^ 2 - B ^ 2 by nlinarith)]
  · by_contra hc
    rw [not_le] at hc
    have h0 : 0 ≤ B * ρ := mul_nonneg (by linarith) hρ0.le
    have h2 := mul_self_lt_mul_self h0 hc
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ B ^ 2 - X ^ 2 by nlinarith)]

private lemma sj_r1 (hf : Free s) : 0 < ‖s.1‖ := norm_pos_iff.2 hf.1
private lemma sj_r2 (hf : Free s) : 0 < ‖s.2.2.1‖ := norm_pos_iff.2 hf.2.1

private lemma sj_w0_re (s : HS) : (-(star s.1 * s.2.2.1)).re = -dt s.1 s.2.2.1 := by simp [dt]
private lemma sj_w0_im (s : HS) : (-(star s.1 * s.2.2.1)).im = -cr s.1 s.2.2.1 := by simp [cr]
private lemma sj_w0_norm (s : HS) : ‖-(star s.1 * s.2.2.1)‖ = ‖s.1‖ * ‖s.2.2.1‖ := by
  simp
private lemma sj_w_re (s : HS) (m : ℝ) :
    (-(star s.1) * Yj m s).re = -dt s.1 s.2.2.1 + alpha m * ‖s.1‖ ^ 2 := by
  simp only [dt, Yj, Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
private lemma sj_w_im (s : HS) (m : ℝ) : (-(star s.1) * Yj m s).im = -cr s.1 s.2.2.1 := by
  simp only [cr, Yj, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring
private lemma sj_w_ne (hg : Good s) {m : ℝ} (hm : 0 ≤ m) : -(star s.1) * Yj m s ≠ 0 :=
  Complex.slitPlane_ne_zero (slit_aux hm hg)
private lemma sj_w0_ne (hf : Free s) : -(star s.1 * s.2.2.1) ≠ 0 := by
  intro h
  have := sj_w0_norm s
  rw [h, norm_zero] at this
  have := mul_pos (sj_r1 hf) (sj_r2 hf)
  linarith
private lemma sj_w_sq (s : HS) (m : ℝ) : ‖-(star s.1) * Yj m s‖ ^ 2 =
    (-dt s.1 s.2.2.1 + alpha m * ‖s.1‖ ^ 2) ^ 2 + (-cr s.1 s.2.2.1) ^ 2 := by
  rw [← sj_w_re s m, ← sj_w_im s m, Complex.sq_norm, Complex.normSq_apply]; ring
private lemma sj_w0_sq (s : HS) : ‖-(star s.1 * s.2.2.1)‖ ^ 2 =
    (-dt s.1 s.2.2.1) ^ 2 + (-cr s.1 s.2.2.1) ^ 2 := by
  rw [← sj_w0_re s, ← sj_w0_im s, Complex.sq_norm, Complex.normSq_apply]; ring

theorem cos_phi (hf : Free s) : Real.cos (phi s) = -dt s.1 s.2.2.1 / (‖s.1‖ * ‖s.2.2.1‖) := by
  unfold phi
  rw [Complex.cos_arg (sj_w0_ne hf), sj_w0_re, sj_w0_norm]
theorem sin_phi (_hf : Free s) : Real.sin (phi s) = -cr s.1 s.2.2.1 / (‖s.1‖ * ‖s.2.2.1‖) := by
  unfold phi
  rw [Complex.sin_arg, sj_w0_im, sj_w0_norm]

/-- generic (label `false`) angle facts -/
private lemma sj_theta_mem (hf : Free s) (hg : Good s) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ Complex.arg (-(star s.1) * Yj m s) ∧
      Complex.arg (-(star s.1) * Yj m s) ≤ phi s ∧ phi s ≤ Real.pi := by
  have ha : 0 ≤ alpha m := alpha_nonneg hm
  have him : 0 ≤ (-(star s.1) * Yj m s).im := by rw [sj_w_im]; linarith [hg.1]
  have him0 : 0 ≤ (-(star s.1 * s.2.2.1)).im := by rw [sj_w0_im]; linarith [hg.1]
  refine ⟨Complex.arg_nonneg_iff.2 him, ?_, Complex.arg_le_pi _⟩
  unfold phi
  rw [Complex.arg_of_im_nonneg_of_ne_zero him (sj_w_ne hg hm),
    Complex.arg_of_im_nonneg_of_ne_zero him0 (sj_w0_ne hf)]
  apply Real.arccos_le_arccos
  have hN0 : 0 < ‖-(star s.1) * Yj m s‖ := norm_pos_iff.2 (sj_w_ne hg hm)
  have hρ0 : 0 < ‖-(star s.1 * s.2.2.1)‖ := norm_pos_iff.2 (sj_w0_ne hf)
  rw [div_le_div_iff₀ hρ0 hN0, sj_w_re, sj_w0_re]
  have hX : -dt s.1 s.2.2.1 ≤ -dt s.1 s.2.2.1 + alpha m * ‖s.1‖ ^ 2 := by
    nlinarith [sq_nonneg ‖s.1‖, mul_nonneg ha (sq_nonneg ‖s.1‖)]
  exact sj_ratio hX (sj_w_sq s m) (sj_w0_sq s) hN0 hρ0

/-- `sin(φ - θ) = α (r/R) sin θ` -/
private lemma sj_sin_sub (hf : Free s) (hg : Good s) {m : ℝ} (hm : 0 ≤ m) :
    Real.sin (phi s - Complex.arg (-(star s.1) * Yj m s)) =
      alpha m * (‖s.1‖ / ‖s.2.2.1‖) * Real.sin (Complex.arg (-(star s.1) * Yj m s)) := by
  have hr := sj_r1 hf
  have hR := sj_r2 hf
  have hN0 : 0 < ‖-(star s.1) * Yj m s‖ := norm_pos_iff.2 (sj_w_ne hg hm)
  rw [Real.sin_sub, sin_phi hf, cos_phi hf, Complex.cos_arg (sj_w_ne hg hm), Complex.sin_arg,
    sj_w_re, sj_w_im]
  field_simp
  ring

private lemma sj_cos_sub_pos (hf : Free s) (hg : Good s) {m : ℝ} (hm : 0 ≤ m)
    (hc : alpha m * ‖s.1‖ / ‖s.2.2.1‖ < 1) :
    0 < Real.cos (phi s - Complex.arg (-(star s.1) * Yj m s)) := by
  have ha : 0 ≤ alpha m := alpha_nonneg hm
  have hr := sj_r1 hf
  have hR := sj_r2 hf
  have hN0 : 0 < ‖-(star s.1) * Yj m s‖ := norm_pos_iff.2 (sj_w_ne hg hm)
  rw [Real.cos_sub, sin_phi hf, cos_phi hf, Complex.cos_arg (sj_w_ne hg hm), Complex.sin_arg,
    sj_w_re, sj_w_im]
  have hdc := dt_sq_add_cr_sq s.1 s.2.2.1
  have hlt : alpha m * ‖s.1‖ < ‖s.2.2.1‖ := by rwa [div_lt_one hR] at hc
  have e : -dt s.1 s.2.2.1 / (‖s.1‖ * ‖s.2.2.1‖) * ((-dt s.1 s.2.2.1 + alpha m * ‖s.1‖ ^ 2) /
        ‖-(star s.1) * Yj m s‖) +
      -cr s.1 s.2.2.1 / (‖s.1‖ * ‖s.2.2.1‖) * (-cr s.1 s.2.2.1 / ‖-(star s.1) * Yj m s‖) =
      ((-dt s.1 s.2.2.1) * (-dt s.1 s.2.2.1 + alpha m * ‖s.1‖ ^ 2) +
        (-cr s.1 s.2.2.1) * (-cr s.1 s.2.2.1)) /
        ((‖s.1‖ * ‖s.2.2.1‖) * ‖-(star s.1) * Yj m s‖) := by
    field_simp
  rw [e]
  apply div_pos _ (by positivity)
  generalize dt s.1 s.2.2.1 = D at *
  generalize cr s.1 s.2.2.1 = C at *
  generalize alpha m = A at *
  have hρ : 0 < ‖s.1‖ * ‖s.2.2.1‖ := by positivity
  have hsq : (-D) * (-D) + (-C) * (-C) = (‖s.1‖ * ‖s.2.2.1‖) ^ 2 := by nlinarith [hdc]
  have hX : -(‖s.1‖ * ‖s.2.2.1‖) ≤ -D := by
    nlinarith [sq_nonneg C]
  have hc2 : 0 < ‖s.1‖ * ‖s.2.2.1‖ - A * ‖s.1‖ ^ 2 := by
    have : ‖s.1‖ * ‖s.2.2.1‖ - A * ‖s.1‖ ^ 2 = ‖s.1‖ * (‖s.2.2.1‖ - A * ‖s.1‖) := by ring
    rw [this]; exact mul_pos hr (by linarith)
  nlinarith [mul_nonneg ha (sq_nonneg ‖s.1‖),
    mul_nonneg (mul_nonneg ha (sq_nonneg ‖s.1‖)) (show 0 ≤ -D + ‖s.1‖ * ‖s.2.2.1‖ by linarith),
    mul_pos hρ hc2]

/-- generic: `φ = θ + arcsin(...)` when `α r / R < 1` -/
private lemma sj_phi_eq (hf : Free s) (hg : Good s) {m : ℝ} (hm : 0 ≤ m)
    (hc : alpha m * ‖s.1‖ / ‖s.2.2.1‖ < 1) :
    phi s = Complex.arg (-(star s.1) * Yj m s) +
      Real.arcsin (alpha m * (‖s.1‖ / ‖s.2.2.1‖) * Real.sin (Complex.arg (-(star s.1) * Yj m s))) := by
  obtain ⟨h0, h1, h2⟩ := sj_theta_mem hf hg hm
  set θ := Complex.arg (-(star s.1) * Yj m s) with hθ
  have hcos := sj_cos_sub_pos hf hg hm hc
  have hle : phi s - θ ≤ Real.pi / 2 := by
    by_contra hh
    rw [not_le] at hh
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hh.le (by linarith [Real.pi_pos])
    linarith
  rw [← sj_sin_sub hf hg hm, Real.arcsin_sin (by linarith [Real.pi_pos]) hle]
  ring

private lemma sj_free_view (i : Bool) (hf : Free s) : Free (view i s) := by
  cases i
  · exact hf
  · exact (Free_view s).2 hf
private lemma sj_good_view (i : Bool) (hg : Good s) : Good (view i s) := by
  cases i
  · exact hg
  · exact (Good_view s).2 hg
private lemma sj_phi_view (i : Bool) (s : HS) : phi (view i s) = phi s := by
  cases i
  · rfl
  · exact phi_view s
private lemma sj_mI_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : 0 ≤ mI x y i := by
  cases i
  · exact hx
  · exact hy
private lemma sj_r_not (i : Bool) (s : HS) : r (!i) s = ‖(view i s).2.2.1‖ := by
  cases i <;> simp [r, view]
private lemma sj_r_self (i : Bool) (s : HS) : r i s = ‖(view i s).1‖ := rfl
private lemma sj_theta_def (x y : ℝ) (i : Bool) (s : HS) :
    theta x y i s = Complex.arg (-(star (view i s).1) * Yj (mI x y i) (view i s)) := rfl

theorem theta_mem (hf : Free s) (hg : Good s) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) :
    0 ≤ theta x y i s ∧ theta x y i s ≤ phi s ∧ phi s ≤ Real.pi := by
  have := sj_theta_mem (sj_free_view i hf) (sj_good_view i hg) (sj_mI_nonneg hx hy i)
  rw [sj_phi_view] at this
  exact this
theorem phi_eq_theta_add (hf : Free s) (hg : Good s) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool)
    (hc : alpha (mI x y i) * r i s / r (!i) s < 1) :
    phi s = theta x y i s +
      Real.arcsin (alpha (mI x y i) * (r i s / r (!i) s) * Real.sin (theta x y i s)) := by
  have := sj_phi_eq (sj_free_view i hf) (sj_good_view i hg) (sj_mI_nonneg hx hy i)
    (by rw [← sj_r_self, ← sj_r_not]; exact hc)
  rw [sj_phi_view] at this
  rw [sj_r_not, sj_r_self, sj_theta_def]
  exact this

private lemma sj_alpha_le (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) :
    0 ≤ alpha (mI x y i) ∧ alpha (mI x y i) < 1 :=
  ⟨alpha_nonneg (sj_mI_nonneg hx hy i), alpha_lt_one (sj_mI_nonneg hx hy i)⟩

private lemma sj_sin_theta_nonneg (hf : Free s) (hg : Good s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (i : Bool) : 0 ≤ Real.sin (theta x y i s) := by
  obtain ⟨h0, h1, h2⟩ := theta_mem hf hg hx hy i
  exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (h1.trans h2)

theorem phi_le_F_of_act (hf : Free s) (hg : Good s) (hx : 0 < x) (hy : 0 < y)
    (hm : x + y ≤ 1 / 100) (i : Bool) (hact : r i s ≤ r (!i) s) :
    phi s ≤ Fz (mI x y i) (theta x y i s) := by
  obtain ⟨ha0, ha1⟩ := sj_alpha_le hx.le hy.le i
  have hRpos : 0 < r (!i) s := by rw [sj_r_not]; exact norm_pos_iff.2 (sj_free_view i hf).2.1
  have hq : r i s / r (!i) s ≤ 1 := (div_le_one hRpos).2 hact
  have hq0 : 0 ≤ r i s / r (!i) s := by
    apply div_nonneg _ hRpos.le
    rw [sj_r_self]; exact norm_nonneg _
  have hc : alpha (mI x y i) * r i s / r (!i) s < 1 := by
    rw [mul_div_assoc]; nlinarith
  rw [phi_eq_theta_add hf hg hx.le hy.le i hc]
  unfold Fz
  have hs := sj_sin_theta_nonneg hf hg hx.le hy.le i
  have h3 : alpha (mI x y i) * (r i s / r (!i) s) ≤ alpha (mI x y i) := by nlinarith
  have h4 := Real.arcsin_le_arcsin (mul_le_mul_of_nonneg_right h3 hs)
  linarith

theorem F_le_phi_of_far (hf : Free s) (hg : Good s) (hx : 0 < x) (hy : 0 < y)
    (hm : x + y ≤ 1 / 100) (i : Bool) (hfar : r (!i) s ≤ r i s) :
    Fz (mI x y i) (theta x y i s) ≤ phi s := by
  obtain ⟨ha0, ha1⟩ := sj_alpha_le hx.le hy.le i
  have hRpos : 0 < r (!i) s := by rw [sj_r_not]; exact norm_pos_iff.2 (sj_free_view i hf).2.1
  have hq : 1 ≤ r i s / r (!i) s := (one_le_div hRpos).2 hfar
  obtain ⟨h0, h1, h2⟩ := theta_mem hf hg hx.le hy.le i
  have hs := sj_sin_theta_nonneg hf hg hx.le hy.le i
  have hsin := sj_sin_sub (sj_free_view i hf) (sj_good_view i hg) (sj_mI_nonneg hx.le hy.le i)
  rw [sj_phi_view, ← sj_r_self, ← sj_r_not, ← sj_theta_def] at hsin
  have hlow : alpha (mI x y i) * Real.sin (theta x y i s) ≤
      Real.sin (phi s - theta x y i s) := by
    rw [hsin]
    have : alpha (mI x y i) ≤ alpha (mI x y i) * (r i s / r (!i) s) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hs
  unfold Fz
  rcases le_or_gt (phi s - theta x y i s) (Real.pi / 2) with hle | hgt
  · have hd : phi s - theta x y i s =
        Real.arcsin (Real.sin (phi s - theta x y i s)) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) hle).symm
    have := Real.arcsin_le_arcsin hlow
    linarith
  · have := Real.arcsin_le_pi_div_two (alpha (mI x y i) * Real.sin (theta x y i s))
    linarith

theorem Theta_eq_of_act (hf : Free s) (hg : Good s) (hx : 0 < x) (hy : 0 < y)
    (hm : x + y ≤ 1 / 100) (i : Bool) (hact : r i s ≤ r (!i) s) :
    Theta x y s = Fz (mI x y i) (theta x y i s) := by
  cases i
  · have h1 := phi_le_F_of_act hf hg hx hy hm false hact
    have h2 := F_le_phi_of_far hf hg hx hy hm true (by simpa using hact)
    unfold Theta
    simp only [mI_false, mI_true] at *
    exact max_eq_left (h2.trans h1)
  · have h1 := phi_le_F_of_act hf hg hx hy hm true hact
    have h2 := F_le_phi_of_far hf hg hx hy hm false (by simpa using hact)
    unfold Theta
    simp only [mI_false, mI_true] at *
    exact max_eq_right (h2.trans h1)

theorem F_eq_phi_of_tie (hf : Free s) (hg : Good s) (hx : 0 < x) (hy : 0 < y)
    (hm : x + y ≤ 1 / 100) (heq : ‖s.1‖ = ‖s.2.2.1‖) (i : Bool) :
    Fz (mI x y i) (theta x y i s) = phi s := by
  have e : r i s = r (!i) s := by cases i <;> simp [heq]
  exact le_antisymm (F_le_phi_of_far hf hg hx hy hm i e.symm.le)
    (phi_le_F_of_act hf hg hx hy hm i e.le)

private lemma sj_zero (hf : Free s) (hsyz : cr s.1 s.2.2.1 = 0 ∧ dt s.1 s.2.2.1 < 0) {m : ℝ}
    (hm : 0 ≤ m) : Complex.arg (-(star s.1) * Yj m s) = 0 ∧ phi s = 0 := by
  have ha : 0 ≤ alpha m := alpha_nonneg hm
  constructor
  · rw [Complex.arg_eq_zero_iff, sj_w_re, sj_w_im]
    exact ⟨by nlinarith [hsyz.2, mul_nonneg ha (sq_nonneg ‖s.1‖)], by rw [hsyz.1]; simp⟩
  · unfold phi
    rw [Complex.arg_eq_zero_iff, sj_w0_re, sj_w0_im]
    exact ⟨by linarith [hsyz.2], by rw [hsyz.1]; simp⟩

theorem theta_zero_of_syz (hf : Free s) (hsyz : cr s.1 s.2.2.1 = 0 ∧ dt s.1 s.2.2.1 < 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : theta x y i s = 0 ∧ phi s = 0 := by
  have hs' : cr (view i s).1 (view i s).2.2.1 = 0 ∧ dt (view i s).1 (view i s).2.2.1 < 0 := by
    rw [cr_view, dt_view]; exact hsyz
  have := sj_zero (sj_free_view i hf) hs' (sj_mI_nonneg hx hy i)
  rw [sj_phi_view] at this
  exact this

private lemma sj_tie_alg (x y r a b p q c d e f k : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) 
  (hk : k = a*c+b*d)
  (hu : a^2+b^2 = r^2) (hU : c^2+d^2 = r^2)
  (hZ : x*(a*q-b*p) + y*(c*f-d*e) + x*y*((c-a)*(f-q)-(d-b)*(e-p)) = 0)
  (hD1 : 0 < r^2 + y*(r^2 - k)) (hD2 : 0 < r^2 + x*(r^2 - k)) :
  (y+x)*(c*f - d*e)/(x*(1+y*(1+(-k/(r*r))))) - (x+y)*(-(a*q-b*p))/(y*(1+x*(1+(-k/(r*r))))) = (x+y)*(-(a*d-b*c)/r)*((a*p+b*q)/r - (c*e+d*f)/r)/((1+x*(1+(-k/(r*r))))*(1+y*(1+(-k/(r*r))))) := by
  have e1 : 1+y*(1+(-k/(r*r))) = (r^2 + y*(r^2 - k))/r^2 := by field_simp; ring
  have e2 : 1+x*(1+(-k/(r*r))) = (r^2 + x*(r^2 - k))/r^2 := by field_simp; ring
  rw [e1, e2, ← sub_eq_zero]
  have hx0 := hx.ne'
  have hy0 := hy.ne'
  have hr0 := hr.ne'
  have h1 := hD1.ne'
  have h2 := hD2.ne'
  have : (y+x)*(c*f - d*e)/(x*((r^2 + y*(r^2 - k))/r^2)) - (x+y)*(-(a*q-b*p))/(y*((r^2 + x*(r^2 - k))/r^2)) - (x+y)*(-(a*d-b*c)/r)*((a*p+b*q)/r - (c*e+d*f)/r)/(((r^2 + x*(r^2 - k))/r^2)*((r^2 + y*(r^2 - k))/r^2)) = (x+y) * r^2 * (y*(c*f-d*e)*(r^2 + x*(r^2 - k)) + x*(a*q-b*p)*(r^2 + y*(r^2 - k)) + x*y*(a*d-b*c)*((a*p+b*q) - (c*e+d*f))) / (x*y*(r^2 + y*(r^2 - k))*(r^2 + x*(r^2 - k))) := by
    field_simp
    ring
  rw [this]
  have key : y*(c*f-d*e)*(r^2 + x*(r^2 - k)) + x*(a*q-b*p)*(r^2 + y*(r^2 - k)) + x*y*(a*d-b*c)*((a*p+b*q) - (c*e+d*f)) = 0 := by
    subst hk
    linear_combination (r^2) * hZ + (x*y*(d*p - c*q)) * hu - (x*y*(a*f-b*e)) * hU
  rw [key]; simp

private lemma sj_cr' (z w : ℂ) : cr z w = z.re * w.im - z.im * w.re := by
  simp [cr]; ring
private lemma sj_dt' (z w : ℂ) : dt z w = z.re * w.re + z.im * w.im := by
  simp [dt]

theorem P_tie (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s) (hg : Good s)
    (hz : ZAM x y s) (heq : ‖s.1‖ = ‖s.2.2.1‖) :
    P x y true s - P x y false s =
      (x + y) * (-cr s.1 s.2.2.1 / ‖s.1‖) * (rdot false s - rdot true s) /
        (Bf x y false s * Bf x y true s) := by
  have hr := sj_r1 hf
  have hF1 := F_eq_phi_of_tie hf hg hx hy hm heq false
  have hF2 := F_eq_phi_of_tie hf hg hx hy hm heq true
  simp only [mI_false, mI_true] at hF1 hF2
  have hBA : Bf x y false s = 1 + x * (1 + Real.cos (phi s)) := by
    simp only [Bf, mI_false]; rw [hF1]
  have hBC : Bf x y true s = 1 + y * (1 + Real.cos (phi s)) := by
    simp only [Bf, mI_true]; rw [hF2]
  have hdt : dt s.1 s.2.2.1 = s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im := sj_dt' _ _
  have hcos : Real.cos (phi s) =
      -(s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im) / (‖s.1‖ * ‖s.1‖) := by
    rw [cos_phi hf, ← heq, hdt]
  have hBApos : 1 ≤ Bf x y false s := by rw [hBA]; exact Bf_ge_one hx.le _
  have hBCpos : 1 ≤ Bf x y true s := by rw [hBC]; exact Bf_ge_one hy.le _
  have hPC : P x y true s = (y + x) * (s.2.2.1.re * s.2.2.2.im - s.2.2.1.im * s.2.2.2.re) /
      (x * (1 + y * (1 + (-(s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im) / (‖s.1‖ * ‖s.1‖))))) := by
    have hh : h true s = s.2.2.1.re * s.2.2.2.im - s.2.2.1.im * s.2.2.2.re := by
      simp only [h, view_true, sj_cr']; simp; ring
    simp only [P, mI_true, mJ_true]
    rw [hBC, hcos, hh]
  have hPA : P x y false s = (x + y) * (-(s.1.re * s.2.1.im - s.1.im * s.2.1.re)) /
      (y * (1 + x * (1 + (-(s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im) / (‖s.1‖ * ‖s.1‖))))) := by
    have hh : h false s = -(s.1.re * s.2.1.im - s.1.im * s.2.1.re) := by
      simp only [h, view_false, sj_cr']
    simp only [P, mI_false, mJ_false]
    rw [hBA, hcos, hh]
  have hRd : rdot true s = (s.2.2.1.re * s.2.2.2.re + s.2.2.1.im * s.2.2.2.im) / ‖s.1‖ := by
    simp only [rdot, r_true, view_true, sj_dt']
    rw [← heq]; simp
  have hRa : rdot false s = (s.1.re * s.2.1.re + s.1.im * s.2.1.im) / ‖s.1‖ := by
    simp only [rdot, r_false, view_false, sj_dt']
  have hcr : cr s.1 s.2.2.1 = s.1.re * s.2.2.1.im - s.1.im * s.2.2.1.re := sj_cr' _ _
  have hu : s.1.re ^ 2 + s.1.im ^ 2 = ‖s.1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hU : s.2.2.1.re ^ 2 + s.2.2.1.im ^ 2 = ‖s.1‖ ^ 2 := by
    rw [heq, Complex.sq_norm, Complex.normSq_apply]; ring
  have hZ : x * (s.1.re * s.2.1.im - s.1.im * s.2.1.re) +
      y * (s.2.2.1.re * s.2.2.2.im - s.2.2.1.im * s.2.2.2.re) +
      x * y * ((s.2.2.1.re - s.1.re) * (s.2.2.2.im - s.2.1.im) -
        (s.2.2.1.im - s.1.im) * (s.2.2.2.re - s.2.1.re)) = 0 := by
    have := hz
    simp only [ZAM, sj_cr', Complex.sub_re, Complex.sub_im] at this
    linear_combination this
  have hD1 : 0 < ‖s.1‖ ^ 2 + y * (‖s.1‖ ^ 2 - (s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im)) := by
    have e : ‖s.1‖ ^ 2 + y * (‖s.1‖ ^ 2 - (s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im)) =
        ‖s.1‖ ^ 2 * (1 + y * (1 + Real.cos (phi s))) := by
      rw [hcos]; field_simp; ring
    rw [e, ← hBC]; positivity
  have hD2 : 0 < ‖s.1‖ ^ 2 + x * (‖s.1‖ ^ 2 - (s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im)) := by
    have e : ‖s.1‖ ^ 2 + x * (‖s.1‖ ^ 2 - (s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im)) =
        ‖s.1‖ ^ 2 * (1 + x * (1 + Real.cos (phi s))) := by
      rw [hcos]; field_simp; ring
    rw [e, ← hBA]; positivity
  have H := sj_tie_alg x y ‖s.1‖ s.1.re s.1.im s.2.1.re s.2.1.im s.2.2.1.re s.2.2.1.im
    s.2.2.2.re s.2.2.2.im (s.1.re * s.2.2.1.re + s.1.im * s.2.2.1.im) hx hy hr rfl hu hU hZ hD1 hD2
  rw [hPC, hPA, hRd, hRa, hcr, hBA, hBC, hcos]
  exact H

private lemma sj_Bf_ge (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) (s : HS) : 1 ≤ Bf x y i s :=
  Bf_ge_one (sj_mI_nonneg hx hy i) _

theorem P_tie_rule (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s) (hg : Good s)
    (hz : ZAM x y s) :
    ∀ i, r i s = r (!i) s → rdot i s ≤ rdot (!i) s → P x y (!i) s ≤ P x y i s := by
  intro i hi hrd
  have heq : ‖s.1‖ = ‖s.2.2.1‖ := by cases i <;> simp [r] at hi <;> simp [hi]
  have ht := P_tie hx hy hm hf hg hz heq
  have hc : 0 ≤ -cr s.1 s.2.2.1 / ‖s.1‖ := div_nonneg (by linarith [hg.1]) (norm_nonneg _)
  have hB : 0 < Bf x y false s * Bf x y true s :=
    mul_pos (by linarith [sj_Bf_ge hx.le hy.le false s]) (by linarith [sj_Bf_ge hx.le hy.le true s])
  have hxy : 0 ≤ (x + y) * (-cr s.1 s.2.2.1 / ‖s.1‖) := mul_nonneg (by linarith) hc
  cases i
  · have hd : rdot false s - rdot true s ≤ 0 := by simpa using hrd
    have : P x y true s - P x y false s ≤ 0 := by
      rw [ht]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxy hd) hB.le
    simpa using (by linarith : P x y true s ≤ P x y false s)
  · have hd : 0 ≤ rdot false s - rdot true s := by simpa using hrd
    have : 0 ≤ P x y true s - P x y false s := by
      rw [ht]
      exact div_nonneg (mul_nonneg hxy hd) hB.le
    simpa using (by linarith : P x y false s ≤ P x y true s)

theorem thetaRate_pos (hx : 0 < x) (hy : 0 < y) (hf : Free s) (i : Bool) :
    0 < thetaRate x y i s := by
  have hr : 0 < r i s := by rw [sj_r_self]; exact norm_pos_iff.2 (sj_free_view i hf).1
  have hmi : 0 < mI x y i := by cases i
                                · exact hx
                                · exact hy
  have hmj : 0 < mJ x y i := by cases i
                                · exact hy
                                · exact hx
  unfold thetaRate
  have h1 : 0 < 1 / r i s ^ 2 := by positivity
  have h2 : 0 ≤ mI x y i * (1 + mI x y i + mJ x y i) /
      (mJ x y i * (1 + mI x y i) ^ 2 * ‖Yj (mI x y i) (view i s)‖ ^ 2) := by positivity
  linarith

theorem Bf_bounds (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (i : Bool) (s : HS) :
    1 ≤ Bf x y i s ∧ mJ x y i * Bf x y i s ≤ x + y := by
  refine ⟨sj_Bf_ge hx.le hy.le i s, ?_⟩
  have hc := Real.cos_le_one (Fz (mI x y i) (theta x y i s))
  cases i
  · simp only [Bf, mI_false, mJ_false] at *
    nlinarith [mul_nonneg hx.le (show 0 ≤ 1 - 2 * y by linarith),
      mul_nonneg (mul_nonneg hy.le hx.le) (sub_nonneg.2 hc)]
  · simp only [Bf, mI_true, mJ_true] at *
    nlinarith [mul_nonneg hy.le (show 0 ≤ 1 - 2 * x by linarith),
      mul_nonneg (mul_nonneg hx.le hy.le) (sub_nonneg.2 hc)]

theorem BB.good {b : ℝ} (hB : BB x y I ζ b) : ∀ t ∈ Icc 0 b, Good (ζ t) := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    exact ⟨hB.syz0.1.le, fun _ => hB.syz0.2⟩
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    exact ⟨hB.syzb.1.le, fun _ => hB.syzb.2⟩
  have := hB.inside t ⟨h0, h1⟩
  exact ⟨this.le, fun h => absurd h this.ne⟩

/-- algebra: a nonvanishing-angular-momentum argument at a syzygy -/
private lemma sj_h_alg (x y a b c d p q e f : ℝ) (hx : 0 < x) (hy : 0 < y) (hN : 0 < a ^ 2 + b ^ 2)
    (hcr : a * d - b * c = 0) (hdt : a * c + b * d < 0) (hcu : a * q - b * p = 0)
    (hZ : x * (a * q - b * p) + y * (c * f - d * e) +
      x * y * ((c - a) * (f - q) - (d - b) * (e - p)) = 0) :
    (p * d - q * c) + (a * f - b * e) = 0 := by
  obtain ⟨κ, hκ, hc, hd⟩ : ∃ κ : ℝ, κ < 0 ∧ c = κ * a ∧ d = κ * b := by
    refine ⟨(a * c + b * d) / (a ^ 2 + b ^ 2), div_neg_of_neg_of_pos hdt hN, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hN.ne']; linear_combination (-b) * hcr
    · rw [div_mul_eq_mul_div, eq_div_iff hN.ne']; linear_combination a * hcr
  obtain ⟨π, hp, hq⟩ : ∃ π : ℝ, p = π * a ∧ q = π * b := by
    refine ⟨(a * p + b * q) / (a ^ 2 + b ^ 2), ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hN.ne']; linear_combination (-b) * hcu
    · rw [div_mul_eq_mul_div, eq_div_iff hN.ne']; linear_combination a * hcu
  subst hc hd hp hq
  have hX : y * (κ + x * (κ - 1)) * (a * f - b * e) = 0 := by linear_combination hZ
  have hne : y * (κ + x * (κ - 1)) ≠ 0 := by
    have : κ + x * (κ - 1) < 0 := by nlinarith
    exact (mul_neg_of_pos_of_neg hy this).ne
  have := (mul_eq_zero.1 hX).resolve_left hne
  linear_combination this

private lemma sj_h_ne (hx : 0 < x) (hy : 0 < y) (hf : Free s)
    (hsyz : cr s.1 s.2.2.1 = 0 ∧ dt s.1 s.2.2.1 < 0) (hz : ZAM x y s)
    (htr : cr s.2.1 s.2.2.1 + cr s.1 s.2.2.2 ≠ 0) : h false s ≠ 0 := by
  intro h0
  have hcu : cr s.1 s.2.1 = 0 := by simpa [h] using h0
  apply htr
  have hN : 0 < s.1.re ^ 2 + s.1.im ^ 2 := by
    have := sj_r1 hf
    have e : ‖s.1‖ ^ 2 = s.1.re ^ 2 + s.1.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← e]; positivity
  have hZ := hz
  simp only [ZAM, sj_cr', Complex.sub_re, Complex.sub_im] at hZ hcu hsyz ⊢
  rw [sj_dt'] at hsyz
  have := sj_h_alg x y s.1.re s.1.im s.2.2.1.re s.2.2.1.im s.2.1.re s.2.1.im s.2.2.2.re
    s.2.2.2.im hx hy hN hsyz.1 hsyz.2 hcu hZ
  linear_combination this

private theorem sj_swap (hT : Traj x y I ζ) : Traj y x I (fun t => view true (ζ t)) := by
  refine ⟨hT.isOpen, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have := hasDerivAt_view (hT.deriv t ht)
    rwa [← field_swap] at this
  · intro t ht; exact (Free_view _).2 (hT.free t ht)
  · intro t ht
    have h := hT.zam t ht
    simp only [ZAM, view_true, cr, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  · intro t ht
    have h := hT.energy t ht
    simp only [EnergyBd, view_true, norm_star, ← star_sub, norm_sub_rev] at h ⊢
    convert h using 1 <;> ring


private lemma sj_start (hx : 0 < x) (hy : 0 < y) (hT : Traj x y I ζ) {b : ℝ} (hb : 0 < b)
    (hsub : Icc 0 b ⊆ I) (hgood : ∀ t ∈ Icc 0 b, Good (ζ t))
    (hsyz : cr (ζ 0).1 (ζ 0).2.2.1 = 0 ∧ dt (ζ 0).1 (ζ 0).2.2.1 < 0)
    (htr : cr (ζ 0).2.1 (ζ 0).2.2.1 + cr (ζ 0).1 (ζ 0).2.2.2 ≠ 0) : 0 < h false (ζ 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hf0 := hT.free 0 (hsub h0)
  have hθ0 := (theta_zero_of_syz hf0 hsyz hx.le hy.le false).1
  have hD := hasDerivAt_theta hx hy hT (hsub h0) (hgood 0 h0) false
  have hT1 := hD.tendsto_slope_zero_right
  have hge : 0 ≤ thetaRate x y false (ζ 0) * h false (ζ 0) := by
    refine ge_of_tendsto hT1 ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le⟩
    have := (theta_mem (hT.free t (hsub ht')) (hgood t ht') hx.le hy.le false).1
    simp only [smul_eq_mul, zero_add, hθ0, sub_zero]
    exact mul_nonneg (inv_nonneg.2 ht.1.le) this
  have hpos := thetaRate_pos hx hy hf0 false
  have hnn : 0 ≤ h false (ζ 0) := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg hpos hneg
    linarith
  exact lt_of_le_of_ne hnn (sj_h_ne hx hy hf0 hsyz (hT.zam 0 (hsub h0)) htr).symm

private lemma sj_end (hx : 0 < x) (hy : 0 < y) (hT : Traj x y I ζ) {b : ℝ} (hb : 0 < b)
    (hsub : Icc 0 b ⊆ I) (hgood : ∀ t ∈ Icc 0 b, Good (ζ t))
    (hsyz : cr (ζ b).1 (ζ b).2.2.1 = 0 ∧ dt (ζ b).1 (ζ b).2.2.1 < 0)
    (htr : cr (ζ b).2.1 (ζ b).2.2.1 + cr (ζ b).1 (ζ b).2.2.2 ≠ 0) : h false (ζ b) < 0 := by
  have h0 : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
  have hf0 := hT.free b (hsub h0)
  have hθ0 := (theta_zero_of_syz hf0 hsyz hx.le hy.le false).1
  have hD := hasDerivAt_theta hx hy hT (hsub h0) (hgood b h0) false
  have hT1 := hD.tendsto_slope_zero_left
  have hle : thetaRate x y false (ζ b) * h false (ζ b) ≤ 0 := by
    refine le_of_tendsto hT1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show -b < 0 by linarith)] with t ht
    have ht' : b + t ∈ Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := (theta_mem (hT.free _ (hsub ht')) (hgood _ ht') hx.le hy.le false).1
    simp only [smul_eq_mul, hθ0, sub_zero]
    have ht0 : t < 0 := by linarith [ht.2]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht0.le) this
  have hpos := thetaRate_pos hx hy hf0 false
  have hnn : h false (ζ b) ≤ 0 := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_pos hpos hneg
    linarith
  exact lt_of_le_of_ne hnn (sj_h_ne hx hy hf0 hsyz (hT.zam b (hsub h0)) htr)

private lemma sj_tr_view (s : HS) :
    cr (view true s).2.1 (view true s).2.2.1 + cr (view true s).1 (view true s).2.2.2 =
      cr s.2.1 s.2.2.1 + cr s.1 s.2.2.2 := by
  simp only [view_true, sj_cr', Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem h_pos_start (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {b : ℝ}
    (hB : BB x y I ζ b) (i : Bool) : 0 < h i (ζ 0) := by
  cases i
  · exact sj_start hx hy hB.traj hB.pos hB.sub hB.good hB.syz0 hB.trans0
  · have := sj_start hy hx (sj_swap hB.traj) hB.pos hB.sub (fun t ht => (Good_view _).2 (hB.good t ht))
      (by rw [cr_view true, dt_view true]; exact hB.syz0) (by rw [sj_tr_view]; exact hB.trans0)
    exact this
theorem h_neg_end (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {b : ℝ}
    (hB : BB x y I ζ b) (i : Bool) : h i (ζ b) < 0 := by
  cases i
  · exact sj_end hx hy hB.traj hB.pos hB.sub hB.good hB.syzb hB.transb
  · have := sj_end hy hx (sj_swap hB.traj) hB.pos hB.sub (fun t ht => (Good_view _).2 (hB.good t ht))
      (by rw [cr_view true, dt_view true]; exact hB.syzb) (by rw [sj_tr_view]; exact hB.transb)
    exact this

end ACS4.Short
