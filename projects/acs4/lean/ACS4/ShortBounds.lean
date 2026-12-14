import ACS4.ShortDefs
import ACS4.ShortJacobi
import ACS4.ShortReal

/-!
# ShortBounds: force, kinetic-energy, `P`-rate bounds

Lemma 3.4 (force and kinetic bounds) and Lemma 3.8 (estimates on a piece) of the paper, with the
bounds on `r̈` and `ḣ` used in (8) and Lemmas 3.12 and 3.13.  All are state-level lemmas.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {s : HS}

/-! ### helpers -/

private lemma sb_dt_eq_inner (z w : ℂ) : dt z w = inner ℝ z w := by
  simp [dt, Complex.inner, mul_comm]

private lemma sb_dt_le (z w : ℂ) : dt z w ≤ ‖z‖ * ‖w‖ := by
  rw [sb_dt_eq_inner]; exact real_inner_le_norm z w

private lemma sb_cr_le (z w : ℂ) : -cr z w ≤ ‖z‖ * ‖w‖ := by
  have h := dt_sq_add_cr_sq z w
  have h0 : 0 ≤ ‖z‖ * ‖w‖ := by positivity
  have h1 : cr z w ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by nlinarith [sq_nonneg (dt z w)]
  have := abs_le_of_sq_le_sq' h1 h0
  linarith [this.1]

private lemma sb_norm_sub_sq (a b : ℂ) : ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * dt a b := by
  rw [norm_sub_sq_real, sb_dt_eq_inner, real_inner_comm a b]; ring

private lemma sb_cr_sub_self (z w : ℂ) : cr z (w - z) = cr z w := by
  have := im_star_self z
  simp only [cr, mul_sub, Complex.sub_im] at *
  linarith

private lemma sb_alpha_nonneg {mi : ℝ} (h0 : 0 ≤ mi) : 0 ≤ alpha mi := by
  unfold alpha; positivity

private lemma sb_alpha_le {mi : ℝ} (h0 : 0 ≤ mi) : alpha mi ≤ mi := by
  unfold alpha
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma sb_mI_pos (hx : 0 < x) (hy : 0 < y) (i : Bool) : 0 < mI x y i := by
  cases i <;> simpa

private lemma sb_mJ_pos (hx : 0 < x) (hy : 0 < y) (i : Bool) : 0 < mJ x y i := by
  cases i <;> simpa

private lemma sb_sum (x y : ℝ) (i : Bool) : mI x y i + mJ x y i = x + y := by
  cases i <;> simp [add_comm]

private lemma sb_mI_le (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (i : Bool) :
    mI x y i ≤ 1 / 100 := by
  have := sb_sum x y i
  have := sb_mJ_pos hx hy i
  linarith

private lemma sb_rj (i : Bool) (s : HS) : r (!i) s = ‖(view i s).2.2.1‖ := by
  cases i <;> simp [r, view]

private lemma sb_rr (i : Bool) (s : HS) : r i s * r (!i) s = ‖s.1‖ * ‖s.2.2.1‖ := by
  cases i <;> simp [r, view, mul_comm]

private lemma sb_free (hf : Free s) (i : Bool) : Free (view i s) := by
  cases i
  · exact hf
  · exact (Free_view s).2 hf

private lemma sb_good (hg : Good s) (i : Bool) : Good (view i s) := by
  cases i
  · exact hg
  · exact (Good_view s).2 hg

private lemma sb_rpos (hf : Free s) (i : Bool) : 0 < r i s :=
  norm_pos_iff.2 (sb_free hf i).1

private lemma sb_Rpos (hf : Free s) (i : Bool) : 0 < r (!i) s := by
  rw [sb_rj]; exact norm_pos_iff.2 (sb_free hf i).2.1

private lemma sb_hcos (i : Bool) (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) :
    dt (view i s).1 (view i s).2.2.1 ≤ ‖(view i s).1‖ * ‖(view i s).2.2.1‖ / 2 := by
  rw [dt_view]
  cases i
  · exact hcos
  · simp only [view_true, norm_star]
    linarith [mul_comm ‖s.1‖ ‖s.2.2.1‖]

private lemma sb_w_im (t : HS) (m : ℝ) : (-(star t.1) * Yj m t).im = -cr t.1 t.2.2.1 := by
  simp only [cr, Yj, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma sb_theta_nn (hg : Good s) (i : Bool) :
    0 ≤ theta x y i s ∧ theta x y i s ≤ Real.pi := by
  have hg' := sb_good hg i
  have hc := cr_view i s
  refine ⟨?_, Complex.arg_le_pi _⟩
  unfold theta
  apply Complex.arg_nonneg_iff.2
  rw [sb_w_im]
  linarith [hg'.1, hg.1]

private lemma sb_P_eq (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (i : Bool) (s : HS) :
    ∃ k, 1 ≤ k ∧ P x y i s = k * h i s := by
  refine ⟨(x + y) / (mJ x y i * Bf x y i s), ?_, ?_⟩
  · obtain ⟨hB1, hB2⟩ := Bf_bounds hx hy hm i s
    have hJ := sb_mJ_pos hx hy i
    rw [le_div_iff₀ (mul_pos hJ (by linarith))]
    linarith
  · unfold P; rw [sb_sum]; ring

/-! ### the force bound -/

theorem fpert_bound (hx : 0 < x) (hy : 0 < y) (hf : Free s)
    (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) (i : Bool) :
    ‖fpert x y i s‖ ≤ 6 / 5 * mJ x y i / r (!i) s ^ 2 := by
  have hf' := sb_free hf i
  have hc := sb_hcos i hcos
  have hk := kdiff_bound (view i s).1 (view i s).2.2.1 hf'.2.1 (sub_ne_zero.2 hf'.2.2) hc
  have hmJ := sb_mJ_pos hx hy i
  unfold fpert
  rw [norm_smul, Real.norm_of_nonneg hmJ.le, sb_rj]
  have := mul_le_mul_of_nonneg_left hk hmJ.le
  exact le_trans this (le_of_eq (by ring))

theorem kinetic_bound (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (he : EnergyBd x y s) (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) (i : Bool) :
    mI x y i * ‖(view i s).2.1‖ ^ 2 ≤ 21 / 10 * (x + y) / dmin s := by
  have hf1 : 0 < ‖s.1‖ := norm_pos_iff.2 hf.1
  have hf2 : 0 < ‖s.2.2.1‖ := norm_pos_iff.2 hf.2.1
  have hD : 0 < dmin s := lt_min hf1 hf2
  have hDr : dmin s ≤ ‖s.1‖ := min_le_left _ _
  have hDR : dmin s ≤ ‖s.2.2.1‖ := min_le_right _ _
  have hρ : dmin s ≤ ‖s.2.2.1 - s.1‖ := by
    have h2 := sb_norm_sub_sq s.1 s.2.2.1
    have hd2 : dmin s ^ 2 ≤ ‖s.1‖ * ‖s.2.2.1‖ := by nlinarith
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [sq_nonneg (‖s.1‖ - ‖s.2.2.1‖)]
  have hρ0 : 0 < ‖s.2.2.1 - s.1‖ := lt_of_lt_of_le hD hρ
  have hlhs : mI x y i * ‖(view i s).2.1‖ ^ 2 ≤ x * ‖s.2.1‖ ^ 2 + y * ‖s.2.2.2‖ ^ 2 := by
    have h1 := mul_nonneg hx.le (sq_nonneg ‖s.2.1‖)
    have h2 := mul_nonneg hy.le (sq_nonneg ‖s.2.2.2‖)
    cases i <;> simp [view] <;> linarith
  have hsum : x / ‖s.1‖ + y / ‖s.2.2.1‖ + x * y / ‖s.2.2.1 - s.1‖ ≤ (x + y + x * y) / dmin s := by
    have e1 : x / ‖s.1‖ ≤ x / dmin s := div_le_div_of_nonneg_left hx.le hD hDr
    have e2 : y / ‖s.2.2.1‖ ≤ y / dmin s := div_le_div_of_nonneg_left hy.le hD hDR
    have e3 : x * y / ‖s.2.2.1 - s.1‖ ≤ x * y / dmin s :=
      div_le_div_of_nonneg_left (by positivity) hD hρ
    have : (x + y + x * y) / dmin s = x / dmin s + y / dmin s + x * y / dmin s := by ring
    rw [this]; linarith
  have hxy : x * y ≤ (x + y) ^ 2 / 2 := by nlinarith [sq_nonneg (x - y)]
  have hN4 := num_N4 (m := x + y) (by linarith) hm
  have hkey : 2 * (1 + x + y) * ((x + y + x * y) / dmin s) ≤ 21 / 10 * (x + y) / dmin s := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hD.le
    have : 2 * (1 + (x + y)) * (x + y + x * y) ≤ 2 * (1 + (x + y)) * ((x + y) + (x + y) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hE := he
  unfold EnergyBd at hE
  have hpos : 0 ≤ 2 * (1 + x + y) := by linarith
  calc mI x y i * ‖(view i s).2.1‖ ^ 2 ≤ x * ‖s.2.1‖ ^ 2 + y * ‖s.2.2.2‖ ^ 2 := hlhs
    _ ≤ 2 * (1 + x + y) * (x / ‖s.1‖ + y / ‖s.2.2.1‖ + x * y / ‖s.2.2.1 - s.1‖) := hE
    _ ≤ 2 * (1 + x + y) * ((x + y + x * y) / dmin s) := mul_le_mul_of_nonneg_left hsum hpos
    _ ≤ _ := hkey

/-! ### `h` versus `P` -/

theorem h_le_P (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (i : Bool)
    (hP : 0 ≤ P x y i s) : 0 ≤ h i s ∧ h i s ≤ P x y i s := by
  obtain ⟨k, hk, hPk⟩ := sb_P_eq hx hy hm i s
  rw [hPk] at hP ⊢
  have h0 : 0 ≤ h i s := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  exact ⟨h0, by nlinarith⟩

theorem P_ge_h (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (i : Bool)
    (hh : 0 ≤ h i s) : h i s ≤ P x y i s := by
  obtain ⟨k, hk, hPk⟩ := sb_P_eq hx hy hm i s
  rw [hPk]
  nlinarith

/-! ### `Θ̇` bounds -/

private lemma sb_Yj_ge {mi : ℝ} (hmi : 0 ≤ mi) (t : HS) (h : ‖t.1‖ ≤ ‖t.2.2.1‖) :
    ‖t.2.2.1‖ / (1 + mi) ≤ ‖Yj mi t‖ := by
  have h1 : ‖t.2.2.1‖ - ‖((alpha mi : ℝ) : ℂ) * t.1‖ ≤ ‖Yj mi t‖ := norm_sub_norm_le _ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sb_alpha_nonneg hmi)] at h1
  have h2 : alpha mi * ‖t.1‖ ≤ alpha mi * ‖t.2.2.1‖ :=
    mul_le_mul_of_nonneg_left h (sb_alpha_nonneg hmi)
  have h3 : ‖t.2.2.1‖ / (1 + mi) = ‖t.2.2.1‖ - alpha mi * ‖t.2.2.1‖ := by
    unfold alpha; field_simp; ring
  linarith

private lemma sb_thetaRate_bounds (hx : 0 < x) (hy : 0 < y) (hf : Free s) (i : Bool)
    (hact : r i s ≤ r (!i) s) :
    1 / r i s ^ 2 ≤ thetaRate x y i s ∧
      thetaRate x y i s ≤ (x + y) * (1 + mI x y i) / (mJ x y i * r i s ^ 2) := by
  have hmi := sb_mI_pos hx hy i
  have hmj := sb_mJ_pos hx hy i
  have hsum := sb_sum x y i
  have hr : 0 < r i s := sb_rpos hf i
  have hY := sb_Yj_ge hmi.le (view i s) (by rw [← sb_rj]; exact hact)
  rw [← sb_rj] at hY
  unfold thetaRate
  rw [← hsum]
  set mi := mI x y i
  set mj := mJ x y i
  set Y := ‖Yj mi (view i s)‖ with hYdef
  have hYr : r i s ≤ Y * (1 + mi) := by
    have := (div_le_iff₀ (by linarith : 0 < 1 + mi)).1 hY
    linarith
  have hYpos : 0 < Y := by
    by_contra hc
    push_neg at hc
    have : Y * (1 + mi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith
  have hT0 : 0 ≤ mi * (1 + mi + mj) / (mj * (1 + mi) ^ 2 * Y ^ 2) := by positivity
  constructor
  · linarith
  · have h2 : r i s ^ 2 ≤ (Y * (1 + mi)) ^ 2 := pow_le_pow_left₀ hr.le hYr 2
    have hT : mi * (1 + mi + mj) / (mj * (1 + mi) ^ 2 * Y ^ 2) ≤
        mi * (1 + mi + mj) / (mj * r i s ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left h2 hmj.le
      nlinarith
    have e : 1 / r i s ^ 2 + mi * (1 + mi + mj) / (mj * r i s ^ 2) =
        (mi + mj) * (1 + mi) / (mj * r i s ^ 2) := by
      field_simp
      ring
    linarith

theorem Thetadot_bounds (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (hg : Good s) (i : Bool) (hact : r i s ≤ r (!i) s) (hP : 0 ≤ P x y i s) :
    (1 - (x + y)) * h i s / r i s ^ 2 ≤
        Fd (mI x y i) (theta x y i s) * (thetaRate x y i s * h i s) ∧
      Fd (mI x y i) (theta x y i s) * (thetaRate x y i s * h i s) ≤ 2 * P x y i s / r i s ^ 2 := by
  obtain ⟨hlo, hup⟩ := sb_thetaRate_bounds hx hy hf i hact
  have hmi := sb_mI_pos hx hy i
  have hmj := sb_mJ_pos hx hy i
  have hsum := sb_sum x y i
  have hmi1 := sb_mI_le hx hy hm i
  have hr : 0 < r i s := sb_rpos hf i
  obtain ⟨hh0, -⟩ := h_le_P hx hy hm i hP
  obtain ⟨hFd1, hFd2⟩ := Fd_bounds (z := theta x y i s) hmi.le hmi1
  have hα := sb_alpha_le hmi.le
  have hα0 := sb_alpha_nonneg hmi.le
  have hr2 : 0 < r i s ^ 2 := by positivity
  have hFd0 : 0 ≤ Fd (mI x y i) (theta x y i s) := by linarith
  have htr0 : 0 ≤ thetaRate x y i s := le_trans (by positivity) hlo
  constructor
  · have hA : (1 - (x + y)) / r i s ^ 2 ≤
        Fd (mI x y i) (theta x y i s) * thetaRate x y i s := by
      have h1 : (1 - mI x y i) * (1 / r i s ^ 2) ≤
          Fd (mI x y i) (theta x y i s) * thetaRate x y i s :=
        mul_le_mul (by linarith) hlo (by positivity) hFd0
      have h2 : (1 - (x + y)) / r i s ^ 2 ≤ (1 - mI x y i) * (1 / r i s ^ 2) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith) hr2.le
      linarith
    calc (1 - (x + y)) * h i s / r i s ^ 2 = (1 - (x + y)) / r i s ^ 2 * h i s := by ring
      _ ≤ (Fd (mI x y i) (theta x y i s) * thetaRate x y i s) * h i s :=
          mul_le_mul_of_nonneg_right hA hh0
      _ = _ := by ring
  · obtain ⟨hB1, hB2⟩ := Bf_bounds hx hy hm i s
    have hBle : Bf x y i s ≤ 1 + 2 * mI x y i := by
      unfold Bf
      nlinarith [Real.cos_le_one (Fz (mI x y i) (theta x y i s))]
    have hkey : (1 + 2 * mI x y i) ≤ 2 / Bf x y i s := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    set Q := (x + y) * h i s / (mJ x y i * r i s ^ 2) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hA : Fd (mI x y i) (theta x y i s) * thetaRate x y i s ≤
        (x + y) * (1 + 2 * mI x y i) / (mJ x y i * r i s ^ 2) := by
      have h1 : Fd (mI x y i) (theta x y i s) * thetaRate x y i s ≤
          (1 + alpha (mI x y i)) * ((x + y) * (1 + mI x y i) / (mJ x y i * r i s ^ 2)) :=
        mul_le_mul hFd2 hup htr0 (by linarith)
      have h2 : (1 + alpha (mI x y i)) * ((x + y) * (1 + mI x y i) / (mJ x y i * r i s ^ 2)) =
          (x + y) * (1 + 2 * mI x y i) / (mJ x y i * r i s ^ 2) := by
        unfold alpha; field_simp; ring
      linarith
    have hP2 : 2 * P x y i s / r i s ^ 2 = Q * (2 / Bf x y i s) := by
      unfold P; rw [hsum, hQ]; field_simp
    rw [hP2]
    calc Fd (mI x y i) (theta x y i s) * (thetaRate x y i s * h i s)
        = (Fd (mI x y i) (theta x y i s) * thetaRate x y i s) * h i s := by ring
      _ ≤ ((x + y) * (1 + 2 * mI x y i) / (mJ x y i * r i s ^ 2)) * h i s :=
          mul_le_mul_of_nonneg_right hA hh0
      _ = Q * (1 + 2 * mI x y i) := by rw [hQ]; ring
      _ ≤ Q * (2 / Bf x y i s) := mul_le_mul_of_nonneg_left hkey hQ0

/-! ### `Ṗ` bounds -/

private lemma sb_T2 (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (hg : Good s) (i : Bool) (hh0 : 0 ≤ h i s)
    (hF : Fz (mI x y i) (theta x y i s) ≤ Real.pi) :
    0 ≤ h i s * mI x y i * Real.sin (Fz (mI x y i) (theta x y i s)) *
      Fd (mI x y i) (theta x y i s) * (thetaRate x y i s * h i s) / Bf x y i s ^ 2 := by
  have hmi := sb_mI_pos hx hy i
  have hmi1 := sb_mI_le hx hy hm i
  obtain ⟨hθ0, hθπ⟩ := sb_theta_nn (x := x) (y := y) hg i
  have hsin0 : 0 ≤ Real.sin (theta x y i s) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hF0 : 0 ≤ Fz (mI x y i) (theta x y i s) := by
    unfold Fz
    have := Real.arcsin_nonneg.2 (mul_nonneg (sb_alpha_nonneg hmi.le) hsin0)
    linarith
  have hsF : 0 ≤ Real.sin (Fz (mI x y i) (theta x y i s)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hF0 hF
  have hFd0 : 0 ≤ Fd (mI x y i) (theta x y i s) := by
    have := (Fd_bounds (z := theta x y i s) hmi.le hmi1).1
    have := sb_alpha_le hmi.le
    linarith
  have htr := thetaRate_pos hx hy hf i
  apply div_nonneg _ (sq_nonneg _)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh0 hmi.le) hsF) hFd0)
    (mul_nonneg htr.le hh0)

theorem Pdot_ge (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (hg : Good s) (i : Bool) (hP : 0 ≤ P x y i s)
    (hF : Fz (mI x y i) (theta x y i s) ≤ Real.pi) :
    (x + y) * cr s.1 s.2.2.1 / r (!i) s ^ 3 ≤ Pdot x y i s := by
  have hmj := sb_mJ_pos hx hy i
  have hsum := sb_sum x y i
  obtain ⟨hh0, -⟩ := h_le_P hx hy hm i hP
  obtain ⟨hB1, hB2⟩ := Bf_bounds hx hy hm i s
  have hT2 := sb_T2 hx hy hm hf hg i hh0 hF
  have hR : 0 < r (!i) s := sb_Rpos hf i
  have hc0 : cr s.1 s.2.2.1 ≤ 0 := hg.1
  have hd : hdot x y i s = -mJ x y i * cr s.1 s.2.2.1 *
      (1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 - 1 / r (!i) s ^ 3) := by
    unfold hdot; rw [cr_view, sb_rj]
  have hXlow : -(1 / r (!i) s ^ 3) ≤
      1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 - 1 / r (!i) s ^ 3 := by
    have : 0 ≤ 1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 := by positivity
    linarith
  set X := 1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 - 1 / r (!i) s ^ 3 with hX
  have hXB : -(1 / r (!i) s ^ 3) ≤ X / Bf x y i s := by
    rcases le_or_gt 0 X with hX0 | hX0
    · have : 0 ≤ X / Bf x y i s := div_nonneg hX0 (by linarith)
      have : 0 ≤ 1 / r (!i) s ^ 3 := by positivity
      linarith
    · rw [le_div_iff₀ (by linarith)]
      have : 0 ≤ 1 / r (!i) s ^ 3 := by positivity
      nlinarith
  have e : (x + y) / mJ x y i * (hdot x y i s / Bf x y i s) =
      (x + y) * (-cr s.1 s.2.2.1) * (X / Bf x y i s) := by
    rw [hd]; field_simp
  have key : (x + y) * cr s.1 s.2.2.1 / r (!i) s ^ 3 ≤
      (x + y) / mJ x y i * (hdot x y i s / Bf x y i s) := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hXB
      (mul_nonneg (by linarith : 0 ≤ x + y) (by linarith : 0 ≤ -cr s.1 s.2.2.1))
    calc (x + y) * cr s.1 s.2.2.1 / r (!i) s ^ 3
        = (x + y) * (-cr s.1 s.2.2.1) * (-(1 / r (!i) s ^ 3)) := by ring
      _ ≤ _ := this
  unfold Pdot
  rw [hsum, mul_add]
  have := mul_nonneg (div_nonneg (by linarith : 0 ≤ x + y) hmj.le) hT2
  linarith

private lemma sb_cr_lower (s : HS) (i : Bool) :
    -(r i s * r (!i) s) ≤ cr s.1 s.2.2.1 := by
  have := sb_cr_le s.1 s.2.2.1
  rw [sb_rr]; linarith

theorem Pdot_ge_inv (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (hg : Good s) (i : Bool) (hP : 0 ≤ P x y i s)
    (hF : Fz (mI x y i) (theta x y i s) ≤ Real.pi) (hact : r i s ≤ r (!i) s) :
    -(x + y) / r i s ≤ Pdot x y i s := by
  refine le_trans ?_ (Pdot_ge hx hy hm hf hg i hP hF)
  have hr := sb_rpos hf i
  have hR := sb_Rpos hf i
  have hc := sb_cr_lower s i
  rw [div_le_div_iff₀ hr (by positivity)]
  have hxy : 0 ≤ x + y := by linarith
  have h1 : -(r (!i) s ^ 3) ≤ cr s.1 s.2.2.1 * r i s := by
    have : r i s * r i s * r (!i) s ≤ r (!i) s * r (!i) s * r (!i) s := by
      have := mul_le_mul hact hact hr.le hR.le
      exact mul_le_mul_of_nonneg_right this hR.le
    nlinarith [mul_le_mul_of_nonneg_right hc hr.le]
  nlinarith [mul_le_mul_of_nonneg_left h1 hxy]

theorem Pdot_ge_Theta (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (hg : Good s) (i : Bool) (hP : 0 ≤ P x y i s)
    (hF : Fz (mI x y i) (theta x y i s) ≤ Real.pi) (hact : r i s ≤ r (!i) s) :
    -(x + y) * Fz (mI x y i) (theta x y i s) / r i s ≤ Pdot x y i s := by
  refine le_trans ?_ (Pdot_ge hx hy hm hf hg i hP hF)
  have hr := sb_rpos hf i
  have hR := sb_Rpos hf i
  have hxy : 0 ≤ x + y := by linarith
  have hφF := phi_le_F_of_act hf hg hx hy hm i hact
  have hφ0 : 0 ≤ phi s := by
    unfold phi
    apply Complex.arg_nonneg_iff.2
    have : (-(star s.1 * s.2.2.1)).im = -cr s.1 s.2.2.1 := by simp [cr]
    rw [this]; linarith [hg.1]
  have hsinφ : -cr s.1 s.2.2.1 = r i s * r (!i) s * Real.sin (phi s) := by
    rw [sb_rr, sin_phi hf]
    have : 0 < ‖s.1‖ * ‖s.2.2.1‖ := mul_pos (norm_pos_iff.2 hf.1) (norm_pos_iff.2 hf.2.1)
    rw [eq_comm, mul_comm, div_mul_cancel₀ _ this.ne']
  have hsle : Real.sin (phi s) ≤ phi s := Real.sin_le hφ0
  have hF0 : 0 ≤ Fz (mI x y i) (theta x y i s) := le_trans hφ0 hφF
  have hcF : -cr s.1 s.2.2.1 ≤ r i s * r (!i) s * Fz (mI x y i) (theta x y i s) := by
    rw [hsinφ]
    have : Real.sin (phi s) ≤ Fz (mI x y i) (theta x y i s) := le_trans hsle hφF
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [div_le_div_iff₀ hr (by positivity)]
  set F := Fz (mI x y i) (theta x y i s)
  have hrR2 : r i s * r i s ≤ r (!i) s * r (!i) s := mul_le_mul hact hact hr.le hR.le
  have h1 : -(r (!i) s ^ 3 * F) ≤ cr s.1 s.2.2.1 * r i s := by
    have h2 : r i s * (r i s * r (!i) s * F) ≤ r i s * r i s * r (!i) s * F := by nlinarith
    have h3 : r i s * r i s * r (!i) s * F ≤ r (!i) s * r (!i) s * r (!i) s * F := by
      have := mul_le_mul_of_nonneg_right hrR2 hR.le
      exact mul_le_mul_of_nonneg_right this hF0
    nlinarith [mul_le_mul_of_nonneg_left hcF hr.le]
  nlinarith [mul_le_mul_of_nonneg_left h1 hxy]

/-! ### radial acceleration -/

private lemma sb_dtf (hx : 0 < x) (hy : 0 < y) (hf : Free s)
    (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) (i : Bool) (hact : r i s ≤ r (!i) s) :
    dt (view i s).1 (fpert x y i s) / r i s ≤ 6 / 5 * mJ x y i / r i s ^ 2 := by
  have hr := sb_rpos hf i
  have hR := sb_Rpos hf i
  have hfb := fpert_bound hx hy hf hcos i
  have h1 : dt (view i s).1 (fpert x y i s) ≤ r i s * ‖fpert x y i s‖ := sb_dt_le _ _
  have hmj := sb_mJ_pos hx hy i
  have h2 : 6 / 5 * mJ x y i / r (!i) s ^ 2 ≤ 6 / 5 * mJ x y i / r i s ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hr.le hact 2)
  rw [div_le_iff₀ hr]
  have : r i s * ‖fpert x y i s‖ ≤ r i s * (6 / 5 * mJ x y i / r i s ^ 2) :=
    mul_le_mul_of_nonneg_left (le_trans hfb h2) hr.le
  have e : r i s * (6 / 5 * mJ x y i / r i s ^ 2) = 6 / 5 * mJ x y i / r i s ^ 2 * r i s := by ring
  linarith

theorem rddot_small (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (hg : Good s) (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) (i : Bool)
    (hact : r i s ≤ r (!i) s) (hP0 : 0 ≤ P x y i s) (hP : P x y i s ≤ Real.sqrt (r i s) / 2) :
    rddot x y i s ≤ -1 / (2 * r i s ^ 2) := by
  have hr := sb_rpos hf i
  have hmi := sb_mI_pos hx hy i
  have hmj := sb_mJ_pos hx hy i
  have hsum := sb_sum x y i
  obtain ⟨hh0, hhP⟩ := h_le_P hx hy hm i hP0
  have hdf := sb_dtf hx hy hf hcos i hact
  have hsq : (Real.sqrt (r i s) / 2) ^ 2 = r i s / 4 := by
    rw [div_pow, Real.sq_sqrt hr.le]; norm_num
  have hh2 : h i s ^ 2 ≤ r i s / 4 := by
    have h1 : h i s ≤ Real.sqrt (r i s) / 2 := le_trans hhP hP
    have := pow_le_pow_left₀ hh0 h1 2
    linarith
  have hA : h i s ^ 2 / r i s ^ 3 ≤ 1 / (4 * r i s ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh2 (sq_nonneg (r i s))]
  have hfin : (1 / 4 - (1 + mI x y i) + 6 / 5 * mJ x y i) / r i s ^ 2 ≤ (-1 / 2) / r i s ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold rddot
  have e1 : 1 / (4 * r i s ^ 2) - (1 + mI x y i) / r i s ^ 2 + 6 / 5 * mJ x y i / r i s ^ 2 =
      (1 / 4 - (1 + mI x y i) + 6 / 5 * mJ x y i) / r i s ^ 2 := by
    field_simp
  have e2 : (-1 / 2) / r i s ^ 2 = -1 / (2 * r i s ^ 2) := by
    field_simp
  linarith

theorem rddot_impulse (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hf : Free s)
    (hg : Good s) (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) (i : Bool)
    (hact : r i s ≤ r (!i) s) (hh : 0 ≤ h i s) :
    rddot x y i s ≤
      ‖(view i s).2.1‖ * h i s / r i s ^ 2 - (1 - 6 / 5 * (x + y)) / r i s ^ 2 := by
  have hr := sb_rpos hf i
  have hmi := sb_mI_pos hx hy i
  have hmj := sb_mJ_pos hx hy i
  have hsum := sb_sum x y i
  have hdf := sb_dtf hx hy hf hcos i hact
  have hhle : h i s ≤ r i s * ‖(view i s).2.1‖ := by
    have := sb_cr_le (view i s).1 (view i s).2.1
    unfold h; exact this
  have hA : h i s ^ 2 / r i s ^ 3 ≤ ‖(view i s).2.1‖ * h i s / r i s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hhle (mul_nonneg hh (sq_nonneg (r i s)))
    nlinarith
  have hfin : (-(1 + mI x y i) + 6 / 5 * mJ x y i) / r i s ^ 2 ≤
      -(1 - 6 / 5 * (x + y)) / r i s ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold rddot
  have e1 : (-(1 + mI x y i) + 6 / 5 * mJ x y i) / r i s ^ 2 =
      -(1 + mI x y i) / r i s ^ 2 + 6 / 5 * mJ x y i / r i s ^ 2 := by ring
  have e2 : -(1 - 6 / 5 * (x + y)) / r i s ^ 2 =
      - ((1 - 6 / 5 * (x + y)) / r i s ^ 2) := by ring
  have e3 : -(1 + mI x y i) / r i s ^ 2 = -((1 + mI x y i) / r i s ^ 2) := by ring
  linarith

/-! ### `ḣ` bound -/

private lemma sb_hdot_core {r ρ R C mj : ℝ} (hmj : 0 < mj) (hr : 0 < r) (hρ : 0 < ρ)
    (hρR : ρ < R) (hrR : r ≤ R) (h34 : 3 * R ^ 2 ≤ 4 * ρ ^ 2) (hC : C ≤ r * ρ) (hC0 : 0 ≤ C) :
    mj * C * (1 / ρ ^ 3 - 1 / R ^ 3) ≤ 11 / 20 * mj / r := by
  have hR : 0 < R := lt_trans hρ hρR
  have hq2 : (R / ρ) ^ 2 ≤ 4 / 3 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  have hq := num_N9 hq2 (by positivity)
  have hR3 : R ^ 3 ≤ (1 + 11 / 20) * ρ ^ 3 := by
    rw [div_pow] at hq
    have h3 : 0 < ρ ^ 3 := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ h3] at hq
    linarith
  have hρ3 : ρ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hρ.le hρR.le 3
  have hX : 1 / ρ ^ 3 - 1 / R ^ 3 = (R ^ 3 - ρ ^ 3) / (ρ ^ 3 * R ^ 3) := by
    field_simp
  have hX0 : 0 ≤ 1 / ρ ^ 3 - 1 / R ^ 3 := by
    rw [hX]; exact div_nonneg (by linarith) (by positivity)
  have h1 : mj * C * (1 / ρ ^ 3 - 1 / R ^ 3) ≤ mj * (r * ρ) * (1 / ρ ^ 3 - 1 / R ^ 3) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hmj.le) hX0
  have h2 : mj * (r * ρ) * (1 / ρ ^ 3 - 1 / R ^ 3) ≤ 11 / 20 * mj * r * ρ / R ^ 3 := by
    rw [hX, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ mj * (r * ρ) * R ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left (show R ^ 3 - ρ ^ 3 ≤ 11 / 20 * ρ ^ 3 by linarith) h4
    nlinarith
  have h3 : 11 / 20 * mj * r * ρ / R ^ 3 ≤ 11 / 20 * mj / r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    have hrr : r * r ≤ R * R := mul_le_mul hrR hrR hr.le hR.le
    have hrρ : r * r * ρ ≤ R * R * R := by
      have := mul_le_mul hrr hρR.le hρ.le (by positivity)
      exact this
    have h5 : 0 ≤ 11 / 20 * mj := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrρ h5]
  linarith

theorem hdot_pos_bound (hx : 0 < x) (hy : 0 < y) (hf : Free s) (hg : Good s)
    (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) (i : Bool) (hpos : 0 < hdot x y i s) :
    hdot x y i s ≤ 11 / 20 * mJ x y i / r i s := by
  have hmj := sb_mJ_pos hx hy i
  have hf' := sb_free hf i
  have hc := sb_hcos i hcos
  have hr := sb_rpos hf i
  have hc0 : cr s.1 s.2.2.1 ≤ 0 := hg.1
  have hru : r i s = ‖(view i s).1‖ := rfl
  have hcrv : cr (view i s).1 (view i s).2.2.1 = cr s.1 s.2.2.1 := cr_view i s
  have hρ0 : 0 < ‖(view i s).2.2.1 - (view i s).1‖ := norm_pos_iff.2 (sub_ne_zero.2 hf'.2.2)
  have hd : hdot x y i s = mJ x y i * (-cr (view i s).1 (view i s).2.2.1) *
      (1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 - 1 / ‖(view i s).2.2.1‖ ^ 3) := by
    unfold hdot; ring
  have hCρ : -cr (view i s).1 (view i s).2.2.1 ≤ ‖(view i s).1‖ * ‖(view i s).2.2.1 - (view i s).1‖ := by
    have := sb_cr_le (view i s).1 ((view i s).2.2.1 - (view i s).1)
    rwa [sb_cr_sub_self] at this
  have hC0 : 0 ≤ -cr (view i s).1 (view i s).2.2.1 := by linarith
  have hρ2 := sb_norm_sub_sq (view i s).1 (view i s).2.2.1
  have hX : 0 < 1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 - 1 / ‖(view i s).2.2.1‖ ^ 3 := by
    by_contra hneg
    push_neg at hneg
    rw [hd] at hpos
    have : mJ x y i * (-cr (view i s).1 (view i s).2.2.1) *
        (1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 - 1 / ‖(view i s).2.2.1‖ ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hmj.le hC0) hneg
    linarith
  have hρR : ‖(view i s).2.2.1 - (view i s).1‖ < ‖(view i s).2.2.1‖ := by
    by_contra hneg
    push_neg at hneg
    have h3 : 1 / ‖(view i s).2.2.1‖ ^ 3 ≥ 1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 :=
      one_div_le_one_div_of_le (pow_pos (norm_pos_iff.2 hf'.2.1) 3) (pow_le_pow_left₀ (norm_nonneg _) hneg 3)
    linarith
  have hrU' : ‖(view i s).1‖ ≤ ‖(view i s).2.2.1‖ := by
    have : ‖(view i s).1‖ ^ 2 < 2 * dt (view i s).1 (view i s).2.2.1 := by
      have h4 : ‖(view i s).2.2.1 - (view i s).1‖ ^ 2 < ‖(view i s).2.2.1‖ ^ 2 :=
        pow_lt_pow_left₀ hρR (norm_nonneg _) (by norm_num)
      nlinarith
    by_contra hcon
    push_neg at hcon
    nlinarith
  have h34 : 3 * ‖(view i s).2.2.1‖ ^ 2 ≤ 4 * ‖(view i s).2.2.1 - (view i s).1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(view i s).1‖ - ‖(view i s).2.2.1‖ / 2)]
  rw [hd, hru]
  exact sb_hdot_core hmj hr hρ0 hρR hrU' h34 hCρ hC0

end ACS4.Short
