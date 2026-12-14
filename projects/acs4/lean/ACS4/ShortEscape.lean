import ACS4.ShortDefs
import ACS4.ShortTwoBranch
import ACS4.ShortBounds
import ACS4.ShortCalc
import ACS4.ShortReal

/-!
# ShortEscape: escape and total torque

Lemma 3.14 and the conclusion of the proof of Theorem 1.1: with `V² > 2.27` the incoming label
has `P > 1/2` at the end of the window.  The main statement is `escape_torque`.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS}

/-! ## Generic calculus helpers -/

private theorem esc_dt_eq_inner (z w : ℂ) : dt z w = inner ℝ z w := by
  simp [dt, Complex.inner, mul_comm]

private theorem esc_dt_comm (a b : ℂ) : dt a b = dt b a := by
  rw [esc_dt_eq_inner, esc_dt_eq_inner, real_inner_comm]

private theorem esc_abs_dt_le (a b : ℂ) : |dt a b| ≤ ‖a‖ * ‖b‖ := by
  rw [esc_dt_eq_inner]; exact abs_real_inner_le_norm a b

private theorem esc_cr_le (z w : ℂ) : -cr z w ≤ ‖z‖ * ‖w‖ := by
  have h := dt_sq_add_cr_sq z w
  have h0 : 0 ≤ ‖z‖ * ‖w‖ := by positivity
  have h1 : cr z w ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by nlinarith [sq_nonneg (dt z w)]
  have := abs_le_of_sq_le_sq' h1 h0
  linarith [this.1]

private theorem esc_mono {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b) ?_ ?_ ?_
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact hp t ⟨ht.1.le, ht.2.le⟩

private theorem esc_anti {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Icc a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have := esc_mono (f := fun t => -f t) (f' := fun t => -f' t) (a := a) (b := b)
    (fun t ht => (hd t ht).neg) (fun t ht => by linarith [hp t ht])
  intro s hs t ht hst
  have h2 : -f s ≤ -f t := this hs ht hst
  linarith

private theorem esc_ftc {g : ℝ → ℝ} {U : Set ℝ} {L : ℝ} (hU : IsOpen U) (hL : Icc 0 L ⊆ U)
    (hg : ContinuousOn g U) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, g τ) (g t) t := by
  have hint : IntervalIntegrable g MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    refine hg.mono ?_
    rw [uIcc_of_le ht.1]
    exact fun τ hτ => hL ⟨hτ.1, hτ.2.trans ht.2⟩
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hg.stronglyMeasurableAtFilter hU t (hL ht))
    ((hg.continuousAt (hU.mem_nhds (hL ht))))

private theorem esc_swap (hT : Traj x y I ζ) : Traj y x I (fun t => view true (ζ t)) := by
  refine ⟨hT.isOpen, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have := hasDerivAt_view (hT.deriv t ht)
    rwa [← field_swap] at this
  · intro t ht; exact (Free_view _).2 (hT.free t ht)
  · intro t ht
    have h := hT.zam t ht
    simp only [ZAM, view_true, cr, star_star, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  · intro t ht
    have h := hT.energy t ht
    simp only [EnergyBd, view_true, norm_star, ← star_sub, norm_sub_rev] at h ⊢
    convert h using 1 <;> ring

private theorem esc_view_traj (hT : Traj x y I ζ) (i : Bool) :
    Traj (mI x y i) (mJ x y i) I (fun t => view i (ζ t)) := by
  cases i
  · exact hT
  · exact esc_swap hT

private theorem esc_mI_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : 0 ≤ mI x y i := by
  cases i <;> simp [hx, hy]

private theorem esc_mJ_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : 0 ≤ mJ x y i :=
  esc_mI_nonneg hx hy _

private theorem esc_rj (i : Bool) (s : HS) : r (!i) s = ‖(view i s).2.2.1‖ := by
  cases i <;> simp [r, view]

private theorem esc_rr (i : Bool) (s : HS) : r i s * r (!i) s = ‖s.1‖ * ‖s.2.2.1‖ := by
  cases i <;> simp [r, view, mul_comm]

private theorem esc_r_pos {s : HS} (hf : Free s) (i : Bool) : 0 < r i s := by
  cases i
  · exact norm_pos_iff.2 hf.1
  · simp only [r_true]; exact norm_pos_iff.2 hf.2.1

private theorem esc_Dmax_eq (i : Bool) (s : HS) : Dmax s = max (r i s) (r (!i) s) := by
  cases i
  · simp [Dmax, r, view]
  · simp [Dmax, r, view, max_comm]

private theorem esc_dmin_eq' (i : Bool) (s : HS) : dmin s = min (r i s) (r (!i) s) := by
  cases i
  · simp [dmin, r, view]
  · simp [dmin, r, view, min_comm]

private theorem esc_dmin_le (t : ℝ) (i : Bool) : dmin (ζ t) ≤ r i (ζ t) := by
  have := sb_dmin_le (rads ζ) i t
  rwa [dminF_rads] at this

private theorem esc_dmin_eq {i : Bool} {t : ℝ} (h : Act (rads ζ) i t) :
    dmin (ζ t) = r i (ζ t) := by
  have := sb_dmin_eq h
  rwa [dminF_rads] at this

private theorem esc_cos_cond {s : HS} (hf : Free s) (hg : Good s) (hx : 0 < x) (hy : 0 < y)
    (hm : x + y ≤ 1 / 100) (hT : Theta x y s ≤ 2 * Real.pi / 3) :
    dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2 := by
  obtain ⟨i, hact⟩ : ∃ i, r i s ≤ r (!i) s := by
    rcases le_total (r false s) (r true s) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have h1 := phi_le_F_of_act hf hg hx hy hm i hact
  have h2 := Theta_eq_of_act hf hg hx hy hm i hact
  have hφ : phi s ≤ 2 * Real.pi / 3 := by rw [← h2] at h1; linarith
  have h0 := (theta_mem hf hg hx.le hy.le i)
  have hφ0 : 0 ≤ phi s := h0.1.trans h0.2.1
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hcos : -1 / 2 ≤ Real.cos (phi s) := by
    rw [← hc23]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφ
  rw [cos_phi hf] at hcos
  have hpos : 0 < ‖s.1‖ * ‖s.2.2.1‖ := mul_pos (norm_pos_iff.2 hf.1) (norm_pos_iff.2 hf.2.1)
  rw [le_div_iff₀ hpos] at hcos
  linarith

private theorem esc_hcos (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    dt (ζ t).1 (ζ t).2.2.1 ≤ ‖(ζ t).1‖ * ‖(ζ t).2.2.1‖ / 2 :=
  esc_cos_cond (hW.traj.free t (hW.sub ht)) (hW.good t ht) hx hy hm (hW.angle t ht)

/-- `Eint` is a primitive of `‖f‖`, monotone and nonnegative on `[0,L]`. -/
private theorem esc_Eint_deriv (hT : Traj x y I ζ) {L : ℝ} (hsub : Icc 0 L ⊆ I) (i : Bool) :
    ∀ t ∈ Icc 0 L, HasDerivAt (Eint x y i ζ) ‖fpert x y i (ζ t)‖ t := fun t ht =>
  esc_ftc hT.isOpen hsub (fun τ hτ => (continuousAt_fpert_norm hT hτ i).continuousWithinAt) ht

private theorem esc_Eint_mono (hT : Traj x y I ζ) {L : ℝ} (hsub : Icc 0 L ⊆ I) (i : Bool) :
    MonotoneOn (Eint x y i ζ) (Icc 0 L) :=
  esc_mono (esc_Eint_deriv hT hsub i) (fun _ _ => norm_nonneg _)

private theorem esc_Eint_zero (i : Bool) : Eint x y i ζ 0 = 0 := by simp [Eint]

private theorem esc_Eint_nonneg (hT : Traj x y I ζ) {L : ℝ} (hL : 0 ≤ L) (hsub : Icc 0 L ⊆ I)
    (i : Bool) : ∀ t ∈ Icc 0 L, 0 ≤ Eint x y i ζ t := fun t ht => by
  have := esc_Eint_mono hT hsub i ⟨le_rfl, hL⟩ ht ht.1
  rwa [esc_Eint_zero] at this



/-! ## Derivative of `Z²` and of the escape functional -/

private theorem esc_hasDerivAt_Zsq_false {w : ℝ → HS} {t : ℝ}
    (hd : HasDerivAt w (field x y (w t)) t) (hf : Free (w t)) :
    HasDerivAt (fun τ => Zsq x y false (w τ)) (2 * dt (w t).2.1 (fpert x y false (w t))) t := by
  obtain ⟨h1, h2, -, -⟩ := hs_comp hd
  have hr := hasDerivAt_r_false hd hf
  have hu : ‖(w t).1‖ ≠ 0 := norm_ne_zero_iff.2 hf.1
  have hn := h2.norm_sq
  have hin := (hasDerivAt_r_false hd hf).inv (by simpa [r] using hu)
  have H := hn.add (((hin.const_mul (2 * (1 + x))).const_sub (2 * (1 + x))))
  have e : (fun τ => Zsq x y false (w τ)) =
      fun τ => ‖(w τ).2.1‖ ^ 2 + (2 * (1 + x) - 2 * (1 + x) * (r false (w τ))⁻¹) := by
    funext τ; simp only [Zsq, view_false, mI_false, r_false]; ring
  rw [e]
  convert H using 1
  have hk : dt (w t).2.1 (field x y (w t)).2.1 =
      -(1 + x) * (‖(w t).1‖ ^ 3)⁻¹ * dt (w t).1 (w t).2.1 + dt (w t).2.1 (fpert x y false (w t)) := by
    rw [field_snd1, dt_add_right, dt_smul_right, K, dt_smul_right, esc_dt_comm (w t).2.1 (w t).1]
    ring
  have hin2 : inner ℝ (w t).2.1 (field x y (w t)).2.1 = dt (w t).2.1 (field x y (w t)).2.1 :=
    (esc_dt_eq_inner _ _).symm
  simp only [rdot, view_false, r_false]
  rw [hin2, hk]
  field_simp
  ring

private theorem esc_Phi_deriv {σ : ℝ} (hd : HasDerivAt ζ (field x y (ζ σ)) σ) (hf : Free (ζ σ))
    (t : ℝ) :
    HasDerivAt (fun τ => ‖(ζ τ).1‖ ^ 2 + 2 * (t - τ) * dt (ζ τ).1 (ζ τ).2.1 +
        (t - τ) ^ 2 * (Zsq x y false (ζ τ) - 2 * (1 + x)))
      (2 * (t - σ) * ((1 + x) / ‖(ζ σ).1‖ + dt (ζ σ).1 (fpert x y false (ζ σ))) +
        2 * (t - σ) ^ 2 * dt (ζ σ).2.1 (fpert x y false (ζ σ))) σ := by
  obtain ⟨h1, h2, -, -⟩ := hs_comp hd
  have hN : HasDerivAt (fun τ => dt (ζ τ).1 (ζ τ).1)
      (dt (field x y (ζ σ)).1 (ζ σ).1 + dt (ζ σ).1 (field x y (ζ σ)).1) σ := by
    have := hasDerivAt_dot' h1 h1
    exact this
  have hD : HasDerivAt (fun τ => dt (ζ τ).1 (ζ τ).2.1)
      (dt (field x y (ζ σ)).1 (ζ σ).2.1 + dt (ζ σ).1 (field x y (ζ σ)).2.1) σ := by
    have := hasDerivAt_dot' h1 h2
    exact this
  have hZ := esc_hasDerivAt_Zsq_false hd hf
  have ht : HasDerivAt (fun τ => t - τ) (-1) σ := by
    simpa using (hasDerivAt_id σ).const_sub t
  have H := (hN.add ((ht.const_mul 2).mul hD)).add ((ht.pow 2).mul (hZ.sub_const (2 * (1 + x))))
  have e : (fun τ => ‖(ζ τ).1‖ ^ 2 + 2 * (t - τ) * dt (ζ τ).1 (ζ τ).2.1 +
        (t - τ) ^ 2 * (Zsq x y false (ζ τ) - 2 * (1 + x))) =
      fun τ => dt (ζ τ).1 (ζ τ).1 + 2 * (t - τ) * dt (ζ τ).1 (ζ τ).2.1 +
        (t - τ) ^ 2 * (Zsq x y false (ζ τ) - 2 * (1 + x)) := by
    funext τ
    rw [show dt (ζ τ).1 (ζ τ).1 = ‖(ζ τ).1‖ ^ 2 from re_star_self _]
  rw [e]
  convert H using 1
  have hu : (ζ σ).1 ≠ 0 := hf.1
  have e1 : dt (field x y (ζ σ)).1 (ζ σ).1 = dt (ζ σ).1 (ζ σ).2.1 := esc_dt_comm _ _
  have e2 : dt (ζ σ).1 (field x y (ζ σ)).1 = dt (ζ σ).1 (ζ σ).2.1 := rfl
  have e3 : dt (field x y (ζ σ)).1 (ζ σ).2.1 = ‖(ζ σ).2.1‖ ^ 2 := re_star_self _
  have e4 := dt_field x y (ζ σ) hu
  have e5 : Zsq x y false (ζ σ) = ‖(ζ σ).2.1‖ ^ 2 + 2 * (1 + x) * (1 - 1 / ‖(ζ σ).1‖) := by
    simp [Zsq]
  rw [e1, e2, e3, e4, e5]
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring


private theorem esc_abs_rdot_le {s : HS} (hf : Free s) (i : Bool) :
    |rdot i s| ≤ ‖(view i s).2.1‖ := by
  have hp := esc_r_pos hf i
  have e : r i s = ‖(view i s).1‖ := rfl
  unfold rdot
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc |dt (view i s).1 (view i s).2.1| ≤ ‖(view i s).1‖ * ‖(view i s).2.1‖ := esc_abs_dt_le _ _
    _ = ‖(view i s).2.1‖ * r i s := by rw [e]; ring

private theorem esc_lin_num {x V e t : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hV : 227 / 100 < V ^ 2)
    (hV0 : 0 < V) (he0 : 0 ≤ e) (he : e ≤ V / 25) (ht : 0 ≤ t) :
    t ^ 2 / 25 ≤ 1 + t ^ 2 * (V ^ 2 - 2 * (1 + x)) - 2 * t * e * (1 + (V + e) * t) := by
  have n14b := num_N14b (m := x) hx
  have n14a := num_N14a (z := V * t) (by positivity)
  have h1 : 2 * t * e ≤ 2 / 25 * (V * t) := by nlinarith
  have h2 : e * (V + e) ≤ (V / 25) * (26 * V / 25) :=
    mul_le_mul he (by linarith) (by linarith) (by positivity)
  have h2' : 2 * t * e * ((V + e) * t) ≤ 2 * (1 / 25) * (26 / 25) * (V * t) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
  set q : ℝ := 2 * (1 + x) / (227 / 100) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : (227 / 100) * q = 2 * (1 + x) := by rw [hq]; field_simp
  have h3 : t ^ 2 * (2 * (1 + x)) ≤ (V * t) ^ 2 * q := by
    rw [← hq1]
    have : (227 / 100) * t ^ 2 ≤ (V * t) ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith [mul_le_mul_of_nonneg_right this hq0]
  have h4 : (V * t) ^ 2 / 50 ≥ t ^ 2 / 25 := by nlinarith [sq_nonneg t]
  have hz : 2 * t * e * (1 + (V + e) * t) = 2 * t * e + 2 * t * e * ((V + e) * t) := by ring
  rw [hz]
  have h5 : t ^ 2 * (V ^ 2 - 2 * (1 + x)) = (V * t) ^ 2 - t ^ 2 * (2 * (1 + x)) := by ring
  rw [h5]
  have hz2 := mul_le_mul_of_nonneg_left n14b (sq_nonneg (V * t))
  nlinarith [sq_nonneg (V * t)]

private theorem esc_linear_core (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hT : Traj x y I ζ) {L : ℝ} (hL : 0 ≤ L) (hsub : Icc 0 L ⊆ I)
    (hr0 : r false (ζ 0) = 1) (hrd0 : rdot false (ζ 0) = 0)
    (hV : 227 / 100 < h false (ζ 0) ^ 2)
    (hE : Eint x y false ζ L ≤ 1 / 25 * h false (ζ 0))
    (hZ : ∀ t ∈ Icc 0 L, ‖(ζ t).2.1‖ ≤ Real.sqrt (Zsq x y false (ζ t)) ∧
        |Real.sqrt (Zsq x y false (ζ t)) - h false (ζ 0)| ≤ Eint x y false ζ t) :
    ∀ t ∈ Icc 0 L, t / 5 ≤ r false (ζ t) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  set V := h false (ζ 0) with hVdef
  set e := Eint x y false ζ L with hedef
  have hEn := esc_Eint_nonneg hT hL hsub false
  have he0 : 0 ≤ e := hEn L ⟨hL, le_rfl⟩
  have hV0 : 0 < V := by
    have h0 : 0 ≤ V := by linarith
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hV; norm_num at hV
  have hEmono := esc_Eint_mono hT hsub false
  have hEle : ∀ σ ∈ Icc 0 L, Eint x y false ζ σ ≤ e := fun σ hσ => hEmono hσ ⟨hL, le_rfl⟩ hσ.2
  have hvbd : ∀ σ ∈ Icc 0 L, ‖(ζ σ).2.1‖ ≤ V + e := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := hZ σ hσ
    have := (abs_le.1 h2).2
    linarith [hEle σ hσ]
  have hrub : ∀ σ ∈ Icc 0 L, r false (ζ σ) ≤ 1 + (V + e) * σ := by
    have hA : AntitoneOn (fun σ => r false (ζ σ) - (V + e) * σ) (Icc 0 L) := by
      refine esc_anti (f' := fun σ => rdot false (ζ σ) - (V + e)) ?_ ?_
      · intro σ hσ
        have h1 := hasDerivAt_r_false (hT.deriv σ (hsub hσ)) (hT.free σ (hsub hσ))
        have h2 : HasDerivAt (fun τ : ℝ => (V + e) * τ) (V + e) σ := by
          simpa using (hasDerivAt_id σ).const_mul (V + e)
        exact h1.sub h2
      · intro σ hσ
        have := esc_abs_rdot_le (hT.free σ (hsub hσ)) false
        have h3 := hvbd σ hσ
        simp only [view_false] at this
        linarith [(abs_le.1 this).2]
    intro σ hσ
    have := hA h0L hσ hσ.1
    simp only [mul_zero, sub_zero] at this
    linarith [hr0]
  have hr0' : ‖(ζ 0).1‖ = 1 := hr0
  have hZ0 : Zsq x y false (ζ 0) = V ^ 2 := by
    obtain ⟨-, h2⟩ := hZ 0 h0L
    rw [esc_Eint_zero] at h2
    have h3 : Real.sqrt (Zsq x y false (ζ 0)) = V := by
      have := abs_nonpos_iff.1 h2
      linarith
    have h4 : Zsq x y false (ζ 0) = ‖(ζ 0).2.1‖ ^ 2 := by
      simp [Zsq, hr0']
    have h5 : 0 ≤ Zsq x y false (ζ 0) := by rw [h4]; positivity
    rw [← h3, Real.sq_sqrt h5]
  have hD0 : dt (ζ 0).1 (ζ 0).2.1 = 0 := by
    have : rdot false (ζ 0) = dt (ζ 0).1 (ζ 0).2.1 / r false (ζ 0) := rfl
    rw [hrd0, hr0, div_one] at this
    exact this.symm
  intro t ht
  have hsubt : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc le_rfl ht.2
  set K : ℝ := 2 * t * (1 + (V + e) * t) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ V + e := by linarith
    have ht0 := ht.1
    rw [hK]; positivity
  set Φ : ℝ → ℝ := fun τ => ‖(ζ τ).1‖ ^ 2 + 2 * (t - τ) * dt (ζ τ).1 (ζ τ).2.1 +
        (t - τ) ^ 2 * (Zsq x y false (ζ τ) - 2 * (1 + x)) with hΦ
  have hΨ : MonotoneOn (fun τ => Φ τ + K * Eint x y false ζ τ) (Icc 0 t) := by
    refine esc_mono (f' := fun σ => (2 * (t - σ) * ((1 + x) / ‖(ζ σ).1‖ +
        dt (ζ σ).1 (fpert x y false (ζ σ))) +
        2 * (t - σ) ^ 2 * dt (ζ σ).2.1 (fpert x y false (ζ σ))) + K * ‖fpert x y false (ζ σ)‖)
      ?_ ?_
    · intro σ hσ
      have hσL := hsubt hσ
      exact (esc_Phi_deriv (hT.deriv σ (hsub hσL)) (hT.free σ (hsub hσL)) t).add
        ((esc_Eint_deriv hT hsub false σ hσL).const_mul K)
    · intro σ hσ
      have hσL := hsubt hσ
      have hf := hT.free σ (hsub hσL)
      set a := t - σ with ha
      have ha0 : 0 ≤ a := by rw [ha]; linarith [hσ.2]
      have hat : a ≤ t := by rw [ha]; linarith [hσ.1]
      set F := ‖fpert x y false (ζ σ)‖ with hF
      have hF0 : 0 ≤ F := norm_nonneg _
      set ru := ‖(ζ σ).1‖ with hru
      have hru0 : 0 < ru := norm_pos_iff.2 hf.1
      have hru1 : ru ≤ 1 + (V + e) * σ := hrub σ hσL
      set nv := ‖(ζ σ).2.1‖ with hnv
      have hnv1 : nv ≤ V + e := hvbd σ hσL
      have c1 := (abs_le.1 (esc_abs_dt_le (ζ σ).1 (fpert x y false (ζ σ)))).1
      have c2 := (abs_le.1 (esc_abs_dt_le (ζ σ).2.1 (fpert x y false (ζ σ)))).1
      have hx1 : 0 ≤ (1 + x) / ru := by positivity
      have hb := mul_le_mul_of_nonneg_left c1 ha0
      have hc := mul_le_mul_of_nonneg_left c2 (sq_nonneg a)
      have k1 : a * ru ≤ a * (1 + (V + e) * σ) := mul_le_mul_of_nonneg_left hru1 ha0
      have k2 : a ^ 2 * nv ≤ a ^ 2 * (V + e) := mul_le_mul_of_nonneg_left hnv1 (sq_nonneg a)
      have k3 : a * (1 + (V + e) * σ) + a ^ 2 * (V + e) = a * (1 + (V + e) * t) := by
        rw [ha]; ring
      have k4 : a * (1 + (V + e) * t) ≤ t * (1 + (V + e) * t) :=
        mul_le_mul_of_nonneg_right hat (by have := ht.1; have : 0 ≤ V + e := by linarith
                                           positivity)
      have k5 : 0 ≤ F * (t * (1 + (V + e) * t) - a * ru - a ^ 2 * nv) :=
        mul_nonneg hF0 (by linarith)
      have k6 : 0 ≤ a * ((1 + x) / ru) := mul_nonneg ha0 hx1
      simp only [hK]
      nlinarith [k5, k6, hb, hc]
  have hmon := hΨ ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only [hΦ, esc_Eint_zero, mul_zero, add_zero, sub_self, zero_pow two_ne_zero, zero_mul,
    zero_add, hZ0, hD0, hr0', sub_zero] at hmon
  have hEt : Eint x y false ζ t ≤ e := hEle t ht
  have hnum := esc_lin_num hx.le (by linarith) hV hV0 he0 (by linarith) ht.1
  have hsq : t ^ 2 / 25 ≤ ‖(ζ t).1‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hEt hK0
    simp only [hK] at this ⊢
    nlinarith
  have hr : 0 ≤ ‖(ζ t).1‖ := norm_nonneg _
  show t / 5 ≤ ‖(ζ t).1‖
  nlinarith


private theorem esc_mI_pos (hx : 0 < x) (hy : 0 < y) (i : Bool) : 0 < mI x y i := by
  cases i <;> simpa

private theorem esc_mJ_pos (hx : 0 < x) (hy : 0 < y) (i : Bool) : 0 < mJ x y i :=
  esc_mI_pos hx hy _

private theorem esc_sum (x y : ℝ) (i : Bool) : mI x y i + mJ x y i = x + y := by
  cases i <;> simp [mI, mJ, add_comm]

private theorem esc_start (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    r i0 (ζ 0) = 1 ∧ rdot i0 (ζ 0) = 0 := by
  have hact0 : Act (rads ζ) i0 0 := sb_act_of_out hi0
  refine ⟨?_, hW.out0 i0 hi0⟩
  rw [← esc_dmin_eq hact0]; exact hW.d0


/-! ## The slow bound (pointwise) -/

private theorem esc_norm_sub_sq (a b : ℂ) : ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * dt a b := by
  rw [norm_sub_sq_real, esc_dt_eq_inner, real_inner_comm a b]; ring

private theorem esc_slow_alg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q ≤ 1 / 100)
    {u du U dU : ℂ} (hu : u ≠ 0) (hU : U ≠ 0) (hUu : U - u ≠ 0)
    (hE : p * ‖du‖ ^ 2 + q * ‖dU‖ ^ 2 ≤
      2 * (1 + p + q) * (p / ‖u‖ + q / ‖U‖ + p * q / ‖U - u‖))
    (hcos : dt u U ≤ ‖u‖ * ‖U‖ / 2) (hr : 1 ≤ ‖u‖)
    (hZ : 2 * (1 + p) + 2 * q ≤ ‖du‖ ^ 2 + 2 * (1 + p) * (1 - 1 / ‖u‖)) :
    ‖dU‖ ^ 2 ≤ 4 / ‖U‖ := by
  have hr0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hR0 : 0 < ‖U‖ := norm_pos_iff.2 hU
  have hρ0 : 0 < ‖U - u‖ := norm_pos_iff.2 hUu
  have e := esc_norm_sub_sq u U
  have hρ : ‖U‖ / 2 ≤ ‖U - u‖ := by
    by_contra hh
    rw [not_le] at hh
    nlinarith [mul_self_lt_mul_self hρ0.le hh, sq_nonneg (‖u‖ - ‖U‖ / 2)]
  set w : ℝ := 1 / ‖u‖ with hw
  set S : ℝ := 1 / ‖U‖ with hS
  set T : ℝ := 1 / ‖U - u‖ with hT
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by rw [hw, div_le_one hr0]; exact hr
  have hS0 : 0 < S := by positivity
  have hT0 : 0 < T := by positivity
  have hTS : T ≤ 2 * S := by
    rw [hT, hS, div_le_iff₀ hρ0]
    have : 1 / ‖U‖ * ‖U - u‖ ≥ 1 / ‖U‖ * (‖U‖ / 2) := mul_le_mul_of_nonneg_left hρ (by positivity)
    have h2 : 1 / ‖U‖ * (‖U‖ / 2) = 1 / 2 := by field_simp
    nlinarith
  have hE' : p * ‖du‖ ^ 2 + q * ‖dU‖ ^ 2 ≤ 2 * (1 + p + q) * (p * w + q * S + p * q * T) := by
    have e1 : p / ‖u‖ = p * w := by rw [hw]; ring
    have e2 : q / ‖U‖ = q * S := by rw [hS]; ring
    have e3 : p * q / ‖U - u‖ = p * q * T := by rw [hT]; ring
    rw [e1, e2, e3] at hE; exact hE
  set A := ‖du‖ ^ 2 with hA
  set B := ‖dU‖ ^ 2 with hB
  have hA' : 2 * (1 + p) + 2 * q ≤ A + 2 * (1 + p) * (1 - w) := hZ
  have hpA : p * (2 * (1 + p) + 2 * q) ≤ p * (A + 2 * (1 + p) * (1 - w)) :=
    mul_le_mul_of_nonneg_left hA' hp.le
  have hqB : q * B ≤ 2 * (1 + p + q) * (q * S) + 2 * (1 + p + q) * (p * q * T) := by
    have h1 : 0 ≤ p * q * (1 - w) := mul_nonneg (mul_nonneg hp.le hq.le) (by linarith)
    nlinarith [hE', hpA, h1]
  have hB' : B ≤ 2 * (1 + p + q) * S + 2 * (1 + p + q) * (p * T) := by
    have : q * B ≤ q * (2 * (1 + p + q) * S + 2 * (1 + p + q) * (p * T)) := by nlinarith
    exact le_of_mul_le_mul_left this hq
  have hN := num_N15 (m := p + q) (by linarith) hpq
  have h3 : 2 * (1 + p + q) * (p * T) ≤ 2 * (1 + p + q) * (p * (2 * S)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTS hp.le) (by linarith)
  have hfin : B ≤ 4 * S := by
    have h4 : 2 * (1 + p + q) * S + 2 * (1 + p + q) * (p * (2 * S)) =
        2 * (1 + p + q) * (1 + 2 * p) * S := by ring
    have h5 : 2 * (1 + p + q) * (1 + 2 * p) ≤ 4 := by
      nlinarith [mul_nonneg hp.le hq.le]
    nlinarith [mul_le_mul_of_nonneg_right h5 hS0.le]
  calc B ≤ 4 * S := hfin
    _ = 4 / ‖U‖ := by rw [hS]; ring

private theorem esc_free_view {s : HS} (hf : Free s) (i : Bool) : Free (view i s) := by
  cases i
  · exact hf
  · exact (Free_view s).2 hf

private theorem esc_energy_view (he : EnergyBd x y s) (i : Bool) :
    mI x y i * ‖(view i s).2.1‖ ^ 2 + mJ x y i * ‖(view i s).2.2.2‖ ^ 2 ≤
      2 * (1 + x + y) * (mI x y i / ‖(view i s).1‖ + mJ x y i / ‖(view i s).2.2.1‖ +
        mI x y i * mJ x y i / ‖(view i s).2.2.1 - (view i s).1‖) := by
  cases i
  · exact he
  · simp only [EnergyBd, view_true, norm_star, ← star_sub, norm_sub_rev, mI_true, mJ_true] at he ⊢
    convert he using 1 <;> ring

private theorem esc_hcos_view (i : Bool) (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) :
    dt (view i s).1 (view i s).2.2.1 ≤ ‖(view i s).1‖ * ‖(view i s).2.2.1‖ / 2 := by
  rw [dt_view]
  cases i
  · exact hcos
  · simp only [view_true, norm_star]
    linarith [mul_comm ‖s.1‖ ‖s.2.2.1‖]

private theorem esc_view_not (i : Bool) (s : HS) :
    ‖(view (!i) s).2.1‖ = ‖(view i s).2.2.2‖ := by
  cases i <;> simp [view]

private theorem esc_slow_pt (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (i : Bool) {s : HS}
    (hf : Free s) (he : EnergyBd x y s) (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2)
    (hr1 : 1 ≤ r i s) (hZ : 2 * (1 + mI x y i) + 2 * mJ x y i ≤ Zsq x y i s) :
    |rdot (!i) s| ≤ 2 / Real.sqrt (r (!i) s) := by
  have hf' := esc_free_view hf i
  have hmI := esc_mI_pos hx hy i
  have hmJ := esc_mJ_pos hx hy i
  have hsum := esc_sum x y i
  have hE0 := esc_energy_view he i
  rw [show 1 + x + y = 1 + mI x y i + mJ x y i by linarith] at hE0
  have halg := esc_slow_alg hmI hmJ (by linarith) hf'.1 hf'.2.1 (sub_ne_zero.2 hf'.2.2)
    hE0 (esc_hcos_view i hcos) hr1 hZ
  have hRpos : 0 < r (!i) s := by
    rw [esc_rj]; exact norm_pos_iff.2 hf'.2.1
  have hb := esc_abs_rdot_le hf (!i)
  rw [esc_view_not] at hb
  have hRn : r (!i) s = ‖(view i s).2.2.1‖ := esc_rj i s
  rw [← hRn] at halg
  have hsq : Real.sqrt (r (!i) s) ^ 2 = r (!i) s := Real.sq_sqrt hRpos.le
  have hsp : 0 < Real.sqrt (r (!i) s) := Real.sqrt_pos.2 hRpos
  rw [le_div_iff₀ hsp]
  have h1 : (|rdot (!i) s| * Real.sqrt (r (!i) s)) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow, hsq]
    have : |rdot (!i) s| ^ 2 ≤ ‖(view i s).2.2.2‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : ‖(view i s).2.2.2‖ ^ 2 * r (!i) s ≤ 4 := by
      have := mul_le_mul_of_nonneg_right halg hRpos.le
      rwa [div_mul_cancel₀ _ hRpos.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_right this hRpos.le]
  exact abs_le_of_sq_le_sq' h1 (by norm_num) |>.2


private theorem esc_V_pos {L : ℝ} (hW : Window x y I ζ L) (i0 : Bool)
    (hV : 227 / 100 < h i0 (ζ 0) ^ 2) (hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0)) :
    0 < h i0 (ζ 0) := by
  have hEn := esc_Eint_nonneg hW.traj hW.L_pos.le hW.sub i0 L ⟨hW.L_pos.le, le_rfl⟩
  have h0 : 0 ≤ h i0 (ζ 0) := by linarith
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h] at hV; norm_num at hV

private theorem esc_Zlow {L : ℝ} (hW : Window x y I ζ L) (hx : 0 < x) (hy : 0 < y)
    (hm : x + y ≤ 1 / 100) {i0 : Bool}
    (hV : 227 / 100 < h i0 (ζ 0) ^ 2) (hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t) :
    ∀ t ∈ Icc 0 L, 2 * (1 + (x + y)) + 1 / 50 < Zsq x y i0 (ζ t) := by
  intro t ht
  have hV0 := esc_V_pos hW i0 hV hE
  have hEle : Eint x y i0 ζ t ≤ Eint x y i0 ζ L :=
    esc_Eint_mono hW.traj hW.sub i0 ht ⟨hW.L_pos.le, le_rfl⟩ ht.2
  have h1 := (abs_le.1 (hZ t ht).2).1
  have h2 : 24 / 25 * h i0 (ζ 0) ≤ Real.sqrt (Zsq x y i0 (ζ t)) := by linarith
  have h3 : (24 / 25 * h i0 (ζ 0)) ^ 2 ≤ Zsq x y i0 (ζ t) := by
    have hZpos : 0 < Zsq x y i0 (ζ t) :=
      Real.sqrt_pos.1 (lt_of_lt_of_le (by positivity) h2)
    exact (Real.le_sqrt (by positivity) hZpos.le).1 h2
  have := num_N13 (m := x + y) hm
  nlinarith [this]

/-! Notation: `j0 = !i0`, `R t = r j0 (ζ t)`, `R0 = R 0` -/

/-- Lemma 3.14, first bound: `t / 5 ≤ r_{i0}(t)`. -/
theorem linear_growth (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0)
    (hV : 227 / 100 < h i0 (ζ 0) ^ 2)
    (hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t) :
    ∀ t ∈ Icc 0 L, t / 5 ≤ r i0 (ζ t) := by
  obtain ⟨hr0, hrd0⟩ := esc_start hW hi0
  have hm' : mI x y i0 + mJ x y i0 ≤ 1 / 100 := by rw [esc_sum]; exact hm
  exact esc_linear_core (x := mI x y i0) (y := mJ x y i0) (ζ := fun t => view i0 (ζ t))
    (esc_mI_pos hx hy i0) (esc_mJ_pos hx hy i0) hm' (esc_view_traj hW.traj i0) hW.L_pos.le
    hW.sub hr0 hrd0 hV hE hZ

/-- Lemma 3.14, second bound: `|ṙ_{j0}| ≤ 2/√R`. -/
theorem slow_other (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0)
    (hV : 227 / 100 < h i0 (ζ 0) ^ 2)
    (hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t) :
    ∀ t ∈ Icc 0 L, |rdot (!i0) (ζ t)| ≤ 2 / Real.sqrt (r (!i0) (ζ t)) := by
  intro t ht
  have hZl := esc_Zlow hW hx hy hm hV hE hZ t ht
  have hsum := esc_sum x y i0
  refine esc_slow_pt hx hy hm i0 (hW.traj.free t (hW.sub ht)) (hW.traj.energy t (hW.sub ht))
    (esc_hcos hx hy hm hW ht) ?_ (by linarith)
  have := esc_dmin_le (ζ := ζ) t i0
  linarith [hW.dge t ht]

/-- growth of `R`: `R√R ≤ R0√R0 + 3t` and `R0 ≤ R + 2t`. -/
theorem R_growth (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0)
    (hV : 227 / 100 < h i0 (ζ 0) ^ 2)
    (hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t) :
    ∀ t ∈ Icc 0 L,
      r (!i0) (ζ t) * Real.sqrt (r (!i0) (ζ t)) ≤
          r (!i0) (ζ 0) * Real.sqrt (r (!i0) (ζ 0)) + 3 * t ∧
        r (!i0) (ζ 0) ≤ r (!i0) (ζ t) + 2 * t := by
  have hslow := slow_other hx hy hm hW hi0 hV hE hZ
  have hR1 : ∀ t ∈ Icc 0 L, 1 ≤ r (!i0) (ζ t) := fun t ht => by
    have := esc_dmin_le (ζ := ζ) t (!i0)
    linarith [hW.dge t ht]
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hW.L_pos.le⟩
  have hder : ∀ t ∈ Icc 0 L, HasDerivAt (fun τ => r (!i0) (ζ τ)) (rdot (!i0) (ζ t)) t :=
    fun t ht => hasDerivAt_r hW.traj (hW.sub ht) (!i0)
  have hbd : ∀ t ∈ Icc 0 L, |rdot (!i0) (ζ t)| * Real.sqrt (r (!i0) (ζ t)) ≤ 2 := by
    intro t ht
    have hp : 0 < Real.sqrt (r (!i0) (ζ t)) := Real.sqrt_pos.2 (by linarith [hR1 t ht])
    have := hslow t ht
    rw [le_div_iff₀ hp] at this
    exact this
  have hA : AntitoneOn (fun σ => r (!i0) (ζ σ) * Real.sqrt (r (!i0) (ζ σ)) - 3 * σ) (Icc 0 L) := by
    refine esc_anti (f' := fun σ => 3 / 2 * rdot (!i0) (ζ σ) * Real.sqrt (r (!i0) (ζ σ)) - 3) ?_ ?_
    · intro σ hσ
      have hRpos : r (!i0) (ζ σ) ≠ 0 := by linarith [hR1 σ hσ]
      have h1 := (hder σ hσ).mul ((hder σ hσ).sqrt hRpos)
      have h2 : HasDerivAt (fun τ : ℝ => 3 * τ) 3 σ := by
        simpa using (hasDerivAt_id σ).const_mul 3
      have := h1.sub h2
      convert this using 1
      have hp : 0 < Real.sqrt (r (!i0) (ζ σ)) := Real.sqrt_pos.2 (by linarith [hR1 σ hσ])
      have hsq := Real.sq_sqrt (show 0 ≤ r (!i0) (ζ σ) by linarith [hR1 σ hσ])
      field_simp
      linear_combination (rdot (!i0) (ζ σ)) * hsq
    · intro σ hσ
      have h1 := hbd σ hσ
      have h2 : rdot (!i0) (ζ σ) * Real.sqrt (r (!i0) (ζ σ)) ≤ 2 := by
        have := le_abs_self (rdot (!i0) (ζ σ))
        have hp : 0 < Real.sqrt (r (!i0) (ζ σ)) := Real.sqrt_pos.2 (by linarith [hR1 σ hσ])
        nlinarith
      nlinarith
  have hM : MonotoneOn (fun σ => r (!i0) (ζ σ) + 2 * σ) (Icc 0 L) := by
    refine esc_mono (f' := fun σ => rdot (!i0) (ζ σ) + 2) ?_ ?_
    · intro σ hσ
      have h2 : HasDerivAt (fun τ : ℝ => 2 * τ) 2 σ := by
        simpa using (hasDerivAt_id σ).const_mul 2
      exact (hder σ hσ).add h2
    · intro σ hσ
      have h1 := hbd σ hσ
      have hp : 1 ≤ Real.sqrt (r (!i0) (ζ σ)) := by
        rw [Real.one_le_sqrt]; exact hR1 σ hσ
      have := neg_abs_le (rdot (!i0) (ζ σ))
      nlinarith [abs_nonneg (rdot (!i0) (ζ σ))]
  intro t ht
  constructor
  · have := hA h0L ht ht.1
    simp only [mul_zero, sub_zero] at this
    linarith
  · have := hM h0L ht ht.1
    simp only [mul_zero, add_zero] at this
    linarith

/-- `D` lower bound: `R0 · (1 + 10 t / R0) ≤ 61 · D(t)`. -/
theorem D_lower (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0)
    (hV : 227 / 100 < h i0 (ζ 0) ^ 2)
    (hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t) :
    ∀ t ∈ Icc 0 L,
      r (!i0) (ζ 0) * (1 + 10 * t / r (!i0) (ζ 0)) ≤ 61 * Dmax (ζ t) := by
  intro t ht
  have hlin := linear_growth hx hy hm hW hi0 hV hE hZ t ht
  have hgr := (R_growth hx hy hm hW hi0 hV hE hZ t ht).2
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hW.L_pos.le⟩
  have hR0 : 1 ≤ r (!i0) (ζ 0) := by
    have := esc_dmin_le (ζ := ζ) 0 (!i0)
    linarith [hW.dge 0 h0L]
  have e : r (!i0) (ζ 0) * (1 + 10 * t / r (!i0) (ζ 0)) = r (!i0) (ζ 0) + 10 * t := by
    field_simp
  rw [e, esc_Dmax_eq i0]
  have h1 := le_max_left (r i0 (ζ t)) (r (!i0) (ζ t))
  have h2 := le_max_right (r i0 (ζ t)) (r (!i0) (ζ t))
  linarith


/-! ## The torque integral -/

private structure EscH (x y : ℝ) (I : Set ℝ) (ζ : ℝ → HS) (L : ℝ) (i0 : Bool) : Prop where
  hx : 0 < x
  hy : 0 < y
  hm : x + y ≤ 1 / 100
  hW : Window x y I ζ L
  hi0 : Out (rads ζ) (rdots ζ) i0 0
  hV : 227 / 100 < h i0 (ζ 0) ^ 2
  hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0)
  hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
    |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t

/-- `w = s^{1/3}` with `s = 1 + 10 t / R0`. -/
private noncomputable def escw (R0 t : ℝ) : ℝ := ((R0 + 10 * t) / R0) ^ ((1 : ℝ) / 3)

private theorem escw_pos {R0 t : ℝ} (h0 : 0 < R0) (hq : 0 < R0 + 10 * t) : 0 < escw R0 t :=
  Real.rpow_pos_of_pos (div_pos hq h0) _

private theorem escw_cube {R0 t : ℝ} (h0 : 0 < R0) (hq : 0 < R0 + 10 * t) :
    escw R0 t ^ 3 = (R0 + 10 * t) / R0 := by
  unfold escw
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hq h0).le]
  norm_num

private theorem escw_deriv {R0 t : ℝ} (h0 : 0 < R0) (hq : 0 < R0 + 10 * t) :
    HasDerivAt (escw R0) ((10 / R0) * (1 / 3) * ((R0 + 10 * t) / R0) ^ ((1 : ℝ) / 3 - 1)) t := by
  have hf : HasDerivAt (fun τ : ℝ => (R0 + 10 * τ) / R0) (10 / R0) t := by
    have := (((hasDerivAt_id t).const_mul 10).const_add R0).div_const R0
    simpa using this
  exact hf.rpow_const (Or.inl (div_pos hq h0).ne')

private theorem escw_inv_sq {R0 t : ℝ} (h0 : 0 < R0) (hq : 0 < R0 + 10 * t) :
    ((R0 + 10 * t) / R0) ^ ((1 : ℝ) / 3 - 1) * escw R0 t ^ 2 = 1 := by
  have hf : 0 < (R0 + 10 * t) / R0 := div_pos hq h0
  unfold escw
  rw [← Real.rpow_natCast, ← Real.rpow_mul hf.le, ← Real.rpow_add hf]
  norm_num

private theorem esc_R_le (H : EscH x y I ζ L i0) {t : ℝ} (ht : t ∈ Icc 0 L) :
    r (!i0) (ζ t) ≤ r (!i0) (ζ 0) * escw (r (!i0) (ζ 0)) t ^ 2 := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, H.hW.L_pos.le⟩
  have hgr := (R_growth H.hx H.hy H.hm H.hW H.hi0 H.hV H.hE H.hZ t ht).1
  have hR0 : 1 ≤ r (!i0) (ζ 0) := by
    have := esc_dmin_le (ζ := ζ) 0 (!i0)
    linarith [H.hW.dge 0 h0L]
  have hR : 1 ≤ r (!i0) (ζ t) := by
    have := esc_dmin_le (ζ := ζ) t (!i0)
    linarith [H.hW.dge t ht]
  set R0 := r (!i0) (ζ 0) with hR0def
  set R := r (!i0) (ζ t) with hRdef
  have hq : 0 < R0 + 10 * t := by linarith [ht.1]
  have hw := escw_pos (by linarith : 0 < R0) hq
  have hw3 := escw_cube (by linarith : 0 < R0) hq
  set w := escw R0 t with hwdef
  have hs0 : 1 ≤ Real.sqrt R0 := by rw [Real.one_le_sqrt]; exact hR0
  have hsR : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
  have hq0 : Real.sqrt R0 ^ 2 = R0 := Real.sq_sqrt (by linarith)
  have hq1 : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
  have hcube : Real.sqrt R ^ 3 ≤ (Real.sqrt R0 * w) ^ 3 := by
    have e1 : Real.sqrt R ^ 3 = R * Real.sqrt R := by
      calc Real.sqrt R ^ 3 = Real.sqrt R ^ 2 * Real.sqrt R := by ring
        _ = R * Real.sqrt R := by rw [hq1]
    have e2 : (Real.sqrt R0 * w) ^ 3 = Real.sqrt R0 * (R0 + 10 * t) := by
      rw [mul_pow, hw3]
      have : Real.sqrt R0 ^ 3 = Real.sqrt R0 * R0 := by
        calc Real.sqrt R0 ^ 3 = Real.sqrt R0 * Real.sqrt R0 ^ 2 := by ring
          _ = Real.sqrt R0 * R0 := by rw [hq0]
      rw [this]
      field_simp
    rw [e1, e2]
    nlinarith [ht.1]
  have hle : Real.sqrt R ≤ Real.sqrt R0 * w :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
  have := pow_le_pow_left₀ hsR hle 2
  rw [hq1, mul_pow, hq0] at this
  exact this

private theorem esc_rate_A (H : EscH x y I ζ L i0) {t : ℝ} (ht : t ∈ Icc 0 L) :
    dmin (ζ t) / Dmax (ζ t) ^ 2 ≤ 61 / (r (!i0) (ζ 0) + 10 * t) := by
  have hD := D_lower H.hx H.hy H.hm H.hW H.hi0 H.hV H.hE H.hZ t ht
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, H.hW.L_pos.le⟩
  have hR0 : 1 ≤ r (!i0) (ζ 0) := by
    have := esc_dmin_le (ζ := ζ) 0 (!i0)
    linarith [H.hW.dge 0 h0L]
  have e : r (!i0) (ζ 0) * (1 + 10 * t / r (!i0) (ζ 0)) = r (!i0) (ζ 0) + 10 * t := by
    field_simp
  rw [e] at hD
  have hd1 : 1 ≤ dmin (ζ t) := H.hW.dge t ht
  have hdD : dmin (ζ t) ≤ Dmax (ζ t) := (min_le_left _ _).trans (le_max_left _ _)
  have hDpos : 0 < Dmax (ζ t) := by linarith
  have hq : 0 < r (!i0) (ζ 0) + 10 * t := by linarith [ht.1]
  rw [div_le_div_iff₀ (by positivity) hq]
  nlinarith [mul_le_mul_of_nonneg_right hdD hDpos.le, mul_pos hDpos hDpos]

private theorem esc_rate_B (H : EscH x y I ζ L i0) {t : ℝ} (ht : t ∈ Icc 0 L) :
    dmin (ζ t) / Dmax (ζ t) ^ 2 ≤ 61 ^ 2 / (r (!i0) (ζ 0) * escw (r (!i0) (ζ 0)) t ^ 4) := by
  have hD := D_lower H.hx H.hy H.hm H.hW H.hi0 H.hV H.hE H.hZ t ht
  have hRle := esc_R_le H ht
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, H.hW.L_pos.le⟩
  have hR0 : 1 ≤ r (!i0) (ζ 0) := by
    have := esc_dmin_le (ζ := ζ) 0 (!i0)
    linarith [H.hW.dge 0 h0L]
  set R0 := r (!i0) (ζ 0) with hR0def
  have hq : 0 < R0 + 10 * t := by linarith [ht.1]
  have hw := escw_pos (by linarith : 0 < R0) hq
  have hw3 := escw_cube (by linarith : 0 < R0) hq
  set w := escw R0 t with hwdef
  have e : R0 * (1 + 10 * t / R0) = R0 + 10 * t := by field_simp
  rw [e] at hD
  have hq3 : R0 * w ^ 3 = R0 + 10 * t := by rw [hw3]; field_simp
  have hD' : R0 * w ^ 3 ≤ 61 * Dmax (ζ t) := by rw [hq3]; exact hD
  have hd1 : 1 ≤ dmin (ζ t) := H.hW.dge t ht
  have hdR : dmin (ζ t) ≤ r (!i0) (ζ t) := esc_dmin_le t (!i0)
  have hDpos : 0 < Dmax (ζ t) := by
    have hdD : dmin (ζ t) ≤ Dmax (ζ t) := (min_le_left _ _).trans (le_max_left _ _)
    linarith
  have hR0p : 0 < R0 := by linarith
  have hnum : dmin (ζ t) ≤ R0 * w ^ 2 := hdR.trans hRle
  have hden : (R0 * w ^ 3 / 61) ^ 2 ≤ Dmax (ζ t) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by norm_num)]; linarith
  calc dmin (ζ t) / Dmax (ζ t) ^ 2 ≤ (R0 * w ^ 2) / (R0 * w ^ 3 / 61) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 61 ^ 2 / (R0 * w ^ 4) := by field_simp

private theorem esc_Pdot_lower (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {s : HS}
    (hf : Free s) (hg : Good s) (i : Bool) (hact : r i s ≤ r (!i) s) (hP : 0 ≤ P x y i s)
    (hTh : Theta x y s ≤ 2 * Real.pi / 3) :
    -(x + y) * (dmin s / Dmax s ^ 2) ≤ Pdot x y i s := by
  have hF : Fz (mI x y i) (theta x y i s) ≤ Real.pi := by
    rw [← Theta_eq_of_act hf hg hx hy hm i hact]
    linarith [Real.pi_pos]
  have h := Pdot_ge hx hy hm hf hg i hP hF
  have hRp : 0 < r (!i) s := by
    rw [esc_rj]; exact norm_pos_iff.2 (esc_free_view hf i).2.1
  have hcr : -(r i s * r (!i) s) ≤ cr s.1 s.2.2.1 := by
    rw [esc_rr]; linarith [esc_cr_le s.1 s.2.2.1]
  rw [esc_dmin_eq' i s, esc_Dmax_eq i s, min_eq_left hact, max_eq_right hact]
  refine le_trans ?_ h
  have hxy : 0 ≤ x + y := by linarith
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcr hxy) (pow_pos hRp 3).le
  refine le_trans (le_of_eq ?_) this
  field_simp

private theorem esc_P_barrier (H : EscH x y I ζ L i0) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hcL : c ≤ L) {Λ lam : ℝ → ℝ} (hΛ : ∀ t ∈ Icc a c, HasDerivAt Λ (lam t) t)
    (hlamc : ContinuousOn lam (Icc a c))
    (hlam : ∀ t ∈ Ico a c, lam t ≤ -(x + y) * (dmin (ζ t) / Dmax (ζ t) ^ 2))
    (hinit : ∀ i, Out (rads ζ) (rdots ζ) i a → Λ a ≤ P x y i (ζ a)) :
    (∀ t ∈ Icc a c, ∀ i, Out (rads ζ) (rdots ζ) i t → Λ t ≤ P x y i (ζ t)) ∧
    (∀ t ∈ Ioc a c, ∀ i, Inc (rads ζ) (rdots ζ) i t → Λ t ≤ P x y i (ζ t)) := by
  have hx := H.hx
  have hy := H.hy
  have hm := H.hm
  have hW := H.hW
  have hmem : ∀ t ∈ Icc a c, t ∈ Icc 0 L := fun t ht => ⟨ha.trans ht.1, ht.2.trans hcL⟩
  refine two_branch (ρ := rads ζ) (ρ' := rdots ζ) (g := fun i t => P x y i (ζ t))
    (g' := fun i t => Pdot x y i (ζ t)) (Λ := Λ) (lam := lam) hac ?_ ?_ hΛ ?_ ?_ ?_ hinit
  · intro i t ht
    exact hasDerivAt_r hW.traj (hW.sub (hmem t ht)) i
  · intro i t ht
    exact hasDerivAt_P hx hy hm hW.traj (hW.sub (hmem t ht)) (hW.good t (hmem t ht)) i
  · intro i
    refine ContinuousOn.sub ?_ hlamc
    intro t ht
    exact (continuousAt_Pdot hx hy hm hW.traj (hW.sub (hmem t ht)) (hW.good t (hmem t ht))
      i).continuousWithinAt
  · intro t ht i hi
    have htI : t ∈ Icc 0 L := hmem t ⟨ht.1, ht.2.le⟩
    have htL : t ∈ Ico 0 L := ⟨htI.1, lt_of_lt_of_le ht.2 hcL⟩
    have hact : Act (rads ζ) i t := sb_act_of_out hi
    have hP := hW.Ppos t htL i hact
    refine (hlam t ht).trans ?_
    exact esc_Pdot_lower hx hy hm (hW.traj.free t (hW.sub htI)) (hW.good t htI) i hact hP.le
      (hW.angle t htI)
  · intro t ht i hi hle
    have htI : t ∈ Icc 0 L := hmem t ⟨ht.1.le, ht.2⟩
    exact P_tie_rule hx hy hm (hW.traj.free t (hW.sub htI)) (hW.good t htI)
      (hW.traj.zam t (hW.sub htI)) i hi hle

private theorem esc_init (H : EscH x y I ζ L i0) :
    ∀ i, Out (rads ζ) (rdots ζ) i 0 → h i0 (ζ 0) ≤ P x y i (ζ 0) := by
  intro i hi
  have hV0 := esc_V_pos H.hW i0 H.hV H.hE
  have hP0 := P_ge_h H.hx H.hy H.hm i0 (s := ζ 0) hV0.le
  rcases sb_bool i i0 with h | h
  · subst h; exact hP0
  · subst h
    have hi0 := H.hi0
    simp only [Out, rads, rdots, Bool.not_not] at hi hi0
    have htie : r i0 (ζ 0) = r (!i0) (ζ 0) ∧ rdot (!i0) (ζ 0) ≤ rdot i0 (ζ 0) := by
      rcases hi with h1 | ⟨h1, h2⟩
      · rcases hi0 with h3 | ⟨h3, h4⟩
        · linarith
        · linarith
      · exact ⟨h1.symm, h2⟩
    have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, H.hW.L_pos.le⟩
    have := P_tie_rule H.hx H.hy H.hm (H.hW.traj.free 0 (H.hW.sub h0L)) (H.hW.good 0 h0L)
      (H.hW.traj.zam 0 (H.hW.sub h0L)) (!i0) (by rw [Bool.not_not]; exact htie.1.symm)
      (by rw [Bool.not_not]; exact htie.2)
    rw [Bool.not_not] at this
    exact hP0.trans this

private noncomputable def escL1 (V m R0 t : ℝ) : ℝ :=
  V - 61 / 10 * m * (Real.log (R0 + 10 * t) - Real.log R0)

private noncomputable def escl1 (m R0 t : ℝ) : ℝ := -(61 * m) / (R0 + 10 * t)

private noncomputable def escL2 (C m R0 a t : ℝ) : ℝ :=
  C + 3 * 61 ^ 2 / 10 * m * ((escw R0 t)⁻¹ - (escw R0 a)⁻¹)

private noncomputable def escl2 (m R0 t : ℝ) : ℝ := -(61 ^ 2 * m) / (R0 * escw R0 t ^ 4)

private theorem esc_R0_ge (H : EscH x y I ζ L i0) : 1 ≤ r (!i0) (ζ 0) := by
  have := esc_dmin_le (ζ := ζ) 0 (!i0)
  linarith [H.hW.dge 0 ⟨le_rfl, H.hW.L_pos.le⟩]

private theorem esc_phase1 (H : EscH x y I ζ L i0) {c : ℝ} (hc0 : 0 ≤ c) (hcL : c ≤ L) :
    (∀ t ∈ Icc 0 c, ∀ i, Out (rads ζ) (rdots ζ) i t →
      escL1 (h i0 (ζ 0)) (x + y) (r (!i0) (ζ 0)) t ≤ P x y i (ζ t)) ∧
    (∀ t ∈ Ioc 0 c, ∀ i, Inc (rads ζ) (rdots ζ) i t →
      escL1 (h i0 (ζ 0)) (x + y) (r (!i0) (ζ 0)) t ≤ P x y i (ζ t)) := by
  have hR0 := esc_R0_ge H
  set R0 := r (!i0) (ζ 0) with hR0def
  have hq : ∀ t ∈ Icc 0 c, 0 < R0 + 10 * t := fun t ht => by linarith [ht.1]
  refine esc_P_barrier H (le_refl 0) hc0 hcL (Λ := escL1 (h i0 (ζ 0)) (x + y) R0)
    (lam := escl1 (x + y) R0) ?_ ?_ ?_ ?_
  · intro t ht
    have hf : HasDerivAt (fun τ : ℝ => R0 + 10 * τ) 10 t := by
      simpa using ((hasDerivAt_id t).const_mul 10).const_add R0
    have hl := hf.log (hq t ht).ne'
    have := ((hl.sub_const (Real.log R0)).const_mul (61 / 10 * (x + y))).const_sub (h i0 (ζ 0))
    unfold escL1 escl1
    convert this using 1
    field_simp
  · unfold escl1
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (fun t ht => (hq t ht).ne')
  · intro t ht
    have hrA := esc_rate_A H ⟨ht.1, ht.2.le.trans hcL⟩
    unfold escl1
    have hxy : 0 ≤ x + y := by have := H.hx; have := H.hy; linarith
    have hq' := hq t ⟨ht.1, ht.2.le⟩
    have : -(61 * (x + y)) / (R0 + 10 * t) = -(x + y) * (61 / (R0 + 10 * t)) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hrA hxy]
  · intro i hi
    have := esc_init H i hi
    unfold escL1
    simpa using this

private theorem esc_phase2 (H : EscH x y I ζ L i0) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hcL : c ≤ L) {C : ℝ} (hinit : ∀ i, Out (rads ζ) (rdots ζ) i a → C ≤ P x y i (ζ a)) :
    (∀ t ∈ Icc a c, ∀ i, Out (rads ζ) (rdots ζ) i t →
      escL2 C (x + y) (r (!i0) (ζ 0)) a t ≤ P x y i (ζ t)) ∧
    (∀ t ∈ Ioc a c, ∀ i, Inc (rads ζ) (rdots ζ) i t →
      escL2 C (x + y) (r (!i0) (ζ 0)) a t ≤ P x y i (ζ t)) := by
  have hR0 := esc_R0_ge H
  set R0 := r (!i0) (ζ 0) with hR0def
  have hq : ∀ t ∈ Icc a c, 0 < R0 + 10 * t := fun t ht => by linarith [ha.trans ht.1]
  have hw : ∀ t ∈ Icc a c, 0 < escw R0 t := fun t ht => escw_pos (by linarith) (hq t ht)
  refine esc_P_barrier H ha hac hcL (Λ := escL2 C (x + y) R0 a) (lam := escl2 (x + y) R0)
    ?_ ?_ ?_ ?_
  · intro t ht
    have hd := escw_deriv (by linarith : 0 < R0) (hq t ht)
    have hi := hd.inv (hw t ht).ne'
    have := (hi.sub_const ((escw R0 a)⁻¹)).const_mul (3 * 61 ^ 2 / 10 * (x + y)) |>.const_add C
    unfold escL2 escl2
    convert this using 1
    have h2 := escw_inv_sq (by linarith : 0 < R0) (hq t ht)
    have hwt := (hw t ht).ne'
    have hR : R0 ≠ 0 := by linarith
    have hF : ((R0 + 10 * t) / R0) ^ ((1 : ℝ) / 3 - 1) = 1 / escw R0 t ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hwt)]; exact h2
    rw [hF]
    field_simp
  · have hcw : ContinuousOn (escw R0) (Icc a c) := fun t ht =>
      (escw_deriv (by linarith : 0 < R0) (hq t ht)).continuousAt.continuousWithinAt
    unfold escl2
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (hcw.pow 4)) ?_
    intro t ht
    exact mul_ne_zero (by linarith : (0 : ℝ) < R0).ne' (pow_ne_zero 4 (hw t ht).ne')
  · intro t ht
    have hrB := esc_rate_B H ⟨ha.trans ht.1, ht.2.le.trans hcL⟩
    unfold escl2
    have hxy : 0 ≤ x + y := by have := H.hx; have := H.hy; linarith
    have : -(61 ^ 2 * (x + y)) / (R0 * escw R0 t ^ 4) =
        -(x + y) * (61 ^ 2 / (R0 * escw R0 t ^ 4)) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hrB hxy]
  · intro i hi
    unfold escL2
    simpa using hinit i hi

private theorem esc_log61 : Real.log 61 < 6 * Real.log 2 := by
  have h1 : Real.log 61 < Real.log 64 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  linarith

private theorem esc_key (H : EscH x y I ζ L i0) {i : Bool}
    (hi : Inc (rads ζ) (rdots ζ) i L) :
    h i0 (ζ 0) - 183 / 10 * (x + y) * (1 + Real.log 61) ≤ P x y i (ζ L) := by
  have hR0 := esc_R0_ge H
  have hLpos := H.hW.L_pos
  have hxy : 0 ≤ x + y := by have := H.hx; have := H.hy; linarith
  have hl61 : 0 ≤ Real.log 61 := Real.log_nonneg (by norm_num)
  set R0 := r (!i0) (ζ 0) with hR0def
  set V := h i0 (ζ 0) with hVdef
  have hR0p : 0 < R0 := by linarith
  by_cases hcase : R0 + 10 * L ≤ 61 ^ 3 * R0
  · have p1 := (esc_phase1 H hLpos.le le_rfl).2 L ⟨hLpos, le_rfl⟩ i hi
    refine le_trans ?_ p1
    unfold escL1
    have hlog : Real.log (R0 + 10 * L) ≤ 3 * Real.log 61 + Real.log R0 := by
      have : Real.log (R0 + 10 * L) ≤ Real.log (61 ^ 3 * R0) :=
        Real.log_le_log (by linarith) hcase
      rw [Real.log_mul (by norm_num) hR0p.ne', Real.log_pow] at this
      push_cast at this
      linarith
    nlinarith [mul_nonneg hxy hl61]
  · push_neg at hcase
    set t1 : ℝ := R0 * (61 ^ 3 - 1) / 10 with ht1
    have ht1pos : 0 < t1 := by rw [ht1]; positivity
    have hq1 : R0 + 10 * t1 = 61 ^ 3 * R0 := by rw [ht1]; ring
    have ht1L : t1 < L := by linarith
    have p1 := (esc_phase1 H ht1pos.le ht1L.le).1 t1 ⟨ht1pos.le, le_rfl⟩
    have p2 := (esc_phase2 H ht1pos.le ht1L.le le_rfl (C := escL1 V (x + y) R0 t1) p1).2 L
      ⟨ht1L, le_rfl⟩ i hi
    refine le_trans ?_ p2
    -- value of the barrier
    have hlog1 : Real.log (R0 + 10 * t1) - Real.log R0 = 3 * Real.log 61 := by
      rw [hq1, Real.log_mul (by norm_num) hR0p.ne', Real.log_pow]; push_cast; ring
    have hq1p : 0 < R0 + 10 * t1 := by linarith
    have hw1 : escw R0 t1 = 61 := by
      have hc := escw_cube hR0p hq1p
      have hp := escw_pos hR0p hq1p
      rw [hq1] at hc
      have : (61 ^ 3 * R0) / R0 = 61 ^ 3 := by field_simp
      rw [this] at hc
      exact (pow_left_inj₀ hp.le (by norm_num) (by norm_num)).1 hc
    have hqL : 0 < R0 + 10 * L := by linarith
    have hwL := escw_pos hR0p hqL
    unfold escL2 escL1
    rw [hlog1, hw1]
    have hinv : 0 ≤ (escw R0 L)⁻¹ := by positivity
    have hK : 0 ≤ 3 * 61 ^ 2 / 10 * (x + y) := by positivity
    nlinarith [mul_nonneg hK hinv, mul_nonneg hxy hl61]

theorem escape_torque (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0)
    (hV : 227 / 100 < h i0 (ζ 0) ^ 2)
    (hE : Eint x y i0 ζ L ≤ 1 / 25 * h i0 (ζ 0))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t) :
    ∀ i, Inc (rads ζ) (rdots ζ) i L → 1 / 2 < P x y i (ζ L) := by
  intro i hi
  have H : EscH x y I ζ L i0 := ⟨hx, hy, hm, hW, hi0, hV, hE, hZ⟩
  have hV0 := esc_V_pos hW i0 hV hE
  have key := esc_key H hi
  have hxy : 0 ≤ x + y := by linarith
  have hC : 183 / 10 * (1 + Real.log 61) < 100 := by
    have := num_N16
    have h61 := esc_log61
    nlinarith
  have hN := (num_N12 (m := x + y) hm hV0 hV).2
  nlinarith [mul_le_mul_of_nonneg_right hC.le hxy]

end ACS4.Short
