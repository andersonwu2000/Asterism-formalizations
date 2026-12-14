import ACS4.ShortDefs
import ACS4.ShortTwoBranch
import ACS4.ShortClock
import ACS4.ShortBounds
import ACS4.ShortAngle
import ACS4.ShortSymm
import ACS4.ShortJacobi

/-!
# ShortRadial: radial growth

Lemma 3.7 (`first_zero`), Proposition 3.10 (`no_small`, `excursion`, `radial_window`) and the
change of units to the normalized window (9) (`window_of_radial`).
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS} {b : ℝ}

/-! ## Auxiliary facts along a BB interval -/

private theorem sr_free (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) : Free (ζ t) :=
  hB.traj.free t (hB.sub ht)

private theorem sr_good (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) : Good (ζ t) :=
  BB.good hB t ht

private theorem sr_zam (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) : ZAM x y (ζ t) :=
  hB.traj.zam t (hB.sub ht)

private theorem sr_cos (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    dt (ζ t).1 (ζ t).2.2.1 ≤ ‖(ζ t).1‖ * ‖(ζ t).2.2.1‖ / 2 :=
  cos_cond_of_Theta (sr_free hB ht) (sr_good hB ht) hx hy hm (BB.Theta_le hx hy hm hB t ht)

private theorem sr_rpos {s : HS} (hf : Free s) (i : Bool) : 0 < r i s := by
  cases i
  · exact norm_pos_iff.2 hf.1
  · simp only [r_true]; exact norm_pos_iff.2 hf.2.1

private theorem sr_hasDeriv_r (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) (i : Bool) :
    HasDerivAt (rads ζ i) (rdots ζ i t) t :=
  hasDerivAt_r hB.traj (hB.sub ht) i

private theorem sr_hasDeriv_rdot (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) (i : Bool) :
    HasDerivAt (rdots ζ i) (rddot x y i (ζ t)) t :=
  hasDerivAt_rdot hB.traj (hB.sub ht) i

private theorem sr_cont_P (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    (i : Bool) : ContinuousOn (fun t => P x y i (ζ t)) (Icc 0 b) :=
  fun t ht => (continuousAt_P hx hy hm hB.traj (hB.sub ht) (sr_good hB ht) i).continuousWithinAt

private theorem sr_cont_r (hB : BB x y I ζ b) (i : Bool) : ContinuousOn (rads ζ i) (Icc 0 b) :=
  fun t ht => (sr_hasDeriv_r hB ht i).continuousAt.continuousWithinAt

private theorem sr_cont_dmin (hB : BB x y I ζ b) : ContinuousOn (fun t => dmin (ζ t)) (Icc 0 b) :=
  fun t ht => (continuousAt_dmin hB.traj (hB.sub ht)).continuousWithinAt

private theorem sr_dminF (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) {i : Bool}
    (h : Act (rads ζ) i t) : dmin (ζ t) = r i (ζ t) := by
  rw [← dminF_rads]; exact sb_dmin_eq h

private theorem sr_dmin_pos (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) : 0 < dmin (ζ t) := by
  have hf := sr_free hB ht
  exact lt_min (norm_pos_iff.2 hf.1) (norm_pos_iff.2 hf.2.1)

/-- `P` has the sign of `h`. -/
private theorem sr_P_pos (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (s : HS) (i : Bool)
    (hh : 0 < h i s) : 0 < P x y i s := by
  have hmi : 0 < mI x y i + mJ x y i := by cases i <;> simp <;> linarith
  have hmj : 0 < mJ x y i := by cases i <;> simpa using ‹_›
  have hb := (Bf_bounds hx hy hm i s).1
  unfold P
  positivity

private theorem sr_P_neg (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (s : HS) (i : Bool)
    (hh : h i s < 0) : P x y i s < 0 := by
  have hmi : 0 < mI x y i + mJ x y i := by cases i <;> simp <;> linarith
  have hmj : 0 < mJ x y i := by cases i <;> simpa using ‹_›
  have hb := (Bf_bounds hx hy hm i s).1
  unfold P
  have : 0 < mJ x y i * Bf x y i s := mul_pos hmj (by linarith)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hmi hh) this

private theorem sr_phi_pos (hx : 0 < x) (hy : 0 < y) (hB : BB x y I ζ b) {t : ℝ}
    (ht : t ∈ Ioo 0 b) : 0 < phi (ζ t) := by
  have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le⟩
  have hf := sr_free hB ht'
  have hg := sr_good hB ht'
  have h0 := (theta_mem hf hg hx.le hy.le false).2.1
  have h1 := (theta_mem hf hg hx.le hy.le false).1
  have hsin := sin_phi hf
  have hcr := hB.inside t ht
  have hr1 : 0 < ‖(ζ t).1‖ := norm_pos_iff.2 hf.1
  have hr2 : 0 < ‖(ζ t).2.2.1‖ := norm_pos_iff.2 hf.2.1
  have hpos : 0 < Real.sin (phi (ζ t)) := by
    rw [hsin]
    exact div_pos (by linarith) (mul_pos hr1 hr2)
  rcases (le_trans h1 h0).lt_or_eq with h | h
  · exact h
  · rw [← h] at hpos; simp at hpos

private theorem sr_dmin_pos' {s : HS} (hf : Free s) : 0 < dmin s :=
  lt_min (norm_pos_iff.2 hf.1) (norm_pos_iff.2 hf.2.1)

private theorem sr_hasDeriv_S (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Icc 0 b) :
    HasDerivAt (fun τ => Sclock (rads ζ) 0 τ) (1 / dmin (ζ t) ^ 2) t := by
  have hcont : ContinuousOn (fun σ => 1 / dminF (rads ζ) σ ^ 2) I := by
    intro σ hσ
    have e : (fun σ => 1 / dminF (rads ζ) σ ^ 2) = fun σ => 1 / dmin (ζ σ) ^ 2 := by
      funext σ; rw [dminF_rads]
    rw [e]
    exact (continuousAt_const.div ((continuousAt_dmin hB.traj hσ).pow 2)
      (pow_ne_zero 2 (sr_dmin_pos' (hB.traj.free σ hσ)).ne')).continuousWithinAt
  have hsub : uIcc 0 t ⊆ I := by
    rw [uIcc_of_le ht.1]
    exact fun u hu => hB.sub ⟨hu.1, hu.2.trans ht.2⟩
  have := hasDerivAt_intervalIntegral_of_continuousOn hB.traj.isOpen hcont hsub
  rw [dminF_rads] at this
  exact this

private theorem sr_S_pos (hB : BB x y I ζ b) {t : ℝ} (ht : t ∈ Ioc 0 b) :
    0 < Sclock (rads ζ) 0 t := by
  have h := sb_mono_of_deriv_pos (F := fun τ => Sclock (rads ζ) 0 τ)
    (F' := fun τ => 1 / dmin (ζ τ) ^ 2) ht.1
    (fun τ hτ => sr_hasDeriv_S hB ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
    (fun τ hτ => (sr_hasDeriv_S hB ⟨hτ.1, hτ.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun τ hτ => by
      have := sr_dmin_pos hB (t := τ) ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      positivity)
  simpa [Sclock] using h

private theorem sr_cont_S (hB : BB x y I ζ b) :
    ContinuousOn (fun τ => Sclock (rads ζ) 0 τ) (Icc 0 b) :=
  fun t ht => (sr_hasDeriv_S hB ht).continuousAt.continuousWithinAt

private theorem sr_cont_invd2 (hB : BB x y I ζ b) :
    ContinuousOn (fun t => 1 / dmin (ζ t) ^ 2) (Icc 0 b) :=
  continuousOn_const.div ((sr_cont_dmin hB).pow 2)
    (fun t ht => pow_ne_zero 2 (sr_dmin_pos hB ht).ne')

private theorem sr_cont_Fp (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hB : BB x y I ζ b) (i : Bool) :
    ContinuousOn (fun t => Fd (mI x y i) (theta x y i (ζ t)) *
      (thetaRate x y i (ζ t) * h i (ζ t))) (Icc 0 b) :=
  fun t ht => ((continuousAt_Fdtheta hx hy hm hB.traj (hB.sub ht) (sr_good hB ht) i).mul
    ((continuousAt_thetaRate hx hy hB.traj (hB.sub ht) (sr_good hB ht) i).mul
      (continuousAt_h hB.traj (hB.sub ht) i))).continuousWithinAt

private theorem sr_cont_F (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hB : BB x y I ζ b) (i : Bool) :
    ContinuousOn (fun t => Fz (mI x y i) (theta x y i (ζ t))) (Icc 0 b) :=
  fun t ht => (continuousAt_Ftheta hx hy hm hB.traj (hB.sub ht) (sr_good hB ht) i).continuousWithinAt

private theorem sr_cont_Pdot (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hB : BB x y I ζ b) (i : Bool) :
    ContinuousOn (fun t => Pdot x y i (ζ t)) (Icc 0 b) :=
  fun t ht => (continuousAt_Pdot hx hy hm hB.traj (hB.sub ht) (sr_good hB ht) i).continuousWithinAt

private theorem sr_F_zero (m : ℝ) : Fz m 0 = 0 := by simp [Fz]

private theorem sr_F_nonneg (hx : 0 < x) (hy : 0 < y) {s : HS} (hf : Free s) (hg : Good s)
    (i : Bool) : 0 ≤ Fz (mI x y i) (theta x y i s) := by
  obtain ⟨h0, h1, h2⟩ := theta_mem hf hg hx.le hy.le i
  have hs : 0 ≤ Real.sin (theta x y i s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (h1.trans h2)
  have ha : 0 ≤ alpha (mI x y i) := by
    cases i
    · exact alpha_nonneg hx.le
    · exact alpha_nonneg hy.le
  unfold Fz
  have := Real.arcsin_nonneg.2 (mul_nonneg ha hs)
  linarith

private theorem sr_F_tie (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    {t : ℝ} (ht : t ∈ Icc 0 b) (i : Bool) (he : r i (ζ t) = r (!i) (ζ t)) :
    Fz (mI x y (!i)) (theta x y (!i) (ζ t)) = Fz (mI x y i) (theta x y i (ζ t)) := by
  have heq : ‖(ζ t).1‖ = ‖(ζ t).2.2.1‖ := by
    cases i
    · simpa using he
    · simpa using he.symm
  rw [F_eq_phi_of_tie (sr_free hB ht) (sr_good hB ht) hx hy hm heq (!i),
    F_eq_phi_of_tie (sr_free hB ht) (sr_good hB ht) hx hy hm heq i]

private theorem sr_bound_P (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hB : BB x y I ζ b) {T : ℝ} (hT : T ∈ Ioo 0 b) :
    ∃ Pm : ℝ, 0 ≤ Pm ∧ ∀ i, ∀ t ∈ Icc 0 T, P x y i (ζ t) ≤ Pm := by
  have hc : ∀ i, ContinuousOn (fun t => P x y i (ζ t)) (Icc 0 T) := fun i =>
    (sr_cont_P hx hy hm hB i).mono (fun t ht => ⟨ht.1, ht.2.trans hT.2.le⟩)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.bddAbove_image (hc false)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.bddAbove_image (hc true)
  refine ⟨max (max M0 M1) 0, le_max_right _ _, fun i t ht => ?_⟩
  cases i
  · exact (hM0 ⟨t, ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hM1 ⟨t, ht, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem sr_rate_alg {S Sp P Pd F Fp d m : ℝ} (hS : 0 < S) (hd : 0 < d)
    (hSp : Sp = 1 / d ^ 2) (hm0 : 0 ≤ m) (hm : m ≤ 1 / 100) (hF : 0 ≤ F)
    (hPd : -m * F / d ≤ Pd) (hFp : Fp ≤ 2 * P / d ^ 2) (hSd : d * S ^ 2 ≤ 4) :
    0 ≤ (Sp * P + S * Pd - Fp / 4) * Real.sqrt S - (S * P - F / 4) * (Sp / (2 * Real.sqrt S)) := by
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  have hss : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS.le
  generalize Real.sqrt S = s at hs hss ⊢
  have e1 : 2 * s * ((Sp * P + S * Pd - Fp / 4) * s) = 2 * S * (Sp * P + S * Pd - Fp / 4) := by
    linear_combination (2 * (Sp * P + S * Pd - Fp / 4)) * hss
  have e2 : 2 * s * ((S * P - F / 4) * (Sp / (2 * s))) = (S * P - F / 4) * Sp := by
    field_simp
  have hSp2 : 2 * P / d ^ 2 = 2 * P * Sp := by rw [hSp]; ring
  have h1 : S * Fp / 2 ≤ S * Sp * P := by
    have := mul_le_mul_of_nonneg_left hFp hS.le
    rw [hSp2] at this
    nlinarith
  have h2 : 2 * S ^ 2 * (-m * F / d) ≤ 2 * S ^ 2 * Pd :=
    mul_le_mul_of_nonneg_left hPd (by positivity)
  have h3 : 0 ≤ 2 * S ^ 2 * (-m * F / d) + F * Sp / 4 := by
    have e : 2 * S ^ 2 * (-m * F / d) + F * Sp / 4 = F / (4 * d ^ 2) * (1 - 8 * m * (d * S ^ 2)) := by
      rw [hSp]; field_simp; ring
    rw [e]
    apply mul_nonneg (by positivity)
    nlinarith [mul_nonneg hm0 (sub_nonneg.2 hSd)]
  have key : 0 ≤ 2 * s * ((Sp * P + S * Pd - Fp / 4) * s - (S * P - F / 4) * (Sp / (2 * s))) := by
    rw [mul_sub, e1, e2]
    nlinarith
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg (by linarith : 0 < 2 * s) hneg
  linarith

/-- The clock inequality on `[a, c] ⊆ [0, b]`, from the smallness of `P` at `Out` labels. -/
private theorem sr_clock (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ b)
    (hsm : ∀ t ∈ Ico a c, ∀ i, Out (rads ζ) (rdots ζ) i t →
      0 ≤ P x y i (ζ t) ∧ P x y i (ζ t) ≤ Real.sqrt (r i (ζ t)) / 2)
    (hstart : ∀ i, Out (rads ζ) (rdots ζ) i a → rdots ζ i a ≤ 0) :
    (∀ t ∈ Icc a c, 1 / dminF (rads ζ) a + Sclock (rads ζ) a t ^ 2 / 4 ≤ 1 / dminF (rads ζ) t) ∧
    (∀ t ∈ Icc a c, Lclock (rads ζ) a t ≤ Real.pi * Real.sqrt (dminF (rads ζ) a)) ∧
    (∀ t ∈ Icc a c, ∀ i, Out (rads ζ) (rdots ζ) i t → rdots ζ i t ≤ -Sclock (rads ζ) a t / 2) ∧
    (∀ t ∈ Ioc a c, ∀ i, Inc (rads ζ) (rdots ζ) i t → rdots ζ i t ≤ -Sclock (rads ζ) a t / 2) := by
  have hsub : Icc a c ⊆ I := fun t ht => hB.sub ⟨ha.trans ht.1, ht.2.trans hc⟩
  exact clock' (ρ := rads ζ) (ρ' := rdots ζ) (ρ'' := fun i t => rddot x y i (ζ t))
    hB.traj.isOpen hac hsub
    (fun i t ht => hasDerivAt_r hB.traj ht i)
    (fun i t ht => sr_hasDeriv_rdot hB ⟨ha.trans ht.1, ht.2.trans hc⟩ i)
    (fun i t ht => (continuousAt_rddot hB.traj (hsub ht) i).continuousWithinAt)
    (fun i t ht => sr_rpos (hB.traj.free t ht) i)
    (fun t ht i hi => by
      have ht' : t ∈ Icc 0 b := ⟨ha.trans ht.1, ht.2.le.trans hc⟩
      obtain ⟨h0, h1⟩ := hsm t ht i hi
      exact rddot_small hx hy hm (sr_free hB ht') (sr_good hB ht') (sr_cos hx hy hm hB ht') i
        (sb_act_of_out hi) h0 h1)
    hstart

private theorem sr_clock_dS (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ b)
    (hsm : ∀ t ∈ Ico a c, ∀ i, Out (rads ζ) (rdots ζ) i t →
      0 ≤ P x y i (ζ t) ∧ P x y i (ζ t) ≤ Real.sqrt (r i (ζ t)) / 2)
    (hstart : ∀ i, Out (rads ζ) (rdots ζ) i a → rdots ζ i a ≤ 0) :
    ∀ t ∈ Icc a c, dmin (ζ t) * Sclock (rads ζ) a t ^ 2 ≤ 4 := by
  have hsub : Icc a c ⊆ I := fun t ht => hB.sub ⟨ha.trans ht.1, ht.2.trans hc⟩
  intro t ht
  have := clock_dS (ρ := rads ζ) (ρ' := rdots ζ) (ρ'' := fun i t => rddot x y i (ζ t))
    hB.traj.isOpen hac hsub
    (fun i t ht => hasDerivAt_r hB.traj ht i)
    (fun i t ht => sr_hasDeriv_rdot hB ⟨ha.trans ht.1, ht.2.trans hc⟩ i)
    (fun i t ht => (continuousAt_rddot hB.traj (hsub ht) i).continuousWithinAt)
    (fun i t ht => sr_rpos (hB.traj.free t ht) i)
    (fun t ht i hi => by
      have ht' : t ∈ Icc 0 b := ⟨ha.trans ht.1, ht.2.le.trans hc⟩
      obtain ⟨h0, h1⟩ := hsm t ht i hi
      exact rddot_small hx hy hm (sr_free hB ht') (sr_good hB ht') (sr_cos hx hy hm hB ht') i
        (sb_act_of_out hi) h0 h1)
    hstart t ht
  rwa [dminF_rads] at this

/-- `F_i(θ_i) ≤ 2 Pmax S` at `Out` labels. -/
private theorem sr_F_le (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    {T : ℝ} (hT : T ∈ Ioo 0 b) {Pm : ℝ} (hPm : ∀ i, ∀ t ∈ Icc 0 T, P x y i (ζ t) ≤ Pm)
    (hpos : ∀ t ∈ Ico 0 T, ∀ i, Act (rads ζ) i t → 0 < P x y i (ζ t)) :
    ∀ t ∈ Icc 0 T, ∀ i, Out (rads ζ) (rdots ζ) i t →
      Fz (mI x y i) (theta x y i (ζ t)) ≤ 2 * Pm * Sclock (rads ζ) 0 t := by
  have hIcc : ∀ t ∈ Icc 0 T, t ∈ Icc 0 b := fun t ht => ⟨ht.1, ht.2.trans hT.2.le⟩
  have key := two_branch (ρ := rads ζ) (ρ' := rdots ζ)
    (g := fun i t => 2 * Pm * Sclock (rads ζ) 0 t - Fz (mI x y i) (theta x y i (ζ t)))
    (g' := fun i t => 2 * Pm * (1 / dmin (ζ t) ^ 2) -
      Fd (mI x y i) (theta x y i (ζ t)) * (thetaRate x y i (ζ t) * h i (ζ t)))
    (Λ := fun _ => 0) (lam := fun _ => 0) (a := 0) (c := T) hT.1.le
    (fun i t ht => sr_hasDeriv_r hB (hIcc t ht) i)
    (fun i t ht => ((sr_hasDeriv_S hB (hIcc t ht)).const_mul (2 * Pm)).sub
      (hasDerivAt_Ftheta hx hy hm hB.traj (hB.sub (hIcc t ht)) (sr_good hB (hIcc t ht)) i))
    (fun t _ => hasDerivAt_const t 0)
    (fun i => by
      have := ((continuousOn_const : ContinuousOn (fun _ : ℝ => 2 * Pm) (Icc 0 b)).mul
        (sr_cont_invd2 hB)).sub (sr_cont_Fp hx hy hm hB i)
      exact (this.mono (fun t ht => hIcc t ht)).sub
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 T)))
    (fun t ht i hi => by
      have ht' := hIcc t ⟨ht.1, ht.2.le⟩
      have hact := sb_act_of_out hi
      have hP := hpos t ht i hact
      have hb := (Thetadot_bounds hx hy hm (sr_free hB ht') (sr_good hB ht') i hact hP.le).2
      have hd := sr_dminF hB ht' hact
      have hr := sr_rpos (sr_free hB ht') i
      show 0 ≤ 2 * Pm * (1 / dmin (ζ t) ^ 2) - _
      rw [hd]
      have h1 : 2 * P x y i (ζ t) / r i (ζ t) ^ 2 ≤ 2 * Pm / r i (ζ t) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [hPm i t ⟨ht.1, ht.2.le⟩]) (by positivity)
      have h2 : 2 * Pm * (1 / r i (ζ t) ^ 2) = 2 * Pm / r i (ζ t) ^ 2 := by ring
      linarith)
    (fun t ht i he _ => by
      have ht' := hIcc t ⟨ht.1.le, ht.2⟩
      have := sr_F_tie hx hy hm hB ht' i he
      show 2 * Pm * Sclock (rads ζ) 0 t - Fz (mI x y (!i)) (theta x y (!i) (ζ t)) ≤ _
      rw [this])
    (fun i hi => by
      obtain ⟨h1, _⟩ := theta_zero_of_syz (sr_free hB ⟨le_rfl, hB.pos.le⟩) hB.syz0 hx.le hy.le i
      show (0 : ℝ) ≤ 2 * Pm * Sclock (rads ζ) 0 0 - Fz (mI x y i) (theta x y i (ζ 0))
      rw [h1, sr_F_zero]
      simp [Sclock])
  intro t ht i hi
  have := key.1 t ht i hi
  show _ ≤ _
  have h' : (0 : ℝ) ≤ 2 * Pm * Sclock (rads ζ) 0 t - Fz (mI x y i) (theta x y i (ζ t)) := this
  linarith

private theorem sr_F_le_Theta (x y : ℝ) (s : HS) (i : Bool) :
    Fz (mI x y i) (theta x y i s) ≤ Theta x y s := by
  cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The function `G` of Step 1 of Proposition 3.10: `g_i = (S P_i - F_i/4)/√S` is bounded below. -/
private theorem sr_G (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    {T : ℝ} (hT : T ∈ Ioo 0 b) {Pm : ℝ}
    (hpos : ∀ t ∈ Ico 0 T, ∀ i, Act (rads ζ) i t → 0 < P x y i (ζ t))
    (hS4 : ∀ t ∈ Icc 0 T, dmin (ζ t) * Sclock (rads ζ) 0 t ^ 2 ≤ 4)
    (hFle : ∀ t ∈ Icc 0 T, ∀ i, Out (rads ζ) (rdots ζ) i t →
      Fz (mI x y i) (theta x y i (ζ t)) ≤ 2 * Pm * Sclock (rads ζ) 0 t)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo 0 T) :
    ∀ t ∈ Ioc t0 T, ∀ i, Inc (rads ζ) (rdots ζ) i t →
      -(Pm * Real.sqrt (Sclock (rads ζ) 0 t0)) / 2 ≤
        (Sclock (rads ζ) 0 t * P x y i (ζ t) - Fz (mI x y i) (theta x y i (ζ t)) / 4) /
          Real.sqrt (Sclock (rads ζ) 0 t) := by
  have hIcc : ∀ t ∈ Icc t0 T, t ∈ Icc 0 b := fun t ht => ⟨ht0.1.le.trans ht.1, ht.2.trans hT.2.le⟩
  have hSpos : ∀ t ∈ Icc t0 T, 0 < Sclock (rads ζ) 0 t := fun t ht =>
    sr_S_pos hB ⟨lt_of_lt_of_le ht0.1 ht.1, ht.2.trans hT.2.le⟩
  have hsqpos : ∀ t ∈ Icc t0 T, 0 < Real.sqrt (Sclock (rads ζ) 0 t) := fun t ht =>
    Real.sqrt_pos.2 (hSpos t ht)
  have hSc : ContinuousOn (fun τ => Sclock (rads ζ) 0 τ) (Icc t0 T) :=
    (sr_cont_S hB).mono (fun t ht => hIcc t ht)
  have hsq : ContinuousOn (fun τ => Real.sqrt (Sclock (rads ζ) 0 τ)) (Icc t0 T) := hSc.sqrt
  have hSp : ContinuousOn (fun τ => 1 / dmin (ζ τ) ^ 2) (Icc t0 T) :=
    (sr_cont_invd2 hB).mono (fun t ht => hIcc t ht)
  have hPc : ∀ i, ContinuousOn (fun τ => P x y i (ζ τ)) (Icc t0 T) := fun i =>
    (sr_cont_P hx hy hm hB i).mono (fun t ht => hIcc t ht)
  have hPd : ∀ i, ContinuousOn (fun τ => Pdot x y i (ζ τ)) (Icc t0 T) := fun i =>
    (sr_cont_Pdot hx hy hm hB i).mono (fun t ht => hIcc t ht)
  have hFp : ∀ i, ContinuousOn (fun t => Fd (mI x y i) (theta x y i (ζ t)) *
      (thetaRate x y i (ζ t) * h i (ζ t))) (Icc t0 T) := fun i =>
    (sr_cont_Fp hx hy hm hB i).mono (fun t ht => hIcc t ht)
  have hFc : ∀ i, ContinuousOn (fun t => Fz (mI x y i) (theta x y i (ζ t))) (Icc t0 T) := fun i =>
    (sr_cont_F hx hy hm hB i).mono (fun t ht => hIcc t ht)
  have key := two_branch (ρ := rads ζ) (ρ' := rdots ζ)
    (g := fun i t => (Sclock (rads ζ) 0 t * P x y i (ζ t) -
      Fz (mI x y i) (theta x y i (ζ t)) / 4) / Real.sqrt (Sclock (rads ζ) 0 t))
    (g' := fun i t => ((1 / dmin (ζ t) ^ 2 * P x y i (ζ t) + Sclock (rads ζ) 0 t * Pdot x y i (ζ t) -
        Fd (mI x y i) (theta x y i (ζ t)) * (thetaRate x y i (ζ t) * h i (ζ t)) / 4) *
        Real.sqrt (Sclock (rads ζ) 0 t) -
      (Sclock (rads ζ) 0 t * P x y i (ζ t) - Fz (mI x y i) (theta x y i (ζ t)) / 4) *
        (1 / dmin (ζ t) ^ 2 / (2 * Real.sqrt (Sclock (rads ζ) 0 t)))) /
        Real.sqrt (Sclock (rads ζ) 0 t) ^ 2)
    (Λ := fun _ => -(Pm * Real.sqrt (Sclock (rads ζ) 0 t0)) / 2) (lam := fun _ => 0)
    (a := t0) (c := T) ht0.2.le
    (fun i t ht => sr_hasDeriv_r hB (hIcc t ht) i)
    (fun i t ht => by
      have ht' := hIcc t ht
      have hS := sr_hasDeriv_S hB ht'
      have hP := hasDerivAt_P hx hy hm hB.traj (hB.sub ht') (sr_good hB ht') i
      have hF := hasDerivAt_Ftheta hx hy hm hB.traj (hB.sub ht') (sr_good hB ht') i
      have hN := (hS.mul hP).sub (hF.div_const 4)
      have hsqd := hS.sqrt (hSpos t ht).ne'
      exact hN.div hsqd (hsqpos t ht).ne')
    (fun t _ => hasDerivAt_const t _)
    (fun i => by
      have h1 := ((hSp.mul (hPc i)).add (hSc.mul (hPd i))).sub ((hFp i).div_const 4)
      have h2 := ((hSc.mul (hPc i)).sub ((hFc i).div_const 4)).mul
        (hSp.div ((continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Icc t0 T)).mul hsq)
          (fun t ht => mul_ne_zero two_ne_zero (hsqpos t ht).ne'))
      have h3 := (h1.mul hsq).sub h2
      exact (h3.div (hsq.pow 2) (fun t ht => pow_ne_zero 2 (hsqpos t ht).ne')).sub
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc t0 T)))
    (fun t ht i hi => by
      have ht' := hIcc t ⟨ht.1, ht.2.le⟩
      have hact := sb_act_of_out hi
      have ht00 : t ∈ Ico 0 T := ⟨ht0.1.le.trans ht.1, ht.2⟩
      have hP := hpos t ht00 i hact
      have hf := sr_free hB ht'
      have hg := sr_good hB ht'
      have hd := sr_dminF hB ht' hact
      have hF0 := sr_F_nonneg hx hy hf hg i
      have hFpi : Fz (mI x y i) (theta x y i (ζ t)) ≤ Real.pi :=
        (sr_F_le_Theta x y _ i).trans ((BB.Theta_le hx hy hm hB t ht').trans
          (by linarith [Real.pi_pos]))
      have hPd1 := Pdot_ge_Theta hx hy hm hf hg i hP.le hFpi hact
      have hFp1 := (Thetadot_bounds hx hy hm hf hg i hact hP.le).2
      have hS4' := hS4 t ⟨ht0.1.le.trans ht.1, ht.2.le⟩
      have hSp0 : 0 < Sclock (rads ζ) 0 t := hSpos t ⟨ht.1, ht.2.le⟩
      rw [← hd] at hPd1 hFp1
      have := sr_rate_alg (S := Sclock (rads ζ) 0 t) (Sp := 1 / dmin (ζ t) ^ 2)
        (P := P x y i (ζ t)) (Pd := Pdot x y i (ζ t)) (F := Fz (mI x y i) (theta x y i (ζ t)))
        (Fp := Fd (mI x y i) (theta x y i (ζ t)) * (thetaRate x y i (ζ t) * h i (ζ t)))
        (d := dmin (ζ t)) (m := x + y) hSp0 (sr_dmin_pos hB ht') rfl (by linarith) hm hF0
        hPd1 hFp1 hS4'
      show 0 ≤ _ / _
      exact div_nonneg this (by positivity))
    (fun t ht i he hd => by
      have ht' := hIcc t ⟨ht.1.le, ht.2⟩
      have hS0 := hSpos t ⟨ht.1.le, ht.2⟩
      have := P_tie_rule hx hy hm (sr_free hB ht') (sr_good hB ht') (sr_zam hB ht') i he hd
      have hFe := sr_F_tie hx hy hm hB ht' i he
      show (Sclock (rads ζ) 0 t * P x y (!i) (ζ t) - Fz (mI x y (!i)) (theta x y (!i) (ζ t)) / 4) /
        Real.sqrt (Sclock (rads ζ) 0 t) ≤ _
      rw [hFe]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_left this hS0.le
      linarith)
    (fun i hi => by
      have ht0' : t0 ∈ Ico 0 T := ⟨ht0.1.le, ht0.2⟩
      have hact := sb_act_of_out hi
      have hP := hpos t0 ht0' i hact
      have hFl := hFle t0 ⟨ht0.1.le, ht0.2.le⟩ i hi
      have hS0 := hSpos t0 ⟨le_rfl, ht0.2.le⟩
      have hq := hsqpos t0 ⟨le_rfl, ht0.2.le⟩
      have hqq := Real.mul_self_sqrt hS0.le
      show -(Pm * Real.sqrt (Sclock (rads ζ) 0 t0)) / 2 ≤ _
      rw [le_div_iff₀ hq]
      have e : -(Pm * Real.sqrt (Sclock (rads ζ) 0 t0)) / 2 * Real.sqrt (Sclock (rads ζ) 0 t0) =
          -(Pm * Sclock (rads ζ) 0 t0) / 2 := by
        linear_combination (-(Pm) / 2) * hqq
      rw [e]
      nlinarith [mul_pos hS0 hP])
  exact fun t ht i hi => key.2 t ht i hi

private theorem sr_cont_invd1 (hB : BB x y I ζ b) :
    ContinuousOn (fun t => 1 / dmin (ζ t)) (Icc 0 b) :=
  continuousOn_const.div (sr_cont_dmin hB) (fun t ht => (sr_dmin_pos hB ht).ne')

private theorem sr_cont_L (hB : BB x y I ζ b) :
    ContinuousOn (fun τ => 1 / dminF (rads ζ) τ) (Icc 0 b) := by
  have e : (fun τ => 1 / dminF (rads ζ) τ) = fun τ => 1 / dmin (ζ τ) := by
    funext τ; rw [dminF_rads]
  rw [e]; exact sr_cont_invd1 hB

private theorem sr_hasDeriv_L (hB : BB x y I ζ b) {a t : ℝ} (ha : a ∈ Icc 0 b)
    (ht : t ∈ Icc 0 b) : HasDerivAt (fun τ => Lclock (rads ζ) a τ) (1 / dmin (ζ t)) t := by
  have hcont : ContinuousOn (fun σ => 1 / dminF (rads ζ) σ) I := by
    intro σ hσ
    have e : (fun σ => 1 / dminF (rads ζ) σ) = fun σ => 1 / dmin (ζ σ) := by
      funext σ; rw [dminF_rads]
    rw [e]
    exact (continuousAt_const.div (continuousAt_dmin hB.traj hσ)
      (sr_dmin_pos' (hB.traj.free σ hσ)).ne').continuousWithinAt
  have hsub : uIcc a t ⊆ I := fun u hu => hB.sub (uIcc_subset_Icc ha ht hu)
  have := hasDerivAt_intervalIntegral_of_continuousOn hB.traj.isOpen hcont hsub
  rw [dminF_rads] at this
  exact this

private theorem sr_L_add (hB : BB x y I ζ b) {a c e : ℝ} (ha : a ∈ Icc 0 b) (hc : c ∈ Icc 0 b)
    (he : e ∈ Icc 0 b) : Lclock (rads ζ) a e = Lclock (rads ζ) a c + Lclock (rads ζ) c e := by
  unfold Lclock
  have h1 : IntervalIntegrable (fun τ => 1 / dminF (rads ζ) τ) MeasureTheory.volume a c :=
    ((sr_cont_L hB).mono (uIcc_subset_Icc ha hc)).intervalIntegrable
  have h2 : IntervalIntegrable (fun τ => 1 / dminF (rads ζ) τ) MeasureTheory.volume c e :=
    ((sr_cont_L hB).mono (uIcc_subset_Icc hc he)).intervalIntegrable
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

/-- First return of a continuous function to a level `c` below its starting value. -/
private theorem sr_first_return {f : ℝ → ℝ} {ts T c : ℝ} (hts : ts ≤ T)
    (hf : ContinuousOn f (Icc ts T)) (hc : c < f ts) :
    ∃ L, ts ≤ L ∧ L ≤ T ∧ (∀ τ ∈ Ico ts L, c < f τ) ∧ c ≤ f L ∧
      (L = T ∨ (ts < L ∧ f L = c)) := by
  set A : Set ℝ := Icc ts T ∩ f ⁻¹' Iic c with hA
  have hAc : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAcomp : IsCompact A := isCompact_Icc.of_isClosed_subset hAc inter_subset_left
  by_cases hne : A.Nonempty
  · have hL := hAcomp.sInf_mem hne
    have hle : ∀ t ∈ A, sInf A ≤ t := fun t ht => csInf_le hAcomp.bddBelow ht
    set L := sInf A with hLdef
    obtain ⟨⟨hL1, hL2⟩, hL3⟩ := hL
    have hL3' : f L ≤ c := hL3
    have htsL : ts < L := by
      rcases eq_or_lt_of_le hL1 with h | h
      · rw [← h] at hL3'; linarith
      · exact h
    have hbefore : ∀ τ ∈ Ico ts L, c < f τ := by
      intro τ hτ
      by_contra hcon
      push Not at hcon
      have : τ ∈ A := ⟨⟨hτ.1, hτ.2.le.trans hL2⟩, hcon⟩
      have := hle τ this
      linarith [hτ.2]
    have hlim : c ≤ f L := by
      have ht : Tendsto f (𝓝[<] L) (𝓝 (f L)) := sb_tendsto_left hf ⟨htsL, hL2⟩
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT htsL] with τ hτ
      exact (hbefore τ ⟨hτ.1.le, hτ.2⟩).le
    exact ⟨L, hL1, hL2, hbefore, hlim, Or.inr ⟨htsL, le_antisymm hL3' hlim⟩⟩
  · refine ⟨T, hts, le_rfl, fun τ hτ => ?_, ?_, Or.inl rfl⟩
    · by_contra hcon
      push Not at hcon
      exact hne ⟨τ, ⟨hτ.1, hτ.2.le⟩, hcon⟩
    · by_contra hcon
      push Not at hcon
      exact hne ⟨T, ⟨hts, le_rfl⟩, hcon.le⟩

section Scaling
variable {lam : ℝ}

private theorem sr_scaled_rads (hl : 0 < lam) (ζ : ℝ → HS) (τ : ℝ → ℝ) :
    rads (fun t => sclS lam (ζ (τ t))) = fun j t => lam * rads ζ j (τ t) := by
  funext j t
  exact r_sclS hl j _

private theorem sr_scaled_rdots (hl : 0 < lam) (ζ : ℝ → HS) (τ : ℝ → ℝ) :
    rdots (fun t => sclS lam (ζ (τ t))) = fun j t => (Real.sqrt lam)⁻¹ * rdots ζ j (τ t) := by
  funext j t
  show rdot j (sclS lam (ζ (τ t))) = _
  rw [rdot_sclS hl, div_eq_inv_mul]
  rfl

private theorem sr_scaled_act (hl : 0 < lam) (ζ : ℝ → HS) (τ : ℝ → ℝ) (i : Bool) (t : ℝ) :
    Act (rads (fun t => sclS lam (ζ (τ t)))) i t ↔ Act (rads ζ) i (τ t) := by
  rw [sr_scaled_rads hl]
  exact act_scale (ρ := fun j σ => rads ζ j (τ σ)) hl i t

private theorem sr_scaled_out (hl : 0 < lam) (ζ : ℝ → HS) (τ : ℝ → ℝ) (i : Bool) (t : ℝ) :
    Out (rads (fun t => sclS lam (ζ (τ t)))) (rdots (fun t => sclS lam (ζ (τ t)))) i t ↔
      Out (rads ζ) (rdots ζ) i (τ t) := by
  rw [sr_scaled_rads hl, sr_scaled_rdots hl]
  exact out_scale (ρ := fun j σ => rads ζ j (τ σ)) (ρ' := fun j σ => rdots ζ j (τ σ)) hl
    (inv_pos.2 (Real.sqrt_pos.2 hl)) i t

private theorem sr_scaled_inc (hl : 0 < lam) (ζ : ℝ → HS) (τ : ℝ → ℝ) (i : Bool) (t : ℝ) :
    Inc (rads (fun t => sclS lam (ζ (τ t)))) (rdots (fun t => sclS lam (ζ (τ t)))) i t ↔
      Inc (rads ζ) (rdots ζ) i (τ t) := by
  rw [sr_scaled_rads hl, sr_scaled_rdots hl]
  exact inc_scale (ρ := fun j σ => rads ζ j (τ σ)) (ρ' := fun j σ => rdots ζ j (τ σ)) hl
    (inv_pos.2 (Real.sqrt_pos.2 hl)) i t

end Scaling

/-- First zero of `P`; `hstart` is the negation of the theorem: `ḋ(0+) ≤ 0`. -/
theorem first_zero (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b) :
    ∃ T ∈ Ioo 0 b, (∀ t ∈ Ico 0 T, ∀ i, Act (rads ζ) i t → 0 < P x y i (ζ t)) ∧
      ∀ i, Inc (rads ζ) (rdots ζ) i T → P x y i (ζ T) = 0 := by
  have h0 : ∀ i, 0 < P x y i (ζ 0) := fun i =>
    sr_P_pos hx hy hm _ i (h_pos_start hx hy hm hB i)
  have hb' : ∀ i, P x y i (ζ b) < 0 := fun i =>
    sr_P_neg hx hy hm _ i (h_neg_end hx hy hm hB i)
  exact first_bad (ρ := rads ζ) (ρ' := rdots ζ) (Q := fun i t => P x y i (ζ t)) hB.pos
    (fun i t ht => sr_hasDeriv_r hB ht i) (sr_cont_P hx hy hm hB)
    (fun t ht i he hd => P_tie_rule hx hy hm (sr_free hB ht) (sr_good hB ht) (sr_zam hB ht) i he hd)
    h0 hb'

theorem no_small (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    (hstart : ∀ i, Out (rads ζ) (rdots ζ) i 0 → rdot i (ζ 0) ≤ 0) {T : ℝ} (hT : T ∈ Ioo 0 b)
    (hpos : ∀ t ∈ Ico 0 T, ∀ i, Act (rads ζ) i t → 0 < P x y i (ζ t))
    (hend : ∀ i, Inc (rads ζ) (rdots ζ) i T → P x y i (ζ T) = 0)
    (hsmall : ∀ t ∈ Ico 0 T, ∀ i, Out (rads ζ) (rdots ζ) i t →
      P x y i (ζ t) ≤ Real.sqrt (r i (ζ t)) / 2) : False := by
  have hTb : T ∈ Icc 0 b := ⟨hT.1.le, hT.2.le⟩
  obtain ⟨Pm, hPm0, hPm⟩ := sr_bound_P hx hy hm hB hT
  have hsm : ∀ t ∈ Ico 0 T, ∀ i, Out (rads ζ) (rdots ζ) i t →
      0 ≤ P x y i (ζ t) ∧ P x y i (ζ t) ≤ Real.sqrt (r i (ζ t)) / 2 :=
    fun t ht i hi => ⟨(hpos t ht i (sb_act_of_out hi)).le, hsmall t ht i hi⟩
  have hS4 := sr_clock_dS hx hy hm hB le_rfl hT.1.le hT.2.le hsm (fun i hi => hstart i hi)
  have hFle := sr_F_le hx hy hm hB hT hPm hpos
  obtain ⟨iT, hiT⟩ := exists_inc (rads ζ) (rdots ζ) T
  have hFpos : 0 < Fz (mI x y iT) (theta x y iT (ζ T)) := by
    have h1 := phi_le_F_of_act (sr_free hB hTb) (sr_good hB hTb) hx hy hm iT (sb_act_of_inc hiT)
    have := sr_phi_pos hx hy hB hT
    linarith
  have hST : 0 < Sclock (rads ζ) 0 T := sr_S_pos hB ⟨hT.1, hT.2.le⟩
  have hu : 0 < Real.sqrt (Sclock (rads ζ) 0 T) := Real.sqrt_pos.2 hST
  set F := Fz (mI x y iT) (theta x y iT (ζ T)) with hF
  set u := Real.sqrt (Sclock (rads ζ) 0 T) with hu_def
  have hcontS : ContinuousAt (fun τ => Real.sqrt (Sclock (rads ζ) 0 τ)) 0 :=
    (Real.continuous_sqrt.continuousAt).comp
      (sr_hasDeriv_S hB ⟨le_rfl, hB.pos.le⟩).continuousAt
  have hδ : 0 < F / (2 * (Pm + 1) * u) := by positivity
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), Real.sqrt (Sclock (rads ζ) 0 τ) < F / (2 * (Pm + 1) * u) :=
    hcontS.eventually (gt_mem_nhds (by simpa [Sclock] using hδ))
  obtain ⟨t0, hlt, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hT.1)).exists
  have ht0' : t0 ∈ Ioo 0 T := ht0
  have hG := sr_G hx hy hm hB hT hpos hS4 hFle ht0' T ⟨ht0'.2, le_rfl⟩ iT hiT
  rw [hend iT hiT] at hG
  set q := Real.sqrt (Sclock (rads ζ) 0 t0) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have h2 : -(Pm * q) / 2 * u ≤ -F / 4 := by
    have := (le_div_iff₀ hu).1 hG
    linarith
  have h3 : q * (2 * (Pm + 1) * u) < F := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (Pm + 1) * u)).1 hlt
    exact this
  nlinarith [mul_nonneg hq0 hu.le, mul_nonneg (mul_nonneg hq0 hu.le) hPm0]

theorem excursion (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    {T s : ℝ} (hT : T ∈ Ioo 0 b) (hs : s ∈ Ico 0 T)
    (hpos : ∀ t ∈ Ico 0 T, ∀ i, Act (rads ζ) i t → 0 < P x y i (ζ t))
    (hend : ∀ i, Inc (rads ζ) (rdots ζ) i T → P x y i (ζ T) = 0)
    (heq : ∀ i, Out (rads ζ) (rdots ζ) i s → P x y i (ζ s) = Real.sqrt (r i (ζ s)) / 2)
    (hsmall : ∀ t ∈ Ioo s T, ∀ i, Act (rads ζ) i t → P x y i (ζ t) < Real.sqrt (r i (ζ t)) / 2) :
    ∃ tstar ∈ Icc s T, IsMaxOn (fun t => dmin (ζ t)) (Icc s T) tstar ∧
      16 * dmin (ζ s) ≤ dmin (ζ tstar) := by
  have hsT := hs.2
  have hs0 := hs.1
  have hIcc : ∀ t ∈ Icc s T, t ∈ Icc 0 b := fun t ht => ⟨hs0.trans ht.1, ht.2.trans hT.2.le⟩
  have hsb : s ∈ Icc 0 b := hIcc s ⟨le_rfl, hsT.le⟩
  have hTb : T ∈ Icc 0 b := hIcc T ⟨hsT.le, le_rfl⟩
  have hsqs : 0 ≤ Real.sqrt (dmin (ζ s)) := Real.sqrt_nonneg _
  -- smallness of `P` at `Out` labels on `[s, T)` and at `Inc` labels on `(s, T]`
  have hOut : ∀ t ∈ Ico s T, ∀ i, Out (rads ζ) (rdots ζ) i t →
      0 ≤ P x y i (ζ t) ∧ P x y i (ζ t) ≤ Real.sqrt (r i (ζ t)) / 2 := by
    intro t ht i hi
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have := heq i hi
      exact ⟨by rw [this]; positivity, this.le⟩
    · exact ⟨(hpos t ⟨hs0.trans ht.1, ht.2⟩ i (sb_act_of_out hi)).le,
        (hsmall t ⟨h, ht.2⟩ i (sb_act_of_out hi)).le⟩
  have hInc : ∀ t ∈ Ioc s T, ∀ i, Inc (rads ζ) (rdots ζ) i t →
      0 ≤ P x y i (ζ t) ∧ P x y i (ζ t) ≤ Real.sqrt (r i (ζ t)) / 2 := by
    intro t ht i hi
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h
      have := hend i hi
      have hr : 0 ≤ Real.sqrt (r i (ζ t)) / 2 := by positivity
      exact ⟨this.symm.le, by rw [this]; exact hr⟩
    · exact ⟨(hpos t ⟨hs0.trans ht.1.le, h⟩ i (sb_act_of_inc hi)).le,
        (hsmall t ⟨ht.1, h⟩ i (sb_act_of_inc hi)).le⟩
  -- Step 1: the momentum `P` stays above the barrier
  obtain ⟨iT, hiT⟩ := exists_inc (rads ζ) (rdots ζ) T
  have key := two_branch (ρ := rads ζ) (ρ' := rdots ζ)
    (g := fun i t => P x y i (ζ t)) (g' := fun i t => Pdot x y i (ζ t))
    (Λ := fun t => Real.sqrt (dmin (ζ s)) / 2 - (x + y) * Lclock (rads ζ) s t)
    (lam := fun t => -((x + y) * (1 / dmin (ζ t)))) (a := s) (c := T) hsT.le
    (fun i t ht => sr_hasDeriv_r hB (hIcc t ht) i)
    (fun i t ht => hasDerivAt_P hx hy hm hB.traj (hB.sub (hIcc t ht)) (sr_good hB (hIcc t ht)) i)
    (fun t ht => ((sr_hasDeriv_L hB hsb (hIcc t ht)).const_mul (x + y)).const_sub _)
    (fun i => by
      have h1 : ContinuousOn (fun t => Pdot x y i (ζ t) + (x + y) * (1 / dmin (ζ t)))
          (Icc s T) := ((sr_cont_Pdot hx hy hm hB i).mono (fun t ht => hIcc t ht)).add
        (((continuousOn_const : ContinuousOn (fun _ : ℝ => x + y) (Icc s T)).mul
          ((sr_cont_invd1 hB).mono (fun t ht => hIcc t ht))))
      exact h1.congr (fun t _ => by ring))
    (fun t ht i hi => by
      have ht' := hIcc t ⟨ht.1, ht.2.le⟩
      have hact := sb_act_of_out hi
      have hP := (hOut t ht i hi).1
      have hf := sr_free hB ht'
      have hg := sr_good hB ht'
      have hFpi : Fz (mI x y i) (theta x y i (ζ t)) ≤ Real.pi :=
        (sr_F_le_Theta x y _ i).trans ((BB.Theta_le hx hy hm hB t ht').trans
          (by linarith [Real.pi_pos]))
      have h1 := Pdot_ge_inv hx hy hm hf hg i hP hFpi hact
      rw [← sr_dminF hB ht' hact] at h1
      show -((x + y) * (1 / dmin (ζ t))) ≤ _
      have : -((x + y) * (1 / dmin (ζ t))) = -(x + y) / dmin (ζ t) := by ring
      rw [this]; exact h1)
    (fun t ht i he hd => P_tie_rule hx hy hm (sr_free hB (hIcc t ⟨ht.1.le, ht.2⟩))
      (sr_good hB (hIcc t ⟨ht.1.le, ht.2⟩)) (sr_zam hB (hIcc t ⟨ht.1.le, ht.2⟩)) i he hd)
    (fun i hi => by
      have h1 := heq i hi
      have hact := sb_act_of_out hi
      show Real.sqrt (dmin (ζ s)) / 2 - (x + y) * Lclock (rads ζ) s s ≤ _
      rw [sr_dminF hB hsb hact, h1]
      simp [Lclock])
  have hP1 := key.2 T ⟨hsT, le_rfl⟩ iT hiT
  rw [hend iT hiT] at hP1
  have hP1' : Real.sqrt (dmin (ζ s)) / 2 ≤ (x + y) * Lclock (rads ζ) s T := by
    have : Real.sqrt (dmin (ζ s)) / 2 - (x + y) * Lclock (rads ζ) s T ≤ 0 := hP1
    linarith
  -- Step 2: the maximum of `d`
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hsT.le)
    ((sr_cont_dmin hB).mono (fun t ht => hIcc t ht))
  have htsb : ts ∈ Icc 0 b := hIcc ts hts
  have hmaxd : ∀ τ ∈ Icc s T, dmin (ζ τ) ≤ dmin (ζ ts) := fun τ hτ => isMaxOn_iff.1 hmax τ hτ
  -- Step 3: the two halves of `∫ dt/d`
  have hA : Lclock (rads ζ) s ts ≤ Real.pi * Real.sqrt (dmin (ζ ts)) := by
    rcases eq_or_lt_of_le hts.1 with h | h
    · rw [← h]; simp [Lclock]; positivity
    · have hsub : Icc s ts ⊆ I := fun t ht => hB.sub (hIcc t ⟨ht.1, ht.2.trans hts.2⟩)
      have := clock_rev (ρ := rads ζ) (ρ' := rdots ζ) (ρ'' := fun i t => rddot x y i (ζ t))
        hB.traj.isOpen h.le hsub
        (fun i t ht => hasDerivAt_r hB.traj ht i)
        (fun i t ht => sr_hasDeriv_rdot hB (hIcc t ⟨ht.1, ht.2.trans hts.2⟩) i)
        (fun i t ht => (continuousAt_rddot hB.traj (hsub ht) i).continuousWithinAt)
        (fun i t ht => sr_rpos (hB.traj.free t ht) i)
        (fun t ht i hi => by
          have ht' := hIcc t ⟨ht.1.le, ht.2.trans hts.2⟩
          obtain ⟨h0, h1⟩ := hInc t ⟨ht.1, ht.2.trans hts.2⟩ i hi
          exact rddot_small hx hy hm (sr_free hB ht') (sr_good hB ht') (sr_cos hx hy hm hB ht') i
            (sb_act_of_inc hi) h0 h1)
        (fun i hi => by
          apply min_left_ge (fun j => sr_hasDeriv_r hB htsb j) _ i hi
          filter_upwards [Ioo_mem_nhdsLT h] with τ hτ
          rw [dminF_rads, dminF_rads]
          exact hmaxd τ ⟨hτ.1.le, hτ.2.le.trans hts.2⟩)
      rw [dminF_rads] at this
      exact this
  have hB' : Lclock (rads ζ) ts T ≤ Real.pi * Real.sqrt (dmin (ζ ts)) := by
    rcases eq_or_lt_of_le hts.2 with h | h
    · rw [h]; simp [Lclock]; positivity
    · have := (sr_clock hx hy hm hB (hs0.trans hts.1) h.le hT.2.le
        (fun t ht i hi => hOut t ⟨hts.1.trans ht.1, ht.2⟩ i hi)
        (fun i hi => by
          apply min_right_le (fun j => sr_hasDeriv_r hB htsb j) _ i hi
          filter_upwards [Ioo_mem_nhdsGT h] with τ hτ
          rw [dminF_rads, dminF_rads]
          exact hmaxd τ ⟨hts.1.trans hτ.1.le, hτ.2.le⟩)).2.1 T ⟨h.le, le_rfl⟩
      rw [dminF_rads] at this
      exact this
  have hLT : Lclock (rads ζ) s T ≤ 2 * (Real.pi * Real.sqrt (dmin (ζ ts))) := by
    rw [sr_L_add hB hsb htsb hTb]; linarith
  -- Step 4: the numerical constant
  refine ⟨ts, hts, hmax, ?_⟩
  have hm0 : 0 < x + y := by linarith
  have hN3 := num_N3 hm0 hm
  have hc0 : 0 < 4 * Real.pi * (x + y) := by positivity
  have hc2 : (4 * Real.pi * (x + y)) ^ 2 * 63 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hN3
    linarith
  have hsq1 : Real.sqrt (dmin (ζ s)) ≤ 4 * Real.pi * (x + y) * Real.sqrt (dmin (ζ ts)) := by
    nlinarith [mul_le_mul_of_nonneg_left hLT hm0.le]
  have hds := sr_dmin_pos hB hsb
  have hdt := sr_dmin_pos hB htsb
  have h1 : dmin (ζ s) ≤ (4 * Real.pi * (x + y)) ^ 2 * dmin (ζ ts) := by
    have := pow_le_pow_left₀ hsqs hsq1 2
    rw [Real.sq_sqrt hds.le, mul_pow, Real.sq_sqrt hdt.le] at this
    exact this
  nlinarith [mul_le_mul_of_nonneg_right hc2 hdt.le]

theorem radial_window (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    (hstart : ∀ i, Out (rads ζ) (rdots ζ) i 0 → rdot i (ζ 0) ≤ 0) :
    ∃ a L : ℝ, 0 ≤ a ∧ a < L ∧ L ≤ b ∧
      (∀ i, Out (rads ζ) (rdots ζ) i a → rdot i (ζ a) = 0) ∧
      (∀ t ∈ Icc a L, dmin (ζ a) ≤ dmin (ζ t)) ∧
      (∃ t ∈ Icc a L, 16 * dmin (ζ a) ≤ dmin (ζ t)) ∧
      (∀ t ∈ Ico a L, ∀ i, Act (rads ζ) i t → 0 < P x y i (ζ t)) ∧
      (∀ i, Inc (rads ζ) (rdots ζ) i L → P x y i (ζ L) ≤ Real.sqrt (dmin (ζ a)) / 2) := by
  obtain ⟨T, hT, hpos, hend⟩ := first_zero hx hy hm hB
  have hTb : T ∈ Icc 0 b := ⟨hT.1.le, hT.2.le⟩
  have hIccT : ∀ t ∈ Icc 0 T, t ∈ Icc 0 b := fun t ht => ⟨ht.1, ht.2.trans hT.2.le⟩
  -- large momentum somewhere
  have hex : ∃ t ∈ Ico 0 T, ∃ i, Out (rads ζ) (rdots ζ) i t ∧
      Real.sqrt (r i (ζ t)) / 2 < P x y i (ζ t) := by
    by_contra hcon
    push Not at hcon
    exact no_small hx hy hm hB hstart hT hpos hend (fun t ht i hi => hcon t ht i hi)
  obtain ⟨s, hs, hsEq, hsSmall⟩ := last_large (ρ := rads ζ) (ρ' := rdots ζ)
    (Q := fun i t => P x y i (ζ t)) (B := fun i t => Real.sqrt (r i (ζ t)) / 2) hT.1
    (fun i t ht => sr_hasDeriv_r hB (hIccT t ht) i)
    (fun i => (sr_cont_P hx hy hm hB i).mono hIccT)
    (fun i => ((sr_cont_r hB i).mono hIccT).sqrt.div_const 2)
    (fun t ht i he hd => P_tie_rule hx hy hm (sr_free hB (hIccT t ht)) (sr_good hB (hIccT t ht))
      (sr_zam hB (hIccT t ht)) i he hd)
    (fun t ht i he => by
      show Real.sqrt (r i (ζ t)) / 2 = Real.sqrt (r (!i) (ζ t)) / 2
      have : r i (ζ t) = r (!i) (ζ t) := he
      rw [this])
    hex
    (fun i hi => by
      have := hend i hi
      show P x y i (ζ T) < Real.sqrt (r i (ζ T)) / 2
      rw [this]
      have := Real.sqrt_pos.2 (sr_rpos (sr_free hB hTb) i)
      linarith)
  have hs0 := hs.1
  have hsT := hs.2
  obtain ⟨ts, hts, hmax, h16⟩ := excursion hx hy hm hB hT hs hpos hend hsEq hsSmall
  have hIcs : ∀ t ∈ Icc 0 ts, t ∈ Icc 0 b := fun t ht => ⟨ht.1, ht.2.trans (hts.2.trans hT.2.le)⟩
  -- the minimum on `[0, ts]`
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (hs0.trans hts.1))
    ((sr_cont_dmin hB).mono hIcs)
  have hmina : ∀ τ ∈ Icc 0 ts, dmin (ζ a) ≤ dmin (ζ τ) := fun τ hτ => isMinOn_iff.1 hmin τ hτ
  have hab : a ∈ Icc 0 b := hIcs a ha
  have hdpos : ∀ t ∈ Icc 0 b, 0 < dmin (ζ t) := fun t ht => sr_dmin_pos hB ht
  have has : dmin (ζ a) ≤ dmin (ζ s) := hmina s ⟨hs0, hts.1⟩
  have hs_pos := hdpos s (hIccT s ⟨hs0, hsT.le⟩)
  have h16a : 16 * dmin (ζ a) ≤ dmin (ζ ts) := by linarith
  have hatsd : dmin (ζ a) < dmin (ζ ts) := by
    have := hdpos a hab
    linarith
  have hats : a < ts := by
    rcases eq_or_lt_of_le ha.2 with h | h
    · rw [h] at hatsd; exact absurd hatsd (lt_irrefl _)
    · exact h
  -- the first return after `ts`
  obtain ⟨L, hL1, hL2, hL3, hL4, hL5⟩ := sr_first_return (f := fun t => dmin (ζ t)) hts.2
    ((sr_cont_dmin hB).mono (fun t ht => ⟨(hs0.trans hts.1).trans ht.1, ht.2.trans hT.2.le⟩))
    hatsd
  have hLb : L ∈ Icc 0 b := ⟨ha.1.trans (hats.le.trans hL1), hL2.trans hT.2.le⟩
  refine ⟨a, L, ha.1, hats.trans_le hL1, hL2.trans hT.2.le, ?_, ?_, ?_, ?_, ?_⟩
  · -- `rdot = 0` at `Out` labels
    intro i hi
    have hρa : ∀ j, HasDerivAt (rads ζ j) (rdots ζ j a) a := fun j => sr_hasDeriv_r hB hab j
    have hge : 0 ≤ rdots ζ i a := by
      refine min_right_ge hρa ?_ i hi
      filter_upwards [Ioo_mem_nhdsGT hats] with τ hτ
      rw [dminF_rads, dminF_rads]
      exact hmina τ ⟨ha.1.trans hτ.1.le, hτ.2.le⟩
    have hle : rdots ζ i a ≤ 0 := by
      rcases eq_or_lt_of_le ha.1 with h | h
      · rw [← h] at hi ⊢
        exact hstart i hi
      · obtain ⟨j, hj⟩ := exists_inc (rads ζ) (rdots ζ) a
        have hj0 : rdots ζ j a ≤ 0 := by
          refine min_left_le hρa ?_ j hj
          filter_upwards [Ioo_mem_nhdsLT h] with τ hτ
          rw [dminF_rads, dminF_rads]
          exact hmina τ ⟨hτ.1.le, hτ.2.le.trans ha.2⟩
        exact (out_le_inc hi hj).trans hj0
    exact le_antisymm hle hge
  · intro t ht
    rcases le_or_gt t ts with h | h
    · exact hmina t ⟨ha.1.trans ht.1, h⟩
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h']; exact hL4
      · exact (hL3 t ⟨h.le, h'⟩).le
  · exact ⟨ts, ⟨hats.le, hL1⟩, h16a⟩
  · intro t ht i hi
    exact hpos t ⟨ha.1.trans ht.1, ht.2.trans_le hL2⟩ i hi
  · intro i hi
    have hr : 0 ≤ Real.sqrt (dmin (ζ a)) / 2 := by positivity
    rcases hL5 with h | ⟨h1, h2⟩
    · rw [h]; rw [hend i (h ▸ hi)]; exact hr
    · have hLT : L < T ∨ L = T := lt_or_eq_of_le hL2
      rcases hLT with hlt | heqT
      · have h3 : P x y i (ζ L) < Real.sqrt (r i (ζ L)) / 2 :=
          hsSmall L ⟨hts.1.trans_lt h1, hlt⟩ i (sb_act_of_inc hi)
        have hd := sr_dminF hB hLb (sb_act_of_inc hi)
        rw [← hd, h2] at h3
        exact h3.le
      · rw [heqT]; rw [hend i (heqT ▸ hi)]; exact hr

theorem window_of_radial (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hB : BB x y I ζ b)
    (hstart : ∀ i, Out (rads ζ) (rdots ζ) i 0 → rdot i (ζ 0) ≤ 0) :
    ∃ (I' : Set ℝ) (ζ' : ℝ → HS) (L' : ℝ), Window x y I' ζ' L' := by
  obtain ⟨a, L, ha0, haL, hLb, hrd, hmin, ⟨tp, htp, hpeak⟩, hPpos, hPL⟩ :=
    radial_window hx hy hm hB hstart
  have hab : a ∈ Icc 0 b := ⟨ha0, haL.le.trans hLb⟩
  have hda : 0 < dmin (ζ a) := sr_dmin_pos hB hab
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = 1 / dmin (ζ a) := ⟨_, rfl⟩
  have hl : 0 < lam := by rw [hlam_def]; positivity
  have hlam : lam * dmin (ζ a) = 1 := by rw [hlam_def]; field_simp
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hl
  have hk : 0 < lam * Real.sqrt lam := mul_pos hl hsl
  -- the time map and its range
  have hτmem : ∀ t ∈ Icc 0 ((L - a) * (lam * Real.sqrt lam)),
      a + t / (lam * Real.sqrt lam) ∈ Icc a L := by
    intro t ht
    refine ⟨by have := div_nonneg ht.1 hk.le; linarith, ?_⟩
    have : t / (lam * Real.sqrt lam) ≤ L - a := by
      rw [div_le_iff₀ hk]; exact ht.2
    linarith
  have hτb : ∀ t ∈ Icc 0 ((L - a) * (lam * Real.sqrt lam)),
      a + t / (lam * Real.sqrt lam) ∈ Icc 0 b := fun t ht =>
    ⟨ha0.trans (hτmem t ht).1, (hτmem t ht).2.trans hLb⟩
  refine ⟨{t | a + t / (lam * Real.sqrt lam) ∈ I},
    fun t => sclS lam (ζ (a + t / (lam * Real.sqrt lam))), (L - a) * (lam * Real.sqrt lam), ?_⟩
  refine
    { traj := hB.traj.affine hl a
      L_pos := mul_pos (sub_pos.2 haL) hk
      sub := fun t ht => hB.sub (hτb t ht)
      good := fun t ht => (Good_sclS hl _).2 (sr_good hB (hτb t ht))
      angle := fun t ht => by
        rw [Theta_sclS hl]
        exact BB.Theta_le hx hy hm hB _ (hτb t ht)
      d0 := ?_
      out0 := ?_
      dge := ?_
      peak := ?_
      Ppos := ?_
      PL := ?_ }
  · show dmin (sclS lam (ζ (a + 0 / (lam * Real.sqrt lam)))) = 1
    rw [zero_div, add_zero, dmin_sclS hl, hlam]
  · intro i hi
    rw [sr_scaled_out hl ζ (fun t => a + t / (lam * Real.sqrt lam))] at hi
    have hi' : Out (rads ζ) (rdots ζ) i a := by simpa using hi
    have := hrd i hi'
    show rdot i (sclS lam (ζ (a + 0 / (lam * Real.sqrt lam)))) = 0
    rw [zero_div, add_zero, rdot_sclS hl]
    rw [show rdot i (ζ a) = 0 from this]
    simp
  · intro t ht
    show 1 ≤ dmin (sclS lam (ζ (a + t / (lam * Real.sqrt lam))))
    rw [dmin_sclS hl]
    have := hmin _ (hτmem t ht)
    nlinarith
  · refine ⟨(tp - a) * (lam * Real.sqrt lam), ⟨mul_nonneg (sub_nonneg.2 htp.1) hk.le, ?_⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [htp.2]) hk.le
    · show 16 ≤ dmin (sclS lam (ζ (a + (tp - a) * (lam * Real.sqrt lam) / (lam * Real.sqrt lam))))
      rw [mul_div_cancel_right₀ _ hk.ne', add_sub_cancel, dmin_sclS hl]
      nlinarith
  · intro t ht i hi
    have hτ' : a + t / (lam * Real.sqrt lam) ∈ Ico a L := by
      refine ⟨by have := div_nonneg ht.1 hk.le; linarith, ?_⟩
      have : t / (lam * Real.sqrt lam) < L - a := by
        rw [div_lt_iff₀ hk]; exact ht.2
      linarith
    have hi' := (sr_scaled_act hl ζ (fun t => a + t / (lam * Real.sqrt lam)) i t).1 hi
    have := hPpos _ hτ' i hi'
    show 0 < P x y i (sclS lam (ζ (a + t / (lam * Real.sqrt lam))))
    rw [P_sclS hl]
    positivity
  · intro i hi
    rw [sr_scaled_inc hl ζ (fun t => a + t / (lam * Real.sqrt lam))] at hi
    have e : a + (L - a) * (lam * Real.sqrt lam) / (lam * Real.sqrt lam) = L := by
      rw [mul_div_cancel_right₀ _ hk.ne']; ring
    have hi' : Inc (rads ζ) (rdots ζ) i L := by simpa only [e] using hi
    have h1 := hPL i hi'
    show P x y i (sclS lam (ζ (a + (L - a) * (lam * Real.sqrt lam) / (lam * Real.sqrt lam)))) ≤ 1 / 2
    rw [e, P_sclS hl]
    have h2 : Real.sqrt lam * Real.sqrt (dmin (ζ a)) = 1 := by
      rw [← Real.sqrt_mul hl.le, hlam, Real.sqrt_one]
    calc Real.sqrt lam * P x y i (ζ L) ≤ Real.sqrt lam * (Real.sqrt (dmin (ζ a)) / 2) :=
          mul_le_mul_of_nonneg_left h1 hsl.le
      _ = 1 / 2 := by rw [← mul_div_assoc, h2]

end ACS4.Short
