import ACS4.ShortDefs
import ACS4.ShortTwoBranch
import ACS4.ShortBounds
import ACS4.ShortJacobi
import ACS4.ShortCalc
import ACS4.ShortAngle

/-!
# ShortImpulse: the initial speed and the impulse (Lemmas 3.11 and 3.12)

On a normalized window the integrated perturbation `E = ∫|f|` is at most `max(V, 3/2)/25` and the speed is
controlled by `Z`.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS}

/-! ## Generic calculus helpers -/

private theorem imp_dt_eq_inner (z w : ℂ) : dt z w = inner ℝ z w := by
  simp [dt, Complex.inner, mul_comm]

private theorem imp_dt_comm (a b : ℂ) : dt a b = dt b a := by
  rw [imp_dt_eq_inner, imp_dt_eq_inner, real_inner_comm]

private theorem imp_abs_dt_le (a b : ℂ) : |dt a b| ≤ ‖a‖ * ‖b‖ := by
  rw [imp_dt_eq_inner]; exact abs_real_inner_le_norm a b

private theorem imp_mono {f f' : ℝ → ℝ} {a b : ℝ}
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

private theorem imp_anti {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Icc a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have := imp_mono (f := fun t => -f t) (f' := fun t => -f' t) (a := a) (b := b)
    (fun t ht => (hd t ht).neg) (fun t ht => by linarith [hp t ht])
  intro s hs t ht hst
  have h2 : -f s ≤ -f t := this hs ht hst
  linarith

/-- FTC for an integrand continuous on an open set containing `[0,L]`. -/
private theorem imp_ftc {g : ℝ → ℝ} {U : Set ℝ} {L : ℝ} (hU : IsOpen U) (hL : Icc 0 L ⊆ U)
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

private theorem imp_ftc_mono {g : ℝ → ℝ} {U : Set ℝ} {L : ℝ} (hU : IsOpen U) (hL : Icc 0 L ⊆ U)
    (hg : ContinuousOn g U) (hg0 : ∀ t ∈ Icc 0 L, 0 ≤ g t) :
    MonotoneOn (fun u => ∫ τ in (0 : ℝ)..u, g τ) (Icc 0 L) :=
  imp_mono (fun _ ht => imp_ftc hU hL hg ht) hg0

private theorem imp_hasDerivAt_Zsq_false {w : ℝ → HS} {t : ℝ}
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
    rw [field_snd1, dt_add_right, dt_smul_right, K, dt_smul_right, imp_dt_comm (w t).2.1 (w t).1]
    ring
  have hin2 : inner ℝ (w t).2.1 (field x y (w t)).2.1 = dt (w t).2.1 (field x y (w t)).2.1 :=
    (imp_dt_eq_inner _ _).symm
  simp only [rdot, view_false, r_false]
  rw [hin2, hk]
  field_simp
  ring



private theorem imp_hasDerivAt_Zsq (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    HasDerivAt (fun τ => Zsq x y i (ζ τ)) (2 * dt (view i (ζ t)).2.1 (fpert x y i (ζ t))) t := by
  cases i
  · exact imp_hasDerivAt_Zsq_false (hT.deriv t ht) (hT.free t ht)
  · have hv := hasDerivAt_view (hT.deriv t ht)
    rw [← field_swap] at hv
    have H := imp_hasDerivAt_Zsq_false (w := fun τ => view true (ζ τ)) (x := y) (y := x) hv
      ((Free_view _).2 (hT.free t ht))
    have e1 : (fun τ => Zsq x y true (ζ τ)) = fun τ => Zsq y x false (view true (ζ τ)) := by
      funext τ; exact Zsq_swap x y _
    rw [e1, fpert_swap]
    exact H

private theorem imp_mI_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : 0 ≤ mI x y i := by
  cases i <;> simp [hx, hy]

private theorem imp_mJ_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : 0 ≤ mJ x y i :=
  imp_mI_nonneg hx hy _

private theorem imp_r_pos {s : HS} (hf : Free s) (i : Bool) : 0 < r i s := by
  cases i
  · exact norm_pos_iff.2 hf.1
  · simp only [r_true]; exact norm_pos_iff.2 hf.2.1

private theorem imp_norm_le_Zsq (hx : 0 ≤ x) (hy : 0 ≤ y) {s : HS} (i : Bool) (hr : 1 ≤ r i s) :
    ‖(view i s).2.1‖ ^ 2 ≤ Zsq x y i s := by
  unfold Zsq
  have h1 : 0 ≤ 1 - 1 / r i s := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hr
  have h2 := imp_mI_nonneg hx hy i
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 + mI x y i)) h1]

private theorem imp_cont_fpertNorm (hT : Traj x y I ζ) (i : Bool) :
    ContinuousOn (fun τ => ‖fpert x y i (ζ τ)‖) I :=
  fun t ht => (continuousAt_fpert_norm hT ht i).continuousWithinAt

private theorem imp_Z_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (hT : Traj x y I ζ) {L : ℝ} (hL : 0 ≤ L)
    (hsub : Icc 0 L ⊆ I) (i : Bool) (hr1 : ∀ t ∈ Icc 0 L, 1 ≤ r i (ζ t)) :
    ∀ t ∈ Icc 0 L, |Real.sqrt (Zsq x y i (ζ t)) - Real.sqrt (Zsq x y i (ζ 0))| ≤ Eint x y i ζ t := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hZ0 : ∀ t ∈ Icc 0 L, 0 ≤ Zsq x y i (ζ t) := fun t ht =>
    (sq_nonneg _).trans (imp_norm_le_Zsq hx hy i (hr1 t ht))
  have hnorm : ∀ t ∈ Icc 0 L, ‖(view i (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i (ζ t)) := fun t ht =>
    Real.le_sqrt_of_sq_le (imp_norm_le_Zsq hx hy i (hr1 t ht))
  have hE : ∀ t ∈ Icc 0 L, HasDerivAt (Eint x y i ζ) ‖fpert x y i (ζ t)‖ t := fun t ht =>
    imp_ftc hT.isOpen hsub (imp_cont_fpertNorm hT i) ht
  have hE0 : Eint x y i ζ 0 = 0 := by simp [Eint]
  have hEmono : MonotoneOn (Eint x y i ζ) (Icc 0 L) :=
    imp_mono hE (fun t _ => norm_nonneg _)
  have hEnn : ∀ t ∈ Icc 0 L, 0 ≤ Eint x y i ζ t := fun t ht => by
    have := hEmono h0L ht ht.1
    linarith
  -- regularised bound
  have key : ∀ η : ℝ, 0 < η → ∀ t ∈ Icc 0 L,
      |Real.sqrt (Zsq x y i (ζ t) + η ^ 2) - Real.sqrt (Zsq x y i (ζ 0) + η ^ 2)| ≤ Eint x y i ζ t := by
    intro η hη
    set F : ℝ → ℝ := fun τ => Real.sqrt (Zsq x y i (ζ τ) + η ^ 2) with hF
    have hFpos : ∀ t ∈ Icc 0 L, 0 < F t := fun t ht =>
      Real.sqrt_pos.2 (by have := hZ0 t ht; positivity)
    set F' : ℝ → ℝ := fun t => 2 * dt (view i (ζ t)).2.1 (fpert x y i (ζ t)) / (2 * F t) with hF'
    have hFd : ∀ t ∈ Icc 0 L, HasDerivAt F (F' t) t := fun t ht =>
      ((imp_hasDerivAt_Zsq hT (hsub ht) i).add_const (η ^ 2)).sqrt
        (ne_of_gt (by have := hZ0 t ht; positivity))
    have hbd : ∀ t ∈ Icc 0 L, |F' t| ≤ ‖fpert x y i (ζ t)‖ := by
      intro t ht
      have hp := hFpos t ht
      have hle : ‖(view i (ζ t)).2.1‖ ≤ F t :=
        (hnorm t ht).trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η]))
      simp only [hF']
      have e : 2 * dt (view i (ζ t)).2.1 (fpert x y i (ζ t)) / (2 * F t) =
          dt (view i (ζ t)).2.1 (fpert x y i (ζ t)) / F t := by field_simp
      rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      calc |dt (view i (ζ t)).2.1 (fpert x y i (ζ t))|
          ≤ ‖(view i (ζ t)).2.1‖ * ‖fpert x y i (ζ t)‖ := imp_abs_dt_le _ _
        _ ≤ F t * ‖fpert x y i (ζ t)‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ‖fpert x y i (ζ t)‖ * F t := mul_comm _ _
    have hA : AntitoneOn (fun t => F t - Eint x y i ζ t) (Icc 0 L) :=
      imp_anti (f' := fun t => F' t - ‖fpert x y i (ζ t)‖)
        (fun t ht => (hFd t ht).sub (hE t ht))
        (fun t ht => by linarith [(abs_le.1 (hbd t ht)).2])
    have hM : MonotoneOn (fun t => F t + Eint x y i ζ t) (Icc 0 L) :=
      imp_mono (f' := fun t => F' t + ‖fpert x y i (ζ t)‖)
        (fun t ht => (hFd t ht).add (hE t ht))
        (fun t ht => by linarith [(abs_le.1 (hbd t ht)).1])
    intro t ht
    have h1 := hA h0L ht ht.1
    have h2 := hM h0L ht ht.1
    simp only [hE0] at h1 h2
    rw [abs_le]
    constructor <;> simp only [hF] at h1 h2 ⊢ <;> linarith
  intro t ht
  have sq_le : ∀ a : ℝ, 0 ≤ a → ∀ η : ℝ, 0 < η →
      Real.sqrt a ≤ Real.sqrt (a + η ^ 2) ∧ Real.sqrt (a + η ^ 2) ≤ Real.sqrt a + η := by
    intro a ha η hη
    refine ⟨Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η]), ?_⟩
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, sq_nonneg η]
  rw [abs_le]
  have hEt := hEnn t ht
  have hmain : ∀ η : ℝ, 0 < η →
      Real.sqrt (Zsq x y i (ζ t)) - Real.sqrt (Zsq x y i (ζ 0)) ≤ Eint x y i ζ t + η ∧
      Real.sqrt (Zsq x y i (ζ 0)) - Real.sqrt (Zsq x y i (ζ t)) ≤ Eint x y i ζ t + η := by
    intro η hη
    have k := abs_le.1 (key η hη t ht)
    have a1 := sq_le _ (hZ0 t ht) η hη
    have a2 := sq_le _ (hZ0 0 h0L) η hη
    constructor <;> linarith [k.1, k.2, a1.1, a1.2, a2.1, a2.2]
  constructor
  · have := le_of_forall_pos_le_add (a := Real.sqrt (Zsq x y i (ζ 0)) - Real.sqrt (Zsq x y i (ζ t)))
      (b := Eint x y i ζ t) (fun η hη => (hmain η hη).2)
    linarith
  · exact le_of_forall_pos_le_add (fun η hη => (hmain η hη).1)

private theorem imp_dmin_eq {i : Bool} {t : ℝ} (h : Act (rads ζ) i t) :
    dmin (ζ t) = r i (ζ t) := by
  have := sb_dmin_eq h
  rwa [dminF_rads] at this

private theorem imp_dmin_le_r (t : ℝ) (i : Bool) : dmin (ζ t) ≤ r i (ζ t) := by
  have := sb_dmin_le (rads ζ) i t
  rwa [dminF_rads] at this

private theorem imp_mJ_le (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : mJ x y i ≤ x + y := by
  cases i <;> simp [mJ, mI] <;> linarith

private theorem imp_hcos (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    dt (ζ t).1 (ζ t).2.2.1 ≤ ‖(ζ t).1‖ * ‖(ζ t).2.2.1‖ / 2 :=
  cos_cond_of_Theta (hW.traj.free t (hW.sub ht)) (hW.good t ht) hx hy hm (hW.angle t ht)

theorem window_start (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    r i0 (ζ 0) = 1 ∧ rdot i0 (ζ 0) = 0 ∧ 0 < h i0 (ζ 0) ∧
      1 - 6 / 5 * (x + y) ≤ h i0 (ζ 0) ^ 2 ∧ h i0 (ζ 0) ≤ P x y i0 (ζ 0) ∧
      ‖(view i0 (ζ 0)).2.1‖ = h i0 (ζ 0) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hW.L_pos.le⟩
  have hact0 : Act (rads ζ) i0 0 := sb_act_of_out hi0
  have hr1 : r i0 (ζ 0) = 1 := by rw [← imp_dmin_eq hact0]; exact hW.d0
  have hrd : rdot i0 (ζ 0) = 0 := hW.out0 i0 hi0
  have hP : 0 < P x y i0 (ζ 0) := hW.Ppos 0 ⟨le_rfl, hW.L_pos⟩ i0 hact0
  obtain ⟨hh0, hhP⟩ := h_le_P hx hy hm i0 hP.le
  have hfree := hW.traj.free 0 (hW.sub h0L)
  -- second-order condition at the minimum
  have hsec : 0 ≤ rddot x y i0 (ζ 0) := by
    have := second_order_min (ρ := rads ζ) (ρ' := rdots ζ)
      (ρ'' := fun i t => rddot x y i (ζ t)) (t := 0) (i := i0)
      (by
        filter_upwards [hW.traj.isOpen.mem_nhds (hW.sub h0L)] with τ hτ
        exact hasDerivAt_r hW.traj hτ i0)
      (hasDerivAt_rdot hW.traj (hW.sub h0L) i0) hrd
      (by
        filter_upwards [Ioo_mem_nhdsGT hW.L_pos] with τ hτ
        have h1 : 1 ≤ dmin (ζ τ) := hW.dge τ ⟨hτ.1.le, hτ.2.le⟩
        have h2 := imp_dmin_le_r (ζ := ζ) τ i0
        show r i0 (ζ 0) ≤ r i0 (ζ τ)
        linarith)
    exact this
  have hcos := imp_hcos hx hy hm hW h0L
  have hfp := fpert_bound hx hy hfree hcos i0
  have hR : 1 ≤ r (!i0) (ζ 0) := by
    have h1 := imp_dmin_le_r (ζ := ζ) 0 (!i0)
    have h2 : dmin (ζ 0) = 1 := hW.d0
    linarith
  have hmJ0 := imp_mJ_nonneg hx.le hy.le i0
  have hmJ1 := imp_mJ_le hx.le hy.le i0
  have hmI0 := imp_mI_nonneg hx.le hy.le i0
  have hfp' : ‖fpert x y i0 (ζ 0)‖ ≤ 6 / 5 * mJ x y i0 := by
    refine hfp.trans ?_
    have : 1 ≤ r (!i0) (ζ 0) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hu1 : ‖(view i0 (ζ 0)).1‖ = 1 := hr1
  have hdtf : dt (view i0 (ζ 0)).1 (fpert x y i0 (ζ 0)) ≤ 6 / 5 * mJ x y i0 := by
    have := imp_abs_dt_le (view i0 (ζ 0)).1 (fpert x y i0 (ζ 0))
    rw [hu1, one_mul] at this
    exact (le_abs_self _).trans (this.trans hfp')
  have hh2 : 1 - 6 / 5 * (x + y) ≤ h i0 (ζ 0) ^ 2 := by
    have : rddot x y i0 (ζ 0) = h i0 (ζ 0) ^ 2 - (1 + mI x y i0) +
        dt (view i0 (ζ 0)).1 (fpert x y i0 (ζ 0)) := by
      unfold rddot; rw [hr1]; ring
    linarith
  have hhpos : 0 < h i0 (ζ 0) := by
    rcases hh0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hh2; nlinarith
  refine ⟨hr1, hrd, hhpos, hh2, hhP, ?_⟩
  have key := dt_sq_add_cr_sq (view i0 (ζ 0)).1 (view i0 (ζ 0)).2.1
  have hdt0 : dt (view i0 (ζ 0)).1 (view i0 (ζ 0)).2.1 = 0 := by
    have : rdot i0 (ζ 0) = dt (view i0 (ζ 0)).1 (view i0 (ζ 0)).2.1 / r i0 (ζ 0) := rfl
    rw [hrd, hr1, div_one] at this
    exact this.symm
  have hcr : cr (view i0 (ζ 0)).1 (view i0 (ζ 0)).2.1 = -h i0 (ζ 0) := by simp [h]
  rw [hdt0, hcr, hu1] at key
  have : ‖(view i0 (ζ 0)).2.1‖ ^ 2 = h i0 (ζ 0) ^ 2 := by nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) hh0).1 this

private theorem imp_dmin_pos {s : HS} (hf : Free s) : 0 < dmin s :=
  lt_min (norm_pos_iff.2 hf.1) (norm_pos_iff.2 hf.2.1)

private theorem imp_cont_invd2 (hT : Traj x y I ζ) :
    ContinuousOn (fun τ => 1 / dminF (rads ζ) τ ^ 2) I := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  simp only [dminF_rads]
  exact continuousAt_const.div ((continuousAt_dmin hT ht).pow 2)
    (pow_ne_zero 2 (imp_dmin_pos (hT.free t ht)).ne')

private theorem imp_hasDerivAt_S (hT : Traj x y I ζ) {L : ℝ} (hsub : Icc 0 L ⊆ I) {t : ℝ}
    (ht : t ∈ Icc 0 L) :
    HasDerivAt (fun u => Sclock (rads ζ) 0 u) (1 / dminF (rads ζ) t ^ 2) t :=
  imp_ftc hT.isOpen hsub (imp_cont_invd2 hT) ht

/-- `√Zsq` at the start equals `V`. -/
private theorem imp_Zsq0 (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    Real.sqrt (Zsq x y i0 (ζ 0)) = h i0 (ζ 0) := by
  obtain ⟨hr1, -, hpos, -, -, hnorm⟩ := window_start hx hy hm hW hi0
  have : Zsq x y i0 (ζ 0) = h i0 (ζ 0) ^ 2 := by
    unfold Zsq; rw [hr1, hnorm]; ring
  rw [this]
  exact Real.sqrt_sq hpos.le

private theorem imp_r_ge_one {L : ℝ} (hW : Window x y I ζ L) (i : Bool) :
    ∀ t ∈ Icc 0 L, 1 ≤ r i (ζ t) := fun t ht =>
  (hW.dge t ht).trans (imp_dmin_le_r t i)

/-- speed bound: `β |u̇_k| ≤ W + E`. -/
private theorem imp_speed (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    ∀ t ∈ Icc 0 L, ∀ k : Bool, mJ x y i0 / (x + y) * ‖(view k (ζ t)).2.1‖ ≤
      max (h i0 (ζ 0)) (3 / 2) + Eint x y i0 ζ L := by
  intro t ht k
  have hm0 : 0 < x + y := by linarith
  have hβ0 : 0 ≤ mJ x y i0 / (x + y) := div_nonneg (imp_mJ_nonneg hx.le hy.le i0) hm0.le
  have hβ1 : mJ x y i0 / (x + y) ≤ 1 := by
    rw [div_le_one hm0]; exact imp_mJ_le hx.le hy.le i0
  have hWge : h i0 (ζ 0) ≤ max (h i0 (ζ 0)) (3 / 2) := le_max_left _ _
  have hWge' : (3 / 2 : ℝ) ≤ max (h i0 (ζ 0)) (3 / 2) := le_max_right _ _
  have hL0 : 0 ≤ L := hW.L_pos.le
  have hE0 : Eint x y i0 ζ 0 = 0 := by simp [Eint]
  have hEmono : MonotoneOn (Eint x y i0 ζ) (Icc 0 L) :=
    imp_ftc_mono hW.traj.isOpen hW.sub (imp_cont_fpertNorm hW.traj i0) (fun _ _ => norm_nonneg _)
  have hEL : Eint x y i0 ζ t ≤ Eint x y i0 ζ L := hEmono ht ⟨hL0, le_rfl⟩ ht.2
  have hEt : 0 ≤ Eint x y i0 ζ t := by
    have := hEmono ⟨le_rfl, hL0⟩ ht ht.1
    linarith
  rcases sb_bool k i0 with hk | hk
  · subst hk
    have hZ := imp_Z_bound hx.le hy.le hW.traj hL0 hW.sub k (imp_r_ge_one hW k) t ht
    rw [imp_Zsq0 hx hy hm hW hi0] at hZ
    have hn : ‖(view k (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y k (ζ t)) :=
      Real.le_sqrt_of_sq_le (imp_norm_le_Zsq hx.le hy.le k (imp_r_ge_one hW k t ht))
    have h1 : ‖(view k (ζ t)).2.1‖ ≤ max (h k (ζ 0)) (3 / 2) + Eint x y k ζ L := by
      have := (abs_le.1 hZ).2
      linarith
    calc mJ x y k / (x + y) * ‖(view k (ζ t)).2.1‖ ≤ 1 * ‖(view k (ζ t)).2.1‖ :=
          mul_le_mul_of_nonneg_right hβ1 (norm_nonneg _)
      _ ≤ _ := by linarith
  · subst hk
    have hf := hW.traj.free t (hW.sub ht)
    have hkin := kinetic_bound hx hy hm hf (hW.traj.energy t (hW.sub ht)) (imp_hcos hx hy hm hW ht)
      (!i0)
    have hd1 : 1 ≤ dmin (ζ t) := hW.dge t ht
    have hmI : mI x y (!i0) = mJ x y i0 := rfl
    rw [hmI] at hkin
    have hkin2 : mJ x y i0 * ‖(view (!i0) (ζ t)).2.1‖ ^ 2 ≤ 21 / 10 * (x + y) := by
      refine hkin.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hmJ0 := imp_mJ_nonneg hx.le hy.le i0
    have hmJ1 := imp_mJ_le hx.le hy.le i0
    set nu := ‖(view (!i0) (ζ t)).2.1‖ with hnu
    have hnu0 : 0 ≤ nu := norm_nonneg _
    have hsq : (mJ x y i0 * nu) ^ 2 ≤ (3 / 2 * (x + y)) ^ 2 := by
      have : (mJ x y i0 * nu) ^ 2 = mJ x y i0 * (mJ x y i0 * nu ^ 2) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hkin2 hmJ0]
    have h3 : mJ x y i0 * nu ≤ 3 / 2 * (x + y) :=
      le_of_sq_le_sq hsq (by positivity)
    have : mJ x y i0 / (x + y) * nu ≤ 3 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm0]; linarith
    linarith

private theorem imp_Fz_le_Theta (x y : ℝ) (k : Bool) (s : HS) :
    Fz (mI x y k) (theta x y k s) ≤ Theta x y s := by
  cases k
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem imp_abs_rdot_le (k : Bool) (s : HS) (hf : Free s) :
    |rdot k s| ≤ ‖(view k s).2.1‖ := by
  have hr : 0 < r k s := imp_r_pos hf k
  unfold rdot
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have := imp_abs_dt_le (view k s).1 (view k s).2.1
  have e : r k s = ‖(view k s).1‖ := rfl
  rw [e, mul_comm]
  exact this

/-- the integrated radial inequality across switches: `β S ≤ (16/5)(W+E)`. -/
private theorem imp_beta_S (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    mJ x y i0 / (x + y) * Sclock (rads ζ) 0 L ≤
      16 / 5 * (max (h i0 (ζ 0)) (3 / 2) + Eint x y i0 ζ L) := by
  have hm0 : 0 < x + y := by linarith
  have hβ0 : 0 ≤ mJ x y i0 / (x + y) := div_nonneg (imp_mJ_nonneg hx.le hy.le i0) hm0.le
  set β := mJ x y i0 / (x + y) with hβ
  set Wc := max (h i0 (ζ 0)) (3 / 2) + Eint x y i0 ζ L with hWc
  have hL0 : 0 ≤ L := hW.L_pos.le
  have hE0 : Eint x y i0 ζ 0 = 0 := by simp [Eint]
  have hEmono : MonotoneOn (Eint x y i0 ζ) (Icc 0 L) :=
    imp_ftc_mono hW.traj.isOpen hW.sub (imp_cont_fpertNorm hW.traj i0) (fun _ _ => norm_nonneg _)
  have hEL0 : 0 ≤ Eint x y i0 ζ L := by
    have := hEmono ⟨le_rfl, hL0⟩ ⟨hL0, le_rfl⟩ hL0
    linarith
  have hWc0 : 0 ≤ Wc := by
    have := le_max_right (h i0 (ζ 0)) (3 / 2)
    rw [hWc]; linarith
  have hm1 : 0 < 1 - (x + y) := by linarith
  set C := Wc / (1 - (x + y)) with hC
  have hC0 : 0 ≤ C := div_nonneg hWc0 hm1.le
  have hCm : C * (1 - (x + y)) = Wc := by rw [hC]; field_simp
  have hspeed := imp_speed hx hy hm hW hi0
  have hT := hW.traj
  have hsub := hW.sub
  -- the functions
  let g : Bool → ℝ → ℝ := fun k t => -β * rdot k (ζ t) +
    (-(β * (1 - 6 / 5 * (x + y)))) * Sclock (rads ζ) 0 t + C * Fz (mI x y k) (theta x y k (ζ t))
  let g' : Bool → ℝ → ℝ := fun k t => -β * rddot x y k (ζ t) +
    (-(β * (1 - 6 / 5 * (x + y)))) * (1 / dminF (rads ζ) t ^ 2) +
    C * (Fd (mI x y k) (theta x y k (ζ t)) * (thetaRate x y k (ζ t) * h k (ζ t)))
  have hgd : ∀ k, ∀ t ∈ Icc 0 L, HasDerivAt (g k) (g' k t) t := by
    intro k t ht
    have h1 := (hasDerivAt_rdot hT (hsub ht) k).const_mul (-β)
    have h2 := (imp_hasDerivAt_S hT hsub ht).const_mul (-(β * (1 - 6 / 5 * (x + y))))
    have h3 := (hasDerivAt_Ftheta hx hy hm hT (hsub ht) (hW.good t ht) k).const_mul C
    exact (h1.add h2).add h3
  have hcont : ∀ k, ContinuousOn (fun t => g' k t - (fun _ : ℝ => (0 : ℝ)) t) (Icc 0 L) := by
    intro k t ht
    apply ContinuousAt.continuousWithinAt
    have c1 := (continuousAt_rddot hT (hsub ht) k).const_mul (-β)
    have c2 := ((imp_cont_invd2 hT).continuousAt (hT.isOpen.mem_nhds (hsub ht))).const_mul
      (-(β * (1 - 6 / 5 * (x + y))))
    have c3 := ((continuousAt_Fdtheta hx hy hm hT (hsub ht) (hW.good t ht) k).mul
      ((continuousAt_thetaRate hx hy hT (hsub ht) (hW.good t ht) k).mul
        (continuousAt_h hT (hsub ht) k))).const_mul C
    exact ((c1.add c2).add c3).sub continuousAt_const
  have hrate : ∀ t ∈ Ico 0 L, ∀ k, Out (rads ζ) (rdots ζ) k t →
      (fun _ : ℝ => (0 : ℝ)) t ≤ g' k t := by
    intro t ht k hk
    have htI : t ∈ Icc 0 L := ⟨ht.1, ht.2.le⟩
    have hact : r k (ζ t) ≤ r (!k) (ζ t) := sb_act_of_out hk
    have hf := hT.free t (hsub htI)
    have hg := hW.good t htI
    have hP := hW.Ppos t ht k hact
    obtain ⟨hh0, -⟩ := h_le_P hx hy hm k hP.le
    have hcos := imp_hcos hx hy hm hW htI
    have hrd := rddot_impulse hx hy hm hf hg hcos k hact hh0
    have hth := (Thetadot_bounds hx hy hm hf hg k hact hP.le).1
    have hd : dminF (rads ζ) t = r k (ζ t) := by
      rw [dminF_rads]; exact imp_dmin_eq hact
    have hrpos : 0 < r k (ζ t) := imp_r_pos hf k
    simp only [g', hd]
    set q := h k (ζ t) / r k (ζ t) ^ 2 with hq
    have hq0 : 0 ≤ q := div_nonneg hh0 (by positivity)
    set nu := ‖(view k (ζ t)).2.1‖ with hnu
    set T := Fd (mI x y k) (theta x y k (ζ t)) * (thetaRate x y k (ζ t) * h k (ζ t)) with hTT
    have e1 : nu * h k (ζ t) / r k (ζ t) ^ 2 = nu * q := by rw [hq]; ring
    have e2 : (1 - 6 / 5 * (x + y)) / r k (ζ t) ^ 2 = (1 - 6 / 5 * (x + y)) * (1 / r k (ζ t) ^ 2) := by
      ring
    have e3 : (1 - (x + y)) * h k (ζ t) / r k (ζ t) ^ 2 = (1 - (x + y)) * q := by rw [hq]; ring
    rw [e1, e2] at hrd
    rw [e3] at hth
    have hsp := hspeed t htI k
    have b1 : β * nu * q ≤ Wc * q := mul_le_mul_of_nonneg_right hsp hq0
    have b2 : C * ((1 - (x + y)) * q) ≤ C * T := mul_le_mul_of_nonneg_left hth hC0
    have b3 : β * rddot x y k (ζ t) ≤ β * (nu * q - (1 - 6 / 5 * (x + y)) * (1 / r k (ζ t) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0
    have b4 : C * ((1 - (x + y)) * q) = Wc * q := by rw [← hCm]; ring
    nlinarith [b1, b2, b3, b4]
  have htie : ∀ t ∈ Ioc 0 L, ∀ k, rads ζ k t = rads ζ (!k) t →
      rdots ζ k t ≤ rdots ζ (!k) t → g (!k) t ≤ g k t := by
    intro t ht k hk hle
    have htI : t ∈ Icc 0 L := ⟨ht.1.le, ht.2⟩
    have heq : ‖(ζ t).1‖ = ‖(ζ t).2.2.1‖ := by
      cases k <;> simp [rads, r] at hk <;> simp [hk]
    have hF := F_eq_phi_of_tie (hT.free t (hsub htI)) (hW.good t htI) hx hy hm heq
    have hFk := hF k
    have hFk' := hF (!k)
    have h1 : β * rdot k (ζ t) ≤ β * rdot (!k) (ζ t) := mul_le_mul_of_nonneg_left hle hβ0
    simp only [g]
    have : Fz (mI x y (!k)) (theta x y (!k) (ζ t)) = Fz (mI x y k) (theta x y k (ζ t)) := by
      rw [hFk, hFk']
    rw [this]
    linarith
  have hinit : ∀ k, Out (rads ζ) (rdots ζ) k 0 → (fun _ : ℝ => (0 : ℝ)) 0 ≤ g k 0 := by
    intro k hk
    have hrd := hW.out0 k hk
    have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL0⟩
    have hf := hT.free 0 (hsub h0L)
    have hg := hW.good 0 h0L
    have hth := (theta_mem hf hg hx.le hy.le k).1
    have hm0k := imp_mI_nonneg hx.le hy.le k
    have hm1k : mI x y k ≤ 1 / 100 := by
      cases k <;> simp <;> linarith
    have hF0 : 0 ≤ Fz (mI x y k) (theta x y k (ζ 0)) := by
      have := (Fz_strictMono hm0k hm1k).monotone hth
      have h00 : Fz (mI x y k) 0 = 0 := by simp [Fz]
      rw [h00] at this; exact this
    simp only [g, hrd, Sclock, intervalIntegral.integral_same]
    nlinarith [mul_nonneg hC0 hF0]
  obtain ⟨-, hinc⟩ := two_branch (ρ := rads ζ) (ρ' := rdots ζ) (g := g) (g' := g')
    (Λ := fun _ => 0) (lam := fun _ => 0) hL0
    (fun k t ht => hasDerivAt_r hT (hsub ht) k) hgd (fun t _ => hasDerivAt_const t 0) hcont hrate
    htie hinit
  obtain ⟨k, hk⟩ := exists_inc (rads ζ) (rdots ζ) L
  have hLI : (L : ℝ) ∈ Icc 0 L := ⟨hL0, le_rfl⟩
  have hg0 : 0 ≤ g k L := hinc L ⟨hW.L_pos, le_rfl⟩ k hk
  simp only [g] at hg0
  have hf := hT.free L (hsub hLI)
  have hrdot : -β * rdot k (ζ L) ≤ Wc := by
    have h1 := imp_abs_rdot_le k (ζ L) hf
    have h2 := hspeed L hLI k
    have h3 : β * |rdot k (ζ L)| ≤ β * ‖(view k (ζ L)).2.1‖ := mul_le_mul_of_nonneg_left h1 hβ0
    have h4 : -β * rdot k (ζ L) ≤ β * |rdot k (ζ L)| := by
      have := neg_abs_le (rdot k (ζ L))
      nlinarith [mul_nonneg hβ0 (abs_nonneg (rdot k (ζ L)))]
    linarith
  have hFle : Fz (mI x y k) (theta x y k (ζ L)) ≤ 2 * Real.pi / 3 :=
    (imp_Fz_le_Theta x y k (ζ L)).trans (hW.angle L hLI)
  have hCF : C * Fz (mI x y k) (theta x y k (ζ L)) ≤ C * (2 * Real.pi / 3) :=
    mul_le_mul_of_nonneg_left hFle hC0
  have hCpi : C * (2 * Real.pi / 3) = Wc * ((2 * Real.pi / 3) / (1 - (x + y))) := by
    rw [hC]; ring
  set S := Sclock (rads ζ) 0 L with hS
  set q := 1 + (2 * Real.pi / 3) / (1 - (x + y)) with hq
  have hmain : β * S * (1 - 6 / 5 * (x + y)) ≤ Wc * q := by
    have : Wc * q = Wc + Wc * ((2 * Real.pi / 3) / (1 - (x + y))) := by rw [hq]; ring
    rw [this]
    nlinarith [hCF, hCpi, hrdot, hg0]
  have hN6 := num_N6 (m := x + y) hm0.le hm
  have hpos : 0 < 1 - 6 / 5 * (x + y) := by linarith
  have hq' : q ≤ 16 / 5 * (1 - 6 / 5 * (x + y)) := by
    rw [hq]; exact (div_le_iff₀ hpos).1 hN6
  have : β * S * (1 - 6 / 5 * (x + y)) ≤ 16 / 5 * Wc * (1 - 6 / 5 * (x + y)) := by
    nlinarith [mul_le_mul_of_nonneg_left hq' hWc0]
  exact le_of_mul_le_mul_right this hpos

private theorem imp_E_le (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) (i0 : Bool) :
    Eint x y i0 ζ L ≤ 6 / 5 * mJ x y i0 * Sclock (rads ζ) 0 L := by
  have hL0 : 0 ≤ L := hW.L_pos.le
  have hT := hW.traj
  have hsubI : uIcc (0 : ℝ) L ⊆ I := by
    rw [uIcc_of_le hL0]; exact hW.sub
  have hint1 : IntervalIntegrable (fun τ => ‖fpert x y i0 (ζ τ)‖) MeasureTheory.volume 0 L :=
    ((imp_cont_fpertNorm hT i0).mono hsubI).intervalIntegrable
  have hint2 : IntervalIntegrable (fun τ => 6 / 5 * mJ x y i0 * (1 / dminF (rads ζ) τ ^ 2))
      MeasureTheory.volume 0 L :=
    ((continuousOn_const.mul (imp_cont_invd2 hT)).mono hsubI).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hL0 hint1 hint2 (by
    intro t ht
    have hf := hT.free t (hW.sub ht)
    have hfp := fpert_bound hx hy hf (imp_hcos hx hy hm hW ht) i0
    have hdp := imp_dmin_pos hf
    have hle : dmin (ζ t) ≤ r (!i0) (ζ t) := imp_dmin_le_r t (!i0)
    have hsq : dmin (ζ t) ^ 2 ≤ r (!i0) (ζ t) ^ 2 := by nlinarith
    have hmJ0 := imp_mJ_nonneg hx.le hy.le i0
    simp only [dminF_rads]
    refine hfp.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsq)
      (by positivity))
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono

theorem impulse (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    Eint x y i0 ζ L ≤ 1 / 25 * max (h i0 (ζ 0)) (3 / 2) ∧
      ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t := by
  have hL0 : 0 ≤ L := hW.L_pos.le
  have hm0 : 0 < x + y := by linarith
  have hE0 : Eint x y i0 ζ 0 = 0 := by simp [Eint]
  have hEmono : MonotoneOn (Eint x y i0 ζ) (Icc 0 L) :=
    imp_ftc_mono hW.traj.isOpen hW.sub (imp_cont_fpertNorm hW.traj i0) (fun _ _ => norm_nonneg _)
  have hEL0 : 0 ≤ Eint x y i0 ζ L := by
    have := hEmono ⟨le_rfl, hL0⟩ ⟨hL0, le_rfl⟩ hL0
    linarith
  refine ⟨?_, ?_⟩
  · have h1 := imp_beta_S hx hy hm hW hi0
    have h2 := imp_E_le hx hy hm hW i0
    set S := Sclock (rads ζ) 0 L
    set E := Eint x y i0 ζ L
    set Wm := max (h i0 (ζ 0)) (3 / 2)
    have hβ : mJ x y i0 = mJ x y i0 / (x + y) * (x + y) := by field_simp
    have hW0 : 0 ≤ Wm := by have := le_max_right (h i0 (ζ 0)) (3 / 2); linarith
    have h3 : E ≤ 6 / 5 * (x + y) * 16 / 5 * (Wm + E) := by
      have : 6 / 5 * mJ x y i0 * S = 6 / 5 * (x + y) * (mJ x y i0 / (x + y) * S) := by
        field_simp
      rw [this] at h2
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 / 5 * (x + y))
      nlinarith
    have := num_N7 hm0.le hm hEL0 hW0 h3
    linarith
  · intro t ht
    have hr := imp_r_ge_one hW i0
    refine ⟨Real.le_sqrt_of_sq_le (imp_norm_le_Zsq hx.le hy.le i0 (hr t ht)), ?_⟩
    have := imp_Z_bound hx.le hy.le hW.traj hL0 hW.sub i0 hr t ht
    rwa [imp_Zsq0 hx hy hm hW hi0] at this

end ACS4.Short
