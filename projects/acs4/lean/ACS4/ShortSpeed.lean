import ACS4.ShortDefs
import ACS4.ShortBounds
import ACS4.ShortJacobi
import ACS4.ShortCalc
import ACS4.ShortReal

/-!
# ShortSpeed: the speed bound (Lemma 3.13)

On a normalized window, projecting the velocity on the rotating unit vector gives `V² > 2.27`.
The main statement is `speed`.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS}

/-- `σ(t) = ∫₀ᵗ h_i / r_i²` : the rotation angle of the unit vector `u_i / r_i`. -/
def sigmaI (i : Bool) (ζ : ℝ → HS) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, h i (ζ τ) / r i (ζ τ) ^ 2

/-! ### Helpers -/

section Helpers

private lemma sp_rpos {s : HS} (hf : Free s) (i : Bool) : 0 < r i s := by
  cases i
  · simpa using norm_pos_iff.2 hf.1
  · simpa using norm_pos_iff.2 hf.2.1

private lemma sp_dmin (i : Bool) (s : HS) : dmin s = min (r i s) (r (!i) s) := by
  cases i <;> simp [dmin, min_comm]

private lemma sp_dmin_le (i : Bool) (s : HS) : dmin s ≤ r i s := by
  rw [sp_dmin i s]; exact min_le_left _ _

private lemma sp_out_act {ρ ρ' : Bool → ℝ → ℝ} {i : Bool} {t : ℝ} (hO : Out ρ ρ' i t) :
    ρ i t ≤ ρ (!i) t := by
  rcases hO with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

private lemma sp_sum (x y : ℝ) (i : Bool) : mI x y i + mJ x y i = x + y := by
  cases i <;> simp [add_comm]

private lemma sp_mI_pos (hx : 0 < x) (hy : 0 < y) (i : Bool) : 0 < mI x y i := by
  cases i <;> simpa

private lemma sp_mJ_pos (hx : 0 < x) (hy : 0 < y) (i : Bool) : 0 < mJ x y i := by
  cases i <;> simpa

private lemma sp_abs_cr_le (a b : ℂ) : |cr a b| ≤ ‖a‖ * ‖b‖ := by
  have h := dt_sq_add_cr_sq a b
  have h0 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  apply abs_le_of_sq_le_sq _ h0
  rw [mul_pow]; nlinarith [sq_nonneg (dt a b)]

private lemma sp_abs_dt_le (a b : ℂ) : |dt a b| ≤ ‖a‖ * ‖b‖ := by
  have h := dt_sq_add_cr_sq a b
  have h0 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  apply abs_le_of_sq_le_sq _ h0
  rw [mul_pow]; nlinarith [sq_nonneg (cr a b)]

private theorem sp_mono {F F' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t) (hn : ∀ t ∈ Icc a b, 0 ≤ F' t) :
    MonotoneOn F (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hn t (interior_subset ht)

private theorem sp_anti {F F' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t) (hn : ∀ t ∈ Icc a b, F' t ≤ 0) :
    AntitoneOn F (Icc a b) := by
  have := sp_mono (F := fun t => -F t) (F' := fun t => -F' t) (a := a) (b := b)
    (fun t ht => (hd t ht).neg) (fun t ht => neg_nonneg.2 (hn t ht))
  intro s hs t ht hst
  have := this hs ht hst
  simp only at this
  linarith

private theorem sp_int_deriv {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    {t : ℝ} (hsub : uIcc 0 t ⊆ U) :
    HasDerivAt (fun τ => ∫ σ in (0:ℝ)..τ, f σ) (f t) t := by
  have ht : t ∈ U := hsub right_mem_uIcc
  have hint : IntervalIntegrable f MeasureTheory.volume 0 t := (hf.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    ((hf.stronglyMeasurableAtFilter hU) t ht) (hf.continuousAt (hU.mem_nhds ht))

private theorem sp_sigma_deriv (hT : Traj x y I ζ) (i : Bool) {t : ℝ} (hsub : uIcc 0 t ⊆ I) :
    HasDerivAt (sigmaI i ζ) (h i (ζ t) / r i (ζ t) ^ 2) t := by
  have hc : ContinuousOn (fun τ => h i (ζ τ) / r i (ζ τ) ^ 2) I := by
    intro τ hτ
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_h hT hτ i).div ((continuousAt_r hT hτ i).pow 2)
      (pow_ne_zero 2 (sp_rpos (hT.free τ hτ) i).ne')
  exact sp_int_deriv hT.isOpen hc hsub

private theorem sp_E_deriv (hT : Traj x y I ζ) (i : Bool) {t : ℝ} (hsub : uIcc 0 t ⊆ I) :
    HasDerivAt (Eint x y i ζ) ‖fpert x y i (ζ t)‖ t := by
  have hc : ContinuousOn (fun τ => ‖fpert x y i (ζ τ)‖) I := by
    intro τ hτ
    exact (continuousAt_fpert_norm hT hτ i).continuousWithinAt
  exact sp_int_deriv hT.isOpen hc hsub

private lemma sp_uIcc_sub {L : ℝ} (hW : Window x y I ζ L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    uIcc 0 t ⊆ I := by
  rw [uIcc_of_le ht.1]
  exact (Icc_subset_Icc_right ht.2).trans hW.sub

private lemma sp_sigma_zero (i : Bool) : sigmaI i ζ 0 = 0 := by simp [sigmaI]
private lemma sp_E_zero (i : Bool) : Eint x y i ζ 0 = 0 := by simp [Eint]

private lemma sp_E_nonneg (i : Bool) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Eint x y i ζ t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)

private lemma sp_E_mono {L : ℝ} (hW : Window x y I ζ L) (i : Bool) :
    MonotoneOn (Eint x y i ζ) (Icc 0 L) :=
  sp_mono (fun t ht => sp_E_deriv hW.traj i (sp_uIcc_sub hW ht)) (fun _ _ => norm_nonneg _)

private lemma sp_sigma_nonneg {t : ℝ} (ht : 0 ≤ t) (i : Bool)
    (hh : ∀ τ ∈ Icc 0 t, 0 ≤ h i (ζ τ)) : 0 ≤ sigmaI i ζ t :=
  intervalIntegral.integral_nonneg ht (fun τ hτ => div_nonneg (hh τ hτ) (sq_nonneg _))

private lemma sp_sigma_mono {L : ℝ} (hW : Window x y I ζ L) (i : Bool) {tf : ℝ}
    (htf : tf ∈ Icc 0 L) (hh : ∀ τ ∈ Icc 0 tf, 0 ≤ h i (ζ τ)) :
    MonotoneOn (sigmaI i ζ) (Icc 0 tf) :=
  sp_mono (fun t ht => sp_sigma_deriv hW.traj i
      (sp_uIcc_sub hW ⟨ht.1, ht.2.trans htf.2⟩))
    (fun t ht => div_nonneg (hh t ht) (sq_nonneg _))

/-- `cos (angle) ≥ -1/2` at the window: the hypothesis of the force bounds. -/
private lemma sp_hcos (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    dt (ζ t).1 (ζ t).2.2.1 ≤ ‖(ζ t).1‖ * ‖(ζ t).2.2.1‖ / 2 := by
  have hf := hW.traj.free t (hW.sub ht)
  have hg := hW.good t ht
  have hang := hW.angle t ht
  have hphi : phi (ζ t) ≤ 2 * Real.pi / 3 := by
    rcases le_total (r false (ζ t)) (r true (ζ t)) with h1 | h1
    · have h2 := phi_le_F_of_act hf hg hx hy hm false (by simpa using h1)
      have h3 : Fz (mI x y false) (theta x y false (ζ t)) ≤ Theta x y (ζ t) := by
        unfold Theta; simp only [mI_false]; exact le_max_left _ _
      linarith
    · have h2 := phi_le_F_of_act hf hg hx hy hm true (by simpa using h1)
      have h3 : Fz (mI x y true) (theta x y true (ζ t)) ≤ Theta x y (ζ t) := by
        unfold Theta; simp only [mI_true]; exact le_max_right _ _
      linarith
  obtain ⟨h0, h1, h2⟩ := theta_mem hf hg hx.le hy.le false
  have hc := cos_phi hf
  have hcos : Real.cos (2 * Real.pi / 3) ≤ Real.cos (phi (ζ t)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hphi
  have e : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rw [e, hc] at hcos
  have hP : 0 < ‖(ζ t).1‖ * ‖(ζ t).2.2.1‖ :=
    mul_pos (norm_pos_iff.2 hf.1) (norm_pos_iff.2 hf.2.1)
  rw [le_div_iff₀ hP] at hcos
  linarith

private lemma sp_hdot_false (x y : ℝ) (s : HS) :
    hdot x y false s = -cr s.1 (fpert x y false s) := by
  rw [cr_fpert]
  simp only [hdot, view_false, mJ_false]
  ring

private lemma sp_hdot_eq (x y : ℝ) (i : Bool) (s : HS) :
    hdot x y i s = -cr (view i s).1 (fpert x y i s) := by
  cases i
  · exact sp_hdot_false x y s
  · rw [hdot_swap, sp_hdot_false, fpert_swap]

private lemma sp_abs_hdot (x y : ℝ) (i : Bool) (s : HS) :
    |hdot x y i s| ≤ r i s * ‖fpert x y i s‖ := by
  rw [sp_hdot_eq, abs_neg]
  exact sp_abs_cr_le _ _

private lemma sp_r0 {L : ℝ} (hW : Window x y I ζ L) {i0 : Bool}
    (hi0 : Out (rads ζ) (rdots ζ) i0 0) : r i0 (ζ 0) = 1 := by
  have h1 : r i0 (ζ 0) ≤ r (!i0) (ζ 0) := sp_out_act hi0
  have h2 := sp_dmin i0 (ζ 0)
  rw [hW.d0, min_eq_left h1] at h2
  exact h2.symm

private lemma sp_rdot0 {L : ℝ} (hW : Window x y I ζ L) {i0 : Bool}
    (hi0 : Out (rads ζ) (rdots ζ) i0 0) : rdot i0 (ζ 0) = 0 := hW.out0 i0 hi0

private lemma sp_zeroIcc {L : ℝ} (hW : Window x y I ζ L) : (0 : ℝ) ∈ Icc 0 L :=
  ⟨le_rfl, hW.L_pos.le⟩

/-- `h ≥ 0` at the start. -/
private lemma sp_h0 (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    0 ≤ h i0 (ζ 0) := by
  have hP := hW.Ppos 0 ⟨le_rfl, hW.L_pos⟩ i0 (sp_out_act hi0)
  exact (h_le_P hx hy hm i0 hP.le).1

/-- `r̈ ≥ 0` at the minimum of the radius. -/
private lemma sp_rddot_nonneg (hx : 0 < x) (hy : 0 < y) {L : ℝ} (hW : Window x y I ζ L)
    {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) : 0 ≤ rddot x y i0 (ζ 0) := by
  by_contra hneg
  push_neg at hneg
  have hT := hW.traj
  have h0 := sp_zeroIcc hW
  have hcont := continuousAt_rddot hT (hW.sub h0) i0
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), rddot x y i0 (ζ t) < 0 :=
    hcont.eventually (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  set δ' : ℝ := min (δ / 2) L with hδ'def
  have hδ'pos : 0 < δ' := lt_min (by linarith) hW.L_pos
  have hδ'L : δ' ≤ L := min_le_right _ _
  have hδ'δ : δ' < δ := by have := min_le_left (δ / 2) L; linarith
  have hmemL : ∀ t ∈ Icc 0 δ', t ∈ Icc 0 L := fun t ht => ⟨ht.1, ht.2.trans hδ'L⟩
  have hneg' : ∀ t ∈ Icc 0 δ', rddot x y i0 (ζ t) < 0 := by
    intro t ht
    apply hδ'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hδ'δ
  have hrdot_anti : StrictAntiOn (fun t => rdot i0 (ζ t)) (Icc 0 δ') := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 δ')
    · exact fun t ht => (continuousAt_rdot hT (hW.sub (hmemL t ht)) i0).continuousWithinAt
    · intro t ht
      rw [(hasDerivAt_rdot hT (hW.sub (hmemL t (interior_subset ht))) i0).deriv]
      exact hneg' t (interior_subset ht)
  have hr_anti : StrictAntiOn (fun t => r i0 (ζ t)) (Icc 0 δ') := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 δ')
    · exact fun t ht => (continuousAt_r hT (hW.sub (hmemL t ht)) i0).continuousWithinAt
    · intro t ht
      rw [(hasDerivAt_r hT (hW.sub (hmemL t (interior_subset ht))) i0).deriv]
      have htI := interior_subset (s := Icc 0 δ') ht
      have hpos : 0 < t := by
        rw [interior_Icc] at ht; exact ht.1
      have := hrdot_anti ⟨le_rfl, hδ'pos.le⟩ htI hpos
      simp only at this
      rw [sp_rdot0 hW hi0] at this
      exact this
  have := hr_anti ⟨le_rfl, hδ'pos.le⟩ ⟨hδ'pos.le, le_rfl⟩ hδ'pos
  simp only at this
  rw [sp_r0 hW hi0] at this
  have h2 := (hW.dge δ' ⟨hδ'pos.le, hδ'L⟩).trans (sp_dmin_le i0 (ζ δ'))
  linarith

/-- `V² ≥ 1 - 1.2 m`. -/
private lemma sp_V2 (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    1 - 6 / 5 * (x + y) ≤ h i0 (ζ 0) ^ 2 := by
  have hrd := sp_rddot_nonneg hx hy hW hi0
  have h0 := sp_zeroIcc hW
  have hf := hW.traj.free 0 (hW.sub h0)
  have hcos := sp_hcos hx hy hm hW h0
  have hfb := fpert_bound hx hy hf hcos i0
  have hr0 := sp_r0 hW hi0
  have hR : 1 ≤ r (!i0) (ζ 0) := (hW.dge 0 h0).trans (sp_dmin_le (!i0) (ζ 0))
  have hmJ := sp_mJ_pos hx hy i0
  have hmI := sp_mI_pos hx hy i0
  have hsum := sp_sum x y i0
  have h1 : ‖fpert x y i0 (ζ 0)‖ ≤ 6 / 5 * mJ x y i0 := by
    refine hfb.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1' : 1 ≤ r (!i0) (ζ 0) ^ 2 := one_le_pow₀ hR
    nlinarith [mul_le_mul_of_nonneg_left h1' hmJ.le]
  have h2 : dt (view i0 (ζ 0)).1 (fpert x y i0 (ζ 0)) ≤ 6 / 5 * mJ x y i0 := by
    have := (le_abs_self _).trans (sp_abs_dt_le (view i0 (ζ 0)).1 (fpert x y i0 (ζ 0)))
    have hu : ‖(view i0 (ζ 0)).1‖ = 1 := hr0
    rw [hu, one_mul] at this
    linarith
  unfold rddot at hrd
  rw [hr0] at hrd
  simp only [one_pow, div_one] at hrd
  linarith

end Helpers

/-! ### First time at radius 16 -/

/-- IVT: the first time the label `i0` reaches radius 16 (the peak has `dmin ≥ 16`). -/
theorem tf_exists (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) :
    ∃ tf ∈ Ioc 0 L, r i0 (ζ tf) = 16 ∧ ∀ t ∈ Ico 0 tf, r i0 (ζ t) < 16 := by
  have hT := hW.traj
  have hcont : ContinuousOn (fun t => r i0 (ζ t)) (Icc 0 L) :=
    fun t ht => (continuousAt_r hT (hW.sub ht) i0).continuousWithinAt
  set S : Set ℝ := Icc 0 L ∩ (fun t => r i0 (ζ t)) ⁻¹' Ici 16 with hS
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨tp, htp, hpk⟩ := hW.peak
  have hSne : S.Nonempty :=
    ⟨tp, htp, show 16 ≤ r i0 (ζ tp) from hpk.trans (sp_dmin_le i0 (ζ tp))⟩
  obtain ⟨tf, htfS, htfl⟩ := hSc.exists_isLeast hSne
  have htf16 : 16 ≤ r i0 (ζ tf) := htfS.2
  have hr0 := sp_r0 hW hi0
  have htf0 : 0 < tf := by
    rcases htfS.1.1.eq_or_lt with h | h
    · rw [← h, hr0] at htf16; norm_num at htf16
    · exact h
  have hcont' : ContinuousOn (fun t => r i0 (ζ t)) (Icc 0 tf) :=
    hcont.mono (Icc_subset_Icc_right htfS.1.2)
  have hivt := intermediate_value_Icc htf0.le hcont'
  have h16mem : (16 : ℝ) ∈ Icc (r i0 (ζ 0)) (r i0 (ζ tf)) := ⟨by rw [hr0]; norm_num, htf16⟩
  obtain ⟨c, hc, hc16⟩ := hivt h16mem
  have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans htfS.1.2⟩, show 16 ≤ r i0 (ζ c) from hc16.ge⟩
  have hctf : c = tf := le_antisymm hc.2 (htfl hcS)
  refine ⟨tf, ⟨htf0, htfS.1.2⟩, ?_, ?_⟩
  · rw [← hctf]; exact hc16
  · intro t ht
    by_contra hcon
    push_neg at hcon
    have : t ∈ S := ⟨⟨ht.1, ht.2.le.trans htfS.1.2⟩, hcon⟩
    exact absurd (htfl this) (not_le.2 ht.2)

/-- `|ḣ| ≤ r |f|`. -/
theorem h_near_V (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) (i0 : Bool) {tf : ℝ} (htf : tf ∈ Ioc 0 L)
    (h16 : ∀ t ∈ Icc 0 tf, r i0 (ζ t) ≤ 16) :
    ∀ t ∈ Icc 0 tf, |h i0 (ζ t) - h i0 (ζ 0)| ≤ 16 * Eint x y i0 ζ t := by
  have hT := hW.traj
  have htL : ∀ τ ∈ Icc 0 tf, τ ∈ Icc 0 L := fun τ hτ => ⟨hτ.1, hτ.2.trans htf.2⟩
  have hbd : ∀ τ ∈ Icc 0 tf, |hdot x y i0 (ζ τ)| ≤ 16 * ‖fpert x y i0 (ζ τ)‖ := by
    intro τ hτ
    refine (sp_abs_hdot x y i0 (ζ τ)).trans ?_
    exact mul_le_mul_of_nonneg_right (h16 τ hτ) (norm_nonneg _)
  have hd1 : ∀ τ ∈ Icc 0 tf,
      HasDerivAt (fun τ => 16 * Eint x y i0 ζ τ - (h i0 (ζ τ) - h i0 (ζ 0)))
        (16 * ‖fpert x y i0 (ζ τ)‖ - hdot x y i0 (ζ τ)) τ := fun τ hτ =>
    ((sp_E_deriv hT i0 (sp_uIcc_sub hW (htL τ hτ))).const_mul 16).sub
      ((hasDerivAt_h hT (hW.sub (htL τ hτ)) i0).sub_const _)
  have hd2 : ∀ τ ∈ Icc 0 tf,
      HasDerivAt (fun τ => 16 * Eint x y i0 ζ τ + (h i0 (ζ τ) - h i0 (ζ 0)))
        (16 * ‖fpert x y i0 (ζ τ)‖ + hdot x y i0 (ζ τ)) τ := fun τ hτ =>
    ((sp_E_deriv hT i0 (sp_uIcc_sub hW (htL τ hτ))).const_mul 16).add
      ((hasDerivAt_h hT (hW.sub (htL τ hτ)) i0).sub_const _)
  have m1 := sp_mono hd1 (fun τ hτ => by
    have := (abs_le.1 (hbd τ hτ)).2
    linarith)
  have m2 := sp_mono hd2 (fun τ hτ => by
    have := (abs_le.1 (hbd τ hτ)).1
    linarith)
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 tf := ⟨le_rfl, htf.1.le⟩
  have a1 := m1 h0 ht ht.1
  have a2 := m2 h0 ht ht.1
  simp only [sp_E_zero, sub_self, mul_zero] at a1 a2
  rw [abs_le]
  constructor <;> linarith

/-- `σ ≤ θ_{i0}(t) - θ_{i0}(0) ≤ 2π/3` while `h ≥ 0`. -/
theorem sigma_le (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) (i0 : Bool) {tf : ℝ} (htf : tf ∈ Icc 0 L)
    (hh : ∀ t ∈ Icc 0 tf, 0 ≤ h i0 (ζ t)) :
    sigmaI i0 ζ tf ≤ theta x y i0 (ζ tf) - theta x y i0 (ζ 0) ∧
      theta x y i0 (ζ tf) - theta x y i0 (ζ 0) ≤ 2 * Real.pi / 3 := by
  have hT := hW.traj
  have htL : ∀ τ ∈ Icc 0 tf, τ ∈ Icc 0 L := fun τ hτ => ⟨hτ.1, hτ.2.trans htf.2⟩
  have hrate : ∀ τ ∈ Icc 0 tf, 1 / r i0 (ζ τ) ^ 2 ≤ thetaRate x y i0 (ζ τ) := by
    intro τ hτ
    have hf := hT.free τ (hW.sub (htL τ hτ))
    have hmi := sp_mI_pos hx hy i0
    have hmj := sp_mJ_pos hx hy i0
    unfold thetaRate
    have h2 : 0 ≤ mI x y i0 * (1 + mI x y i0 + mJ x y i0) /
        (mJ x y i0 * (1 + mI x y i0) ^ 2 * ‖Yj (mI x y i0) (view i0 (ζ τ))‖ ^ 2) := by positivity
    linarith
  have hd : ∀ τ ∈ Icc 0 tf,
      HasDerivAt (fun τ => theta x y i0 (ζ τ) - theta x y i0 (ζ 0) - sigmaI i0 ζ τ)
        (thetaRate x y i0 (ζ τ) * h i0 (ζ τ) - h i0 (ζ τ) / r i0 (ζ τ) ^ 2) τ := fun τ hτ =>
    ((hasDerivAt_theta hx hy hT (hW.sub (htL τ hτ)) (hW.good τ (htL τ hτ)) i0).sub_const _).sub
      (sp_sigma_deriv hT i0 (sp_uIcc_sub hW (htL τ hτ)))
  have hm' := sp_mono hd (fun τ hτ => by
    have h1 := hrate τ hτ
    have h2 := hh τ hτ
    have : h i0 (ζ τ) / r i0 (ζ τ) ^ 2 = 1 / r i0 (ζ τ) ^ 2 * h i0 (ζ τ) := by ring
    rw [this]
    nlinarith)
  have h0 : (0 : ℝ) ∈ Icc 0 tf := ⟨le_rfl, htf.1⟩
  have a := hm' h0 ⟨htf.1, le_rfl⟩ htf.1
  simp only [sub_self, sp_sigma_zero, sub_zero] at a
  refine ⟨by linarith, ?_⟩
  -- upper bound: θ ≤ F(θ) ≤ Θ ≤ 2π/3 and θ(0) ≥ 0
  have hf0 := hT.free 0 (hW.sub (sp_zeroIcc hW))
  have hg0 := hW.good 0 (sp_zeroIcc hW)
  have hff := hT.free tf (hW.sub htf)
  have hgf := hW.good tf htf
  obtain ⟨t0, -, -⟩ := theta_mem hf0 hg0 hx.le hy.le i0
  obtain ⟨tf0, tf1, tf2⟩ := theta_mem hff hgf hx.le hy.le i0
  have hsin : 0 ≤ Real.sin (theta x y i0 (ζ tf)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi tf0 (tf1.trans tf2)
  have hFge : theta x y i0 (ζ tf) ≤ Fz (mI x y i0) (theta x y i0 (ζ tf)) := by
    unfold Fz
    have : 0 ≤ Real.arcsin (alpha (mI x y i0) * Real.sin (theta x y i0 (ζ tf))) :=
      Real.arcsin_nonneg.2 (mul_nonneg (alpha_nonneg (sp_mI_pos hx hy i0).le) hsin)
    linarith
  have hTh : Fz (mI x y i0) (theta x y i0 (ζ tf)) ≤ Theta x y (ζ tf) := by
    cases i0
    · unfold Theta; simp only [mI_false]; exact le_max_left _ _
    · unfold Theta; simp only [mI_true]; exact le_max_right _ _
  have := hW.angle tf htf
  linarith

/-- `(h²)' ≤ 1.1 m_j r σ̇` with `hdot_pos_bound`, `num_N9` and `num_N10`. -/
theorem hsq_bound (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0)
    (hE : Eint x y i0 ζ L ≤ 1 / 25 * max (h i0 (ζ 0)) (3 / 2))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t)
    {tf : ℝ} (htf : tf ∈ Ioc 0 L) (h16 : ∀ t ∈ Icc 0 tf, r i0 (ζ t) ≤ 16) :
    ∀ t ∈ Icc 0 tf, h i0 (ζ t) ≤ 13 / 12 * max (h i0 (ζ 0)) (3 / 2) := by
  have hT := hW.traj
  have htL : ∀ τ ∈ Icc 0 tf, τ ∈ Icc 0 L := fun τ hτ => ⟨hτ.1, hτ.2.trans htf.2⟩
  have hV2 := sp_V2 hx hy hm hW hi0
  have hV0 := sp_h0 hx hy hm hW hi0
  have hmm : 0 ≤ x + y := by linarith
  have hVpos : 0 < h i0 (ζ 0) := by
    by_contra hc
    have h00 : h i0 (ζ 0) = 0 := le_antisymm (not_lt.1 hc) hV0
    rw [h00] at hV2
    nlinarith
  have hN8 := num_N8 hmm hm hVpos hV2
  have hnear := h_near_V hx hy hm hW i0 htf h16
  have hEt : ∀ t ∈ Icc 0 tf, Eint x y i0 ζ t ≤ max (h i0 (ζ 0)) (3 / 2) / 25 := by
    intro t ht
    have := sp_E_mono hW i0 (htL t ht) ⟨hW.L_pos.le, le_rfl⟩ (htL t ht).2
    linarith
  have hhpos : ∀ t ∈ Icc 0 tf, 0 ≤ h i0 (ζ t) := by
    intro t ht
    have h1 := (abs_le.1 (hnear t ht)).1
    have h2 := hEt t ht
    linarith
  have hmJ := sp_mJ_pos hx hy i0
  have hmI := sp_mI_pos hx hy i0
  have hsum := sp_sum x y i0
  set c : ℝ := 88 / 5 * mJ x y i0 with hc
  have hc0 : 0 ≤ c := by positivity
  have hd : ∀ t ∈ Icc 0 tf,
      HasDerivAt (fun τ => h i0 (ζ τ) * h i0 (ζ τ) - c * sigmaI i0 ζ τ)
        (hdot x y i0 (ζ t) * h i0 (ζ t) + h i0 (ζ t) * hdot x y i0 (ζ t) -
          c * (h i0 (ζ t) / r i0 (ζ t) ^ 2)) t := by
    intro t ht
    have h1 := hasDerivAt_h hT (hW.sub (htL t ht)) i0
    exact (h1.mul h1).sub ((sp_sigma_deriv hT i0 (sp_uIcc_sub hW (htL t ht))).const_mul c)
  have hn : ∀ t ∈ Icc 0 tf,
      hdot x y i0 (ζ t) * h i0 (ζ t) + h i0 (ζ t) * hdot x y i0 (ζ t) -
          c * (h i0 (ζ t) / r i0 (ζ t) ^ 2) ≤ 0 := by
    intro t ht
    have hf := hT.free t (hW.sub (htL t ht))
    have hg := hW.good t (htL t ht)
    have hcos := sp_hcos hx hy hm hW (htL t ht)
    have hr := sp_rpos hf i0
    have hr16 := h16 t ht
    have hh0 := hhpos t ht
    have hcterm : 0 ≤ c * (h i0 (ζ t) / r i0 (ζ t) ^ 2) := by positivity
    rcases le_or_gt (hdot x y i0 (ζ t)) 0 with hle | hpos
    · nlinarith [mul_nonneg hh0 (neg_nonneg.2 hle)]
    · have hb := hdot_pos_bound hx hy hf hg hcos i0 hpos
      have key : c * (h i0 (ζ t) / r i0 (ζ t) ^ 2) - 11 / 10 * mJ x y i0 * h i0 (ζ t) / r i0 (ζ t) =
          mJ x y i0 * h i0 (ζ t) / r i0 (ζ t) ^ 2 * (88 / 5 - 11 / 10 * r i0 (ζ t)) := by
        rw [hc]; field_simp
      have key2 : 0 ≤ mJ x y i0 * h i0 (ζ t) / r i0 (ζ t) ^ 2 * (88 / 5 - 11 / 10 * r i0 (ζ t)) :=
        mul_nonneg (by positivity) (by linarith)
      have h2 : h i0 (ζ t) * hdot x y i0 (ζ t) ≤ h i0 (ζ t) * (11 / 20 * mJ x y i0 / r i0 (ζ t)) :=
        mul_le_mul_of_nonneg_left hb hh0
      have e : h i0 (ζ t) * (11 / 20 * mJ x y i0 / r i0 (ζ t)) =
          11 / 20 * mJ x y i0 * h i0 (ζ t) / r i0 (ζ t) := by ring
      have e2 : 11 / 10 * mJ x y i0 * h i0 (ζ t) / r i0 (ζ t) =
          2 * (11 / 20 * mJ x y i0 * h i0 (ζ t) / r i0 (ζ t)) := by ring
      linarith
  have hanti := sp_anti hd hn
  have h0 : (0 : ℝ) ∈ Icc 0 tf := ⟨le_rfl, htf.1.le⟩
  intro t ht
  have hA := hanti h0 ht ht.1
  simp only [sp_sigma_zero, mul_zero, sub_zero] at hA
  have hσ := (sigma_le hx hy hm hW i0 (htL t ht)
    (fun τ hτ => hhpos τ ⟨hτ.1, hτ.2.trans ht.2⟩))
  have hσ2 : sigmaI i0 ζ t ≤ 2 * Real.pi / 3 := hσ.1.trans hσ.2
  have hN10 := num_N10 hmm hm
  have hmJm : mJ x y i0 ≤ x + y := by linarith
  have hW32 : (3 / 2 : ℝ) ≤ max (h i0 (ζ 0)) (3 / 2) := le_max_right _ _
  have hVW : h i0 (ζ 0) ≤ max (h i0 (ζ 0)) (3 / 2) := le_max_left _ _
  have hpi := Real.pi_pos
  have hcσ : c * sigmaI i0 ζ t ≤ 11 / 10 * (x + y) * 16 * (2 * Real.pi / 3) := by
    have hσ0 : 0 ≤ sigmaI i0 ζ t := sp_sigma_nonneg ht.1 i0 (fun τ hτ => hhpos τ ⟨hτ.1, hτ.2.trans ht.2⟩)
    calc c * sigmaI i0 ζ t ≤ c * (2 * Real.pi / 3) := mul_le_mul_of_nonneg_left hσ2 hc0
      _ ≤ 11 / 10 * (x + y) * 16 * (2 * Real.pi / 3) := by
        rw [hc]; nlinarith [mul_nonneg hpi.le (sub_nonneg.2 hmJm)]
  set W := max (h i0 (ζ 0)) (3 / 2) with hWdef
  have hsq : h i0 (ζ t) * h i0 (ζ t) ≤ (13 / 12 * W) ^ 2 := by
    have h1 : h i0 (ζ t) * h i0 (ζ t) ≤ h i0 (ζ 0) * h i0 (ζ 0) + c * sigmaI i0 ζ t := by linarith
    nlinarith [mul_nonneg hVpos.le hVpos.le]
  have := abs_le_of_sq_le_sq' (by nlinarith [hsq] : h i0 (ζ t) ^ 2 ≤ (13 / 12 * W) ^ 2)
    (by positivity)
  exact this.2

private lemma sp_conj_mul (a b : ℂ) :
    star a * b = (dt a b : ℂ) + (cr a b : ℂ) * Complex.I :=
  (Complex.re_add_im (star a * b)).symm

private lemma sp_mul_conj (a : ℂ) : a * star a = ((‖a‖ : ℝ) : ℂ) ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj']

private theorem sp_hasDerivAt_view (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    HasDerivAt (fun τ => (view i (ζ τ)).1) (view i (ζ t)).2.1 t ∧
    HasDerivAt (fun τ => (view i (ζ τ)).2.1)
      (-(1 + mI x y i) • K (view i (ζ t)).1 + fpert x y i (ζ t)) t := by
  cases i
  · obtain ⟨h1, h2, -, -⟩ := hs_comp (hT.deriv t ht)
    exact ⟨h1, h2⟩
  · have H := hasDerivAt_view (hT.deriv t ht)
    rw [← field_swap] at H
    obtain ⟨h1, h2, -, -⟩ := hs_comp H
    exact ⟨h1, h2⟩

/-- the unit vector `u_i / r_i` rotates by `-σ`. -/
theorem rotation (hT : Traj x y I ζ) {L : ℝ} (hL : Icc 0 L ⊆ I) (i0 : Bool) :
    ∀ t ∈ Icc 0 L, (view i0 (ζ t)).1 / (r i0 (ζ t) : ℂ) =
      (view i0 (ζ 0)).1 / (r i0 (ζ 0) : ℂ) * Complex.exp (-(sigmaI i0 ζ t : ℂ) * Complex.I) := by
  have hderiv : ∀ t ∈ Icc 0 L,
      HasDerivAt (fun τ => (view i0 (ζ τ)).1 / (r i0 (ζ τ) : ℂ) *
        Complex.exp ((sigmaI i0 ζ τ : ℂ) * Complex.I)) 0 t := by
    intro t ht
    have htI := hL ht
    have hsub : uIcc 0 t ⊆ I := by
      rw [uIcc_of_le ht.1]; exact (Icc_subset_Icc_right ht.2).trans hL
    have hu := (sp_hasDerivAt_view hT htI i0).1
    have hr := (hasDerivAt_r hT htI i0).ofReal_comp
    have hs := ((sp_sigma_deriv hT i0 hsub).ofReal_comp).mul_const Complex.I
    have he := hs.cexp
    have hrne : ((r i0 (ζ t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sp_rpos (hT.free t htI) i0).ne'
    have H := (hu.div hr hrne).mul he
    refine H.congr_deriv ?_
    simp only [Pi.div_apply]
    set a := (view i0 (ζ t)).1 with ha
    set b := (view i0 (ζ t)).2.1 with hb
    have hrr : r i0 (ζ t) = ‖a‖ := rfl
    have hrd : rdot i0 (ζ t) = dt a b / ‖a‖ := rfl
    have hhh : h i0 (ζ t) = -cr a b := rfl
    have key : b * ((‖a‖ : ℝ) : ℂ) ^ 2 = a * (dt a b : ℂ) + a * (cr a b : ℂ) * Complex.I := by
      have e1 := sp_conj_mul a b
      have e2 := sp_mul_conj a
      linear_combination a * e1 - b * e2
    rw [hrr, hrd, hhh]
    have hrne' : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by rw [← hrr]; exact hrne
    push_cast
    field_simp
    linear_combination (Complex.exp (↑(sigmaI i0 ζ t) * Complex.I)) * key
  intro t ht
  have hcont : ContinuousOn (fun τ => (view i0 (ζ τ)).1 / (r i0 (ζ τ) : ℂ) *
        Complex.exp ((sigmaI i0 ζ τ : ℂ) * Complex.I)) (Icc 0 L) :=
    fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun τ hτ => (hderiv τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt) t ht
  simp only [sp_sigma_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp

private lemma sp_star_exp (θ : ℝ) :
    star (Complex.exp (-(θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- the projection inequality of Lemma 3.13, as a real inequality. -/
private theorem sp_projection (hx : 0 < x) (hy : 0 < y) {L : ℝ} (hW : Window x y I ζ L)
    {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0) {tf : ℝ} (htf : tf ∈ Ioc 0 L)
    (hr16 : r i0 (ζ tf) = 16) (hh : ∀ t ∈ Icc 0 tf, 0 ≤ h i0 (ζ t)) {Q : ℝ} (hQ0 : 0 < Q)
    (hQ : ∀ t ∈ Icc 0 tf, h i0 (ζ t) ≤ Q) (hσ : sigmaI i0 ζ tf ≤ Real.pi) :
    h i0 (ζ 0) * Real.cos (sigmaI i0 ζ tf) + (1 - Real.cos (sigmaI i0 ζ tf)) / Q
        - Eint x y i0 ζ tf ≤ h i0 (ζ tf) / r i0 (ζ tf) := by
  have hT := hW.traj
  have htL : ∀ τ ∈ Icc 0 tf, τ ∈ Icc 0 L := fun τ hτ => ⟨hτ.1, hτ.2.trans htf.2⟩
  have htfL : tf ∈ Icc 0 L := ⟨htf.1.le, htf.2⟩
  have hrot := rotation hT hW.sub i0
  have hr0 := sp_r0 hW hi0
  have hrd0 := sp_rdot0 hW hi0
  have hσmono := sp_sigma_mono hW i0 htfL hh
  have h0tf : (0 : ℝ) ∈ Icc 0 tf := ⟨le_rfl, htf.1.le⟩
  have htftf : tf ∈ Icc 0 tf := ⟨htf.1.le, le_rfl⟩
  -- constants
  obtain ⟨σf, hσf⟩ : ∃ σf, σf = sigmaI i0 ζ tf := ⟨_, rfl⟩
  obtain ⟨ef, hef⟩ : ∃ ef : ℂ, ef = (view i0 (ζ tf)).1 / (r i0 (ζ tf) : ℂ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ = -Complex.I * ef := ⟨_, rfl⟩
  have hnorm0 : ‖(view i0 (ζ 0)).1‖ = 1 := hr0
  have hunit0 : star (view i0 (ζ 0)).1 * (view i0 (ζ 0)).1 = 1 := by
    have := sp_mul_conj (view i0 (ζ 0)).1
    rw [hnorm0] at this
    rw [mul_comm]; simpa using this
  have hrot' : ∀ t ∈ Icc 0 tf, (view i0 (ζ t)).1 / (r i0 (ζ t) : ℂ) =
      (view i0 (ζ 0)).1 * Complex.exp (-(sigmaI i0 ζ t : ℂ) * Complex.I) := by
    intro t ht
    rw [hrot t (htL t ht), hr0]; simp
  have hef' : ef = (view i0 (ζ 0)).1 * Complex.exp (-(σf : ℂ) * Complex.I) := by
    rw [hef, hrot' tf htftf, hσf]
  have hnormef : ‖ef‖ = 1 := by
    rw [hef, norm_div]
    have : ‖((r i0 (ζ tf) : ℝ) : ℂ)‖ = r i0 (ζ tf) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sp_rpos (hT.free tf (hW.sub htfL)) i0).le]
    rw [this]
    exact div_self (sp_rpos (hT.free tf (hW.sub htfL)) i0).ne'
  have hnormτ : ‖τ‖ = 1 := by
    rw [hτ, norm_mul, hnormef]; simp
  have hStar : star τ = star ef * Complex.I := by
    rw [hτ]; simp [star_mul']; ring
  -- K1
  have hK1 : ∀ t ∈ Icc 0 tf, star ef * ((view i0 (ζ t)).1 / (r i0 (ζ t) : ℂ)) =
      Complex.exp (((σf - sigmaI i0 ζ t : ℝ) : ℂ) * Complex.I) := by
    intro t ht
    rw [hrot' t ht, hef', star_mul', sp_star_exp]
    have e1 : star (view i0 (ζ 0)).1 * (view i0 (ζ 0)).1 = 1 := hunit0
    calc _
        = (star (view i0 (ζ 0)).1 * (view i0 (ζ 0)).1) *
          (Complex.exp (↑σf * Complex.I) * Complex.exp (-↑(sigmaI i0 ζ t) * Complex.I)) := by ring
      _ = _ := by
        rw [e1, one_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
  -- K2
  have hK2 : ∀ t ∈ Icc 0 tf, dt τ (view i0 (ζ t)).1 =
      -r i0 (ζ t) * Real.sin (σf - sigmaI i0 ζ t) := by
    intro t ht
    have hrne : ((r i0 (ζ t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sp_rpos (hT.free t (hW.sub (htL t ht))) i0).ne'
    have hu : (view i0 (ζ t)).1 = ((r i0 (ζ t) : ℝ) : ℂ) *
        ((view i0 (ζ t)).1 / (r i0 (ζ t) : ℂ)) := by field_simp
    have hP : star τ * (view i0 (ζ t)).1 = ((r i0 (ζ t) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (((σf - sigmaI i0 ζ t : ℝ) : ℂ) * Complex.I)) := by
      rw [← hK1 t ht, hStar]
      conv_lhs => rw [hu]
      ring
    have := congrArg Complex.re hP
    unfold dt
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]
    ring
  -- K3
  have hK3 : ∀ t ∈ Icc 0 tf, dt τ (view i0 (ζ t)).2.1 =
      h i0 (ζ t) / r i0 (ζ t) * Real.cos (σf - sigmaI i0 ζ t) -
        rdot i0 (ζ t) * Real.sin (σf - sigmaI i0 ζ t) := by
    intro t ht
    have hrpos := sp_rpos (hT.free t (hW.sub (htL t ht))) i0
    have hrne : ((r i0 (ζ t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrpos.ne'
    have hu : (view i0 (ζ t)).1 = ((r i0 (ζ t) : ℝ) : ℂ) *
        ((view i0 (ζ t)).1 / (r i0 (ζ t) : ℂ)) := by field_simp
    have hz := hK1 t ht
    obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = Complex.exp (((σf - sigmaI i0 ζ t : ℝ) : ℂ) * Complex.I) :=
      ⟨_, rfl⟩
    have hzre : z.re = Real.cos (σf - sigmaI i0 ζ t) := by
      rw [hzdef, Complex.exp_ofReal_mul_I_re]
    have hzim : z.im = Real.sin (σf - sigmaI i0 ζ t) := by
      rw [hzdef, Complex.exp_ofReal_mul_I_im]
    rw [← hzdef] at hz
    have hrd : rdot i0 (ζ t) = dt (view i0 (ζ t)).1 (view i0 (ζ t)).2.1 / r i0 (ζ t) := rfl
    have hhh : h i0 (ζ t) = -cr (view i0 (ζ t)).1 (view i0 (ζ t)).2.1 := rfl
    have key : (view i0 (ζ t)).2.1 * ((r i0 (ζ t) : ℝ) : ℂ) ^ 2 =
        (view i0 (ζ t)).1 * (dt (view i0 (ζ t)).1 (view i0 (ζ t)).2.1 : ℂ) +
          (view i0 (ζ t)).1 * (cr (view i0 (ζ t)).1 (view i0 (ζ t)).2.1 : ℂ) * Complex.I := by
      have e1 := sp_conj_mul (view i0 (ζ t)).1 (view i0 (ζ t)).2.1
      have e2 := sp_mul_conj (view i0 (ζ t)).1
      have hrr : r i0 (ζ t) = ‖(view i0 (ζ t)).1‖ := rfl
      rw [← hrr] at e2
      linear_combination (view i0 (ζ t)).1 * e1 - (view i0 (ζ t)).2.1 * e2
    obtain ⟨a, ha⟩ : ∃ a, a = (view i0 (ζ t)).1 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (view i0 (ζ t)).2.1 := ⟨_, rfl⟩
    rw [← ha, ← hb] at key hrd hhh
    rw [← ha] at hu hz
    rw [← hb]
    have hP : star τ * b * ((r i0 (ζ t) ^ 2 : ℝ) : ℂ) = ((r i0 (ζ t) : ℝ) : ℂ) *
        (Complex.I * z * ((dt a b : ℝ) + (cr a b : ℝ) * Complex.I)) := by
      rw [hStar]
      push_cast
      linear_combination (star ef * Complex.I) * key +
        (star ef * Complex.I * ((dt a b : ℂ) + (cr a b : ℂ) * Complex.I)) * hu +
        (((r i0 (ζ t) : ℝ) : ℂ) * Complex.I * ((dt a b : ℂ) + (cr a b : ℂ) * Complex.I)) * hz
    have hre := congrArg Complex.re hP
    rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at hre
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = (star τ * b).re := ⟨_, rfl⟩
    rw [← hΨ] at hre
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hzre, hzim] at hre
    have hr2 : r i0 (ζ t) ^ 2 ≠ 0 := pow_ne_zero 2 hrpos.ne'
    rw [hrd, hhh]
    show (star τ * b).re = _
    rw [← hΨ]
    apply mul_right_cancel₀ hr2
    rw [hre]
    field_simp
    ring
  have hσ0 : sigmaI i0 ζ 0 = 0 := sp_sigma_zero i0
  have hσrange : ∀ t ∈ Icc 0 tf, 0 ≤ σf - sigmaI i0 ζ t ∧ σf - sigmaI i0 ζ t ≤ Real.pi := by
    intro t ht
    have h1 := hσmono ht htftf ht.2
    have h2 := hσmono h0tf ht ht.1
    rw [hσ0] at h2
    rw [hσf]
    constructor <;> linarith
  have hd : ∀ t ∈ Icc 0 tf, HasDerivAt
      (fun τ' => dt τ (view i0 (ζ τ')).2.1 + Eint x y i0 ζ τ' -
        Real.cos (σf - sigmaI i0 ζ τ') / Q)
      (dt τ (-(1 + mI x y i0) • K (view i0 (ζ t)).1 + fpert x y i0 (ζ t)) +
        ‖fpert x y i0 (ζ t)‖ -
        (-Real.sin (σf - sigmaI i0 ζ t) * -(h i0 (ζ t) / r i0 (ζ t) ^ 2) / Q)) t := by
    intro t ht
    have hw := (sp_hasDerivAt_view hT (hW.sub (htL t ht)) i0).2
    have H1 := hw.const_mul (star τ)
    have H2 : HasDerivAt (fun τ' => dt τ (view i0 (ζ τ')).2.1)
        (dt τ (-(1 + mI x y i0) • K (view i0 (ζ t)).1 + fpert x y i0 (ζ t))) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H1
    have hE := sp_E_deriv hT i0 (sp_uIcc_sub hW (htL t ht))
    have hσd := sp_sigma_deriv hT i0 (sp_uIcc_sub hW (htL t ht))
    have hC := ((hσd.const_sub σf).cos).div_const Q
    exact (H2.add hE).sub hC
  have hn : ∀ t ∈ Icc 0 tf, 0 ≤
      dt τ (-(1 + mI x y i0) • K (view i0 (ζ t)).1 + fpert x y i0 (ζ t)) +
        ‖fpert x y i0 (ζ t)‖ -
        (-Real.sin (σf - sigmaI i0 ζ t) * -(h i0 (ζ t) / r i0 (ζ t) ^ 2) / Q) := by
    intro t ht
    have hf := hT.free t (hW.sub (htL t ht))
    have hr := sp_rpos hf i0
    obtain ⟨hs0, hs1⟩ := hσrange t ht
    have hsin : 0 ≤ Real.sin (σf - sigmaI i0 ζ t) := Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs1
    have hmI := sp_mI_pos hx hy i0
    have e1 : dt τ (-(1 + mI x y i0) • K (view i0 (ζ t)).1 + fpert x y i0 (ζ t)) =
        (1 + mI x y i0) * Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 +
          dt τ (fpert x y i0 (ζ t)) := by
      rw [dt_add_right, dt_smul_right]
      unfold K
      rw [dt_smul_right, hK2 t ht]
      have hrr : ‖(view i0 (ζ t)).1‖ = r i0 (ζ t) := rfl
      rw [hrr]
      field_simp
    have hdt : -‖fpert x y i0 (ζ t)‖ ≤ dt τ (fpert x y i0 (ζ t)) := by
      have := sp_abs_dt_le τ (fpert x y i0 (ζ t))
      rw [hnormτ, one_mul] at this
      exact (abs_le.1 this).1
    have hQh : h i0 (ζ t) / Q ≤ 1 := (div_le_one hQ0).2 (hQ t ht)
    rw [e1]
    have e2 : -Real.sin (σf - sigmaI i0 ζ t) * -(h i0 (ζ t) / r i0 (ζ t) ^ 2) / Q =
        Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 * (h i0 (ζ t) / Q) := by
      field_simp
    rw [e2]
    have h3 : Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 * (h i0 (ζ t) / Q) ≤
        Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hQh (by positivity)
    have h4 : 0 ≤ mI x y i0 * Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 := by positivity
    have h5 : (1 + mI x y i0) * Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 =
        Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 +
          mI x y i0 * Real.sin (σf - sigmaI i0 ζ t) / r i0 (ζ t) ^ 2 := by ring
    linarith
  have hΞ := sp_mono hd hn h0tf htftf htf.1.le
  simp only at hΞ
  rw [hK3 0 h0tf, hK3 tf htftf] at hΞ
  have hz : σf - sigmaI i0 ζ tf = 0 := by rw [hσf]; ring
  rw [hz, hr0, hrd0, hσ0, sp_E_zero] at hΞ
  rw [← hσf]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_mul, div_one,
    zero_add] at hΞ
  have e3 : (1 - Real.cos σf) / Q = 1 / Q - Real.cos σf / Q := by ring
  rw [e3]
  linarith

theorem speed (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) {i0 : Bool} (hi0 : Out (rads ζ) (rdots ζ) i0 0)
    (hE : Eint x y i0 ζ L ≤ 1 / 25 * max (h i0 (ζ 0)) (3 / 2))
    (hZ : ∀ t ∈ Icc 0 L, ‖(view i0 (ζ t)).2.1‖ ≤ Real.sqrt (Zsq x y i0 (ζ t)) ∧
        |Real.sqrt (Zsq x y i0 (ζ t)) - h i0 (ζ 0)| ≤ Eint x y i0 ζ t) :
    227 / 100 < h i0 (ζ 0) ^ 2 := by
  have hmm : 0 ≤ x + y := by linarith
  obtain ⟨tf, htf, hr16, hlt⟩ := tf_exists hx hy hm hW hi0
  have h16 : ∀ t ∈ Icc 0 tf, r i0 (ζ t) ≤ 16 := by
    intro t ht
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', hr16]
    · exact (hlt t ⟨ht.1, h'⟩).le
  have htL : ∀ τ ∈ Icc 0 tf, τ ∈ Icc 0 L := fun τ hτ => ⟨hτ.1, hτ.2.trans htf.2⟩
  have htfL : tf ∈ Icc 0 L := ⟨htf.1.le, htf.2⟩
  have hV2 := sp_V2 hx hy hm hW hi0
  have hV0 := sp_h0 hx hy hm hW hi0
  have hVpos : 0 < h i0 (ζ 0) := by
    by_contra hc
    have h00 : h i0 (ζ 0) = 0 := le_antisymm (not_lt.1 hc) hV0
    rw [h00] at hV2
    nlinarith
  have hnear := h_near_V hx hy hm hW i0 htf h16
  have hN8 := num_N8 hmm hm hVpos hV2
  have hEt : ∀ t ∈ Icc 0 tf, Eint x y i0 ζ t ≤ max (h i0 (ζ 0)) (3 / 2) / 25 := by
    intro t ht
    have := sp_E_mono hW i0 (htL t ht) ⟨hW.L_pos.le, le_rfl⟩ (htL t ht).2
    linarith
  have hhpos : ∀ t ∈ Icc 0 tf, 0 ≤ h i0 (ζ t) := by
    intro t ht
    have h1 := (abs_le.1 (hnear t ht)).1
    have h2 := hEt t ht
    linarith
  have hsq := hsq_bound hx hy hm hW hi0 hE hZ htf h16
  have hsig := sigma_le hx hy hm hW i0 htfL hhpos
  have hσ0 : 0 ≤ sigmaI i0 ζ tf := sp_sigma_nonneg htf.1.le i0 hhpos
  have hpi := Real.pi_pos
  have hσle : sigmaI i0 ζ tf ≤ 2 * Real.pi / 3 := hsig.1.trans hsig.2
  obtain ⟨W, hWdef⟩ : ∃ W, W = max (h i0 (ζ 0)) (3 / 2) := ⟨_, rfl⟩
  rw [← hWdef] at hE hsq hN8 hEt
  have hW32 : (3 / 2 : ℝ) ≤ W := by rw [hWdef]; exact le_max_right _ _
  have hVW : h i0 (ζ 0) ≤ W := by rw [hWdef]; exact le_max_left _ _
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = 13 / 12 * W := ⟨_, rfl⟩
  rw [← hQdef] at hsq
  have hQ0 : 0 < Q := by rw [hQdef]; linarith
  have hproj := sp_projection hx hy hW hi0 htf hr16 hhpos hQ0 hsq
    (hσle.trans (by linarith))
  rw [hr16] at hproj
  have hhtf : h i0 (ζ tf) ≤ Q := hsq tf ⟨htf.1.le, le_rfl⟩
  have hEtf := hEt tf ⟨htf.1.le, le_rfl⟩
  -- cos σf ≥ -1/2
  have hcosσ : -1 / 2 ≤ Real.cos (sigmaI i0 ζ tf) := by
    have hc : Real.cos (2 * Real.pi / 3) ≤ Real.cos (sigmaI i0 ζ tf) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hσ0 (by linarith) hσle
    have e : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    linarith
  obtain ⟨c, hcdef⟩ : ∃ c, c = Real.cos (sigmaI i0 ζ tf) := ⟨_, rfl⟩
  rw [← hcdef] at hproj hcosσ
  obtain ⟨V, hVdef⟩ : ∃ V, V = h i0 (ζ 0) := ⟨_, rfl⟩
  rw [← hVdef] at hproj hVpos hV2 hVW hWdef ⊢
  have hV99 : 99 / 100 < V := by nlinarith
  have hVQ : 1 < V * Q := by
    rw [hQdef]; nlinarith
  have hkey : 3 / (2 * Q) - V / 2 ≤ V * c + (1 - c) / Q := by
    have e : V * c + (1 - c) / Q - (3 / (2 * Q) - V / 2) = (c + 1 / 2) * (V * Q - 1) / Q := by
      field_simp; ring
    have : 0 ≤ (c + 1 / 2) * (V * Q - 1) / Q :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hQ0.le
    linarith
  have h1 : 3 / (2 * Q) - W / 2 - W / 25 ≤ Q / 16 := by
    have : h i0 (ζ tf) / 16 ≤ Q / 16 := by linarith
    linarith
  have e3 : 3 / (2 * Q) = 18 / (13 * W) := by
    rw [hQdef]; field_simp; ring
  rw [e3, hQdef] at h1
  have hWpos : 0 < W := by linarith
  have h2 : 18 / (13 * W) ≤ W * (13 / 192 + 1 / 2 + 1 / 25) := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  have hW2 : 227 / 100 < W ^ 2 := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  rw [hWdef] at hW2
  rcases le_total V (3 / 2) with hle | hle
  · rw [max_eq_right hle] at hW2; norm_num at hW2
  · rw [max_eq_left hle] at hW2; exact hW2

end ACS4.Short
