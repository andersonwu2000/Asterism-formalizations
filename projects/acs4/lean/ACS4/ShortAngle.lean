import ACS4.ShortDefs
import ACS4.ShortCalc
import ACS4.ShortReal
import ACS4.ShortJacobi

/-!
# ShortAngle: the angular bound

Lemma 3.3 of the paper: on a BB interval `Θ ≤ 2π/3`, hence `cos φ ≥ -1/2` and `ρ² ≥ 3D²/4`.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS}

private lemma sj_free_view (i : Bool) {s : HS} (hf : Free s) : Free (view i s) := by
  cases i
  · exact hf
  · exact (Free_view s).2 hf

private lemma sj_mI_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : 0 ≤ mI x y i := by
  cases i
  · exact hx
  · exact hy

private lemma sj_mI_le (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) : mI x y i ≤ x + y := by
  cases i
  · show x ≤ x + y; linarith
  · show y ≤ x + y; linarith

private lemma sj_alpha_le {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1 / 100) : alpha m ≤ 1 / 100 := by
  unfold alpha
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma sj_F_le_Theta (x y : ℝ) (i : Bool) (s : HS) :
    Fz (mI x y i) (theta x y i s) ≤ Theta x y s := by
  cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma sj_Theta_syz {s : HS} (hf : Free s)
    (hsyz : cr s.1 s.2.2.1 = 0 ∧ dt s.1 s.2.2.1 < 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Theta x y s = 0 := by
  unfold Theta
  rw [(theta_zero_of_syz hf hsyz hx hy false).1, (theta_zero_of_syz hf hsyz hx hy true).1]
  simp [Fz]

private lemma sj_r_not (i : Bool) (s : HS) : r (!i) s = ‖(view i s).2.2.1‖ := by
  cases i <;> simp [r, view]

private lemma sj_prod (i : Bool) (s : HS) : ‖s.1‖ * ‖s.2.2.1‖ = r i s * r (!i) s := by
  cases i
  · simp
  · simp [mul_comm]

private lemma sj_norm_sq_sub (u w : ℂ) : ‖w - u‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * dt u w := by
  simp only [Complex.sq_norm, Complex.normSq_apply, dt, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- `ḣ ≤ 0` forces `ρ ≥ r_j`, i.e. `dt ≤ r_i² / 2` -/
private lemma sj_dt_le {v : HS} (hv : Free v) (hcr : cr v.1 v.2.2.1 < 0) {mj : ℝ} (hmj : 0 < mj)
    (hd : -mj * cr v.1 v.2.2.1 * (1 / ‖v.2.2.1 - v.1‖ ^ 3 - 1 / ‖v.2.2.1‖ ^ 3) ≤ 0) :
    dt v.1 v.2.2.1 ≤ ‖v.1‖ ^ 2 / 2 := by
  have hpos : 0 < -mj * cr v.1 v.2.2.1 := by nlinarith
  have h1 : 1 / ‖v.2.2.1 - v.1‖ ^ 3 - 1 / ‖v.2.2.1‖ ^ 3 ≤ 0 := by
    by_contra hh
    rw [not_le] at hh
    have := mul_pos hpos hh
    linarith
  have hR : 0 < ‖v.2.2.1‖ := norm_pos_iff.2 hv.2.1
  have hρ : 0 < ‖v.2.2.1 - v.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hv.2.2)
  have h2 : ‖v.2.2.1‖ ^ 3 ≤ ‖v.2.2.1 - v.1‖ ^ 3 := by
    have := sub_nonpos.1 h1
    rwa [one_div_le_one_div (by positivity) (by positivity)] at this
  have h3 : ‖v.2.2.1‖ ≤ ‖v.2.2.1 - v.1‖ := by
    by_contra hh
    rw [not_le] at hh
    have := pow_lt_pow_left₀ hh hρ.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have e := sj_norm_sq_sub v.1 v.2.2.1
  nlinarith

theorem cos_cond_of_Theta {s : HS} (hf : Free s) (hg : Good s) (hx : 0 < x) (hy : 0 < y)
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

theorem rho_sq_ge {s : HS} (hf : Free s) (hcos : dt s.1 s.2.2.1 ≤ ‖s.1‖ * ‖s.2.2.1‖ / 2) :
    3 / 4 * Dmax s ^ 2 ≤ ‖s.2.2.1 - s.1‖ ^ 2 ∧ dmin s / 2 ≤ ‖s.2.2.1 - s.1‖ := by
  have hr := norm_nonneg s.1
  have hR := norm_nonneg s.2.2.1
  have e := sj_norm_sq_sub s.1 s.2.2.1
  have hmain : 3 / 4 * Dmax s ^ 2 ≤ ‖s.2.2.1 - s.1‖ ^ 2 := by
    unfold Dmax
    rcases le_total ‖s.1‖ ‖s.2.2.1‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (‖s.2.2.1‖ / 2 - ‖s.1‖)]
    · rw [max_eq_left h]; nlinarith [sq_nonneg (‖s.1‖ / 2 - ‖s.2.2.1‖)]
  refine ⟨hmain, ?_⟩
  have hd0 : 0 ≤ dmin s := le_min hr hR
  have hdD : dmin s ≤ Dmax s := (min_le_left _ _).trans (le_max_left _ _)
  by_contra hh
  rw [not_le] at hh
  have h0 : 0 ≤ ‖s.2.2.1 - s.1‖ := norm_nonneg _
  nlinarith [mul_self_lt_mul_self h0 hh]

theorem BB.Theta_le (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {b : ℝ}
    (hB : BB x y I ζ b) : ∀ t ∈ Icc 0 b, Theta x y (ζ t) ≤ 2 * Real.pi / 3 := by
  have hgood := hB.good
  have hcont : ContinuousOn (fun t => Theta x y (ζ t)) (Icc 0 b) := fun t ht =>
    (continuousAt_Theta hx hy hm hB.traj (hB.sub ht) (hgood t ht)).continuousWithinAt
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hB.pos.le) hcont
  suffices hs : Theta x y (ζ t0) ≤ 2 * Real.pi / 3 from fun t ht => (hmax ht).trans hs
  by_contra hlt
  rw [not_le] at hlt
  have hpi := Real.pi_pos
  have h0b : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hB.pos.le⟩
  have hbb : b ∈ Icc 0 b := ⟨hB.pos.le, le_rfl⟩
  have hTh0 : Theta x y (ζ 0) = 0 :=
    sj_Theta_syz (hB.traj.free 0 (hB.sub h0b)) hB.syz0 hx.le hy.le
  have hThb : Theta x y (ζ b) = 0 :=
    sj_Theta_syz (hB.traj.free b (hB.sub hbb)) hB.syzb hx.le hy.le
  have hne0 : t0 ≠ 0 := by
    rintro rfl; linarith
  have hneb : t0 ≠ b := by
    rintro rfl; linarith
  have hin : t0 ∈ Ioo 0 b := ⟨lt_of_le_of_ne ht0.1 (Ne.symm hne0), lt_of_le_of_ne ht0.2 hneb⟩
  have hI0 : t0 ∈ I := hB.sub ht0
  have hf0 := hB.traj.free t0 hI0
  have hg0 := hgood t0 ht0
  have hcr0 := hB.inside t0 hin
  obtain ⟨i, hact⟩ : ∃ i, r i (ζ t0) ≤ r (!i) (ζ t0) := by
    rcases le_total (r false (ζ t0)) (r true (ζ t0)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hTi := Theta_eq_of_act hf0 hg0 hx hy hm i hact
  have hm0 := sj_mI_nonneg hx.le hy.le i
  have hm1 : mI x y i ≤ 1 / 100 := (sj_mI_le hx.le hy.le i).trans hm
  have hmono := Fz_strictMono hm0 hm1
  -- θ_i is maximal at t0 on [0,b]
  have hθmax : ∀ t ∈ Icc 0 b, theta x y i (ζ t) ≤ theta x y i (ζ t0) := by
    intro t ht
    rw [← hmono.le_iff_le]
    calc Fz (mI x y i) (theta x y i (ζ t)) ≤ Theta x y (ζ t) := sj_F_le_Theta x y i _
      _ ≤ Theta x y (ζ t0) := hmax ht
      _ = _ := hTi
  have hlocal : IsLocalMax (fun t => theta x y i (ζ t)) t0 := by
    filter_upwards [Ioo_mem_nhds hin.1 hin.2] with t ht
    exact hθmax t ⟨ht.1.le, ht.2.le⟩
  have hD := hasDerivAt_theta hx hy hB.traj hI0 hg0 i
  have hh0 : h i (ζ t0) = 0 := by
    have := hlocal.hasDerivAt_eq_zero hD
    have hpos := thetaRate_pos hx hy hf0 i
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpos.ne'
    · exact h
  -- ḣ ≤ 0
  have hdle : hdot x y i (ζ t0) ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hH := hasDerivAt_h hB.traj hI0 i
    have hev := hH.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
    obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hε0 : (0 : ℝ) < ε := hε
    set d := min ε (b - t0) / 2 with hd
    have hdpos : 0 < d := by
      have : 0 < min ε (b - t0) := lt_min hε0 (by linarith [hin.2])
      rw [hd]; linarith
    have hmpos : 0 < min ε (b - t0) := lt_min hε0 (by linarith [hin.2])
    have hdε : d < ε := by
      have := min_le_left ε (b - t0); rw [hd]; linarith
    have hdb : t0 + d < b := by
      have := min_le_right ε (b - t0); rw [hd]; linarith
    have hpos_h : ∀ t ∈ Ioo t0 (t0 + d), 0 < h i (ζ t) := by
      intro t ht
      have h1 : t - t0 ∈ Ioo 0 ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := hεsub h1
      simp only [Set.mem_ofPred_eq, smul_eq_mul, add_sub_cancel, hh0, sub_zero] at h2
      have h3 : 0 < t - t0 := by linarith [ht.1]
      by_contra hc
      rw [not_lt] at hc
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h3.le) hc
      linarith
    have hsub : Icc t0 (t0 + d) ⊆ Icc 0 b := fun t ht => ⟨by linarith [ht.1, hin.1], by linarith [ht.2]⟩
    have hmo : StrictMonoOn (fun t => theta x y i (ζ t)) (Icc t0 (t0 + d)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro t ht
        exact (hasDerivAt_theta hx hy hB.traj (hB.sub (hsub ht)) (hgood t (hsub ht)) i).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Icc 0 b := hsub ⟨ht.1.le, ht.2.le⟩
        rw [(hasDerivAt_theta hx hy hB.traj (hB.sub ht') (hgood t ht') i).deriv]
        exact mul_pos (thetaRate_pos hx hy (hB.traj.free t (hB.sub ht')) i) (hpos_h t ht)
    have hlt2 := hmo ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t0 < t0 + d)
    have := hθmax (t0 + d) (hsub ⟨by linarith, le_rfl⟩)
    simp only at hlt2
    linarith
  -- consequences
  have hv : Free (view i (ζ t0)) := sj_free_view i hf0
  have hmj : 0 < mJ x y i := by
    cases i
    · exact hy
    · exact hx
  have hcr' : cr (view i (ζ t0)).1 (view i (ζ t0)).2.2.1 < 0 := by rw [cr_view]; exact hcr0
  have hdt := sj_dt_le hv hcr' hmj hdle
  rw [dt_view] at hdt
  have hri : 0 < r i (ζ t0) := norm_pos_iff.2 hv.1
  have hrj : 0 < r (!i) (ζ t0) := by rw [sj_r_not]; exact norm_pos_iff.2 hv.2.1
  have hp1 : r i (ζ t0) / r (!i) (ζ t0) ≤ 1 := (div_le_one hrj).2 hact
  have hp0 : 0 < r i (ζ t0) / r (!i) (ζ t0) := div_pos hri hrj
  have ha0 : 0 ≤ alpha (mI x y i) := alpha_nonneg hm0
  have ha1 : alpha (mI x y i) ≤ 1 / 100 := sj_alpha_le hm0 hm1
  have hc : alpha (mI x y i) * r i (ζ t0) / r (!i) (ζ t0) < 1 := by
    rw [mul_div_assoc]; nlinarith
  have hφθ := phi_eq_theta_add hf0 hg0 hx.le hy.le i hc
  have hcos : -(r i (ζ t0) / r (!i) (ζ t0) / 2) ≤ Real.cos (phi (ζ t0)) := by
    rw [cos_phi hf0, sj_prod i, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have e : r i (ζ t0) / r (!i) (ζ t0) / 2 * (r i (ζ t0) * r (!i) (ζ t0)) = r i (ζ t0) ^ 2 / 2 := by
      field_simp
    rw [e]
    exact hdt
  have hθ := theta_mem hf0 hg0 hx.le hy.le i
  have hbound := angle_real_bound ha0 ha1 hp0 hp1 hθ.1 hθ.2.2 hφθ hcos
  have : Theta x y (ζ t0) ≤ 2 * Real.pi / 3 := by rw [hTi]; exact hbound
  linarith

end ACS4.Short
