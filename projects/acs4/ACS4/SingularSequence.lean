import Mathlib.Topology.MetricSpace.Sequences
import ACS4.SingularOrbit
import ACS4.Wings
import ACS4.BMarkSymmetry

/-!
# Final assembly of the singular-gap exclusion (A side and C side)

If the mass ratio `ε → 0` and the normalized first gap `x/y → 0`, an orbit with
two consecutive body-1-middle syzygy wings (one forward, one backward) has
its launch data converging to a zero-scale reference of `singular_radial_orbit`
or `singular_cone_orbit`, which excludes the second wing.
-/

noncomputable section
namespace ACS4
open Filter Topology

/-! ## Flip invariance of wings -/

theorem Orbit.BWing.flip {m : Mass} {o : Orbit m} {t₀ t₂ : ℝ} (h : o.BWing t₀ t₂) :
    o.flip.BWing t₀ t₂ := by
  obtain ⟨hlt, hsub, hm, ha, hd, hnz, ha2, hm2⟩ := h
  have hq : ∀ t, area (o.flip.q t) = area (o.q t) := fun t => area_flipState _
  have hmid : ∀ t, Middle (o.flip.q t) 1 ↔ Middle (o.q t) 1 :=
    fun t => middle_one_flipState_iff _
  refine ⟨hlt, hsub, (hmid _).2 hm, by rw [hq]; exact ha, ?_, ?_, by rw [hq]; exact ha2,
    (hmid _).2 hm2⟩
  · obtain ⟨d, hd0, hd'⟩ := hd
    refine ⟨d, hd0, ?_⟩
    have : (fun t => area (o.flip.q t)) = fun t => area (o.q t) := funext hq
    rw [this]; exact hd'
  · intro t ht; rw [hq]; exact hnz t ht

theorem Orbit.reverse_flip_BWing {m : Mass} {o : Orbit m} {t₀ t₂ : ℝ}
    (h : o.reverse.BWing t₀ t₂) : o.flip.reverse.BWing t₀ t₂ :=
  h.flip

/-! ## Step 1: one index -/

theorem singular_one_index (A' P' : ℝ) (hA : 0 ≤ A') (hP : 0 ≤ P')
    (hE : (A'^2+P'^2)/2 ≤ 1) :
    ∃ κ₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : Mass), PositiveMass m →
      m 0/(m 0+m 1) ≤ 1/4 → m 2/(m 2+m 1) ≤ 1/4 →
      ∀ (o : Orbit m) (t₀ t₂ x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0-o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2-o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → 0 < bmP o t₀ x y → |bmk o t₀ x y| ≤ κ₀ →
      lcAugmentedLaunch (m 0,m 1,m 2,bmSigma x y) (bmA o t₀ x y) (bmY m x y)
          (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,0) A' 1 0 0 P') δ →
      (P' = 0 → lcAugmentedLaunch (m 0,m 1,m 2,bmSigma x y) (bmA o t₀ x y) (bmY m x y)
          (bmB o t₀ x y) (bmk o t₀ x y) (-bmP o t₀ x y) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,0) A' 1 0 0 0) δ) → False := by
  rcases hP.eq_or_lt with h0 | hpos
  · subst h0
    have hE' : A'^2/2 ≤ 1 := by simpa using hE
    obtain ⟨κ₀, hκ₀, δ, hδ, hwing⟩ := singular_radial_orbit A' hA hE'
    refine ⟨κ₀, hκ₀, δ, hδ, ?_⟩
    intro m hm _ _ o t₀ t₂ x y hx hy h0 h2 hw hPp hk hp hn
    obtain ⟨hlt, hdom, _, _, _, hnz, hz, hmid⟩ := hw
    exact hwing m hm o t₀ t₂ x y hx hy hlt h0 h2 hdom hnz hz hPp.ne' hk hp (hn rfl) hmid
  · obtain ⟨δ, hδ, hwing⟩ := singular_cone_orbit A' P' hA hpos hE
    refine ⟨1, one_pos, δ, hδ, ?_⟩
    intro m hm ha4 hc4 o t₀ t₂ x y hx hy h0 h2 hw hPp _ hp _
    obtain ⟨hlt, hdom, _, _, _, hnz, hz, hmid⟩ := hw
    exact hwing m hm ha4 hc4 o t₀ t₂ x y hx hy hlt h0 h2 hdom hnz hz hPp.ne' hp hmid


/-! ## Step 2: positive-`P` variants -/

theorem bwing_variant {m : Mass} (o : Orbit m) {t₀ t₂ x y : ℝ}
    (h0 : o.q t₀ 0-o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2-o.q t₀ 1 = (y : ℂ))
    (hw : o.BWing t₀ t₂) (hP : bmP o t₀ x y ≠ 0) :
    ∃ o' : Orbit m, o'.q t₀ 0-o'.q t₀ 1 = -(x : ℂ) ∧ o'.q t₀ 2-o'.q t₀ 1 = (y : ℂ) ∧
      o'.BWing t₀ t₂ ∧ bmA o' t₀ x y = bmA o t₀ x y ∧ bmB o' t₀ x y = bmB o t₀ x y ∧
      bmP o' t₀ x y = |bmP o t₀ x y| ∧ 0 < bmP o' t₀ x y := by
  rcases lt_or_gt_of_ne hP with hneg | hpos
  · refine ⟨o.conj, (o.conj_q_diff_real h0 h2).1, (o.conj_q_diff_real h0 h2).2, hw.conj,
      bmA_conj o t₀ x y, bmB_conj o t₀ x y, ?_, ?_⟩
    · rw [bmP_conj, abs_of_neg hneg]
    · rw [bmP_conj]; exact neg_pos.2 hneg
  · exact ⟨o, h0, h2, hw, rfl, rfl, (abs_of_pos hpos).symm, hpos⟩

/-- Data of an orbit in normal form with a forward wing and positive transverse parameter. -/
def VData (a c ε A P B σ Y : ℝ) : Prop :=
  ∃ (o : Orbit (dominantMass a c ε)) (t₀ t₂ x y : ℝ), 0 < x ∧ 0 < y ∧
    o.q t₀ 0-o.q t₀ 1 = -(x : ℂ) ∧ o.q t₀ 2-o.q t₀ 1 = (y : ℂ) ∧
    o.BWing t₀ t₂ ∧ 0 < bmP o t₀ x y ∧ bmA o t₀ x y = A ∧ bmP o t₀ x y = P ∧
    bmB o t₀ x y = B ∧ bmSigma x y = σ ∧ bmY (dominantMass a c ε) x y = Y

theorem vdata_of_orig (a c ε : ℝ) (o : Orbit (dominantMass a c ε)) {t₀ t₂ tb x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0-o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2-o.q t₀ 1 = (y : ℂ))
    (hw : o.BWing t₀ t₂) (hr : o.reverse.BWing (-t₀) (-tb)) (hP : bmP o t₀ x y ≠ 0) :
    VData a c ε (bmA o t₀ x y) |bmP o t₀ x y| (bmB o t₀ x y) (bmSigma x y)
        (bmY (dominantMass a c ε) x y) ∧
      VData a c ε (-bmA o t₀ x y) |bmP o t₀ x y| (-bmB o t₀ x y) (bmSigma x y)
        (bmY (dominantMass a c ε) x y) := by
  constructor
  · obtain ⟨o', h0', h2', hw', hA, hB, hP', hpos⟩ := bwing_variant o h0 h2 hw hP
    exact ⟨o', t₀, t₂, x, y, hx, hy, h0', h2', hw', hpos, hA, hP', hB, rfl, rfl⟩
  · have h0r := (o.reverse_q_diff_real h0 h2).1
    have h2r := (o.reverse_q_diff_real h0 h2).2
    have hPr : bmP o.reverse (-t₀) x y ≠ 0 := by rw [bmP_reverse]; exact neg_ne_zero.2 hP
    obtain ⟨o', h0', h2', hw', hA, hB, hP', hpos⟩ := bwing_variant o.reverse h0r h2r hr hPr
    refine ⟨o', -t₀, -tb, x, y, hx, hy, h0', h2', hw', hpos, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hA, bmA_reverse]
    · rw [hP', bmP_reverse, abs_neg]
    · rw [hB, bmB_reverse]

theorem positiveMass_dominant {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < ε) :
    PositiveMass (dominantMass a c ε) := by
  intro i
  fin_cases i <;> simp [dominantMass] <;> positivity

theorem vdata_exclusion (a c A' P' : ℝ) (ha : 0 < a) (hc : 0 < c) (hA : 0 ≤ A') (hP : 0 ≤ P')
    (hE : (A'^2+P'^2)/2 ≤ 1) :
    ∃ κ₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε →
      ε*a/(ε*a+1) ≤ 1/4 → ε*c/(ε*c+1) ≤ 1/4 →
      ∀ A P B σ Y : ℝ, VData a c ε A P B σ Y →
      |lcZeroAngularSlope (ε*a) 1 (ε*c) σ Y| ≤ κ₀ →
      lcAugmentedLaunch (ε*a,1,ε*c,σ) A Y B (lcZeroAngularSlope (ε*a) 1 (ε*c) σ Y) P ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,0) A' 1 0 0 P') δ →
      (P' = 0 → lcAugmentedLaunch (ε*a,1,ε*c,σ) A Y B (lcZeroAngularSlope (ε*a) 1 (ε*c) σ Y)
          (-P) ∈ Metric.ball (lcAugmentedLaunch (0,1,0,0) A' 1 0 0 0) δ) → False := by
  obtain ⟨κ₀, hκ₀, δ, hδ, hone⟩ := singular_one_index A' P' hA hP hE
  refine ⟨κ₀, hκ₀, δ, hδ, ?_⟩
  intro ε he ha4 hc4 A P B σ Y hV hk hp hn
  obtain ⟨o, t₀, t₂, x, y, hx, hy, h0, h2, hw, hpos, rfl, rfl, rfl, rfl, rfl⟩ := hV
  have hm := positiveMass_dominant ha hc he
  have hdom : t₀ ∈ o.domain := hw.2.1 ⟨le_rfl, hw.1.le⟩
  have hkk := bm_slope hm o hdom hx hy h0 h2 hpos.ne'
  have e0 : dominantMass a c ε 0 = ε*a := rfl
  have e1 : dominantMass a c ε 1 = 1 := rfl
  have e2 : dominantMass a c ε 2 = ε*c := rfl
  rw [e0, e1, e2] at hkk
  refine hone (dominantMass a c ε) hm ?_ ?_ o t₀ t₂ x y hx hy h0 h2 hw hpos ?_ ?_ ?_
  · rw [e0, e1]; simpa using ha4
  · rw [e2, e1]; simpa using hc4
  · rw [hkk]; exact hk
  · rw [e0, e1, e2, hkk]; exact hp
  · intro h; rw [e0, e1, e2, hkk]; exact hn h

/-! ## Step 3: normalization and the limit argument -/

theorem normalize_wings {m : Mass} (o : Orbit m) {t₀ t₂ tb : ℝ} (hw : o.BWing t₀ t₂)
    (hr : o.reverse.BWing (-t₀) (-tb)) :
    ∃ (o' : Orbit m) (x y : ℝ), 0 < x ∧ 0 < y ∧
      o'.q t₀ 0-o'.q t₀ 1 = -(x : ℂ) ∧ o'.q t₀ 2-o'.q t₀ 1 = (y : ℂ) ∧
      o'.BWing t₀ t₂ ∧ o'.reverse.BWing (-t₀) (-tb) ∧
      ‖o.q t₀ 0 - o.q t₀ 1‖ = x ∧ ‖o.q t₀ 2 - o.q t₀ 1‖ = y := by
  have hdom : t₀ ∈ o.domain := hw.2.1 ⟨le_rfl, hw.1.le⟩
  obtain ⟨ω, hω, x, y, hx, hy, h0, h2⟩ := o.exists_rotate_real_differences hdom hw.2.2.1
  refine ⟨o.rotate ω hω, x, y, hx, hy, h0, h2, hw.rotate ω hω, hr.rotate ω hω, ?_, ?_⟩
  · have : ‖(o.rotate ω hω).q t₀ 0 - (o.rotate ω hω).q t₀ 1‖ = ‖o.q t₀ 0 - o.q t₀ 1‖ := by
      show ‖ω * o.q t₀ 0 - ω * o.q t₀ 1‖ = _
      rw [← mul_sub, norm_mul, hω, one_mul]
    rw [← this, h0, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  · have : ‖(o.rotate ω hω).q t₀ 2 - (o.rotate ω hω).q t₀ 1‖ = ‖o.q t₀ 2 - o.q t₀ 1‖ := by
      show ‖ω * o.q t₀ 2 - ω * o.q t₀ 1‖ = _
      rw [← mul_sub, norm_mul, hω, one_mul]
    rw [← this, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]

theorem lc_launch_continuous (a c : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      lcAugmentedLaunch (p.1*a, 1, p.1*c, p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold lcAugmentedLaunch lcLaunchState
  fun_prop

theorem dominant_apply0 (a c ε : ℝ) : dominantMass a c ε 0 = ε * a := rfl
theorem dominant_apply1 (a c ε : ℝ) : dominantMass a c ε 1 = 1 := rfl
theorem dominant_apply2 (a c ε : ℝ) : dominantMass a c ε 2 = ε * c := rfl

theorem energy_alg (a c e s : ℝ) (ha : a ≠ 0) (he : e ≠ 0) (hs : 1 - s ≠ 0)
    (hea : e * a + 1 ≠ 0) :
    s * (1 * (e * c) / (1 - s) + e * a * (e * c)) / (e * a * 1 / (e * a + 1)) =
      s * (c / (1 - s) + e * a * c) * (1 + e * a) / a := by
  have : 1 + e * a ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem slope_alg (a c e s Y : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) (hY : Y ≠ 0)
    (hea : e * a + 1 ≠ 0) :
    lcZeroAngularSlope (e * a) 1 (e * c) s Y =
      a * (1 + e * a + e * c) * s ^ 2 / (c * (1 + e * a) ^ 2 * Y) := by
  unfold lcZeroAngularSlope
  have : 1 + e * a ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem singular_core (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧
      ∃ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb : ℝ), o.BWing t₀ t₂ ∧
        o.reverse.BWing (-t₀) (-tb) ∧
        ‖o.q t₀ 0 - o.q t₀ 1‖ < 1 / ((n : ℝ) + 1) * ‖o.q t₀ 2 - o.q t₀ 1‖) : False := by
  choose ε hε0 hε1 o t₀ t₂ tb hw hr hlt using hseq
  have hnorm : ∀ n, ∃ (o' : Orbit (dominantMass a c (ε n))) (x y : ℝ), 0 < x ∧ 0 < y ∧
      o'.q (t₀ n) 0 - o'.q (t₀ n) 1 = -(x : ℂ) ∧ o'.q (t₀ n) 2 - o'.q (t₀ n) 1 = (y : ℂ) ∧
      o'.BWing (t₀ n) (t₂ n) ∧ o'.reverse.BWing (-t₀ n) (-tb n) ∧
      x < 1 / ((n : ℝ) + 1) * y := by
    intro n
    obtain ⟨o', x, y, hx, hy, h0, h2, hw', hr', hnx, hny⟩ :=
      normalize_wings (o n) (hw n) (hr n)
    exact ⟨o', x, y, hx, hy, h0, h2, hw', hr', by rw [← hnx, ← hny]; exact hlt n⟩
  choose ob x y hx hy h0 h2 hwb hrb hxy using hnorm
  have hm : ∀ n, PositiveMass (dominantMass a c (ε n)) :=
    fun n => positiveMass_dominant ha hc (hε0 n)
  have hdom : ∀ n, t₀ n ∈ (ob n).domain := fun n => (hwb n).2.1 ⟨le_rfl, (hwb n).1.le⟩
  have hPne : ∀ n, bmP (ob n) (t₀ n) (x n) (y n) ≠ 0 := by
    intro n hP
    rw [bmP_eq_zero_iff _ _ (hx n) (hy n)] at hP
    obtain ⟨d, hd0, hd⟩ := (hwb n).2.2.2.2.1
    exact Orbit.transverse_inner_velocity_im_ne (hm n) (ob n) (hdom n) (hx n) (hy n)
      (h0 n) (h2 n) hd hd0 hP
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, ∀ n, σ n = bmSigma (x n) (y n) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ n, Y n = bmY (dominantMass a c (ε n)) (x n) (y n) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ n, A n = bmA (ob n) (t₀ n) (x n) (y n) := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ n, P n = |bmP (ob n) (t₀ n) (x n) (y n)| :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ n, B n = bmB (ob n) (t₀ n) (x n) (y n) := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℝ, ∀ n,
      k n = lcZeroAngularSlope (ε n * a) 1 (ε n * c) (σ n) (Y n) := ⟨_, fun _ => rfl⟩
  have hσ0 : ∀ n, 0 < σ n := fun n => by rw [hσ]; exact bmSigma_pos (hx n) (hy n)
  have hσ1 : ∀ n, σ n < 1 := fun n => by rw [hσ]; exact bmSigma_lt_one (hx n) (hy n)
  have hYpos : ∀ n, 0 < Y n := fun n => by rw [hY]; exact bmY_pos (hm n) (hx n) (hy n)
  have hσs : ∀ n, σ n < 1 / ((n : ℝ) + 1) := by
    intro n
    rw [hσ]; unfold bmSigma
    have h := hxy n
    have hx' := hx n
    have hy' := hy n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h' : x n * ((n : ℝ) + 1) < y n := by
      calc x n * ((n : ℝ) + 1) < (1 / ((n : ℝ) + 1) * y n) * ((n : ℝ) + 1) :=
            mul_lt_mul_of_pos_right h hn
        _ = y n := by field_simp
    rw [div_lt_div_iff₀ (by positivity) hn]
    linarith
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hεt : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n => (hε0 n).le) (fun n => (hε1 n).le) hlim0
  have hσt : Tendsto σ atTop (𝓝 0) :=
    squeeze_zero (fun n => (hσ0 n).le) (fun n => (hσs n).le) hlim0
  -- the exterior position
  have hα : ∀ n, 0 ≤ ε n * a / (ε n * a + 1) ∧ ε n * a / (ε n * a + 1) < 1 := by
    intro n
    have h1 := hε0 n
    have h2 : 0 < ε n * a := by positivity
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have hYeq : ∀ n, Y n - 1 = -(1 - ε n * a / (ε n * a + 1)) * σ n := by
    intro n
    rw [hY, hσ]
    unfold bmY bmAlpha bmSigma
    rw [dominant_apply0, dominant_apply1]
    have := hx n
    have := hy n
    have := hε0 n
    have : 0 < ε n * a := by positivity
    field_simp
    ring
  have hYabs : ∀ n, |Y n - 1| ≤ σ n := by
    intro n
    rw [hYeq, abs_mul, abs_neg, abs_of_pos (hσ0 n)]
    have h1 : |1 - ε n * a / (ε n * a + 1)| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hα n).1, (hα n).2], by linarith [(hα n).1, (hα n).2]⟩
    nlinarith [hσ0 n]
  have hYt : Tendsto Y atTop (𝓝 1) := by
    have h : Tendsto (fun n => Y n - 1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hYabs n) hσt
    simpa using h.add_const 1
  -- the energy bound
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, ∀ e s,
      G e s = (1 + e * a) + s * (c / (1 - s) + e * a * c) * (1 + e * a) / a :=
    ⟨_, fun _ _ => rfl⟩
  have hen : ∀ n, ((A n) ^ 2 + (P n) ^ 2) / 2 ≤ G (ε n) (σ n) := by
    intro n
    have h := bm_inner_energy_bound (ob n) (hm n) (hdom n) (hx n) (hy n) (h0 n) (h2 n)
    rw [dominant_apply0, dominant_apply1, dominant_apply2] at h
    have hs1 := hσ1 n
    have heq := energy_alg a c (ε n) (bmSigma (x n) (y n)) ha.ne' (hε0 n).ne'
      (by rw [← hσ]; linarith) (by have := hε0 n; positivity)
    rw [hA, hP, sq_abs, hG, hσ]
    rw [heq] at h
    linarith
  have hGt : Tendsto (fun n => G (ε n) (σ n)) atTop (𝓝 1) := by
    have hc0 : ContinuousAt (fun p : ℝ × ℝ =>
        (1 + p.1 * a) + p.2 * (c / (1 - p.2) + p.1 * a * c) * (1 + p.1 * a) / a) (0, 0) := by
      fun_prop (disch := first | (simp [ha.ne', hc.ne']; done) | (norm_num; done) | exact ha.ne' | exact hc.ne')
    have h := hc0.tendsto.comp (hεt.prodMk_nhds hσt)
    have h' : Tendsto ((fun p : ℝ × ℝ =>
        (1 + p.1 * a) + p.2 * (c / (1 - p.2) + p.1 * a * c) * (1 + p.1 * a) / a) ∘
        fun n => (ε n, σ n)) atTop (𝓝 1) := by
      convert h using 2
      simp
    exact Tendsto.congr (fun n => (hG _ _).symm) h'
  -- the exterior velocity
  have hBb : ∀ n, |B n| ≤ bmBBound a c (ε n) (σ n) := by
    intro n
    rw [hB, hσ]
    exact bm_outer_bound a c (ε n) ha hc (hε0 n) (ob n) (hdom n) (hx n) (hy n) (h0 n) (h2 n)
  have hBBt : Tendsto (fun n => bmBBound a c (ε n) (σ n)) atTop (𝓝 0) := by
    have hc0 : ContinuousAt (fun p : ℝ × ℝ => bmBBound a c p.1 p.2) (0, 0) := by
      unfold bmBBound bmBv bmAv
      fun_prop (disch := first | (simp [ha.ne', hc.ne']; done) | (norm_num; done) | exact ha.ne' | exact hc.ne')
    have h := hc0.tendsto.comp (hεt.prodMk_nhds hσt)
    have h' : Tendsto ((fun p : ℝ × ℝ => bmBBound a c p.1 p.2) ∘ fun n => (ε n, σ n))
        atTop (𝓝 0) := by
      convert h using 2
      simp [bmBBound]
    exact h'
  have hBt : Tendsto B atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hBb n) hBBt
  -- the slope
  have hkK : ∀ n, k n = a * (1 + ε n * a + ε n * c) * σ n ^ 2 /
      (c * (1 + ε n * a) ^ 2 * Y n) := by
    intro n
    rw [hk]
    exact slope_alg a c (ε n) (σ n) (Y n) ha.ne' hc.ne' (hε0 n).ne' (hYpos n).ne'
      (by have := hε0 n; positivity)
  have hkt : Tendsto k atTop (𝓝 0) := by
    have hc0 : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
        a * (1 + p.1 * a + p.1 * c) * p.2.1 ^ 2 / (c * (1 + p.1 * a) ^ 2 * p.2.2)) (0, 0, 1) := by
      fun_prop (disch := first | (simp [ha.ne', hc.ne']; done) | (norm_num; done) | exact ha.ne' | exact hc.ne')
    have h := hc0.tendsto.comp (hεt.prodMk_nhds (hσt.prodMk_nhds hYt))
    have h' : Tendsto ((fun p : ℝ × ℝ × ℝ =>
        a * (1 + p.1 * a + p.1 * c) * p.2.1 ^ 2 / (c * (1 + p.1 * a) ^ 2 * p.2.2)) ∘
        fun n => (ε n, σ n, Y n)) atTop (𝓝 0) := by
      convert h using 2
      simp
    exact Tendsto.congr (fun n => (hkK n).symm) h'
  -- boundedness and a convergent subsequence
  obtain ⟨M, hM⟩ := hGt.bddAbove_range
  have hAP : ∀ n, (A n) ^ 2 + (P n) ^ 2 ≤ 2 * M := fun n => by
    have h1 := hM ⟨n, rfl⟩
    have h2 := hen n
    linarith
  have hM0 : 0 ≤ M := by
    have := hAP 0
    nlinarith [sq_nonneg (A 0), sq_nonneg (P 0)]
  have hmem : ∀ n, (A n, P n) ∈ Metric.closedBall (0 : ℝ × ℝ) (2 * M + 1) := by
    intro n
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]
      exact abs_le_of_sq_le_sq (by nlinarith [hAP n, sq_nonneg (P n)]) (by linarith)
    · rw [Real.norm_eq_abs]
      exact abs_le_of_sq_le_sq (by nlinarith [hAP n, sq_nonneg (A n)]) (by linarith)
  obtain ⟨⟨As, Ps⟩, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hAφ : Tendsto (A ∘ φ) atTop (𝓝 As) := (continuous_fst.tendsto _).comp hlim
  have hPφ : Tendsto (P ∘ φ) atTop (𝓝 Ps) := (continuous_snd.tendsto _).comp hlim
  have hεφ : Tendsto (ε ∘ φ) atTop (𝓝 0) := hεt.comp hφt
  have hσφ : Tendsto (σ ∘ φ) atTop (𝓝 0) := hσt.comp hφt
  have hYφ : Tendsto (Y ∘ φ) atTop (𝓝 1) := hYt.comp hφt
  have hBφ : Tendsto (B ∘ φ) atTop (𝓝 0) := hBt.comp hφt
  have hkφ : Tendsto (k ∘ φ) atTop (𝓝 0) := hkt.comp hφt
  have hPs : 0 ≤ Ps := ge_of_tendsto' hPφ (fun n => by
    show 0 ≤ P (φ n)
    rw [hP]; exact abs_nonneg _)
  have hE : (As ^ 2 + Ps ^ 2) / 2 ≤ 1 :=
    le_of_tendsto_of_tendsto' (((hAφ.pow 2).add (hPφ.pow 2)).div_const 2) (hGt.comp hφt)
      (fun n => hen (φ n))
  have hV : ∀ n, VData a c (ε n) (A n) (P n) (B n) (σ n) (Y n) ∧
      VData a c (ε n) (-A n) (P n) (-B n) (σ n) (Y n) := by
    intro n
    have := vdata_of_orig a c (ε n) (ob n) (hx n) (hy n) (h0 n) (h2 n) (hwb n) (hrb n) (hPne n)
    rw [hA, hP, hB, hσ, hY]
    exact this
  have finish : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ s * As →
      (∀ n, VData a c (ε n) (s * A n) (P n) (s * B n) (σ n) (Y n)) → False := by
    intro s hs hsA hVs
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hE' : ((s * As) ^ 2 + Ps ^ 2) / 2 ≤ 1 := by rw [mul_pow, hs2, one_mul]; exact hE
    obtain ⟨κ₀, hκ₀, δ, hδ, hex⟩ := vdata_exclusion a c (s * As) Ps ha hc hsA hPs hE'
    have hT : Tendsto (fun n => (ε (φ n), σ (φ n), s * A (φ n), Y (φ n), s * B (φ n),
        k (φ n), P (φ n))) atTop (𝓝 (0, 0, s * As, 1, s * 0, 0, Ps)) :=
      hεφ.prodMk_nhds (hσφ.prodMk_nhds ((hAφ.const_mul s).prodMk_nhds (hYφ.prodMk_nhds
        ((hBφ.const_mul s).prodMk_nhds (hkφ.prodMk_nhds hPφ)))))
    have hL := ((lc_launch_continuous a c).tendsto _).comp hT
    have hval : (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        lcAugmentedLaunch (p.1*a, 1, p.1*c, p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          p.2.2.2.2.2.1 p.2.2.2.2.2.2) (0, 0, s * As, 1, s * 0, 0, Ps) =
        lcAugmentedLaunch (0, 1, 0, 0) (s * As) 1 0 0 Ps := by
      simp
    have hev1 : ∀ᶠ n in atTop, lcAugmentedLaunch (ε (φ n) * a, 1, ε (φ n) * c, σ (φ n))
        (s * A (φ n)) (Y (φ n)) (s * B (φ n)) (k (φ n)) (P (φ n)) ∈
        Metric.ball (lcAugmentedLaunch (0, 1, 0, 0) (s * As) 1 0 0 Ps) δ := by
      rw [← hval]
      exact hL.eventually (Metric.ball_mem_nhds _ hδ)
    have hev2 : ∀ᶠ n in atTop, Ps = 0 → lcAugmentedLaunch (ε (φ n) * a, 1, ε (φ n) * c, σ (φ n))
        (s * A (φ n)) (Y (φ n)) (s * B (φ n)) (k (φ n)) (-P (φ n)) ∈
        Metric.ball (lcAugmentedLaunch (0, 1, 0, 0) (s * As) 1 0 0 0) δ := by
      by_cases hP0 : Ps = 0
      · have hT' : Tendsto (fun n => (ε (φ n), σ (φ n), s * A (φ n), Y (φ n), s * B (φ n),
            k (φ n), -P (φ n))) atTop (𝓝 (0, 0, s * As, 1, s * 0, 0, -Ps)) :=
          hεφ.prodMk_nhds (hσφ.prodMk_nhds ((hAφ.const_mul s).prodMk_nhds (hYφ.prodMk_nhds
            ((hBφ.const_mul s).prodMk_nhds (hkφ.prodMk_nhds hPφ.neg)))))
        have hL' := ((lc_launch_continuous a c).tendsto _).comp hT'
        have hval' : (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
            lcAugmentedLaunch (p.1*a, 1, p.1*c, p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
              p.2.2.2.2.2.1 p.2.2.2.2.2.2) (0, 0, s * As, 1, s * 0, 0, -Ps) =
            lcAugmentedLaunch (0, 1, 0, 0) (s * As) 1 0 0 0 := by
          rw [hP0]; simp
        rw [← hval'] at *
        have := hL'.eventually (Metric.ball_mem_nhds _ hδ)
        filter_upwards [this] with n hn _
        exact hn
      · exact Eventually.of_forall (fun n h => absurd h hP0)
    have hkabs : Tendsto (fun n => |k (φ n)|) atTop (𝓝 0) := by
      have := hkφ.abs
      rwa [abs_zero] at this
    have hev3 : ∀ᶠ n in atTop, |k (φ n)| < κ₀ := (tendsto_order.1 hkabs).2 _ hκ₀
    have hθ : (0 : ℝ) < 1 / (3 * (a + c)) := by positivity
    have hev4 : ∀ᶠ n in atTop, ε (φ n) < 1 / (3 * (a + c)) := (tendsto_order.1 hεφ).2 _ hθ
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
    have hkn : lcZeroAngularSlope (ε (φ n) * a) 1 (ε (φ n) * c) (σ (φ n)) (Y (φ n)) =
        k (φ n) := (hk _).symm
    have he := hε0 (φ n)
    rw [lt_div_iff₀ (by positivity)] at hn4
    refine hex (ε (φ n)) he ?_ ?_ (s * A (φ n)) (P (φ n)) (s * B (φ n)) (σ (φ n)) (Y (φ n))
      (hVs (φ n)) ?_ ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos he ha, mul_pos he hc]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos he ha, mul_pos he hc]
    · rw [hkn]; exact hn3.le
    · rw [hkn]; exact hn1
    · intro hP0; rw [hkn]; exact hn2 hP0
  by_cases hAs : 0 ≤ As
  · exact finish 1 (Or.inl rfl) (by simpa using hAs)
      (fun n => by simpa only [one_mul] using (hV n).1)
  · exact finish (-1) (Or.inr rfl) (by linarith [not_le.1 hAs])
      (fun n => by simpa only [neg_one_mul] using (hV n).2)

/-! ## The two exclusion theorems -/

/-- **Singular-gap exclusion, A side.** -/
theorem singular_exclusion_A (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η → ∀ (m : Mass), m = dominantMass a c ε →
      ∀ (o : Orbit m) (t₀ t₂ tb : ℝ), o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      ‖o.q t₀ 0 - o.q t₀ 1‖ < η * ‖o.q t₀ 2 - o.q t₀ 1‖ → False := by
  by_contra hcon
  push_neg at hcon
  apply singular_core a c ha hc
  intro n
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨ε, hε0, hε1, m, hm, o, t₀, t₂, tb, hw, hr, hlt⟩ := hcon _ hn
  subst hm
  exact ⟨ε, hε0, hε1, o, t₀, t₂, tb, hw, hr, hlt.1⟩

/-- **Singular-gap exclusion, C side**: the same with bodies 0 and 2 exchanged. -/
theorem singular_exclusion_C (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η → ∀ (m : Mass), m = dominantMass a c ε →
      ∀ (o : Orbit m) (t₀ t₂ tb : ℝ), o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      ‖o.q t₀ 2 - o.q t₀ 1‖ < η * ‖o.q t₀ 0 - o.q t₀ 1‖ → False := by
  obtain ⟨η, hη, h⟩ := singular_exclusion_A c a hc ha
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη m hm o t₀ t₂ tb hw hr hlt
  refine h ε hε hεη (flipMass m) (by rw [hm, flipMass_dominantMass]) o.flip t₀ t₂ tb
    hw.flip (Orbit.reverse_flip_BWing hr) ?_
  rw [Orbit.flip_q01, Orbit.flip_q21, norm_star, norm_star]
  exact hlt

end ACS4
