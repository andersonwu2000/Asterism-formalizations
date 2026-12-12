import ACS4.Partition

noncomputable section
namespace ACS4
open Set Filter Topology

/-! ## Real induction on a half-open interval -/

theorem real_induction_Ioc (P : ℝ → Prop) {a b : ℝ}
    (hclosed : ∀ t ∈ Ioc a b, (∀ s ∈ Ioo a t, P s) → P t)
    (hext : ∀ t ∈ Icc a b, t < b → (∀ s ∈ Ioc a t, P s) →
      ∃ δ > 0, t + δ ≤ b ∧ ∀ s ∈ Ioo t (t + δ), P s) :
    ∀ t ∈ Ioc a b, P t := by
  let S : Set ℝ := {t | ∀ u ∈ Ioc a t, P u}
  have hcl : IsClosed (S ∩ Icc a b) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxI : x ∈ Icc a b := closure_minimal inter_subset_right isClosed_Icc hx
    have hlt : ∀ u ∈ Ioo a x, P u := by
      intro u hu
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hx (Ioi u) (Ioi_mem_nhds hu.2)
      exact hy2.1 u ⟨hu.1, le_of_lt hy1⟩
    refine ⟨fun u hu => ?_, hxI⟩
    rcases lt_or_eq_of_le hu.2 with h | h
    · exact hlt u ⟨hu.1, h⟩
    · subst h
      exact hclosed u ⟨hu.1, hxI.2⟩ hlt
  have ha : a ∈ S := fun u hu => absurd hu.2 (not_le.mpr hu.1)
  have hgt : ∀ x ∈ S ∩ Ico a b, S ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx⟩
    obtain ⟨δ, hδ, hb, h⟩ := hext x ⟨hx.1, hx.2.le⟩ hx.2 hxS
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨x + δ, by simp [hδ], fun y hy u hu => ?_⟩
    by_cases hux : u ≤ x
    · exact hxS u ⟨hu.1, hux⟩
    · exact h u ⟨lt_of_not_ge hux, lt_of_le_of_lt hu.2 hy.2⟩
  have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin ha hgt
  intro t ht
  exact hsub ⟨ht.1.le, ht.2⟩ t ⟨ht.1, le_rfl⟩

/-! ## One-sided limit helpers -/

theorem le_of_frequently_left {f : ℝ → ℝ} {t c : ℝ} (hf : ContinuousAt f t)
    (h : ∃ᶠ s in 𝓝[<] t, f s ≤ c) : f t ≤ c := by
  by_contra hlt
  push Not at hlt
  have h1 : ∀ᶠ s in 𝓝 t, c < f s := ContinuousAt.eventually_lt continuousAt_const hf hlt
  have h2 : ∀ᶠ s in 𝓝[<] t, c < f s := h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨s, h3, h4⟩ := (h.and_eventually h2).exists
  linarith

theorem deriv_nonpos_of_frequently_left {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t)
    (h : ∃ᶠ s in 𝓝[<] t, f t ≤ f s) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hs : ∀ᶠ s in 𝓝[<] t, 0 < slope f t s :=
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).1).eventually_const_lt hpos
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := ((h.and_eventually hs).and_eventually
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] t, s ∈ Iio t)).exists
  rw [slope_def_field] at h2
  have hst : s - t < 0 := sub_neg.mpr h3
  have : (f s - f t) / (s - t) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) hst.le
  linarith

theorem eventually_gt_of_deriv_pos {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t)
    (hpos : 0 < d) : ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have hs : ∀ᶠ s in 𝓝[>] t, 0 < slope f t s :=
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2).eventually_const_lt hpos
  filter_upwards [hs, self_mem_nhdsWithin] with s h1 h2
  rw [slope_def_field] at h1
  have hst : 0 < s - t := sub_pos.mpr h2
  have := (div_pos_iff_of_pos_right hst).mp h1
  linarith


/-! ## Flip dictionary -/

@[simp] theorem Orbit.flip_q20 {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.q t 2-o.flip.q t 0 = star (o.q t 0-o.q t 2) := by
  simp [Orbit.flip, flipState, star_sub]

theorem Orbit.flip_cross_eq {m : Mass} (o : Orbit m) (t : ℝ) :
    cross (components (o.flip.q t 0-o.flip.q t 1)) (components (o.flip.q t 2-o.flip.q t 1)) =
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) := by
  simp only [Orbit.flip_q01, Orbit.flip_q21, cross_conjugate]
  rw [cross_exchange, neg_neg]

theorem Orbit.flip_dot_eq {m : Mass} (o : Orbit m) (t : ℝ) :
    dot (components (o.flip.q t 0-o.flip.q t 1)) (components (o.flip.q t 2-o.flip.q t 1)) =
      dot (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) := by
  simp only [Orbit.flip_q01, Orbit.flip_q21, dot_conjugate]
  rw [dot_exchange]

theorem Orbit.flip_nearestAt_A {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.nearestAt .A t ↔ o.nearestAt .C t := by
  simp only [Orbit.nearestAt, Orbit.flip_q01, Orbit.flip_q21, norm_star]

theorem Orbit.flip_nearestAt_C {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.nearestAt .C t ↔ o.nearestAt .A t := by
  simp only [Orbit.nearestAt, Orbit.flip_q01, Orbit.flip_q21, norm_star]

theorem Orbit.flip_coneAt_A {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.coneAt .A t ↔ o.coneAt .C t := by
  simp only [Orbit.coneAt, Orbit.flip_angularSeparation, Orbit.flip_innerAngular, neg_lt_zero,
    Orbit.flip_innerMagnitude, flipMass, outerSwap_zero, outerSwap_one]

theorem Orbit.flip_coneAt_C {m : Mass} (o : Orbit m) (t : ℝ) :
    o.flip.coneAt .C t ↔ o.coneAt .A t := by
  simp only [Orbit.coneAt, Orbit.flip_angularSeparation, Orbit.flip_outerAngular, neg_pos,
    Orbit.flip_outerMagnitude, flipMass, outerSwap_two, outerSwap_one]

/-- The invariant carried by the continuation: whichever pair is nearest has its cone. -/
def Orbit.coneInv {m : Mass} (o : Orbit m) (s : ℝ) : Prop :=
  (o.nearestAt .A s → o.coneAt .A s) ∧ (o.nearestAt .C s → o.coneAt .C s)

theorem Orbit.flip_coneInv {m : Mass} (o : Orbit m) (s : ℝ) :
    o.flip.coneInv s ↔ o.coneInv s := by
  unfold Orbit.coneInv
  rw [o.flip_nearestAt_A, o.flip_nearestAt_C, o.flip_coneAt_A, o.flip_coneAt_C]
  exact and_comm

theorem Orbit.coneInv.cone {m : Mass} {o : Orbit m} {s : ℝ} (h : o.coneInv s)
    (X : NearestSide) (hn : o.nearestAt X s) : o.coneAt X s := by
  cases X
  · exact h.1 hn
  · exact h.2 hn

theorem Orbit.coneInv_of_cone_strict {m : Mass} (o : Orbit m) {s : ℝ} (X Y : NearestSide)
    (hXY : X ≠ Y) (hY : ¬ o.nearestAt Y s) (hc : o.coneAt X s) : o.coneInv s := by
  cases X <;> cases Y
  · exact absurd rfl hXY
  · exact ⟨fun _ => hc, fun h => absurd h hY⟩
  · exact ⟨fun h => absurd h hY, fun _ => hc⟩
  · exact absurd rfl hXY

theorem Orbit.nearest_total {m : Mass} (o : Orbit m) (s : ℝ) :
    o.nearestAt .A s ∨ o.nearestAt .C s := by
  rcases le_total ‖o.q s 0-o.q s 1‖ ‖o.q s 2-o.q s 1‖ with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ## Continuity helpers -/

theorem Orbit.continuousAt_rel {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain) (i j : Body) :
    ContinuousAt (fun s => o.q s i-o.q s j) t :=
  (o.relative_position_deriv ht i j).continuousAt

theorem continuousAt_dot_alpha (u v : ℝ → ℂ) {t : ℝ} (hu : ContinuousAt u t)
    (hv : ContinuousAt v t) (α : ℝ) :
    ContinuousAt (fun s => dot (components (u s)) (components (v s)) - α*‖u s‖^2) t := by
  have h1 : ContinuousAt (fun s => (u s).re) t := Complex.continuous_re.continuousAt.comp hu
  have h2 : ContinuousAt (fun s => (u s).im) t := Complex.continuous_im.continuousAt.comp hu
  have h3 : ContinuousAt (fun s => (v s).re) t := Complex.continuous_re.continuousAt.comp hv
  have h4 : ContinuousAt (fun s => (v s).im) t := Complex.continuous_im.continuousAt.comp hv
  change ContinuousAt (fun s => (u s).re*(v s).re+(u s).im*(v s).im - α*‖u s‖^2) t
  exact ((h1.mul h3).add (h2.mul h4)).sub (continuousAt_const.mul (hu.norm.pow 2))

theorem continuousAt_cross (u v : ℝ → ℂ) {t : ℝ} (hu : ContinuousAt u t)
    (hv : ContinuousAt v t) :
    ContinuousAt (fun s => cross (components (u s)) (components (v s))) t := by
  have h1 : ContinuousAt (fun s => (u s).re) t := Complex.continuous_re.continuousAt.comp hu
  have h2 : ContinuousAt (fun s => (u s).im) t := Complex.continuous_im.continuousAt.comp hu
  have h3 : ContinuousAt (fun s => (v s).re) t := Complex.continuous_re.continuousAt.comp hv
  have h4 : ContinuousAt (fun s => (v s).im) t := Complex.continuous_im.continuousAt.comp hv
  change ContinuousAt (fun s => (u s).re*(v s).im-(u s).im*(v s).re) t
  exact (h1.mul h4).sub (h2.mul h3)

theorem Orbit.continuousAt_innerMagnitude {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain)
    (hd : dot (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) -
      (m 0/(m 0+m 1))*‖o.q t 0-o.q t 1‖^2 ≠ 0) :
    ContinuousAt o.innerMagnitude t := by
  have hc := continuousAt_cross _ _ (o.continuousAt_rel ht 0 1) (o.continuousAt_rel ht 2 1)
  have hden := continuousAt_dot_alpha _ _ (o.continuousAt_rel ht 0 1)
    (o.continuousAt_rel ht 2 1) (m 0/(m 0+m 1))
  exact Real.continuous_arctan.continuousAt.comp (hc.neg.div hden hd)

/-! ## Equal-radius guards -/

theorem Orbit.equal_radius_guards {m : Mass} (o : Orbit m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ o.domain)
    (heq : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hθ : o.angularSeparation t < Real.pi/3) :
    ‖o.q t 2-o.q t 0‖ < ‖o.q t 2-o.q t 1‖ ∧ ‖o.q t 2-o.q t 0‖ < ‖o.q t 0-o.q t 1‖ ∧
    0 < dot (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) -
      (m 0/(m 0+m 1))*‖o.q t 0-o.q t 1‖^2 ∧
    0 < dot (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) -
      (m 2/(m 2+m 1))*‖o.q t 2-o.q t 1‖^2 := by
  have hu : o.q t 0-o.q t 1 ≠ 0 := norm_pos_iff.mp (o.distance_pos ht (by decide))
  have hv : o.q t 2-o.q t 1 ≠ 0 := norm_pos_iff.mp (o.distance_pos ht (by decide))
  have hr : 0 < ‖o.q t 0-o.q t 1‖ := norm_pos_iff.mpr hu
  have hcosd := separationAngle_cos _ _ hu hv
  have hcos : 1/2 < Real.cos (separationAngle (o.q t 0-o.q t 1) (o.q t 2-o.q t 1)) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (separationAngle_mem _ _).1
      (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) hθ
    rwa [Real.cos_pi_div_three] at h
  rw [← heq] at hcosd
  have hdot : ‖o.q t 0-o.q t 1‖^2/2 < dot (components (o.q t 0-o.q t 1))
      (components (o.q t 2-o.q t 1)) := by
    rw [hcosd]
    have := mul_pos (mul_pos hr hr) (sub_pos.mpr hcos)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := distance_lt_of_dot_guard (o.q t 0-o.q t 1) (o.q t 2-o.q t 1) (by linarith)
    rwa [sub_sub_sub_cancel_right] at h
  · have h := distance_lt_of_dot_guard (o.q t 2-o.q t 1) (o.q t 0-o.q t 1)
      (by rw [dot_exchange, ← heq]; linarith)
    rwa [sub_sub_sub_cancel_right, norm_sub_rev] at h
  · nlinarith [mul_le_mul_of_nonneg_right ha4 (sq_nonneg ‖o.q t 0-o.q t 1‖)]
  · rw [← heq]
    nlinarith [mul_le_mul_of_nonneg_right hc4 (sq_nonneg ‖o.q t 0-o.q t 1‖)]


/-! ## Persistence under the torque guards (no nearest-pair assumption) -/

theorem Orbit.cone_persist_A {m : Mass} (o : Orbit m) (hm : PositiveMass m) {t0 t1 : ℝ}
    (h01 : t0 ≤ t1) (hdom : Icc t0 t1 ⊆ o.domain)
    (hcross : ∀ s ∈ Icc t0 t1,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hG : ∀ s ∈ Icc t0 t1, ‖o.q s 2-o.q s 0‖ ≤ ‖o.q s 2-o.q s 1‖)
    (hD : ∀ s ∈ Icc t0 t1, 0 < dot (components (o.q s 0-o.q s 1))
      (components (o.q s 2-o.q s 1)) - (m 0/(m 0+m 1))*‖o.q s 0-o.q s 1‖^2)
    (hθ : ∀ s ∈ Icc t0 t1, o.angularSeparation s < Real.pi/3)
    (h0 : o.coneAt .A t0) : ∀ s ∈ Icc t0 t1, o.coneAt .A s := by
  have hab : 0 < m 0+m 1 := add_pos (hm 0) (hm 1)
  have hanti := o.innerAngular_antitoneOn hm (convex_Icc t0 t1) hdom hcross hG
  have hneg : ∀ s ∈ Icc t0 t1, o.innerAngular s < 0 := fun s hs =>
    (hanti ⟨le_rfl, h01⟩ hs hs.1).trans_lt h0.2.1
  have hd : ∀ s ∈ Icc t0 t1, dot (components (o.q s 0-o.q s 1))
      (components (scaledJacobi (m 0) (m 1) (o.q s 0-o.q s 1) (o.q s 2-o.q s 1))) ≠ 0 := by
    intro s hs
    rw [dot_scaledJacobi]
    have heq : (m 0+m 1)*dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
        m 0*‖o.q s 0-o.q s 1‖^2 =
        (m 0+m 1)*(dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
          (m 0/(m 0+m 1))*‖o.q s 0-o.q s 1‖^2) := by field_simp
    rw [heq]
    exact (mul_pos hab (hD s hs)).ne'
  have hderiv : ∀ s ∈ Icc t0 t1, deriv o.innerMagnitude s < 0 := fun s hs =>
    o.jacobiMagnitude_deriv_neg hm (hdom hs) (hd s hs) (hneg s hs)
  have hmag : StrictAntiOn o.innerMagnitude (Icc t0 t1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc t0 t1)
    · intro s hs
      exact (differentiableAt_of_deriv_ne_zero (hderiv s hs).ne).continuousAt.continuousWithinAt
    · intro s hs
      exact hderiv s (interior_subset hs)
  intro s hs
  exact ⟨hθ s hs, hneg s hs,
    ((hmag.antitoneOn ⟨le_rfl, h01⟩ hs hs.1)).trans h0.2.2⟩

theorem Orbit.cone_persist_C {m : Mass} (o : Orbit m) (hm : PositiveMass m) {t0 t1 : ℝ}
    (h01 : t0 ≤ t1) (hdom : Icc t0 t1 ⊆ o.domain)
    (hcross : ∀ s ∈ Icc t0 t1,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hG : ∀ s ∈ Icc t0 t1, ‖o.q s 2-o.q s 0‖ ≤ ‖o.q s 0-o.q s 1‖)
    (hD : ∀ s ∈ Icc t0 t1, 0 < dot (components (o.q s 0-o.q s 1))
      (components (o.q s 2-o.q s 1)) - (m 2/(m 2+m 1))*‖o.q s 2-o.q s 1‖^2)
    (hθ : ∀ s ∈ Icc t0 t1, o.angularSeparation s < Real.pi/3)
    (h0 : o.coneAt .C t0) : ∀ s ∈ Icc t0 t1, o.coneAt .C s := by
  have h := o.flip.cone_persist_A (flipMass_positive hm) h01 hdom
    (fun s hs => by rw [o.flip_cross_eq]; exact hcross s hs)
    (fun s hs => by
      simp only [Orbit.flip_q20, Orbit.flip_q21, norm_star]
      rw [norm_sub_rev]
      exact hG s hs)
    (fun s hs => by
      rw [o.flip_dot_eq]
      simp only [flipMass, outerSwap_zero, outerSwap_one, Orbit.flip_q01, norm_star]
      exact hD s hs)
    (fun s hs => by rw [Orbit.flip_angularSeparation]; exact hθ s hs)
    ((o.flip_coneAt_A t0).mpr h0)
  exact fun s hs => (o.flip_coneAt_A s).mp (h s hs)

/-! ## Transfer at equal radii from the sign of the radial rate -/

theorem Orbit.inner_to_outer_rad {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ o.domain)
    (hn : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hrad : dot (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) -
      dot (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) ≤ 0)
    (hc : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hA : o.coneAt .A t) : o.coneAt .C t :=
  ⟨hA.1, o.equal_radius_switch_to_second hm ht hn hc hrad hA.2.1,
    (o.equal_radius_envelope_transfer hm ha4 hc4 ht hn hc.le hA.1.le hA.2.2).2⟩

theorem Orbit.radial_hasDerivAt {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain) :
    HasDerivAt (fun s => ‖o.q s 2-o.q s 1‖^2-‖o.q s 0-o.q s 1‖^2)
      (2*dot (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) -
        2*dot (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1))) t :=
  (norm_sq_hasDerivAt _ _ t (o.relative_position_deriv ht 2 1)).sub
    (norm_sq_hasDerivAt _ _ t (o.relative_position_deriv ht 0 1))

theorem Orbit.both_cones_A {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ o.domain)
    (hn : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hrad : dot (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) -
      dot (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) ≤ 0)
    (hc : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hA : o.coneAt .A t) : o.coneAt .A t ∧ o.coneAt .C t :=
  ⟨hA, o.inner_to_outer_rad hm ha4 hc4 ht hn hrad hc hA⟩

/-! ## Closedness at an equal-radius limit point -/

theorem Orbit.limit_cones_A {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a t : ℝ} (hat : a < t) (hdom : Icc a t ⊆ o.domain)
    (hcross : ∀ s ∈ Icc a t,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (heq : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hfreq : ∃ᶠ s in 𝓝[<] t, o.nearestAt .A s ∧ o.coneAt .A s) :
    o.coneAt .A t ∧ o.coneAt .C t := by
  have ht : t ∈ o.domain := hdom ⟨hat.le, le_rfl⟩
  have hα : 0 ≤ m 0/(m 0+m 1) := div_nonneg (hm 0).le (add_pos (hm 0) (hm 1)).le
  have hu : o.q t 0-o.q t 1 ≠ 0 := norm_pos_iff.mp (o.distance_pos ht (by decide))
  have hθle : o.angularSeparation t ≤ Real.pi/3 :=
    le_of_frequently_left (f := o.angularSeparation) (o.continuousAt_separationAngle ht)
      (hfreq.mono fun s hs => hs.2.1.le)
  have hden := (nearest_angle_guards (o.q t 0-o.q t 1) (o.q t 2-o.q t 1) hα ha4 hu heq.le hθle).1
  have hmagc := o.continuousAt_innerMagnitude ht hden.ne'
  have hmag : o.innerMagnitude t ≤ angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12) :=
    le_of_frequently_left hmagc (hfreq.mono fun s hs => hs.2.2.2)
  have hphys := separationAngle_le_jacobiMagnitude (o.q t 0-o.q t 1) (o.q t 2-o.q t 1) hα ha4 hu
    heq.le (hcross t ⟨hat.le, le_rfl⟩).le hθle
  have hθ : o.angularSeparation t < Real.pi/3 :=
    (hphys.trans hmag).trans_lt (launch_envelope_lt_pi_div_three ha4)
  obtain ⟨hE1, -, hE3, -⟩ := o.equal_radius_guards ha4 hc4 ht heq hθ
  have hev : ∀ᶠ s in 𝓝 t, ‖o.q s 2-o.q s 0‖ < ‖o.q s 2-o.q s 1‖ ∧
      0 < dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
        (m 0/(m 0+m 1))*‖o.q s 0-o.q s 1‖^2 ∧ o.angularSeparation s < Real.pi/3 := by
    have c1 := (o.continuousAt_rel ht 2 0).norm
    have c2 := (o.continuousAt_rel ht 2 1).norm
    have c3 := continuousAt_dot_alpha _ _ (o.continuousAt_rel ht 0 1)
      (o.continuousAt_rel ht 2 1) (m 0/(m 0+m 1))
    have c4 : ContinuousAt o.angularSeparation t := o.continuousAt_separationAngle ht
    exact (c1.eventually_lt c2 hE1).and
      ((ContinuousAt.eventually_lt continuousAt_const c3 hE3).and
        (ContinuousAt.eventually_lt c4 continuousAt_const hθ))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmax : max a (t-ε) < t := max_lt hat (by linarith)
  obtain ⟨s1, hs1f, hs1I⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT hmax)).exists
  have hs1a : a < s1 := lt_of_le_of_lt (le_max_left _ _) hs1I.1
  have hs1e : t-ε < s1 := lt_of_le_of_lt (le_max_right _ _) hs1I.1
  have hsub : Icc s1 t ⊆ Icc a t := fun s hs => ⟨hs1a.le.trans hs.1, hs.2⟩
  have hb : ∀ s ∈ Icc s1 t, ‖o.q s 2-o.q s 0‖ < ‖o.q s 2-o.q s 1‖ ∧
      0 < dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
        (m 0/(m 0+m 1))*‖o.q s 0-o.q s 1‖^2 ∧ o.angularSeparation s < Real.pi/3 := by
    intro s hs
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hA : o.coneAt .A t :=
    o.cone_persist_A hm hs1I.2.le (fun s hs => hdom (hsub hs))
      (fun s hs => hcross s (hsub hs)) (fun s hs => (hb s hs).1.le)
      (fun s hs => (hb s hs).2.1) (fun s hs => (hb s hs).2.2) hs1f.2 t ⟨hs1I.2.le, le_rfl⟩
  have hrad : dot (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) -
      dot (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) ≤ 0 := by
    have hd := o.radial_hasDerivAt ht
    have hfr : ∃ᶠ s in 𝓝[<] t, ‖o.q t 2-o.q t 1‖^2-‖o.q t 0-o.q t 1‖^2 ≤
        ‖o.q s 2-o.q s 1‖^2-‖o.q s 0-o.q s 1‖^2 := by
      refine hfreq.mono fun s hs => ?_
      have := pow_le_pow_left₀ (norm_nonneg _) hs.1 2
      rw [heq]
      linarith
    have := deriv_nonpos_of_frequently_left hd hfr
    linarith
  exact o.both_cones_A hm ha4 hc4 ht heq hrad (hcross t ⟨hat.le, le_rfl⟩) hA

theorem Orbit.limit_cones_C {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a t : ℝ} (hat : a < t) (hdom : Icc a t ⊆ o.domain)
    (hcross : ∀ s ∈ Icc a t,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (heq : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hfreq : ∃ᶠ s in 𝓝[<] t, o.nearestAt .C s ∧ o.coneAt .C s) :
    o.coneAt .A t ∧ o.coneAt .C t := by
  have h := o.flip.limit_cones_A (flipMass_positive hm)
    (by simpa only [flipMass, outerSwap_zero, outerSwap_one] using hc4)
    (by simpa only [flipMass, outerSwap_two, outerSwap_one] using ha4) hat hdom
    (fun s hs => by rw [o.flip_cross_eq]; exact hcross s hs)
    (by simpa only [Orbit.flip_q01, Orbit.flip_q21, norm_star] using heq.symm)
    (hfreq.mono fun s hs => ⟨(o.flip_nearestAt_A s).mpr hs.1, (o.flip_coneAt_A s).mpr hs.2⟩)
  exact ⟨(o.flip_coneAt_C t).mp h.2, (o.flip_coneAt_A t).mp h.1⟩


theorem continuousAt_dot_alpha_norm (u v w : ℝ → ℂ) {t : ℝ} (hu : ContinuousAt u t)
    (hv : ContinuousAt v t) (hw : ContinuousAt w t) (α : ℝ) :
    ContinuousAt (fun s => dot (components (u s)) (components (v s)) - α*‖w s‖^2) t := by
  have h1 : ContinuousAt (fun s => (u s).re) t := Complex.continuous_re.continuousAt.comp hu
  have h2 : ContinuousAt (fun s => (u s).im) t := Complex.continuous_im.continuousAt.comp hu
  have h3 : ContinuousAt (fun s => (v s).re) t := Complex.continuous_re.continuousAt.comp hv
  have h4 : ContinuousAt (fun s => (v s).im) t := Complex.continuous_im.continuousAt.comp hv
  change ContinuousAt (fun s => (u s).re*(v s).re+(u s).im*(v s).im - α*‖w s‖^2) t
  exact ((h1.mul h3).add (h2.mul h4)).sub (continuousAt_const.mul (hw.norm.pow 2))

/-! ## Both cones persist past an equal-radius point -/

theorem Orbit.both_cones_persist {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t b : ℝ} (htb : t < b) (hdom : Icc t b ⊆ o.domain)
    (hcross : ∀ s ∈ Icc t b,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (heq : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hA : o.coneAt .A t) (hC : o.coneAt .C t) :
    ∃ δ > 0, t + δ ≤ b ∧ ∀ s ∈ Icc t (t+δ), o.coneAt .A s ∧ o.coneAt .C s := by
  have ht : t ∈ o.domain := hdom ⟨le_rfl, htb.le⟩
  obtain ⟨hE1, hE2, hE3, hE4⟩ := o.equal_radius_guards ha4 hc4 ht heq hA.1
  have hev : ∀ᶠ s in 𝓝 t, ‖o.q s 2-o.q s 0‖ < ‖o.q s 2-o.q s 1‖ ∧
      ‖o.q s 2-o.q s 0‖ < ‖o.q s 0-o.q s 1‖ ∧
      0 < dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
        (m 0/(m 0+m 1))*‖o.q s 0-o.q s 1‖^2 ∧
      0 < dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
        (m 2/(m 2+m 1))*‖o.q s 2-o.q s 1‖^2 ∧
      o.angularSeparation s < Real.pi/3 := by
    have c1 := (o.continuousAt_rel ht 2 0).norm
    have c2 := (o.continuousAt_rel ht 2 1).norm
    have c0 := (o.continuousAt_rel ht 0 1).norm
    have c3 := continuousAt_dot_alpha_norm _ _ _ (o.continuousAt_rel ht 0 1)
      (o.continuousAt_rel ht 2 1) (o.continuousAt_rel ht 0 1) (m 0/(m 0+m 1))
    have c3' := continuousAt_dot_alpha_norm _ _ _ (o.continuousAt_rel ht 0 1)
      (o.continuousAt_rel ht 2 1) (o.continuousAt_rel ht 2 1) (m 2/(m 2+m 1))
    have c4 : ContinuousAt o.angularSeparation t := o.continuousAt_separationAngle ht
    exact (c1.eventually_lt c2 hE1).and ((c1.eventually_lt c0 hE2).and
      ((ContinuousAt.eventually_lt continuousAt_const c3 hE3).and
      ((ContinuousAt.eventually_lt continuousAt_const c3' hE4).and
        (ContinuousAt.eventually_lt c4 continuousAt_const hA.1))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hδ1 : min (ε/2) (b-t) ≤ ε/2 := min_le_left _ _
  have hδ2 : min (ε/2) (b-t) ≤ b-t := min_le_right _ _
  have hδpos : 0 < min (ε/2) (b-t) := lt_min (by linarith) (by linarith)
  refine ⟨min (ε/2) (b-t), hδpos, by linarith, ?_⟩
  have hsub : Icc t (t+min (ε/2) (b-t)) ⊆ Icc t b := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hb : ∀ s ∈ Icc t (t+min (ε/2) (b-t)), ‖o.q s 2-o.q s 0‖ < ‖o.q s 2-o.q s 1‖ ∧
      ‖o.q s 2-o.q s 0‖ < ‖o.q s 0-o.q s 1‖ ∧
      0 < dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
        (m 0/(m 0+m 1))*‖o.q s 0-o.q s 1‖^2 ∧
      0 < dot (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) -
        (m 2/(m 2+m 1))*‖o.q s 2-o.q s 1‖^2 ∧
      o.angularSeparation s < Real.pi/3 := by
    intro s hs
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hle : t ≤ t + min (ε/2) (b-t) := by linarith
  have hPA := o.cone_persist_A hm hle (fun s hs => hdom (hsub hs))
    (fun s hs => hcross s (hsub hs)) (fun s hs => (hb s hs).1.le)
    (fun s hs => (hb s hs).2.2.1) (fun s hs => (hb s hs).2.2.2.2) hA
  have hPC := o.cone_persist_C hm hle (fun s hs => hdom (hsub hs))
    (fun s hs => hcross s (hsub hs)) (fun s hs => (hb s hs).2.1.le)
    (fun s hs => (hb s hs).2.2.2.1) (fun s hs => (hb s hs).2.2.2.2) hC
  exact fun s hs => ⟨hPA s hs, hPC s hs⟩

/-! ## Strict segments -/

theorem Orbit.strict_extend {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    (X Y : NearestSide) (hXY : X ≠ Y) {t b ε : ℝ} (htb : t < b) (hε : 0 < ε)
    (hdom : Icc t b ⊆ o.domain)
    (hcross : ∀ s ∈ Icc t b,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hnt : o.nearestAt X t) (hc : o.coneAt X t)
    (hstr : ∀ s ∈ Ioo t (t+ε), o.nearestAt X s ∧ ¬ o.nearestAt Y s) :
    ∃ δ > 0, t + δ ≤ b ∧ ∀ s ∈ Ioo t (t+δ), o.coneInv s := by
  have hδ1 : min (ε/2) (b-t) ≤ ε/2 := min_le_left _ _
  have hδ2 : min (ε/2) (b-t) ≤ b-t := min_le_right _ _
  have hδpos : 0 < min (ε/2) (b-t) := lt_min (by linarith) (by linarith)
  have hsub : Icc t (t+min (ε/2) (b-t)) ⊆ Icc t b := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hin : ∀ s ∈ Ioc t (t+min (ε/2) (b-t)), s ∈ Ioo t (t+ε) :=
    fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hp := o.propagate_fixed_side hm ha4 hc4 X (by linarith) (fun s hs => hdom (hsub hs))
    (fun s hs => by
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h]; exact hnt
      · exact (hstr s (hin s ⟨h, hs.2⟩)).1)
    (fun s hs => hcross s (hsub hs)) hc
  refine ⟨min (ε/2) (b-t), hδpos, by linarith, fun s hs => ?_⟩
  exact o.coneInv_of_cone_strict X Y hXY (hstr s (hin s ⟨hs.1, hs.2.le⟩)).2
    (hp s ⟨hs.1.le, hs.2.le⟩)

theorem Orbit.strict_closed {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    (X Y : NearestSide) (hXY : X ≠ Y) {a t ε : ℝ} (hat : a < t) (hε : 0 < ε)
    (hdom : Icc a t ⊆ o.domain)
    (hcross : ∀ s ∈ Icc a t,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hJ : ∀ s ∈ Ioo a t, o.coneInv s)
    (hs : ∀ s ∈ Ioc (t-ε) t, o.nearestAt X s ∧ ¬ o.nearestAt Y s) : o.coneInv t := by
  have hs0a : a < max ((a+t)/2) (t-ε/2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs0t : max ((a+t)/2) (t-ε/2) < t := max_lt (by linarith) (by linarith)
  have hs0e : t-ε < max ((a+t)/2) (t-ε/2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hc0 : o.coneAt X (max ((a+t)/2) (t-ε/2)) :=
    (hJ _ ⟨hs0a, hs0t⟩).cone X (hs _ ⟨hs0e, hs0t.le⟩).1
  have hsub : Icc (max ((a+t)/2) (t-ε/2)) t ⊆ Icc a t := fun s hs => ⟨hs0a.le.trans hs.1, hs.2⟩
  have hp := o.propagate_fixed_side hm ha4 hc4 X hs0t.le (fun s hs => hdom (hsub hs))
    (fun s hs' => (hs s ⟨lt_of_lt_of_le hs0e hs'.1, hs'.2⟩).1)
    (fun s hs => hcross s (hsub hs)) hc0 t ⟨hs0t.le, le_rfl⟩
  exact o.coneInv_of_cone_strict X Y hXY (hs t ⟨by linarith, le_rfl⟩).2 hp


/-! ## Extension past an anchored point -/

theorem Orbit.coneInv_extend_A {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t b : ℝ} (htb : t < b) (hdom : Icc t b ⊆ o.domain)
    (hcross : ∀ s ∈ Icc t b,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hn : o.nearestAt .A t) (hc : o.coneAt .A t) :
    ∃ δ > 0, t + δ ≤ b ∧ ∀ s ∈ Ioo t (t+δ), o.coneInv s := by
  have ht : t ∈ o.domain := hdom ⟨le_rfl, htb.le⟩
  rcases lt_or_eq_of_le hn with hlt | heq
  · have hev : ∀ᶠ s in 𝓝 t, ‖o.q s 0-o.q s 1‖ < ‖o.q s 2-o.q s 1‖ :=
      ContinuousAt.eventually_lt (o.continuousAt_rel ht 0 1).norm
        (o.continuousAt_rel ht 2 1).norm hlt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine o.strict_extend hm ha4 hc4 .A .C (by decide) htb hε hdom hcross hn hc ?_
    intro s hs
    have h := hball (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    exact ⟨h.le, fun h' => absurd h' (not_le.mpr h)⟩
  · by_cases hrad : dot (components (o.q t 2-o.q t 1)) (components (o.v t 2-o.v t 1)) -
        dot (components (o.q t 0-o.q t 1)) (components (o.v t 0-o.v t 1)) ≤ 0
    · obtain ⟨hA, hC⟩ := o.both_cones_A hm ha4 hc4 ht heq hrad (hcross t ⟨le_rfl, htb.le⟩) hc
      obtain ⟨δ, hδ, hδb, h⟩ := o.both_cones_persist hm ha4 hc4 htb hdom hcross heq hA hC
      exact ⟨δ, hδ, hδb, fun s hs =>
        ⟨fun _ => (h s ⟨hs.1.le, hs.2.le⟩).1, fun _ => (h s ⟨hs.1.le, hs.2.le⟩).2⟩⟩
    · push Not at hrad
      have hd := o.radial_hasDerivAt ht
      have hev := eventually_gt_of_deriv_pos hd (by linarith)
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
      refine o.strict_extend hm ha4 hc4 .A .C (by decide) htb (sub_pos.mpr hu) hdom hcross hn hc ?_
      intro s hs
      have hs' : s ∈ Ioo t u := ⟨hs.1, by linarith [hs.2]⟩
      have hf : ‖o.q t 2-o.q t 1‖^2-‖o.q t 0-o.q t 1‖^2 <
          ‖o.q s 2-o.q s 1‖^2-‖o.q s 0-o.q s 1‖^2 := hsub hs'
      rw [heq] at hf
      have hlt : ‖o.q s 0-o.q s 1‖ < ‖o.q s 2-o.q s 1‖ := by
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ (norm_nonneg _) hge 2
        linarith
      exact ⟨hlt.le, fun h' => absurd h' (not_le.mpr hlt)⟩

theorem Orbit.coneInv_extend_C {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t b : ℝ} (htb : t < b) (hdom : Icc t b ⊆ o.domain)
    (hcross : ∀ s ∈ Icc t b,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hn : o.nearestAt .C t) (hc : o.coneAt .C t) :
    ∃ δ > 0, t + δ ≤ b ∧ ∀ s ∈ Ioo t (t+δ), o.coneInv s := by
  obtain ⟨δ, hδ, hb, h⟩ := o.flip.coneInv_extend_A (flipMass_positive hm)
    (by simpa only [flipMass, outerSwap_zero, outerSwap_one] using hc4)
    (by simpa only [flipMass, outerSwap_two, outerSwap_one] using ha4) htb hdom
    (fun s hs => by rw [o.flip_cross_eq]; exact hcross s hs)
    ((o.flip_nearestAt_A t).mpr hn) ((o.flip_coneAt_A t).mpr hc)
  exact ⟨δ, hδ, hb, fun s hs => (o.flip_coneInv s).mp (h s hs)⟩

/-! ## Closedness of the invariant -/

theorem Orbit.coneInv_closed {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a t : ℝ} (hat : a < t) (hdom : Icc a t ⊆ o.domain)
    (hcross : ∀ s ∈ Icc a t,
      cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hJ : ∀ s ∈ Ioo a t, o.coneInv s) : o.coneInv t := by
  have ht : t ∈ o.domain := hdom ⟨hat.le, le_rfl⟩
  have c1 := (o.continuousAt_rel ht 0 1).norm
  have c2 := (o.continuousAt_rel ht 2 1).norm
  rcases lt_trichotomy ‖o.q t 0-o.q t 1‖ ‖o.q t 2-o.q t 1‖ with hlt | heq | hgt
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (c1.eventually_lt c2 hlt)
    refine o.strict_closed hm ha4 hc4 .A .C (by decide) hat hε hdom hcross hJ ?_
    intro s hs
    have h := hball (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    exact ⟨h.le, fun h' => absurd h' (not_le.mpr h)⟩
  · have hfr : (∃ᶠ s in 𝓝[<] t, o.nearestAt .A s ∧ o.coneAt .A s) ∨
        (∃ᶠ s in 𝓝[<] t, o.nearestAt .C s ∧ o.coneAt .C s) := by
      by_contra hno
      rw [not_or, Filter.not_frequently, Filter.not_frequently] at hno
      obtain ⟨h1, h2⟩ := hno
      obtain ⟨s, hs1, hs2, hs3⟩ := (h1.and (h2.and (Ioo_mem_nhdsLT hat))).exists
      rcases o.nearest_total s with hn | hn
      · exact hs1 ⟨hn, (hJ s hs3).1 hn⟩
      · exact hs2 ⟨hn, (hJ s hs3).2 hn⟩
    rcases hfr with h | h
    · have := o.limit_cones_A hm ha4 hc4 hat hdom hcross heq h
      exact ⟨fun _ => this.1, fun _ => this.2⟩
    · have := o.limit_cones_C hm ha4 hc4 hat hdom hcross heq h
      exact ⟨fun _ => this.1, fun _ => this.2⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (c2.eventually_lt c1 hgt)
    refine o.strict_closed hm ha4 hc4 .C .A (by decide) hat hε hdom hcross hJ ?_
    intro s hs
    have h := hball (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    exact ⟨h.le, fun h' => absurd h' (not_le.mpr h)⟩

/-! ## The continuation theorems -/

theorem Orbit.coneInv_on_Ioc {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a b : ℝ} (hab : a < b) (hdom : Icc a b ⊆ o.domain)
    (hcross : ∀ t ∈ Icc a b,
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (initial : NearestSide) (hnear : o.nearestAt initial a)
    (hstart : o.coneAt initial a) : ∀ t ∈ Ioc a b, o.coneInv t := by
  have hinit : ∃ δ > 0, a + δ ≤ b ∧ ∀ s ∈ Ioo a (a+δ), o.coneInv s := by
    cases initial
    · exact o.coneInv_extend_A hm ha4 hc4 hab hdom hcross hnear hstart
    · exact o.coneInv_extend_C hm ha4 hc4 hab hdom hcross hnear hstart
  apply real_induction_Ioc
  · intro t ht hJ
    exact o.coneInv_closed hm ha4 hc4 ht.1 (fun s hs => hdom ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hcross s ⟨hs.1, hs.2.trans ht.2⟩) hJ
  · intro t ht htb hP
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      exact hinit
    · have hJt := hP t ⟨h, le_rfl⟩
      have hd : Icc t b ⊆ o.domain := fun s hs => hdom ⟨ht.1.trans hs.1, hs.2⟩
      have hx : ∀ s ∈ Icc t b,
          cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0 :=
        fun s hs => hcross s ⟨ht.1.trans hs.1, hs.2⟩
      rcases o.nearest_total t with hn | hn
      · exact o.coneInv_extend_A hm ha4 hc4 htb hd hx hn (hJt.1 hn)
      · exact o.coneInv_extend_C hm ha4 hc4 htb hd hx hn (hJt.2 hn)

/-- Cone propagation without any regularity hypothesis on the distance
difference: the cone invariant is carried by real induction instead of a
finite partition into fixed-nearest segments. -/
theorem Orbit.cone_angle_bound {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a b : ℝ} (hab : a < b) (hdom : Icc a b ⊆ o.domain)
    (hcross : ∀ t ∈ Icc a b,
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (initial : NearestSide) (hnear : o.nearestAt initial a)
    (hstart : o.coneAt initial a) :
    ∀ t ∈ Ioc a b, o.angularSeparation t < Real.pi/4 := by
  have hJ := o.coneInv_on_Ioc hm ha4 hc4 hab hdom hcross initial hnear hstart
  intro t ht
  have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  rcases o.nearest_total t with hn | hn
  · exact o.coneAt_angle_lt_pi_div_four hm ha4 hc4 .A (hdom htI) hn (hcross t htI)
      ((hJ t ht).1 hn)
  · exact o.coneAt_angle_lt_pi_div_four hm ha4 hc4 .C (hdom htI) hn (hcross t htI)
      ((hJ t ht).2 hn)

/-- The limiting syzygy need not have nonzero oriented area: control is
propagated on compact truncations and passed to the endpoint by continuity. -/
theorem Orbit.cone_excludes_middle_endpoint {m : Mass} (o : Orbit m)
    (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a b : ℝ} (hab : a < b) (hdom : Icc a b ⊆ o.domain)
    (hcross : ∀ t ∈ Ico a b,
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (initial : NearestSide) (hnear : o.nearestAt initial a)
    (hstart : o.coneAt initial a) : ¬ Middle (o.q b) 1 := by
  apply o.not_middle_one_at_controlled_endpoint hab (hdom ⟨hab.le, le_rfl⟩)
  intro t ht
  have hsub : Icc a t ⊆ Ico a b := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact (o.cone_angle_bound hm ha4 hc4 ht.1
    (fun s hs => hdom ⟨hs.1, hs.2.trans ht.2.le⟩)
    (fun s hs => hcross s (hsub hs))
    initial hnear hstart t ⟨ht.1, le_rfl⟩).le

end ACS4
