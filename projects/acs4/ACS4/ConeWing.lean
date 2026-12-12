import ACS4.ConeContinuation

/-!
# Cone launch to the next syzygy

If an orbit satisfies the physical A-cone launch conditions at time `s` and
its area does not vanish on `[s, t₂)`, then body 1 is not the middle body at
`t₂`. The sign of the oriented cross product is propagated from `s` by the
intermediate value theorem; `Orbit.cone_excludes_middle_endpoint` does the
rest. Scale invariance of the launch quantities is recorded for transferring
them from a rescaled trajectory.
-/

noncomputable section
namespace ACS4
open Filter Topology

theorem area_eq_neg_cross (q : State) :
    area q = -cross (components (q 0-q 1)) (components (q 2-q 1)) := by
  simp only [area,cross,components,Complex.mul_im,Complex.star_def,Complex.conj_re,
    Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

theorem continuous_area : Continuous area := by
  unfold area
  fun_prop

theorem Orbit.continuousAt_q {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain) :
    ContinuousAt o.q t :=
  continuousAt_pi.2 fun i => (o.position_deriv t ht i).continuousAt

/-- A nonvanishing area on `[s, t₂)` keeps the sign of the cross product. -/
theorem Orbit.cross_neg_of_area_ne {m : Mass} (o : Orbit m) {s t₂ : ℝ}
    (hdom : Set.Icc s t₂ ⊆ o.domain)
    (harea : ∀ t ∈ Set.Ico s t₂, area (o.q t) ≠ 0)
    (hs : cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0) :
    ∀ t ∈ Set.Ico s t₂,
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0 := by
  intro t ht
  by_contra hcon
  have hf : ContinuousOn (fun x => area (o.q x)) (Set.Icc s t) := fun x hx =>
    (continuous_area.continuousAt.comp
      (o.continuousAt_q (hdom ⟨hx.1,hx.2.trans ht.2.le⟩))).continuousWithinAt
  have hs' : 0 < area (o.q s) := by rw [area_eq_neg_cross]; linarith
  have ht' : area (o.q t) ≤ 0 := by rw [area_eq_neg_cross]; linarith
  obtain ⟨c,hc,hzero⟩ := intermediate_value_Icc' ht.1 hf ⟨ht',hs'.le⟩
  exact harea c ⟨hc.1,hc.2.trans_lt ht.2⟩ hzero

/-- **Cone launch excludes a next B syzygy.** -/
theorem Orbit.cone_launch_excludes_next_B {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {s t₂ : ℝ} (hst : s < t₂) (hdom : Set.Icc s t₂ ⊆ o.domain)
    (harea : ∀ t ∈ Set.Ico s t₂, area (o.q t) ≠ 0)
    (hnear : ‖o.q s 0-o.q s 1‖ ≤ ‖o.q s 2-o.q s 1‖)
    (hcross : cross (components (o.q s 0-o.q s 1)) (components (o.q s 2-o.q s 1)) < 0)
    (hsep : separationAngle (o.q s 0-o.q s 1) (o.q s 2-o.q s 1) < Real.pi/3)
    (hang : cross (components (o.q s 0-o.q s 1)) (components (o.v s 0-o.v s 1)) < 0)
    (hmag : jacobiMagnitude (m 0/(m 0+m 1)) (o.q s 0-o.q s 1) (o.q s 2-o.q s 1) ≤
      angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12)) :
    ¬ Middle (o.q t₂) 1 :=
  o.cone_excludes_middle_endpoint hm ha4 hc4 hst hdom
    (o.cross_neg_of_area_ne hdom harea hcross) NearestSide.A hnear ⟨hsep,hang,hmag⟩

/-! ### Scale invariance of the launch quantities -/

theorem components_smul (c : ℝ) (z : ℂ) :
    components (c • z) = (c*(components z).1,c*(components z).2) := by
  simp [components,Complex.smul_re,Complex.smul_im]

theorem cross_smul (c d : ℝ) (u v : ℂ) :
    cross (components (c • u)) (components (d • v)) = c*d*cross (components u) (components v) := by
  simp only [cross,components_smul]
  ring

theorem dot_smul (c d : ℝ) (u v : ℂ) :
    dot (components (c • u)) (components (d • v)) = c*d*dot (components u) (components v) := by
  simp only [dot,components_smul]
  ring

theorem separationAngle_smul {c : ℝ} (hc : 0 < c) (u v : ℂ) :
    separationAngle (c • u) (c • v) = separationAngle u v := by
  unfold separationAngle
  rw [dot_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  congr 1
  by_cases h : ‖u‖*‖v‖ = 0
  · have h' : c*‖u‖*(c*‖v‖) = 0 := by
      calc c*‖u‖*(c*‖v‖) = c*c*(‖u‖*‖v‖) := by ring
        _ = 0 := by rw [h,mul_zero]
    rw [h,h',div_zero,div_zero]
  · field_simp

theorem jacobiMagnitude_smul {c : ℝ} (hc : 0 < c) (α : ℝ) (u v : ℂ) :
    jacobiMagnitude α (c • u) (c • v) = jacobiMagnitude α u v := by
  unfold jacobiMagnitude
  rw [cross_smul,dot_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  congr 1
  have hc2 : c*c ≠ 0 := by positivity
  by_cases h : dot (components u) (components v)-α*‖u‖^2 = 0
  · have h' : c*c*dot (components u) (components v)-α*(c*‖u‖)^2 = 0 := by
      calc c*c*dot (components u) (components v)-α*(c*‖u‖)^2
          = c*c*(dot (components u) (components v)-α*‖u‖^2) := by ring
        _ = 0 := by rw [h,mul_zero]
    rw [h,h',div_zero,div_zero]
  · have h' : c*c*dot (components u) (components v)-α*(c*‖u‖)^2 =
        c*c*(dot (components u) (components v)-α*‖u‖^2) := by ring
    rw [h',neg_div,neg_div,mul_div_mul_left _ _ hc2]

end ACS4
