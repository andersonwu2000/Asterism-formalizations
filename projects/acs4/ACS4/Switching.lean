import ACS4.Symmetry

noncomputable section
namespace ACS4
open Filter Topology

theorem equal_radius_jacobiMagnitude (α : ℝ) (u v : ℂ) (hu : u ≠ 0)
    (hn : ‖u‖ = ‖v‖) (hc : cross (components u) (components v) ≤ 0) :
    jacobiMagnitude α u v = angleEnvelope α (separationAngle u v) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : 0 < ‖v‖ := hn ▸ hr
  have hv : v ≠ 0 := norm_pos_iff.mp hs
  have h := jacobi_angle_eq_envelope α ‖u‖ ‖v‖ (separationAngle u v)
    (components u) (components v) hr.ne' hs.ne' (squareLength_components u)
    (separationAngle_cos u v hu hv) (separationAngle_sin u v hu hv hc)
  have halpha : α*‖u‖/‖v‖ = α := by rw [hn]; field_simp
  rw [squareLength_components, halpha] at h
  exact h

theorem Orbit.equal_radius_envelope_transfer {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ o.domain)
    (hn : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hc : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) ≤ 0)
    (hθ : o.angularSeparation t ≤ Real.pi/3)
    (hbound : o.innerMagnitude t ≤ angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12)) :
    o.angularSeparation t ≤ Real.pi/12 ∧
      o.outerMagnitude t ≤ angleEnvelope (m 2/(m 2+m 1)) (Real.pi/12) := by
  have hu : o.q t 0-o.q t 1 ≠ 0 := norm_pos_iff.mp (o.distance_pos ht (by decide))
  have hinner := equal_radius_jacobiMagnitude (m 0/(m 0+m 1)) _ _ hu hn hc
  change o.innerMagnitude t = angleEnvelope (m 0/(m 0+m 1)) (o.angularSeparation t) at hinner
  have houter : o.outerMagnitude t = angleEnvelope (m 2/(m 2+m 1)) (o.angularSeparation t) := by
    have h := equal_radius_jacobiMagnitude (m 2/(m 2+m 1)) _ _ hu hn hc
    simpa only [Orbit.outerMagnitude, jacobiMagnitude, Orbit.angularSeparation, hn] using h
  rw [hinner] at hbound
  have hapos : 0 ≤ m 0/(m 0+m 1) := div_nonneg (hm 0).le (add_pos (hm 0) (hm 1)).le
  have hcpos : 0 ≤ m 2/(m 2+m 1) := div_nonneg (hm 2).le (add_pos (hm 2) (hm 1)).le
  have hmem : o.angularSeparation t ∈ Set.Icc 0 (Real.pi/3) :=
    ⟨(separationAngle_mem _ _).1,hθ⟩
  have hsmall : Real.pi/12 ∈ Set.Icc 0 (Real.pi/3) := by constructor <;> linarith [Real.pi_pos]
  constructor
  · by_contra hbad
    have hlt := angleEnvelope_strictMonoOn hapos ha4 hsmall hmem (lt_of_not_ge hbad)
    exact (not_lt_of_ge hbound) hlt
  · rw [houter]
    exact angleEnvelope_transfer hapos ha4 hcpos hc4 hmem hsmall hbound

/-- A genuine A-to-C nearest-pair switch transfers all three launch guards. -/
theorem Orbit.inner_to_outer_launch {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ o.domain)
    (hn : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hswitch : ∀ᶠ s in 𝓝[Set.Ioi t] t, ‖o.q s 2-o.q s 1‖ ≤ ‖o.q s 0-o.q s 1‖)
    (hc : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hθ : o.angularSeparation t < Real.pi/3) (hl : o.innerAngular t < 0)
    (hbound : o.innerMagnitude t ≤ angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12)) :
    o.angularSeparation t < Real.pi/3 ∧ 0 < o.outerAngular t ∧
      o.outerMagnitude t ≤ angleEnvelope (m 2/(m 2+m 1)) (Real.pi/12) := by
  exact ⟨hθ, o.nearest_switch_to_second hm ht hn hswitch hc hl,
    (o.equal_radius_envelope_transfer hm ha4 hc4 ht hn hc.le hθ.le hbound).2⟩

theorem Orbit.outer_to_inner_launch {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ o.domain)
    (hn : ‖o.q t 0-o.q t 1‖ = ‖o.q t 2-o.q t 1‖)
    (hswitch : ∀ᶠ s in 𝓝[Set.Ioi t] t, ‖o.q s 0-o.q s 1‖ ≤ ‖o.q s 2-o.q s 1‖)
    (hc : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hθ : o.angularSeparation t < Real.pi/3) (hl : 0 < o.outerAngular t)
    (hbound : o.outerMagnitude t ≤ angleEnvelope (m 2/(m 2+m 1)) (Real.pi/12)) :
    o.angularSeparation t < Real.pi/3 ∧ o.innerAngular t < 0 ∧
      o.innerMagnitude t ≤ angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12) := by
  have h := o.flip.inner_to_outer_launch (flipMass_positive hm)
    (by simpa only [flipMass, outerSwap_zero, outerSwap_one] using hc4)
    (by simpa only [flipMass, outerSwap_two, outerSwap_one] using ha4) ht
    (by simpa only [Orbit.flip_q01, Orbit.flip_q21, norm_star] using hn.symm)
    (by simpa only [Orbit.flip_q01, Orbit.flip_q21, norm_star] using hswitch)
    (by
      simp only [Orbit.flip_q01, Orbit.flip_q21, cross_conjugate]
      rw [cross_exchange, neg_neg]
      exact hc)
    (by simpa only [Orbit.flip_angularSeparation] using hθ)
    (by simpa only [Orbit.flip_innerAngular, neg_lt_zero] using hl)
    (by simpa only [Orbit.flip_innerMagnitude, flipMass, outerSwap_zero, outerSwap_one] using hbound)
  simpa only [Orbit.flip_angularSeparation, Orbit.flip_outerAngular, neg_pos,
    Orbit.flip_outerMagnitude, flipMass, outerSwap_two, outerSwap_one] using h

/-- A complete two-segment application on one physical orbit. No symmetry of
the trajectory or of its masses is imposed. -/
theorem Orbit.two_segment_cone_transfer {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a s b : ℝ} (has : a ≤ s) (hsb : s < b)
    (hdom : Set.Icc a b ⊆ o.domain)
    (hcross : ∀ t ∈ Set.Icc a b, cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hnA : ∀ t ∈ Set.Icc a s, ‖o.q t 0-o.q t 1‖ ≤ ‖o.q t 2-o.q t 1‖)
    (hnC : ∀ t ∈ Set.Icc s b, ‖o.q t 2-o.q t 1‖ ≤ ‖o.q t 0-o.q t 1‖)
    (haθ : o.angularSeparation a < Real.pi/3) (hal : o.innerAngular a < 0)
    (ham : o.innerMagnitude a ≤ angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12)) :
    o.angularSeparation b < Real.pi/3 ∧ 0 < o.outerAngular b ∧
      o.outerMagnitude b ≤ angleEnvelope (m 2/(m 2+m 1)) (Real.pi/12) := by
  have hleft : Set.Icc a s ⊆ Set.Icc a b := fun t ht => ⟨ht.1,ht.2.trans hsb.le⟩
  have hright : Set.Icc s b ⊆ Set.Icc a b := fun t ht => ⟨has.trans ht.1,ht.2⟩
  have hA := o.fixed_nearest_cone_invariance hm ha4 has (fun t ht => hdom (hleft ht))
    hnA (fun t ht => hcross t (hleft ht)) haθ hal ham s ⟨has,le_rfl⟩
  have heq := le_antisymm (hnA s ⟨has,le_rfl⟩) (hnC s ⟨le_rfl,hsb.le⟩)
  have hswitch : ∀ᶠ t in 𝓝[Set.Ioi s] s, ‖o.q t 2-o.q t 1‖ ≤ ‖o.q t 0-o.q t 1‖ := by
    filter_upwards [Ioo_mem_nhdsGT hsb] with t ht
    exact hnC t ⟨ht.1.le,ht.2.le⟩
  have hstart := o.inner_to_outer_launch hm ha4 hc4 (hdom ⟨has,hsb.le⟩) heq hswitch
    (hcross s ⟨has,hsb.le⟩) hA.1 hA.2.1 (hA.2.2.trans ham)
  have hC := o.outer_fixed_nearest_cone_invariance hm hc4 hsb.le
    (fun t ht => hdom (hright ht)) hnC (fun t ht => hcross t (hright ht))
    hstart.1 hstart.2.1 hstart.2.2 b ⟨hsb.le,le_rfl⟩
  exact ⟨hC.1,hC.2.1,hC.2.2.trans hstart.2.2⟩

end ACS4
