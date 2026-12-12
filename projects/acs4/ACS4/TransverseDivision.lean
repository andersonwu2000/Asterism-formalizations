import ACS4.LCReflection
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
namespace ACS4
open Filter Topology

theorem reflected_real_response_odd (s : ℝ → LCState)
    (hreflect : ∀ p, s (-p) = lcReflect (s p)) :
    ∀ p, (s (-p)).1.re = -(s p).1.re := by
  intro p
  rw [hreflect]
  simp [lcReflect]

/-- The divided response has an explicit continuous extension at zero.
Differentiability of the response is required, not inferred from symmetry. -/
theorem odd_response_continuous_division (f : ℝ → ℝ) (d : ℝ)
    (hodd : ∀ p, f (-p) = -f p) (hd : HasDerivAt f d 0) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ g 0 = d ∧
      (∀ p, f p = p*g p) ∧ (∀ p ≠ 0, g p = f p/p) := by
  have hzero : f 0 = 0 := by have h := hodd 0; simp only [neg_zero] at h; linarith
  refine ⟨dslope f 0, continuousAt_dslope_same.mpr hd.differentiableAt, ?_, ?_, ?_⟩
  · rw [dslope_same,hd.deriv]
  · intro p
    have h := sub_smul_dslope f 0 p
    simpa only [sub_zero,smul_eq_mul,hzero] using h.symm
  · intro p hp
    rw [dslope_of_ne f hp]
    simp [slope,hzero,div_eq_mul_inv,mul_comm]

/-- A derivative lower bound controls the divided response on either side
of zero, with no relation imposed between the small parameter and other
parameters that may have been fixed to obtain this bound. -/
theorem divided_response_lower_bound (f f' : ℝ → ℝ) {δ k p : ℝ}
    (hδ : 0 < δ) (hzero : f 0 = 0)
    (hd : ∀ u ∈ Set.Ioo (-δ) δ, HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Set.Ioo (-δ) δ, k ≤ f' u)
    (hp : p ∈ Set.Ioo (-δ) δ) (hp0 : p ≠ 0) : k ≤ f p/p := by
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · have hsub : Set.Icc p 0 ⊆ Set.Ioo (-δ) δ := by
      intro u hu
      exact ⟨hp.1.trans_le hu.1, hu.2.trans_lt hδ⟩
    have hc : ContinuousOn f (Set.Icc p 0) := fun u hu => (hd u (hsub hu)).continuousAt.continuousWithinAt
    obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope f f' hneg hc
      (fun u hu => hd u (hsub (Set.Ioo_subset_Icc_self hu)))
    have h := hb u (hsub (Set.Ioo_subset_Icc_self hu))
    rw [heq] at h
    simpa [hzero] using h
  · have hsub : Set.Icc 0 p ⊆ Set.Ioo (-δ) δ := by
      intro u hu
      exact ⟨(neg_neg_of_pos hδ).trans_le hu.1, hu.2.trans_lt hp.2⟩
    have hc : ContinuousOn f (Set.Icc 0 p) := fun u hu => (hd u (hsub hu)).continuousAt.continuousWithinAt
    obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope f f' hpos hc
      (fun u hu => hd u (hsub (Set.Ioo_subset_Icc_self hu)))
    have h := hb u (hsub (Set.Ioo_subset_Icc_self hu))
    rw [heq] at h
    simpa [hzero] using h

/-- Positivity of a jointly continuous transverse derivative gives one
uniform neighborhood for the quotient, without a rate comparison between
the transverse parameter and the remaining parameters. -/
theorem uniform_divided_response_positive {P : Type*} [TopologicalSpace P]
    (F D : P → ℝ → ℝ) (q₀ : P)
    (hzero : ∀ᶠ q in 𝓝 q₀, F q 0 = 0)
    (hd : ∀ᶠ qu in 𝓝 (q₀,(0 : ℝ)), HasDerivAt (F qu.1) (D qu.1 qu.2) qu.2)
    (hD : ContinuousAt (fun qu : P × ℝ => D qu.1 qu.2) (q₀,0))
    (hpos : 0 < D q₀ 0) :
    ∃ U ∈ 𝓝 q₀, ∃ δ > (0 : ℝ), ∀ q ∈ U, ∀ p ∈ Set.Ioo (-δ) δ,
      p ≠ 0 → 0 < F q p/p := by
  have hbound : ∀ᶠ qu in 𝓝 (q₀,(0 : ℝ)), D q₀ 0/2 < D qu.1 qu.2 :=
    hD (lt_mem_nhds (by linarith : D q₀ 0/2 < D q₀ 0))
  obtain ⟨U,hU,V,hV,hrect⟩ := mem_nhds_prod_iff.mp (hd.and hbound)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
  have hinterval : Set.Ioo (-δ) δ ⊆ V := by
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hball
  refine ⟨U ∩ {q | F q 0 = 0}, inter_mem hU hzero, δ,hδ,?_⟩
  intro q hq p hp hp0
  have hder : ∀ u ∈ Set.Ioo (-δ) δ, HasDerivAt (F q) (D q u) u :=
    fun u hu => (@hrect (q,u) ⟨hq.1,hinterval hu⟩).1
  have hb : ∀ u ∈ Set.Ioo (-δ) δ, D q₀ 0/2 ≤ D q u :=
    fun u hu => (@hrect (q,u) ⟨hq.1,hinterval hu⟩).2.le
  exact lt_of_lt_of_le (by linarith : 0 < D q₀ 0/2)
    (divided_response_lower_bound (F q) (D q) hδ hq.2 hder hb hp hp0)

/-- A compact time interval admits a common transverse-parameter neighborhood.
The derivative hypotheses are joint in the external parameters, transverse
parameter, and time; no relative rate of approach is imposed. -/
theorem compact_divided_response_positive {P : Type*} [TopologicalSpace P]
    (F D : P → ℝ → ℝ → ℝ) (q₀ : P) (K : Set ℝ) (hK : IsCompact K)
    (hzero : ∀ᶠ q in 𝓝 q₀, ∀ t ∈ K, F q 0 t = 0)
    (hd : ∀ t ∈ K, ∀ᶠ z : (P × ℝ) × ℝ in 𝓝 ((q₀,0),t),
      HasDerivAt (fun p => F z.1.1 p z.2) (D z.1.1 z.1.2 z.2) z.1.2)
    (hD : ∀ t ∈ K, ContinuousAt (fun z : (P × ℝ) × ℝ => D z.1.1 z.1.2 z.2)
      ((q₀,0),t))
    (hpos : ∀ t ∈ K, 0 < D q₀ 0 t) :
    ∃ U ∈ 𝓝 q₀, ∃ δ > (0 : ℝ), ∀ q ∈ U, ∀ p ∈ Set.Ioo (-δ) δ,
      p ≠ 0 → ∀ t ∈ K, 0 < F q p t / p := by
  have hgood : ∀ᶠ qu : P × ℝ in 𝓝 (q₀,0), ∀ t ∈ K,
      HasDerivAt (fun p => F qu.1 p t) (D qu.1 qu.2 t) qu.2 ∧
        0 < D qu.1 qu.2 t := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    exact (hd t ht).and ((hD t ht) (lt_mem_nhds (hpos t ht)))
  obtain ⟨U,hU,V,hV,hrect⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
  have hinterval : Set.Ioo (-δ) δ ⊆ V := by
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hball
  refine ⟨U ∩ {q | ∀ t ∈ K, F q 0 t = 0}, inter_mem hU hzero, δ,hδ,?_⟩
  intro q hq p hp hp0 t ht
  have hder : ∀ u ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun p => F q p t) (D q u t) u :=
    fun u hu => ((@hrect (q,u) ⟨hq.1,hinterval hu⟩) t ht).1
  have hpositive : ∀ u ∈ Set.Ioo (-δ) δ, 0 < D q u t :=
    fun u hu => ((@hrect (q,u) ⟨hq.1,hinterval hu⟩) t ht).2
  rcases lt_or_gt_of_ne hp0 with hneg | hposp
  · have hsub : Set.Icc p 0 ⊆ Set.Ioo (-δ) δ :=
      fun u hu => ⟨hp.1.trans_le hu.1,hu.2.trans_lt hδ⟩
    obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope (fun p => F q p t) (fun p => D q p t)
      hneg (fun u hu => (hder u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => hder u (hsub (Set.Ioo_subset_Icc_self hu)))
    have hb := hpositive u (hsub (Set.Ioo_subset_Icc_self hu))
    rw [heq] at hb
    simpa [hq.2 t ht] using hb
  · have hsub : Set.Icc 0 p ⊆ Set.Ioo (-δ) δ :=
      fun u hu => ⟨(neg_neg_of_pos hδ).trans_le hu.1,hu.2.trans_lt hp.2⟩
    obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope (fun p => F q p t) (fun p => D q p t)
      hposp (fun u hu => (hder u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => hder u (hsub (Set.Ioo_subset_Icc_self hu)))
    have hb := hpositive u (hsub (Set.Ioo_subset_Icc_self hu))
    rw [heq] at hb
    simpa [hq.2 t ht] using hb

end ACS4


