import ACS4.Envelope
import Mathlib.Topology.Order.Compact

noncomputable section
namespace ACS4
open Filter Topology

theorem first_nonnegative {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Set.Icc a b, ContinuousAt f t)
    (ha : f a < 0) (hb : 0 ≤ f b) :
    ∃ t ∈ Set.Ioc a b, f t = 0 ∧ ∀ s ∈ Set.Ioo a t, f s < 0 := by
  let S := Set.Icc a b ∩ f ⁻¹' Set.Ici 0
  have hclosed : IsClosed S :=
    (show ContinuousOn f (Set.Icc a b) from fun t ht => (hf t ht).continuousWithinAt).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (by intro t ht; exact ht.1)
  obtain ⟨t, ht, hleast⟩ := hcompact.exists_isLeast (show S.Nonempty from ⟨b, ⟨⟨hab, le_rfl⟩, hb⟩⟩)
  have hat : a < t := by
    have ha_ne : a ≠ t := by intro he; subst t; exact (not_le_of_gt ha) ht.2
    exact lt_of_le_of_ne ht.1.1 ha_ne
  have hbefore : ∀ s ∈ Set.Ioo a t, f s < 0 := by
    intro s hs
    by_contra hn
    have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht.1.2⟩, le_of_not_gt hn⟩
    exact (not_le_of_gt hs.2) (hleast hsS)
  have hlim : Tendsto f (𝓝[Set.Iio t] t) (𝓝 (f t)) :=
    (hf t ht.1).mono_left nhdsWithin_le_nhds
  have hle : f t ≤ 0 := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    exact (hbefore s hs).le)
  exact ⟨t, ⟨hat, ht.1.2⟩, le_antisymm hle ht.2, hbefore⟩

theorem derivative_nonneg_of_left_le {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt f d t) (hf : ∀ᶠ s in 𝓝[Set.Iio t] t, f s ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [hf, self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hs) (sub_nonpos.mpr (le_of_lt hst))

/-- Two strict barriers cannot be crossed if each derivative points inward
on its boundary whenever the other barrier is satisfied. -/
theorem two_barrier_invariance (f g df dg : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (dg t) t)
    (ha : f a < 0 ∧ g a < 0)
    (hdf : ∀ t ∈ Set.Icc a b, f t = 0 → g t ≤ 0 → df t < 0)
    (hdg : ∀ t ∈ Set.Icc a b, g t = 0 → f t ≤ 0 → dg t < 0) :
    ∀ t ∈ Set.Icc a b, f t < 0 ∧ g t < 0 := by
  intro t ht
  by_contra hn
  have hmax : 0 ≤ max (f t) (g t) := by
    by_contra hm
    exact hn (max_lt_iff.mp (lt_of_not_ge hm))
  obtain ⟨s, hs, heq, hbefore⟩ := first_nonnegative ht.1
    (fun x hx => ((hf x ⟨hx.1, hx.2.trans ht.2⟩).continuousAt).max
      ((hg x ⟨hx.1, hx.2.trans ht.2⟩).continuousAt)) (max_lt_iff.mpr ha) hmax
  have hsab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
  have hfle : f s ≤ 0 := (le_max_left (f s) (g s)).trans heq.le
  have hgle : g s ≤ 0 := (le_max_right (f s) (g s)).trans heq.le
  have hfleft : ∀ᶠ x in 𝓝[Set.Iio s] s, f x < 0 := by
    filter_upwards [Ioo_mem_nhdsLT hs.1] with x hx
    exact (max_lt_iff.mp (hbefore x hx)).1
  have hgleft : ∀ᶠ x in 𝓝[Set.Iio s] s, g x < 0 := by
    filter_upwards [Ioo_mem_nhdsLT hs.1] with x hx
    exact (max_lt_iff.mp (hbefore x hx)).2
  rcases le_total (f s) (g s) with hfg | hgf
  · have hz : g s = 0 := by simpa only [max_eq_right hfg] using heq
    have hd := derivative_nonneg_of_left_le (hg s hsab)
      (hgleft.mono fun x hx => by rw [hz]; exact hx.le)
    exact (not_le_of_gt (hdg s hsab hz hfle)) hd
  · have hz : f s = 0 := by simpa only [max_eq_left hgf] using heq
    have hd := derivative_nonneg_of_left_le (hf s hsab)
      (hfleft.mono fun x hx => by rw [hz]; exact hx.le)
    exact (not_le_of_gt (hdf s hsab hz hgle)) hd

end ACS4
