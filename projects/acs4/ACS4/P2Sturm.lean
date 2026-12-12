import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Metric
open scoped NNReal Topology

namespace P2Sturm

/-- The first-order system `(z, z')' = (z', -q z)` for `z'' + q z = 0`. -/
noncomputable def fld (q : ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.2, -(q t) * y.1)

theorem fld_zero (q : ℝ → ℝ) (t : ℝ) : fld q t 0 = 0 := by
  simp [fld]

theorem fld_lipschitz (q : ℝ → ℝ) {Q : ℝ} (t : ℝ) (hQ : |q t| ≤ Q) :
    LipschitzWith (Real.toNNReal (max 1 Q)) (fld q t) := by
  have h1 : (0 : ℝ) ≤ max 1 Q := le_trans zero_le_one (le_max_left _ _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ h1, Prod.dist_eq, Prod.dist_eq]
  set D := max (dist x.1 y.1) (dist x.2 y.2) with hD
  have hD0 : 0 ≤ D := le_trans dist_nonneg (le_max_left _ _)
  have hx1 : dist x.1 y.1 ≤ D := le_max_left _ _
  have hx2 : dist x.2 y.2 ≤ D := le_max_right _ _
  apply max_le
  · show dist x.2 y.2 ≤ _
    exact le_trans hx2 (le_mul_of_one_le_left hD0 (le_max_left _ _))
  · show dist (-(q t) * x.1) (-(q t) * y.1) ≤ _
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_neg]
    rw [Real.dist_eq] at hx1
    exact mul_le_mul (le_trans hQ (le_max_right _ _)) hx1 (abs_nonneg _) h1

theorem local_step {q : ℝ → ℝ} (hq : Continuous q) {Q : ℝ} (hQ : ∀ t, |q t| ≤ Q) :
    ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y₀ : ℝ × ℝ), ∃ α : ℝ → ℝ × ℝ, α s = y₀ ∧
      ∀ t ∈ Icc (s - h) (s + h), HasDerivWithinAt α (fld q t (α t)) (Icc (s - h) (s + h)) t := by
  set K : ℝ≥0 := Real.toNNReal (max 1 Q) with hK
  set h : ℝ≥0 := (2 * (K + 1))⁻¹ with hh
  have hhpos : (0 : ℝ) < h := by
    rw [hh]; positivity
  refine ⟨h, hhpos, fun s y₀ => ?_⟩
  have hts : s ∈ Icc (s - h) (s + h) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fld q) (⟨s, hts⟩ : Icc (s - h) (s + h)) y₀ ‖y₀‖₊ 0 (2 * K * ‖y₀‖₊) K := by
    refine ⟨fun t _ => ((fld_lipschitz q t (hQ t)).lipschitzOnWith), ?_, ?_, ?_⟩
    · intro x _
      have : Continuous (fun t => fld q t x) := by
        unfold fld
        exact continuous_const.prodMk ((hq.neg).mul continuous_const)
      exact this.continuousOn
    · intro t _ x hx
      have hl := (fld_lipschitz q t (hQ t)).dist_le_mul x 0
      rw [fld_zero, dist_zero_right, dist_zero_right] at hl
      have hx' : ‖x‖ ≤ 2 * ‖y₀‖ := by
        have := mem_closedBall_iff_norm.mp hx
        have h2 := norm_le_of_mem_closedBall hx
        simpa [two_mul] using h2
      calc ‖fld q t x‖ ≤ K * ‖x‖ := hl
        _ ≤ K * (2 * ‖y₀‖) := by gcongr
        _ = ((2 * K * ‖y₀‖₊ : ℝ≥0) : ℝ) := by push_cast; ring
    · show ((2 * K * ‖y₀‖₊ : ℝ≥0) : ℝ) * max (s + h - s) (s - (s - h)) ≤ (‖y₀‖₊ : ℝ) - ((0 : ℝ≥0) : ℝ)
      have hKh : (K : ℝ) * h ≤ 1 / 2 := by
        rw [hh]; push_cast
        rw [mul_inv_le_iff₀ (by positivity)]
        linarith [(K.2 : (0:ℝ) ≤ K)]
      have : max (s + h - s) (s - (s - h)) = h := by
        have : s + (h:ℝ) - s = h := by ring
        have h' : s - (s - (h:ℝ)) = h := by ring
        rw [this, h', max_self]
      rw [this]
      push_cast
      have hn : (0:ℝ) ≤ ‖y₀‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hKh hn]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

theorem glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E}
    {a b e : ℝ} {α β : ℝ → E}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc b e, HasDerivWithinAt β (f t (β t)) (Icc b e) t)
    (hb : α b = β b) :
    ∀ t ∈ Icc a e, HasDerivWithinAt (fun t => if t ≤ b then α t else β t)
      (f t (if t ≤ b then α t else β t)) (Icc a e) t := by
  intro t ht
  rcases lt_trichotomy t b with h | h | h
  · have h1 := hα t ⟨ht.1, h.le⟩
    have h2 : Icc a b ∈ 𝓝[Icc a e] t := by
      refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, h, ?_⟩
      intro x hx
      exact ⟨hx.2.1, le_of_lt (show x < b from hx.1)⟩
    have h3 := h1.mono_of_mem_nhdsWithin h2
    have h4 : (fun t => if t ≤ b then α t else β t) =ᶠ[𝓝[Icc a e] t] α := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx
      have hx' : x < b := hx
      simp [hx'.le]
    have h5 : (if t ≤ b then α t else β t) = α t := by simp [h.le]
    rw [h5]
    exact h3.congr_of_eventuallyEq h4 h5
  · subst h
    have h1 : HasDerivWithinAt (fun s => if s ≤ t then α s else β s) (f t (α t)) (Icc a t) t := by
      refine (hα t ⟨ht.1, le_rfl⟩).congr (fun x hx => ?_) (by simp)
      simp [hx.2]
    have h2 : HasDerivWithinAt (fun s => if s ≤ t then α s else β s) (f t (α t)) (Icc t e) t := by
      rw [hb]
      refine (hβ t ⟨le_rfl, ht.2⟩).congr (fun x hx => ?_) (by simp [hb])
      by_cases hxt : x ≤ t
      · have : x = t := le_antisymm hxt hx.1
        subst this; simp [hb]
      · simp [hxt]
    have h3 := h1.union h2
    rw [Icc_union_Icc_eq_Icc ht.1 ht.2] at h3
    simpa using h3
  · have h1 := hβ t ⟨h.le, ht.2⟩
    have h2 : Icc b e ∈ 𝓝[Icc a e] t := by
      refine mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, h, ?_⟩
      intro x hx
      exact ⟨le_of_lt (show b < x from hx.1), hx.2.2⟩
    have h3 := h1.mono_of_mem_nhdsWithin h2
    have h4 : (fun t => if t ≤ b then α t else β t) =ᶠ[𝓝[Icc a e] t] β := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx
      have hx' : b < x := hx
      simp [not_le.2 hx']
    have h5 : (if t ≤ b then α t else β t) = β t := by simp [not_le.2 h]
    rw [h5]
    exact h3.congr_of_eventuallyEq h4 h5

theorem exists_global {q : ℝ → ℝ} (hq : Continuous q) {Q : ℝ} (hQ : ∀ t, |q t| ≤ Q) :
    ∃ h : ℝ, 0 < h ∧ ∀ (n : ℕ) (s : ℝ) (y₀ : ℝ × ℝ), ∃ α : ℝ → ℝ × ℝ, α s = y₀ ∧
      ∀ t ∈ Icc (s - n * h) (s + n * h),
        HasDerivWithinAt α (fld q t (α t)) (Icc (s - n * h) (s + n * h)) t := by
  obtain ⟨h, hpos, hstep⟩ := local_step hq hQ
  refine ⟨h, hpos, fun n => ?_⟩
  induction n with
  | zero =>
    intro s y₀
    refine ⟨fun _ => y₀, rfl, fun t ht => ?_⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero] at ht ⊢
    rw [Icc_self] at ht ⊢
    rw [mem_singleton_iff] at ht
    subst ht
    simp [hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton, Asymptotics.isLittleO_pure]
  | succ n ih =>
    intro s y₀
    obtain ⟨α, hα0, hα⟩ := hstep s y₀
    obtain ⟨β, hβ0, hβ⟩ := ih (s + h) (α (s + h))
    obtain ⟨δ, hδ0, hδ⟩ := ih (s - h) (α (s - h))
    have hnh : 0 ≤ (n : ℝ) * h := by positivity
    have hδ' : ∀ t ∈ Icc (s - h - n * h) (s - h),
        HasDerivWithinAt δ (fld q t (δ t)) (Icc (s - h - n * h) (s - h)) t := by
      intro t ht
      exact (hδ t ⟨ht.1, by linarith [ht.2]⟩).mono (Icc_subset_Icc le_rfl (by linarith))
    have hβ' : ∀ t ∈ Icc (s + h) (s + h + n * h),
        HasDerivWithinAt β (fld q t (β t)) (Icc (s + h) (s + h + n * h)) t := by
      intro t ht
      exact (hβ t ⟨by linarith [ht.1], ht.2⟩).mono (Icc_subset_Icc (by linarith) le_rfl)
    -- glue δ and α on [s-h-nh, s+h]
    have hg1 := glue (a := s - h - n * h) (b := s - h) (e := s + h) hδ' hα hδ0
    have hg2 := glue (a := s - h - n * h) (b := s + h) (e := s + h + n * h) hg1 hβ'
      (by
        have : ¬ (s + h ≤ s - h) := by linarith
        simp [this, hβ0])
    have e1 : s - ((n + 1 : ℕ) : ℝ) * h = s - h - n * h := by push_cast; ring
    have e2 : s + ((n + 1 : ℕ) : ℝ) * h = s + h + n * h := by push_cast; ring
    rw [e1, e2]
    refine ⟨fun t => if t ≤ s + h then (if t ≤ s - h then δ t else α t) else β t, ?_, hg2⟩
    have : s ≤ s + h := by linarith
    have : ¬ (s ≤ s - h) := by linarith
    simp [*]


theorem exists_on_Icc {q : ℝ → ℝ} {c d : ℝ} (hq : ContinuousOn q (Icc c d))
    {a : ℝ} (ha : a ∈ Icc c d) (y₀ : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α a = y₀ ∧
      ∀ t ∈ Icc c d, HasDerivWithinAt α (fld q t (α t)) (Icc c d) t := by
  have hcd : c ≤ d := le_trans ha.1 ha.2
  set cl : ℝ → ℝ := fun t => max c (min d t) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclm : ∀ t, cl t ∈ Icc c d := fun t =>
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hclid : ∀ t ∈ Icc c d, cl t = t := by
    intro t ht
    simp [hcl, min_eq_right ht.2, max_eq_right ht.1]
  set q' : ℝ → ℝ := fun t => q (cl t) with hq'
  have hq'c : Continuous q' := hq.comp_continuous hclc hclm
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  obtain ⟨h, hpos, hex⟩ := exists_global hq'c (Q := Q) (fun t => hQ (cl t) (hclm t))
  set n : ℕ := ⌈(d - c) / h⌉₊ with hn
  have hnh : d - c ≤ n * h := by
    have := Nat.le_ceil ((d - c) / h)
    rwa [div_le_iff₀ hpos] at this
  obtain ⟨α, hα0, hα⟩ := hex n a y₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  have hsub : Icc c d ⊆ Icc (a - n * h) (a + n * h) :=
    Icc_subset_Icc (by linarith [ha.2]) (by linarith [ha.1])
  have := (hα t (hsub ht)).mono hsub
  have e : fld q' t (α t) = fld q t (α t) := by
    simp [fld, hq', hclid t ht]
  rwa [e] at this


theorem unique_Icc {q : ℝ → ℝ} {c d a : ℝ} (hq : ContinuousOn q (Icc c d)) (ha : a ∈ Ioo c d)
    {α β : ℝ → ℝ × ℝ}
    (hα : ∀ t ∈ Icc c d, HasDerivWithinAt α (fld q t (α t)) (Icc c d) t)
    (hβ : ∀ t ∈ Icc c d, HasDerivWithinAt β (fld q t (β t)) (Icc c d) t)
    (h : α a = β a) : ∀ t ∈ Icc c d, α t = β t := by
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have := ODE_solution_unique_of_mem_Icc (v := fld q) (s := fun _ => (univ : Set (ℝ × ℝ)))
    (K := Real.toNNReal (max 1 Q)) (f := α) (g := β) (a := c) (b := d) (t₀ := a)
    (fun t ht => (fld_lipschitz q t (by simpa using hQ t (Ioo_subset_Icc_self ht))).lipschitzOnWith)
    ha (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ => mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ => mem_univ _) h
  exact fun t ht => this ht

theorem exists_Ioo {q : ℝ → ℝ} {t₀ t₁ : ℝ} (hq : ContinuousOn q (Ioo t₀ t₁)) {a : ℝ}
    (ha : a ∈ Ioo t₀ t₁) (y₀ : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α a = y₀ ∧ ∀ t ∈ Ioo t₀ t₁, HasDerivAt α (fld q t (α t)) t := by
  have key : ∀ c d : ℝ, ∃ α : ℝ → ℝ × ℝ, (t₀ < c → c < a → a < d → d < t₁ →
      (α a = y₀ ∧ ∀ t ∈ Icc c d, HasDerivWithinAt α (fld q t (α t)) (Icc c d) t)) := by
    intro c d
    by_cases H : t₀ < c ∧ c < a ∧ a < d ∧ d < t₁
    · obtain ⟨α, h1, h2⟩ := exists_on_Icc (q := q) (c := c) (d := d)
        (hq.mono (Icc_subset_Ioo H.1 H.2.2.2)) ⟨H.2.1.le, H.2.2.1.le⟩ y₀
      exact ⟨α, fun _ _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ H⟩
  choose S hS using key
  set c : ℝ → ℝ := fun t => (t₀ + min t a) / 2 with hc
  set d : ℝ → ℝ := fun t => (t₁ + max t a) / 2 with hd
  have hct : ∀ t ∈ Ioo t₀ t₁, t₀ < c t ∧ c t < t ∧ c t < a ∧ t < d t ∧ a < d t ∧ d t < t₁ := by
    intro t ht
    have h1 : t₀ < min t a := lt_min ht.1 ha.1
    have h2 : max t a < t₁ := max_lt ht.2 ha.2
    have h3 : min t a ≤ t := min_le_left _ _
    have h4 : min t a ≤ a := min_le_right _ _
    have h5 : t ≤ max t a := le_max_left _ _
    have h6 : a ≤ max t a := le_max_right _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hc, hd] <;> linarith
  refine ⟨fun t => S (c t) (d t) t, ?_, ?_⟩
  · have := hct a ha
    exact (hS (c a) (d a) this.1 this.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2).1
  · -- agreement lemma
    have agree : ∀ t' ∈ Ioo t₀ t₁, ∀ t ∈ Ioo (c t') (d t'),
        S (c t) (d t) t = S (c t') (d t') t := by
      intro t' ht' t ht
      have ht0 : t ∈ Ioo t₀ t₁ := ⟨lt_trans (hct t' ht').1 ht.1, lt_trans ht.2 (hct t' ht').2.2.2.2.2⟩
      have h1 := hct t ht0
      have h2 := hct t' ht'
      have hS1 := hS (c t) (d t) h1.1 h1.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
      have hS2 := hS (c t') (d t') h2.1 h2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2
      have hsub1 : Icc (max (c t) (c t')) (min (d t) (d t')) ⊆ Icc (c t) (d t) :=
        Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have hsub2 : Icc (max (c t) (c t')) (min (d t) (d t')) ⊆ Icc (c t') (d t') :=
        Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
      have hcc : max (c t) (c t') < a := max_lt h1.2.2.1 h2.2.2.1
      have hdd : a < min (d t) (d t') := lt_min h1.2.2.2.2.1 h2.2.2.2.2.1
      have htm : t ∈ Icc (max (c t) (c t')) (min (d t) (d t')) :=
        ⟨max_le h1.2.1.le ht.1.le, le_min h1.2.2.2.1.le ht.2.le⟩
      have hqq : ContinuousOn q (Icc (max (c t) (c t')) (min (d t) (d t'))) :=
        hq.mono (Icc_subset_Ioo (lt_of_lt_of_le h1.1 (le_max_left _ _))
          (lt_of_le_of_lt (min_le_left _ _) h1.2.2.2.2.2))
      exact unique_Icc hqq ⟨hcc, hdd⟩
        (fun u hu => (hS1.2 u (hsub1 hu)).mono hsub1)
        (fun u hu => (hS2.2 u (hsub2 hu)).mono hsub2)
        (by rw [hS1.1, hS2.1]) t htm
    intro t' ht'
    have h2 := hct t' ht'
    have hS2 := hS (c t') (d t') h2.1 h2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2
    have hmem : t' ∈ Ioo (c t') (d t') := ⟨h2.2.1, h2.2.2.2.1⟩
    have hnhds : Ioo (c t') (d t') ∈ 𝓝 t' := Ioo_mem_nhds hmem.1 hmem.2
    have hd1 := (hS2.2 t' ⟨hmem.1.le, hmem.2.le⟩).hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
    have heq : (fun t => S (c t) (d t) t) =ᶠ[𝓝 t'] S (c t') (d t') := by
      filter_upwards [hnhds] with t ht using agree t' ht' t ht
    have := hd1.congr_of_eventuallyEq heq
    exact this



/-- Boundary expression of the Picone argument. -/
noncomputable def Aq (R R1 z z1 : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (R s * x) * (R s * x) * z1 s / z s - R s * R1 s * (x * x)

/-- Pointwise derivative identity behind the Picone argument for the test function `R χ`. -/
theorem picone_deriv {R R1 z z1 χ χ1 : ℝ → ℝ} {l κ t : ℝ}
    (hR : HasDerivAt R (R1 t) t) (hR1 : HasDerivAt R1 (-l / (R t) ^ 2) t)
    (hRpos : 0 < R t) (hz : HasDerivAt z (z1 t) t)
    (hz1 : HasDerivAt z1 (-(κ / (R t) ^ 3) * z t) t) (hz0 : z t ≠ 0)
    (hχ : HasDerivAt χ (χ1 t) t) :
    HasDerivAt (fun s => (R s * χ s) * (R s * χ s) * z1 s / z s - R s * R1 s * (χ s * χ s))
      (R t ^ 2 * χ1 t ^ 2 - (κ - l) * (χ t ^ 2 / R t)
        - ((R1 t * χ t + R t * χ1 t) - R t * χ t * z1 t / z t) ^ 2) t := by
  have hφ : HasDerivAt (fun s => R s * χ s) (R1 t * χ t + R t * χ1 t) t := hR.mul hχ
  have hφφ := hφ.mul hφ
  have hnum := hφφ.mul hz1
  have hdiv := hnum.div hz hz0
  have hRR := hR.mul hR1
  have hχχ := hχ.mul hχ
  have hsub := hdiv.sub (hRR.mul hχχ)
  have hRne : R t ≠ 0 := hRpos.ne'
  convert hsub using 1
  simp only [Pi.mul_apply]
  field_simp
  ring


theorem picone_piece {R R1 z z1 χ χ1 : ℝ → ℝ} {l κ c d P m : ℝ} (hcd : c ≤ d) (hlk : l ≤ κ)
    (hR : ∀ t ∈ Icc c d, HasDerivAt R (R1 t) t)
    (hR1 : ∀ t ∈ Icc c d, HasDerivAt R1 (-l / (R t) ^ 2) t)
    (hRpos : ∀ t ∈ Icc c d, 0 < R t)
    (hz : ∀ t ∈ Icc c d, HasDerivAt z (z1 t) t)
    (hz1 : ∀ t ∈ Icc c d, HasDerivAt z1 (-(κ / (R t) ^ 3) * z t) t)
    (hz0 : ∀ t ∈ Icc c d, z t ≠ 0)
    (hχ : ∀ t ∈ Icc c d, HasDerivAt χ (χ1 t) t)
    (hP : ∀ t ∈ Icc c d, R t ^ 2 * χ1 t ^ 2 ≤ P)
    (hm : ∀ t ∈ Icc c d, m ≤ χ t ^ 2 / R t) :
    Aq R R1 z z1 d (χ d) - Aq R R1 z z1 c (χ c) ≤ (P - (κ - l) * m) * (d - c) := by
  have hD : ∀ t ∈ Icc c d, HasDerivAt (fun s => Aq R R1 z z1 s (χ s))
      (R t ^ 2 * χ1 t ^ 2 - (κ - l) * (χ t ^ 2 / R t)
        - ((R1 t * χ t + R t * χ1 t) - R t * χ t * z1 t / z t) ^ 2) t := by
    intro t ht
    exact picone_deriv (hR t ht) (hR1 t ht) (hRpos t ht) (hz t ht) (hz1 t ht) (hz0 t ht) (hχ t ht)
  have hcont : ContinuousOn (fun s => Aq R R1 z z1 s (χ s)) (Icc c d) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => Aq R R1 z z1 s (χ s)) (interior (Icc c d)) :=
    fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have := (convex_Icc c d).image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (C := P - (κ - l) * m) (fun t ht => by
      have ht' : t ∈ Icc c d := interior_subset ht
      rw [(hD t ht').deriv]
      have h1 := hP t ht'
      have h2 := hm t ht'
      have h3 : 0 ≤ ((R1 t * χ t + R t * χ1 t) - R t * χ t * z1 t / z t) ^ 2 := sq_nonneg _
      have h4 : (κ - l) * m ≤ (κ - l) * (χ t ^ 2 / R t) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith) c ⟨le_rfl, hcd⟩ d ⟨hcd, le_rfl⟩ hcd
  exact this


/-- Ramp estimate: the endpoint bound makes `R²` small near an endpoint. -/
theorem ramp_bound {r C ε η s : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η)
    (hCε : 16 * C ^ 4 * ε ≤ η ^ 3) (hs : s ≤ 2 * ε) (hrs : r ^ (3 / 2 : ℝ) ≤ C * s) :
    r ^ 2 ≤ η * ε := by
  have h0 : 0 ≤ r ^ (3 / 2 : ℝ) := Real.rpow_nonneg hr.le _
  have h1 : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have hs0 : 0 ≤ C * s := le_trans h0 hrs
  have hs' : C * s ≤ C * (2 * ε) := mul_le_mul_of_nonneg_left hs hC
  have h2 : r ^ 3 ≤ (C * (2 * ε)) ^ 2 := by
    rw [← h1]
    exact pow_le_pow_left₀ h0 (le_trans hrs hs') 2
  have h3 : (r ^ 2) ^ 3 ≤ (η * ε) ^ 3 := by
    have e1 : (r ^ 2) ^ 3 = (r ^ 3) ^ 2 := by ring
    have h4 : (r ^ 3) ^ 2 ≤ ((C * (2 * ε)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have e2 : ((C * (2 * ε)) ^ 2) ^ 2 = 16 * C ^ 4 * ε * ε ^ 3 := by ring
    have h5 : 16 * C ^ 4 * ε * ε ^ 3 ≤ η ^ 3 * ε ^ 3 :=
      mul_le_mul_of_nonneg_right hCε (by positivity)
    calc (r ^ 2) ^ 3 = (r ^ 3) ^ 2 := e1
      _ ≤ _ := h4
      _ = 16 * C ^ 4 * ε * ε ^ 3 := e2
      _ ≤ η ^ 3 * ε ^ 3 := h5
      _ = (η * ε) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3


/-- **Test-function estimate.** For the data of the problem there is a width `ε` such that every
solution of `z'' + (κ/R³) z = 0` has a zero in `[t₀ + ε, t₁ - ε]`. -/
theorem zero_in_core {R R1 : ℝ → ℝ} {t₀ t₁ l κ C Rmax : ℝ} (h01 : t₀ < t₁) (_hl : 0 < l)
    (hlk : l < κ)
    (hR : ∀ t ∈ Ioo t₀ t₁, HasDerivAt R (R1 t) t)
    (hR1 : ∀ t ∈ Ioo t₀ t₁, HasDerivAt R1 (-l / (R t) ^ 2) t)
    (hpos : ∀ t ∈ Ioo t₀ t₁, 0 < R t) (hmax : ∀ t ∈ Ioo t₀ t₁, R t ≤ Rmax)
    (hC0 : ∀ t ∈ Ioo t₀ t₁, R t ^ (3 / 2 : ℝ) ≤ C * (t - t₀))
    (hC1 : ∀ t ∈ Ioo t₀ t₁, R t ^ (3 / 2 : ℝ) ≤ C * (t₁ - t)) :
    ∃ ε : ℝ, 0 < ε ∧ 8 * ε ≤ t₁ - t₀ ∧ ∀ z z1 : ℝ → ℝ,
      (∀ t ∈ Ioo t₀ t₁, HasDerivAt z (z1 t) t ∧ HasDerivAt z1 (-(κ / (R t) ^ 3) * z t) t) →
      ∃ t ∈ Icc (t₀ + ε) (t₁ - ε), z t = 0 := by
  set Δ : ℝ := t₁ - t₀ with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hmid : (t₀ + t₁) / 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  have hRmax : 0 < Rmax := lt_of_lt_of_le (hpos _ hmid) (hmax _ hmid)
  have hC : 0 ≤ C := by
    have h1 := hC0 _ hmid
    have h2 : 0 ≤ R ((t₀ + t₁) / 2) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (hpos _ hmid).le _
    by_contra hneg
    push Not at hneg
    have : C * ((t₀ + t₁) / 2 - t₀) < 0 :=
      mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  set δ : ℝ := κ - l with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set η : ℝ := δ * Δ / (8 * Rmax) with hη
  have hη0 : 0 < η := by positivity
  set ε : ℝ := min (Δ / 8) (η ^ 3 / (16 * C ^ 4 + 1)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ Δ / 8 := min_le_left _ _
  have hε2 : 16 * C ^ 4 * ε ≤ η ^ 3 := by
    have h1 : ε ≤ η ^ 3 / (16 * C ^ 4 + 1) := min_le_right _ _
    have h2 : 0 < 16 * C ^ 4 + 1 := by positivity
    rw [le_div_iff₀ h2] at h1
    have h3 : 0 ≤ ε := hε0.le
    nlinarith
  refine ⟨ε, hε0, by linarith, fun z z1 hz => ?_⟩
  by_contra hno
  push Not at hno
  -- breakpoints
  set c₀ := t₀ + ε with hc₀
  set c₁ := t₀ + 2 * ε with hc₁
  set c₂ := t₁ - 2 * ε with hc₂
  set c₃ := t₁ - ε with hc₃
  have hsub : ∀ t ∈ Icc c₀ c₃, t ∈ Ioo t₀ t₁ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz0 : ∀ t ∈ Icc c₀ c₃, z t ≠ 0 := fun t ht h => hno t ht h
  have ramp0 : ∀ t ∈ Icc c₀ c₁, R t ^ 2 ≤ η * ε := fun t ht =>
    ramp_bound (hpos t (hsub t ⟨ht.1, by linarith [ht.2]⟩)) hC hε0 hη0 hε2
      (s := t - t₀) (by linarith [ht.2]) (hC0 t (hsub t ⟨ht.1, by linarith [ht.2]⟩))
  have ramp1 : ∀ t ∈ Icc c₂ c₃, R t ^ 2 ≤ η * ε := fun t ht =>
    ramp_bound (hpos t (hsub t ⟨by linarith [ht.1], ht.2⟩)) hC hε0 hη0 hε2
      (s := t₁ - t) (by linarith [ht.1]) (hC1 t (hsub t ⟨by linarith [ht.1], ht.2⟩))
  -- common derivative data
  have gR : ∀ t ∈ Icc c₀ c₃, HasDerivAt R (R1 t) t := fun t ht => hR t (hsub t ht)
  have gR1 : ∀ t ∈ Icc c₀ c₃, HasDerivAt R1 (-l / (R t) ^ 2) t := fun t ht => hR1 t (hsub t ht)
  have gpos : ∀ t ∈ Icc c₀ c₃, 0 < R t := fun t ht => hpos t (hsub t ht)
  have gz : ∀ t ∈ Icc c₀ c₃, HasDerivAt z (z1 t) t := fun t ht => (hz t (hsub t ht)).1
  have gz1 : ∀ t ∈ Icc c₀ c₃, HasDerivAt z1 (-(κ / (R t) ^ 3) * z t) t :=
    fun t ht => (hz t (hsub t ht)).2
  have hlk' : l ≤ κ := hlk.le
  have h01' : c₀ ≤ c₁ := by linarith
  have h12' : c₁ ≤ c₂ := by linarith
  have h23' : c₂ ≤ c₃ := by linarith
  -- piece 1: ramp up
  have p1 := picone_piece (R := R) (R1 := R1) (z := z) (z1 := z1) (χ := fun s => (s - c₀) / ε)
    (χ1 := fun _ => 1 / ε) (l := l) (κ := κ) (c := c₀) (d := c₁) (P := η / ε) (m := 0) h01' hlk'
    (fun t ht => gR t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => gR1 t ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => gpos t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => gz t ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => gz1 t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => hz0 t ⟨ht.1, by linarith [ht.2]⟩)
    (fun t _ => by
      have := ((hasDerivAt_id t).sub_const c₀).div_const ε
      simpa using this)
    (fun t ht => by
      have h := ramp0 t ht
      have : R t ^ 2 * (1 / ε) ^ 2 ≤ η * ε * (1 / ε) ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      calc R t ^ 2 * (1 / ε) ^ 2 ≤ η * ε * (1 / ε) ^ 2 := this
        _ = η / ε := by field_simp)
    (fun t ht => by
      have : 0 ≤ ((t - c₀) / ε) ^ 2 / R t := by
        have := gpos t ⟨ht.1, by linarith [ht.2]⟩
        positivity
      exact this)
  -- piece 2: middle
  have p2 := picone_piece (R := R) (R1 := R1) (z := z) (z1 := z1) (χ := fun _ => (1 : ℝ))
    (χ1 := fun _ => 0) (l := l) (κ := κ) (c := c₁) (d := c₂) (P := 0) (m := 1 / Rmax) h12' hlk'
    (fun t ht => gR t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => gR1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => gpos t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => gz t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => gz1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hz0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t _ => hasDerivAt_const t (1 : ℝ))
    (fun t _ => by simp)
    (fun t ht => by
      have h1 := gpos t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := hmax t (hsub t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simp only [one_pow]
      exact one_div_le_one_div_of_le h1 h2)
  -- piece 3: ramp down
  have p3 := picone_piece (R := R) (R1 := R1) (z := z) (z1 := z1) (χ := fun s => (c₃ - s) / ε)
    (χ1 := fun _ => -(1 / ε)) (l := l) (κ := κ) (c := c₂) (d := c₃) (P := η / ε) (m := 0) h23' hlk'
    (fun t ht => gR t ⟨by linarith [ht.1], ht.2⟩) (fun t ht => gR1 t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => gpos t ⟨by linarith [ht.1], ht.2⟩) (fun t ht => gz t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => gz1 t ⟨by linarith [ht.1], ht.2⟩) (fun t ht => hz0 t ⟨by linarith [ht.1], ht.2⟩)
    (fun t _ => by
      have := ((hasDerivAt_id t).const_sub c₃).div_const ε
      simpa [neg_div] using this)
    (fun t ht => by
      have h := ramp1 t ht
      have : R t ^ 2 * (-(1 / ε)) ^ 2 ≤ η * ε * (-(1 / ε)) ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      calc R t ^ 2 * (-(1 / ε)) ^ 2 ≤ η * ε * (-(1 / ε)) ^ 2 := this
        _ = η / ε := by field_simp)
    (fun t ht => by
      have : 0 ≤ ((c₃ - t) / ε) ^ 2 / R t := by
        have := gpos t ⟨by linarith [ht.1], ht.2⟩
        positivity
      exact this)
  -- evaluate the endpoint values
  have v0 : (c₀ - c₀) / ε = 0 := by simp
  have v1 : (c₁ - c₀) / ε = 1 := by
    rw [hc₁, hc₀]; field_simp; ring
  have v2 : (c₃ - c₂) / ε = 1 := by
    rw [hc₃, hc₂]; field_simp; ring
  have v3 : (c₃ - c₃) / ε = 0 := by simp
  simp only [v0, v1, v2, v3] at p1 p3
  have a0 : ∀ s, Aq R R1 z z1 s 0 = 0 := fun s => by simp [Aq]
  rw [a0] at p1 p3
  simp only [mul_zero, sub_zero, zero_sub] at p1 p3 p2
  have hlen1 : c₁ - c₀ = ε := by rw [hc₁, hc₀]; ring
  have hlen3 : c₃ - c₂ = ε := by rw [hc₃, hc₂]; ring
  rw [hlen1] at p1
  rw [hlen3] at p3
  have e1 : η / ε * ε = η := by field_simp
  rw [e1] at p1 p3
  have hlen2 : Δ / 2 ≤ c₂ - c₁ := by rw [hc₂, hc₁]; linarith
  have hneg : (κ - l) * (1 / Rmax) * (c₂ - c₁) ≥ 4 * η := by
    have : (κ - l) * (1 / Rmax) * (Δ / 2) = 4 * η := by
      rw [hη, hδ]; field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hlen2 (by positivity)
  nlinarith [p1, p2, p3]


/-- Component derivatives of a solution of the first-order system. -/
theorem sol_components {q : ℝ → ℝ} {α : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt α (fld q t (α t)) t) :
    HasDerivAt (fun s => (α s).1) (α t).2 t ∧
      HasDerivAt (fun s => (α s).2) (-(q t) * (α t).1) t :=
  ⟨(ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp_hasDerivAt t h,
   (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp_hasDerivAt t h⟩

/-- A solution of the first-order system vanishing at one point vanishes identically. -/
theorem zero_of_zero_Ioo {q : ℝ → ℝ} {t₀ t₁ : ℝ} (hq : ContinuousOn q (Ioo t₀ t₁))
    {α : ℝ → ℝ × ℝ} (hα : ∀ t ∈ Ioo t₀ t₁, HasDerivAt α (fld q t (α t)) t)
    {s : ℝ} (hs : s ∈ Ioo t₀ t₁) (h0 : α s = 0) : ∀ t ∈ Ioo t₀ t₁, α t = 0 := by
  intro t ht
  set c := (t₀ + min s t) / 2 with hc
  set d := (t₁ + max s t) / 2 with hd
  have h1 : t₀ < min s t := lt_min hs.1 ht.1
  have h2 : max s t < t₁ := max_lt hs.2 ht.2
  have h3 : min s t ≤ s := min_le_left _ _
  have h4 : min s t ≤ t := min_le_right _ _
  have h5 : s ≤ max s t := le_max_left _ _
  have h6 : t ≤ max s t := le_max_right _ _
  have hcd : Icc c d ⊆ Ioo t₀ t₁ := Icc_subset_Ioo (by rw [hc]; linarith) (by rw [hd]; linarith)
  have hsI : s ∈ Ioo c d := ⟨by rw [hc]; linarith, by rw [hd]; linarith⟩
  have htI : t ∈ Icc c d := ⟨by rw [hc]; linarith, by rw [hd]; linarith⟩
  have := unique_Icc (q := q) (hq.mono hcd) hsI (α := α) (β := fun _ => 0)
    (fun u hu => (hα u (hcd hu)).hasDerivWithinAt)
    (fun u _ => by simpa [fld_zero] using hasDerivWithinAt_const u (Icc c d) (0 : ℝ × ℝ))
    (by simpa using h0) t htI
  simpa using this

/-- Two consecutive simple zeros, abstractly: a solution with a simple zero at `a` and another
zero `t₂ > a` has a first zero `b ∈ (a, t₂]` after `a`, and it is simple. -/
theorem first_zero {q : ℝ → ℝ} {t₀ t₁ : ℝ} (hq : ContinuousOn q (Ioo t₀ t₁))
    {α : ℝ → ℝ × ℝ} (hα : ∀ t ∈ Ioo t₀ t₁, HasDerivAt α (fld q t (α t)) t)
    {a t₂ : ℝ} (ha : a ∈ Ioo t₀ t₁) (ht₂ : t₂ ∈ Ioo t₀ t₁) (hat : a < t₂)
    (ha0 : α a = (0, 1)) (ht0 : (α t₂).1 = 0) :
    ∃ b, a < b ∧ b ≤ t₂ ∧ (α b).1 = 0 ∧ (α b).2 ≠ 0 ∧ ∀ t ∈ Ioo a b, (α t).1 ≠ 0 := by
  have hz : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (fun s => (α s).1) (α t).2 t :=
    fun t ht => (sol_components (hα t ht)).1
  have hza : HasDerivAt (fun s => (α s).1) 1 a := by
    have := hz a ha
    rw [ha0] at this
    simpa using this
  have hev : ∀ᶠ t in 𝓝[≠] a, (α t).1 ≠ 0 := by
    have := hza.eventually_ne (c := 0) one_ne_zero
    exact this
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hiso : ∀ t, t ≠ a → |t - a| < δ → (α t).1 ≠ 0 := by
    intro t hta htd
    exact hδ' ⟨by simpa [Real.dist_eq] using htd, hta⟩
  -- the first zero
  have hge : a + δ ≤ t₂ := by
    by_contra hlt
    push Not at hlt
    exact hiso t₂ hat.ne' (by rw [abs_of_pos (by linarith)]; linarith) ht0
  set Z : Set ℝ := Icc (a + δ) t₂ ∩ (fun s => (α s).1) ⁻¹' {0} with hZ
  have hcont : ContinuousOn (fun s => (α s).1) (Icc (a + δ) t₂) := by
    intro t ht
    exact (hz t ⟨by linarith [ht.1, ha.1, hδ], by linarith [ht.2, ht₂.2]⟩).continuousAt.continuousWithinAt
  have hZcl : IsClosed Z := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset hZcl inter_subset_left
  have hZne : Z.Nonempty := ⟨t₂, ⟨⟨hge, le_rfl⟩, by simpa using ht0⟩⟩
  have hb : sInf Z ∈ Z := hZc.sInf_mem hZne
  set b := sInf Z with hbdef
  have hb1 : a + δ ≤ b := hb.1.1
  have hb2 : b ≤ t₂ := hb.1.2
  have hb0 : (α b).1 = 0 := by simpa using hb.2
  have hbI : b ∈ Ioo t₀ t₁ := ⟨by linarith [ha.1], by linarith [ht₂.2]⟩
  refine ⟨b, by linarith, hb2, hb0, ?_, ?_⟩
  · intro h2
    have h0 : α b = 0 := by
      rw [Prod.ext_iff]; exact ⟨by simpa using hb0, by simpa using h2⟩
    have := zero_of_zero_Ioo hq hα hbI h0 a ha
    rw [ha0] at this
    have := congrArg Prod.snd this
    simp at this
  · intro t ht h0
    by_cases htd : t < a + δ
    · exact hiso t ht.1.ne' (by rw [abs_of_pos (by linarith [ht.1])]; linarith) h0
    · push Not at htd
      have htZ : t ∈ Z := ⟨⟨htd, by linarith [ht.2]⟩, by simpa using h0⟩
      have : b ≤ t := csInf_le ⟨a + δ, fun x hx => hx.1.1⟩ htZ
      linarith [ht.2]


/-- **Main theorem.** Two consecutive simple zeros of a solution of `z'' + (κ/R³) z = 0`, for
`R'' = -lam/R²`, `κ > lam`, with the endpoint bounds `R^(3/2) ≤ C (t - t₀)`, `R^(3/2) ≤ C (t₁ - t)`. -/
theorem exists_consecutive_simple_zeros
    {t₀ t₁ lam κ C Rmax : ℝ} {R : ℝ → ℝ}
    (h01 : t₀ < t₁) (hlam : 0 < lam) (hκ : lam < κ)
    (hpos : ∀ t ∈ Ioo t₀ t₁, 0 < R t)
    (hR : ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ R t)
    (hR' : ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ (deriv R) t)
    (hRODE : ∀ t ∈ Ioo t₀ t₁, deriv (deriv R) t = -lam / (R t) ^ 2)
    (hmax : ∀ t ∈ Ioo t₀ t₁, R t ≤ Rmax)
    (hC0 : ∀ t ∈ Ioo t₀ t₁, R t ^ (3 / 2 : ℝ) ≤ C * (t - t₀))
    (hC1 : ∀ t ∈ Ioo t₀ t₁, R t ^ (3 / 2 : ℝ) ≤ C * (t₁ - t)) :
    ∃ a b : ℝ, ∃ z : ℝ → ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧
      (∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ z t ∧ DifferentiableAt ℝ (deriv z) t ∧
        deriv (deriv z) t + κ / (R t) ^ 3 * z t = 0) ∧
      z a = 0 ∧ deriv z a ≠ 0 ∧ z b = 0 ∧ deriv z b ≠ 0 ∧ ∀ t ∈ Ioo a b, z t ≠ 0 := by
  have hRd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt R (deriv R t) t := fun t ht => (hR t ht).hasDerivAt
  have hR1d : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (deriv R) (-lam / (R t) ^ 2) t := fun t ht =>
    ((hR' t ht).hasDerivAt).congr_deriv (hRODE t ht)
  obtain ⟨ε, hε, hε8, hcore⟩ := zero_in_core h01 hlam hκ hRd hR1d hpos hmax hC0 hC1
  set q : ℝ → ℝ := fun t => κ / (R t) ^ 3 with hq
  have hRc : ContinuousOn R (Ioo t₀ t₁) :=
    fun t ht => (hR t ht).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Ioo t₀ t₁) :=
    continuousOn_const.div (hRc.pow 3) (fun t ht => pow_ne_zero 3 (hpos t ht).ne')
  set a : ℝ := t₀ + ε / 2 with ha
  have haI : a ∈ Ioo t₀ t₁ := ⟨by rw [ha]; linarith, by rw [ha]; linarith⟩
  obtain ⟨α, hα0, hα⟩ := exists_Ioo hqc haI ((0 : ℝ), (1 : ℝ))
  set z : ℝ → ℝ := fun s => (α s).1 with hz
  set z1 : ℝ → ℝ := fun s => (α s).2 with hz1
  have hzd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt z (z1 t) t ∧ HasDerivAt z1 (-(κ / (R t) ^ 3) * z t) t :=
    fun t ht => sol_components (hα t ht)
  obtain ⟨t₂, ht₂, ht₂0⟩ := hcore z z1 hzd
  have ht₂I : t₂ ∈ Ioo t₀ t₁ := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have hat : a < t₂ := by linarith [ht₂.1]
  obtain ⟨b, hab, hbt, hb0, hb1, hbno⟩ := first_zero hqc hα haI ht₂I hat hα0 ht₂0
  have hbI : b ∈ Ioo t₀ t₁ := ⟨by linarith [haI.1], by linarith [ht₂I.2]⟩
  -- identify derivatives
  have hderiv : ∀ t ∈ Ioo t₀ t₁, deriv z t = z1 t := fun t ht => (hzd t ht).1.deriv
  have hderiv_ev : ∀ t ∈ Ioo t₀ t₁, deriv z =ᶠ[𝓝 t] z1 := by
    intro t ht
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hderiv s hs
  refine ⟨a, b, z, haI.1, hab, hbI.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨(hzd t ht).1.differentiableAt, ?_, ?_⟩
    · exact ((hzd t ht).2.differentiableAt).congr_of_eventuallyEq (hderiv_ev t ht)
    · have h2 : HasDerivAt (deriv z) (-(κ / (R t) ^ 3) * z t) t :=
        (hzd t ht).2.congr_of_eventuallyEq (hderiv_ev t ht)
      rw [h2.deriv]
      ring
  · have : (α a).1 = 0 := by rw [hα0]
    exact this
  · rw [hderiv a haI]
    have : (α a).2 = 1 := by rw [hα0]
    simp [hz1, this]
  · exact hb0
  · rw [hderiv b hbI]
    exact hb1
  · exact hbno

end P2Sturm
