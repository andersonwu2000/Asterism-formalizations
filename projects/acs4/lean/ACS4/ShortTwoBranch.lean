import ACS4.ShortDefs

/-!
# ShortTwoBranch: two-label (nonsmooth) machinery

The passage across changes of the nearer body (Lemmas 2.3, 3.6, 3.7 and Proposition 3.10) by
real induction, in place of the partition of Lemma 3.5; analyticity and finiteness of the
changes are not used.  Abstract: no dynamics, only two functions `ρ i`.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {ρ ρ' : Bool → ℝ → ℝ} {i j : Bool} {t : ℝ}

theorem sh_real_induction_Ioc (P : ℝ → Prop) {a b : ℝ}
    (hclosed : ∀ t ∈ Ioc a b, (∀ s ∈ Ioo a t, P s) → P t)
    (hext : ∀ t ∈ Icc a b, t < b → (∀ s ∈ Ioc a t, P s) →
      ∃ δ > 0, t + δ ≤ b ∧ ∀ s ∈ Ioo t (t + δ), P s) : ∀ t ∈ Ioc a b, P t := by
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

/-! ## One-sided slope and limit helpers -/

theorem sb_right_pos {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t) (h : 0 < d) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have hs : ∀ᶠ s in 𝓝[>] t, 0 < slope f t s :=
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2).eventually_const_lt h
  filter_upwards [hs, self_mem_nhdsWithin] with s h1 h2
  rw [slope_def_field] at h1
  have hst : 0 < s - t := sub_pos.mpr h2
  have := (div_pos_iff_of_pos_right hst).mp h1
  linarith

theorem sb_right_neg {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t) (h : d < 0) :
    ∀ᶠ s in 𝓝[>] t, f s < f t := by
  have := sb_right_pos hd.neg (by linarith)
  filter_upwards [this] with s hs
  simp only [Pi.neg_apply] at hs
  linarith

theorem sb_left_pos {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t) (h : 0 < d) :
    ∀ᶠ s in 𝓝[<] t, f s < f t := by
  have hs : ∀ᶠ s in 𝓝[<] t, 0 < slope f t s :=
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).1).eventually_const_lt h
  filter_upwards [hs, self_mem_nhdsWithin] with s h1 h2
  rw [slope_def_field] at h1
  have hst : s - t < 0 := sub_neg.mpr h2
  by_contra hle
  push Not at hle
  have : (f s - f t) / (s - t) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hst.le
  linarith

theorem sb_left_neg {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t) (h : d < 0) :
    ∀ᶠ s in 𝓝[<] t, f t < f s := by
  have := sb_left_pos hd.neg (by linarith)
  filter_upwards [this] with s hs
  simp only [Pi.neg_apply] at hs
  linarith

theorem sb_nonneg_of_frequently {l : Filter ℝ} {h : ℝ → ℝ} {x : ℝ}
    (ht : Tendsto h l (𝓝 x)) (hf : ∃ᶠ τ in l, 0 ≤ h τ) : 0 ≤ x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨τ, h1, h2⟩ := (hf.and_eventually (ht.eventually (gt_mem_nhds hneg))).exists
  linarith

theorem sb_nonpos_of_frequently {l : Filter ℝ} {h : ℝ → ℝ} {x : ℝ}
    (ht : Tendsto h l (𝓝 x)) (hf : ∃ᶠ τ in l, h τ ≤ 0) : x ≤ 0 := by
  have := sb_nonneg_of_frequently ht.neg (hf.mono fun τ hτ => by simpa using hτ)
  linarith

theorem sb_tendsto_left {h : ℝ → ℝ} {a b s : ℝ} (hc : ContinuousOn h (Icc a b))
    (hs : s ∈ Ioc a b) : Tendsto h (𝓝[<] s) (𝓝 (h s)) := by
  have hmem : Icc a b ∈ 𝓝[<] s :=
    mem_of_superset (Ioo_mem_nhdsLT hs.1) (fun x hx => ⟨hx.1.le, hx.2.le.trans hs.2⟩)
  exact (hc s ⟨hs.1.le, hs.2⟩).tendsto.mono_left (nhdsWithin_le_of_mem hmem)

theorem sb_tendsto_right {h : ℝ → ℝ} {a b s : ℝ} (hc : ContinuousOn h (Icc a b))
    (hs : s ∈ Ico a b) : Tendsto h (𝓝[>] s) (𝓝 (h s)) := by
  have hmem : Icc a b ∈ 𝓝[>] s :=
    mem_of_superset (Ioo_mem_nhdsGT hs.2) (fun x hx => ⟨hs.1.trans hx.1.le, hx.2.le⟩)
  exact (hc s ⟨hs.1, hs.2.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem hmem)

theorem sb_bool (k i : Bool) : k = i ∨ k = !i := by cases k <;> cases i <;> simp

theorem sb_mono_of_deriv_pos {F F' : ℝ → ℝ} {t s : ℝ} (hts : t < s)
    (hd : ∀ y ∈ Ioo t s, HasDerivAt F (F' y) y) (hc : ContinuousOn F (Icc t s))
    (hpos : ∀ y ∈ Ioo t s, 0 < F' y) : F t < F s := by
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope F F' hts hc hd
  have h1 := hpos ξ hξ
  rw [heq] at h1
  have := (div_pos_iff_of_pos_right (sub_pos.mpr hts)).mp h1
  linarith

/-! ## Labels at a time -/

theorem act_iff_out_or_inc : Act ρ i t ↔ Out ρ ρ' i t ∨ Inc ρ ρ' i t := by
  unfold Act Out Inc
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total (ρ' i t) (ρ' (!i) t) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (h | h) <;> rcases h with h | h
    all_goals first | exact h.le | exact h.1.le

theorem sb_act_of_out (h : Out ρ ρ' i t) : Act ρ i t :=
  act_iff_out_or_inc.mpr (Or.inl h)

theorem sb_act_of_inc (h : Inc ρ ρ' i t) : Act ρ i t :=
  act_iff_out_or_inc.mpr (Or.inr h)

theorem exists_out (ρ ρ' : Bool → ℝ → ℝ) (t : ℝ) : ∃ i, Out ρ ρ' i t := by
  rcases lt_trichotomy (ρ false t) (ρ true t) with h | h | h
  · exact ⟨false, Or.inl (by simpa using h)⟩
  · rcases le_total (ρ' false t) (ρ' true t) with h2 | h2
    · exact ⟨false, Or.inr ⟨by simpa using h, by simpa using h2⟩⟩
    · exact ⟨true, Or.inr ⟨by simpa using h.symm, by simpa using h2⟩⟩
  · exact ⟨true, Or.inl (by simpa using h)⟩

theorem exists_inc (ρ ρ' : Bool → ℝ → ℝ) (t : ℝ) : ∃ i, Inc ρ ρ' i t := by
  rcases lt_trichotomy (ρ false t) (ρ true t) with h | h | h
  · exact ⟨false, Or.inl (by simpa using h)⟩
  · rcases le_total (ρ' false t) (ρ' true t) with h2 | h2
    · exact ⟨true, Or.inr ⟨by simpa using h.symm, by simpa using h2⟩⟩
    · exact ⟨false, Or.inr ⟨by simpa using h, by simpa using h2⟩⟩
  · exact ⟨true, Or.inl (by simpa using h)⟩

theorem out_le_inc (hi : Out ρ ρ' i t) (hj : Inc ρ ρ' j t) : ρ' i t ≤ ρ' j t := by
  cases i <;> cases j <;> simp only [Out, Inc, Bool.not_false, Bool.not_true] at hi hj
  all_goals first
    | exact le_rfl
    | (rcases hi with h | ⟨h1, h2⟩ <;> rcases hj with h' | ⟨h1', h2'⟩ <;> linarith)

theorem sb_dmin_le (ρ : Bool → ℝ → ℝ) (i : Bool) (τ : ℝ) : dminF ρ τ ≤ ρ i τ := by
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem sb_lt_dmin {ρ : Bool → ℝ → ℝ} {c τ : ℝ} (i : Bool) (h1 : c < ρ i τ) (h2 : c < ρ (!i) τ) :
    c < dminF ρ τ := by
  cases i
  · exact lt_min h1 h2
  · exact lt_min h2 h1

theorem sb_dmin_eq {ρ : Bool → ℝ → ℝ} {i : Bool} {t : ℝ} (h : Act ρ i t) : dminF ρ t = ρ i t := by
  unfold Act at h
  cases i
  · exact min_eq_left h
  · exact min_eq_right h

theorem out_eventually (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t) :
    ∀ᶠ τ in 𝓝[>] t, ∀ i, Act ρ i τ → Out ρ ρ' i t := by
  rw [Filter.eventually_all]
  intro i
  by_cases h : Out ρ ρ' i t
  · exact Filter.Eventually.of_forall (fun _ _ => h)
  · have hf : HasDerivAt (fun x => ρ i x - ρ (!i) x) (ρ' i t - ρ' (!i) t) t :=
      (hρ i).sub (hρ (!i))
    unfold Out at h
    push Not at h
    by_cases h0 : ρ i t = ρ (!i) t
    · have hd := h.2 h0
      have := sb_right_pos hf (by linarith)
      filter_upwards [this] with τ hτ hact
      exfalso
      unfold Act at hact
      linarith
    · have hlt : ρ (!i) t < ρ i t := lt_of_le_of_ne h.1 (Ne.symm h0)
      have hc : ContinuousAt (fun x => ρ i x - ρ (!i) x) t := hf.continuousAt
      have h1 : ∀ᶠ x in 𝓝 t, 0 < ρ i x - ρ (!i) x :=
        hc.eventually (lt_mem_nhds (by linarith : (0:ℝ) < ρ i t - ρ (!i) t))
      filter_upwards [h1.filter_mono (nhdsWithin_le_nhds (s := Ioi t))] with τ hτ hact
      exfalso
      unfold Act at hact
      linarith

theorem inc_eventually (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t) :
    ∀ᶠ τ in 𝓝[<] t, ∀ i, Act ρ i τ → Inc ρ ρ' i t := by
  rw [Filter.eventually_all]
  intro i
  by_cases h : Inc ρ ρ' i t
  · exact Filter.Eventually.of_forall (fun _ _ => h)
  · have hf : HasDerivAt (fun x => ρ i x - ρ (!i) x) (ρ' i t - ρ' (!i) t) t :=
      (hρ i).sub (hρ (!i))
    unfold Inc at h
    push Not at h
    by_cases h0 : ρ i t = ρ (!i) t
    · have hd := h.2 h0
      have := sb_left_neg hf (by linarith)
      filter_upwards [this] with τ hτ hact
      exfalso
      unfold Act at hact
      linarith
    · have hlt : ρ (!i) t < ρ i t := lt_of_le_of_ne h.1 (Ne.symm h0)
      have hc : ContinuousAt (fun x => ρ i x - ρ (!i) x) t := hf.continuousAt
      have h1 : ∀ᶠ x in 𝓝 t, 0 < ρ i x - ρ (!i) x :=
        hc.eventually (lt_mem_nhds (by linarith : (0:ℝ) < ρ i t - ρ (!i) t))
      filter_upwards [h1.filter_mono (nhdsWithin_le_nhds (s := Iio t))] with τ hτ hact
      exfalso
      unfold Act at hact
      linarith

theorem out_reverse (ρ ρ' : Bool → ℝ → ℝ) (c τ : ℝ) (i : Bool) :
    Out (fun j σ => ρ j (c - σ)) (fun j σ => -ρ' j (c - σ)) i τ ↔ Inc ρ ρ' i (c - τ) := by
  simp only [Out, Inc, neg_le_neg_iff]

/-! ## One-sided derivatives of `d = min` at extrema -/

theorem min_right_le (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t)
    (hmax : ∀ᶠ τ in 𝓝[>] t, dminF ρ τ ≤ dminF ρ t) : ∀ i, Out ρ ρ' i t → ρ' i t ≤ 0 := by
  intro i hi
  by_contra hpos
  push Not at hpos
  have hact : Act ρ i t := sb_act_of_out hi
  have h1 := sb_right_pos (hρ i) hpos
  have h2 : ∀ᶠ τ in 𝓝[>] t, ρ i t < ρ (!i) τ := by
    rcases hi with hlt | ⟨heq, hle⟩
    · have hc : ContinuousAt (ρ (!i)) t := (hρ (!i)).continuousAt
      exact (hc.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    · have := sb_right_pos (hρ (!i)) (lt_of_lt_of_le hpos hle)
      filter_upwards [this] with τ hτ
      rw [heq]
      exact hτ
  obtain ⟨τ, a, b, c⟩ := (h1.and (h2.and hmax)).exists
  have := sb_lt_dmin i a b
  rw [sb_dmin_eq hact] at c
  linarith

theorem min_right_ge (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t)
    (hmin : ∀ᶠ τ in 𝓝[>] t, dminF ρ t ≤ dminF ρ τ) : ∀ i, Out ρ ρ' i t → 0 ≤ ρ' i t := by
  intro i hi
  by_contra hneg
  push Not at hneg
  have hact : Act ρ i t := sb_act_of_out hi
  have h1 := sb_right_neg (hρ i) hneg
  obtain ⟨τ, a, b⟩ := (h1.and hmin).exists
  have := sb_dmin_le ρ i τ
  rw [sb_dmin_eq hact] at b
  linarith

theorem min_left_le (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t)
    (hmin : ∀ᶠ τ in 𝓝[<] t, dminF ρ t ≤ dminF ρ τ) : ∀ i, Inc ρ ρ' i t → ρ' i t ≤ 0 := by
  intro i hi
  by_contra hpos
  push Not at hpos
  have hact : Act ρ i t := sb_act_of_inc hi
  have h1 := sb_left_pos (hρ i) hpos
  obtain ⟨τ, a, b⟩ := (h1.and hmin).exists
  have := sb_dmin_le ρ i τ
  rw [sb_dmin_eq hact] at b
  linarith

theorem min_left_ge (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t)
    (hmax : ∀ᶠ τ in 𝓝[<] t, dminF ρ τ ≤ dminF ρ t) : ∀ i, Inc ρ ρ' i t → 0 ≤ ρ' i t := by
  intro i hi
  by_contra hneg
  push Not at hneg
  have hact : Act ρ i t := sb_act_of_inc hi
  have h1 := sb_left_neg (hρ i) hneg
  have h2 : ∀ᶠ τ in 𝓝[<] t, ρ i t < ρ (!i) τ := by
    rcases hi with hlt | ⟨heq, hle⟩
    · have hc : ContinuousAt (ρ (!i)) t := (hρ (!i)).continuousAt
      exact (hc.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    · have := sb_left_neg (hρ (!i)) (lt_of_le_of_lt hle hneg)
      filter_upwards [this] with τ hτ
      rw [heq]
      exact hτ
  obtain ⟨τ, a, b, c⟩ := (h1.and (h2.and hmax)).exists
  have := sb_lt_dmin i a b
  rw [sb_dmin_eq hact] at c
  linarith

theorem second_order_min {ρ ρ' ρ'' : Bool → ℝ → ℝ} {t : ℝ} {i : Bool}
    (hρ : ∀ᶠ τ in 𝓝 t, HasDerivAt (ρ i) (ρ' i τ) τ) (hρ' : HasDerivAt (ρ' i) (ρ'' i t) t)
    (h0 : ρ' i t = 0) (hmin : ∀ᶠ τ in 𝓝[>] t, ρ i t ≤ ρ i τ) : 0 ≤ ρ'' i t := by
  by_contra hneg
  push Not at hneg
  have h1 : ∀ᶠ τ in 𝓝[>] t, ρ' i τ < 0 := by
    have := sb_right_neg hρ' hneg
    filter_upwards [this] with τ hτ
    rw [h0] at hτ
    exact hτ
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and hmin)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hρ
  have hu0 : t < u := hu
  set w := min u (t + ε) with hw
  have htw : t < w := lt_min hu0 (by linarith)
  set x := (t + w) / 2 with hx
  have htx : t < x := by rw [hx]; linarith
  have hxw : x < w := by rw [hx]; linarith
  have hxu : x < u := lt_of_lt_of_le hxw (min_le_left _ _)
  have hxe : x < t + ε := lt_of_lt_of_le hxw (min_le_right _ _)
  have hderiv : ∀ y ∈ Icc t x, HasDerivAt (ρ i) (ρ' i y) y := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (ρ i) (ρ' i) htx
    (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
    (fun y hy => hderiv y ⟨hy.1.le, hy.2.le⟩)
  have hξneg : ρ' i ξ < 0 := (hu' ⟨hξ.1, lt_trans hξ.2 hxu⟩).1
  have hmx : ρ i t ≤ ρ i x := (hu' ⟨htx, hxu⟩).2
  rw [heq] at hξneg
  have : ρ i x - ρ i t < 0 := by
    by_contra hh
    push Not at hh
    have := div_nonneg hh (sub_pos.mpr htx).le
    linarith
  linarith

/-! ## Left/right dichotomy for an active label -/

theorem sb_left_dichotomy (i : Bool) (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t) (hact : Act ρ i t)
    (hnf : ¬ ∃ᶠ τ in 𝓝[<] t, Act ρ i τ) :
    ρ i t = ρ (!i) t ∧ ρ' i t ≤ ρ' (!i) t ∧ ∀ᶠ τ in 𝓝[<] t, Act ρ (!i) τ := by
  have hev : ∀ᶠ τ in 𝓝[<] t, ¬ Act ρ i τ := Filter.not_frequently.mp hnf
  have hlt : ∀ᶠ τ in 𝓝[<] t, ρ (!i) τ < ρ i τ := hev.mono (fun τ h => by
    unfold Act at h
    push Not at h
    exact h)
  have hf : HasDerivAt (fun x => ρ i x - ρ (!i) x) (ρ' i t - ρ' (!i) t) t :=
    (hρ i).sub (hρ (!i))
  have ht : Tendsto (fun x => ρ i x - ρ (!i) x) (𝓝[<] t) (𝓝 (ρ i t - ρ (!i) t)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hge : 0 ≤ ρ i t - ρ (!i) t :=
    sb_nonneg_of_frequently ht (hlt.frequently.mono fun τ h => by linarith)
  have heq : ρ i t = ρ (!i) t := le_antisymm hact (by linarith)
  refine ⟨heq, ?_, hlt.mono fun τ h => ?_⟩
  · by_contra hd
    push Not at hd
    have := sb_left_pos hf (by linarith)
    obtain ⟨τ, h1, h2⟩ := (this.and hlt).exists
    linarith
  · unfold Act
    rw [Bool.not_not]
    exact h.le

theorem sb_right_dichotomy (i : Bool) (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i t) t) (hact : Act ρ i t)
    (hnf : ¬ ∃ᶠ τ in 𝓝[>] t, Act ρ i τ) :
    ρ i t = ρ (!i) t ∧ ρ' (!i) t ≤ ρ' i t ∧ ∀ᶠ τ in 𝓝[>] t, Act ρ (!i) τ := by
  have hev : ∀ᶠ τ in 𝓝[>] t, ¬ Act ρ i τ := Filter.not_frequently.mp hnf
  have hlt : ∀ᶠ τ in 𝓝[>] t, ρ (!i) τ < ρ i τ := hev.mono (fun τ h => by
    unfold Act at h
    push Not at h
    exact h)
  have hf : HasDerivAt (fun x => ρ i x - ρ (!i) x) (ρ' i t - ρ' (!i) t) t :=
    (hρ i).sub (hρ (!i))
  have ht : Tendsto (fun x => ρ i x - ρ (!i) x) (𝓝[>] t) (𝓝 (ρ i t - ρ (!i) t)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hge : 0 ≤ ρ i t - ρ (!i) t :=
    sb_nonneg_of_frequently ht (hlt.frequently.mono fun τ h => by linarith)
  have heq : ρ i t = ρ (!i) t := le_antisymm hact (by linarith)
  refine ⟨heq, ?_, hlt.mono fun τ h => ?_⟩
  · by_contra hd
    push Not at hd
    have := sb_right_neg hf (by linarith)
    obtain ⟨τ, h1, h2⟩ := (this.and hlt).exists
    linarith
  · unfold Act
    rw [Bool.not_not]
    exact h.le

theorem sb_isClosed_act {ρ u : Bool → ℝ → ℝ} {a b : ℝ}
    (hρ : ∀ i, ContinuousOn (ρ i) (Icc a b)) (hu : ∀ i, ContinuousOn (u i) (Icc a b)) :
    IsClosed {t | t ∈ Icc a b ∧ ∃ i, Act ρ i t ∧ u i t ≤ 0} := by
  have : {t | t ∈ Icc a b ∧ ∃ i, Act ρ i t ∧ u i t ≤ 0} =
      ⋃ i : Bool, (Icc a b ∩ (fun t => (ρ (!i) t - ρ i t, u i t)) ⁻¹' (Ici 0 ×ˢ Iic 0)) := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Iic,
      Act, sub_nonneg]
    constructor
    · rintro ⟨h, i, hi⟩
      exact ⟨i, h, hi⟩
    · rintro ⟨i, h, hi⟩
      exact ⟨h, i, hi⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    ContinuousOn.preimage_isClosed_of_isClosed (((hρ (!i)).sub (hρ i)).prodMk (hu i))
      isClosed_Icc (isClosed_Ici.prod isClosed_Iic)

/-- The nonsmooth workhorse. `Λ` is a lower barrier that every currently-nearest branch stays above;
it may only be crossed at a tie, and there in the favourable direction (`htie`). -/
theorem two_branch {ρ ρ' g g' : Bool → ℝ → ℝ} {Λ lam : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hρ : ∀ i, ∀ t ∈ Icc a c, HasDerivAt (ρ i) (ρ' i t) t)
    (hg : ∀ i, ∀ t ∈ Icc a c, HasDerivAt (g i) (g' i t) t)
    (hΛ : ∀ t ∈ Icc a c, HasDerivAt Λ (lam t) t)
    (hcont : ∀ i, ContinuousOn (fun t => g' i t - lam t) (Icc a c))
    (hrate : ∀ t ∈ Ico a c, ∀ i, Out ρ ρ' i t → lam t ≤ g' i t)
    (htie : ∀ t ∈ Ioc a c, ∀ i, ρ i t = ρ (!i) t → ρ' i t ≤ ρ' (!i) t → g (!i) t ≤ g i t)
    (hinit : ∀ i, Out ρ ρ' i a → Λ a ≤ g i a) :
    (∀ t ∈ Icc a c, ∀ i, Out ρ ρ' i t → Λ t ≤ g i t) ∧
    (∀ t ∈ Ioc a c, ∀ i, Inc ρ ρ' i t → Λ t ≤ g i t) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Ioc a c, ∀ i, Act ρ i t →
      0 ≤ g i t - Λ t + ε * (t - a) := by
    intro ε hε
    have hΦd : ∀ i, ∀ t ∈ Icc a c,
        HasDerivAt (fun x => g i x - Λ x + ε * (x - a)) (g' i t - lam t + ε) t := by
      intro i t ht
      have := ((hg i t ht).sub (hΛ t ht)).add (((hasDerivAt_id' t).sub_const a).const_mul ε)
      exact this.congr_deriv (by ring)
    have hclosed : ∀ t ∈ Ioc a c,
        (∀ s ∈ Ioo a t, ∀ i, Act ρ i s → 0 ≤ g i s - Λ s + ε * (s - a)) →
        ∀ i, Act ρ i t → 0 ≤ g i t - Λ t + ε * (t - a) := by
      intro t ht hP i hi
      have hρt : ∀ j, HasDerivAt (ρ j) (ρ' j t) t := fun j => hρ j t ⟨ht.1.le, ht.2⟩
      have hct : ∀ j, ContinuousAt (fun x => g j x - Λ x + ε * (x - a)) t :=
        fun j => (hΦd j t ⟨ht.1.le, ht.2⟩).continuousAt
      by_cases hf : ∃ᶠ τ in 𝓝[<] t, Act ρ i τ
      · have h1 : ∃ᶠ τ in 𝓝[<] t, 0 ≤ g i τ - Λ τ + ε * (τ - a) :=
          (hf.and_eventually (Ioo_mem_nhdsLT ht.1)).mono fun τ ⟨h1, h2⟩ => hP τ h2 i h1
        exact sb_nonneg_of_frequently ((hct i).tendsto.mono_left nhdsWithin_le_nhds) h1
      · obtain ⟨heq, hle, hev⟩ := sb_left_dichotomy i hρt hi hf
        have h1 : ∀ᶠ τ in 𝓝[<] t, 0 ≤ g (!i) τ - Λ τ + ε * (τ - a) := by
          filter_upwards [hev, Ioo_mem_nhdsLT ht.1] with τ h1 h2 using hP τ h2 (!i) h1
        have hge : 0 ≤ g (!i) t - Λ t + ε * (t - a) :=
          sb_nonneg_of_frequently ((hct (!i)).tendsto.mono_left nhdsWithin_le_nhds) h1.frequently
        have := htie t ht i heq hle
        linarith
    have hext : ∀ t ∈ Icc a c, t < c →
        (∀ s ∈ Ioc a t, ∀ i, Act ρ i s → 0 ≤ g i s - Λ s + ε * (s - a)) →
        ∃ δ > 0, t + δ ≤ c ∧ ∀ s ∈ Ioo t (t + δ),
          ∀ i, Act ρ i s → 0 ≤ g i s - Λ s + ε * (s - a) := by
      intro t ht htc hP
      have hρt : ∀ j, HasDerivAt (ρ j) (ρ' j t) t := fun j => hρ j t ht
      have hOut : ∀ k, Out ρ ρ' k t → 0 ≤ g k t - Λ t + ε * (t - a) := by
        intro k hk
        rcases eq_or_lt_of_le ht.1 with h | h
        · subst h
          have := hinit k hk
          simp only [sub_self, mul_zero, add_zero]
          linarith
        · exact hP t ⟨h, le_rfl⟩ k (sb_act_of_out hk)
      -- derivative positivity near t
      have hδk : ∀ k, ∃ δ > 0, Out ρ ρ' k t →
          ∀ y ∈ Icc a c, |y - t| < δ → 0 < g' k y - lam y + ε := by
        intro k
        by_cases hk : Out ρ ρ' k t
        · have h0 : 0 ≤ g' k t - lam t := by
            have := hrate t ⟨ht.1, htc⟩ k hk
            linarith
          obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hcont k t ht) ε hε
          refine ⟨δ, hδ, fun _ y hy hyδ => ?_⟩
          have := hδ' hy (by rwa [Real.dist_eq])
          rw [Real.dist_eq, abs_lt] at this
          linarith [this.1]
        · exact ⟨1, one_pos, fun h => absurd h hk⟩
      choose δk hδk0 hδk1 using hδk
      obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (out_eventually hρt)
      have hu0 : t < u := hu
      refine ⟨min (min (δk false) (δk true)) (min (u - t) (c - t)), ?_, ?_, ?_⟩
      · exact lt_min (lt_min (hδk0 _) (hδk0 _)) (lt_min (by linarith) (by linarith))
      · have := min_le_right (min (δk false) (δk true)) (min (u - t) (c - t))
        have := min_le_right (u - t) (c - t)
        linarith
      · intro s hs i hi
        have hδ1 : min (min (δk false) (δk true)) (min (u - t) (c - t)) ≤ δk i := by
          cases i
          · exact (min_le_left _ _).trans (min_le_left _ _)
          · exact (min_le_left _ _).trans (min_le_right _ _)
        have hδ2 := min_le_right (min (δk false) (δk true)) (min (u - t) (c - t))
        have hδ3 := min_le_left (u - t) (c - t)
        have hδ4 := min_le_right (u - t) (c - t)
        have hsu : s ∈ Ioo t u := ⟨hs.1, by linarith [hs.2]⟩
        have hout : Out ρ ρ' i t := hu' hsu i hi
        have hsc : s ≤ c := by linarith [hs.2]
        have hIcc : ∀ y ∈ Icc t s, y ∈ Icc a c := fun y hy => ⟨ht.1.trans hy.1, hy.2.trans hsc⟩
        have hlt := sb_mono_of_deriv_pos (F := fun x => g i x - Λ x + ε * (x - a))
          (F' := fun y => g' i y - lam y + ε) hs.1
          (fun y hy => hΦd i y (hIcc y ⟨hy.1.le, hy.2.le⟩))
          (fun y hy => (hΦd i y (hIcc y hy)).continuousAt.continuousWithinAt)
          (fun y hy => by
            apply hδk1 i hout y (hIcc y ⟨hy.1.le, hy.2.le⟩)
            rw [abs_lt]
            constructor <;> linarith [hy.1, hy.2, hs.2])
        have := hOut i hout
        linarith
    exact sh_real_induction_Ioc
      (fun t => ∀ i, Act ρ i t → 0 ≤ g i t - Λ t + ε * (t - a)) hclosed hext
  have hlim : ∀ t ∈ Ioc a c, ∀ i, Act ρ i t → Λ t ≤ g i t := by
    intro t ht i hi
    by_contra hlt
    push Not at hlt
    have hta : 0 < t - a := sub_pos.mpr ht.1
    have h := key ((Λ t - g i t) / (2 * (t - a))) (div_pos (by linarith) (by linarith)) t ht i hi
    have : (Λ t - g i t) / (2 * (t - a)) * (t - a) = (Λ t - g i t) / 2 := by
      field_simp
    linarith
  refine ⟨fun t ht i hi => ?_, fun t ht i hi => hlim t ht i (sb_act_of_inc hi)⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    exact hinit i hi
  · exact hlim t ⟨h, ht.2⟩ i (sb_act_of_out hi)

/-- First zero `T` of `P`, counting a zero left limit (Lemma 3.7). -/
theorem first_bad {ρ ρ' Q : Bool → ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hρ : ∀ i, ∀ t ∈ Icc 0 b, HasDerivAt (ρ i) (ρ' i t) t)
    (hQ : ∀ i, ContinuousOn (Q i) (Icc 0 b))
    (htie : ∀ t ∈ Icc 0 b, ∀ i, ρ i t = ρ (!i) t → ρ' i t ≤ ρ' (!i) t → Q (!i) t ≤ Q i t)
    (h0 : ∀ i, 0 < Q i 0) (hb' : ∀ i, Q i b < 0) :
    ∃ T ∈ Ioo 0 b, (∀ t ∈ Ico 0 T, ∀ i, Act ρ i t → 0 < Q i t) ∧
      (∀ i, Inc ρ ρ' i T → Q i T = 0) := by
  have hρc : ∀ i, ContinuousOn (ρ i) (Icc 0 b) :=
    fun i t ht => (hρ i t ht).continuousAt.continuousWithinAt
  set Z : Set ℝ := {t | t ∈ Icc 0 b ∧ ∃ i, Act ρ i t ∧ Q i t ≤ 0} with hZ
  have hZc : IsClosed Z := sb_isClosed_act hρc hQ
  have hZcomp : IsCompact Z := isCompact_Icc.of_isClosed_subset hZc (fun t ht => ht.1)
  have hbmem : b ∈ Z := by
    obtain ⟨i, hi⟩ := exists_out ρ ρ' b
    exact ⟨⟨hb.le, le_rfl⟩, i, sb_act_of_out hi, (hb' i).le⟩
  have hne : Z.Nonempty := ⟨b, hbmem⟩
  have hTZ : sInf Z ∈ Z := hZcomp.sInf_mem hne
  have hTle : ∀ t ∈ Z, sInf Z ≤ t := fun t ht => csInf_le hZcomp.bddBelow ht
  set T := sInf Z with hT
  obtain ⟨hTI, k, hkT, hQk⟩ := hTZ
  have hT0 : 0 < T := by
    rcases eq_or_lt_of_le hTI.1 with h | h
    · exfalso
      rw [← h] at hQk
      exact absurd hQk (not_le.mpr (h0 k))
    · exact h
  have hTb : T < b := by
    rcases eq_or_lt_of_le hTI.2 with h | h
    · exfalso
      have hQev : ∀ᶠ τ in 𝓝[<] b, ∀ i, Q i τ < 0 := by
        rw [Filter.eventually_all]
        intro i
        exact (sb_tendsto_left (hQ i) ⟨hb, le_rfl⟩).eventually (gt_mem_nhds (hb' i))
      obtain ⟨τ, hτ1, hτ2⟩ := (hQev.and (Ioo_mem_nhdsLT hb)).exists
      obtain ⟨i, hi⟩ := exists_out ρ ρ' τ
      have hτZ : τ ∈ Z := ⟨⟨hτ2.1.le, hτ2.2.le⟩, i, sb_act_of_out hi, (hτ1 i).le⟩
      have := hTle τ hτZ
      linarith [hτ2.2]
    · exact h
  refine ⟨T, ⟨hT0, hTb⟩, ?_, ?_⟩
  · intro t ht i hi
    by_contra hneg
    push Not at hneg
    have : t ∈ Z := ⟨⟨ht.1, ht.2.le.trans hTb.le⟩, i, hi, hneg⟩
    have := hTle t this
    linarith [ht.2]
  · intro i hi
    have hρT : ∀ j, HasDerivAt (ρ j) (ρ' j T) T := fun j => hρ j T hTI
    have hactT : Act ρ i T := sb_act_of_inc hi
    have hTpos : T ∈ Ioc 0 b := ⟨hT0, hTI.2⟩
    have hbefore : ∀ τ ∈ Ico 0 T, ∀ j, Act ρ j τ → 0 < Q j τ := by
      intro τ hτ j hj
      by_contra hneg
      push Not at hneg
      have : τ ∈ Z := ⟨⟨hτ.1, hτ.2.le.trans hTb.le⟩, j, hj, hneg⟩
      have := hTle τ this
      linarith [hτ.2]
    -- nonnegativity of Q at T for a label which is active frequently on the left
    have hnonneg : ∀ j, (∃ᶠ τ in 𝓝[<] T, Act ρ j τ) → 0 ≤ Q j T := by
      intro j hj
      refine sb_nonneg_of_frequently (sb_tendsto_left (hQ j) hTpos) ?_
      exact (hj.and_eventually (Ioo_mem_nhdsLT hT0)).mono fun τ ⟨h1, h2⟩ =>
        (hbefore τ ⟨h2.1.le, h2.2⟩ j h1).le
    apply le_antisymm
    · rcases hi with hlt | ⟨heq, hle⟩
      · rcases sb_bool k i with hk | hk
        · subst hk
          exact hQk
        · exfalso
          subst hk
          unfold Act at hkT
          rw [Bool.not_not] at hkT
          linarith
      · have h1 := htie T hTI (!i) (by rw [Bool.not_not]; exact heq.symm)
          (by rw [Bool.not_not]; exact hle)
        rw [Bool.not_not] at h1
        rcases sb_bool k i with hk | hk
        · subst hk
          exact hQk
        · subst hk
          linarith
    · by_cases hf : ∃ᶠ τ in 𝓝[<] T, Act ρ i τ
      · exact hnonneg i hf
      · obtain ⟨heq, hle, hev⟩ := sb_left_dichotomy i hρT hactT hf
        have h1 := htie T hTI i heq hle
        have h2 := hnonneg (!i) hev.frequently
        linarith

/-- Last time with large momentum, with equality there (Step 2 of Proposition 3.10). -/
theorem last_large {ρ ρ' Q B : Bool → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hρ : ∀ i, ∀ t ∈ Icc 0 T, HasDerivAt (ρ i) (ρ' i t) t)
    (hQ : ∀ i, ContinuousOn (Q i) (Icc 0 T)) (hB : ∀ i, ContinuousOn (B i) (Icc 0 T))
    (htie : ∀ t ∈ Icc 0 T, ∀ i, ρ i t = ρ (!i) t → ρ' i t ≤ ρ' (!i) t → Q (!i) t ≤ Q i t)
    (hBtie : ∀ t ∈ Icc 0 T, ∀ i, ρ i t = ρ (!i) t → B i t = B (!i) t)
    (hex : ∃ t ∈ Ico 0 T, ∃ i, Out ρ ρ' i t ∧ B i t < Q i t)
    (hend : ∀ i, Inc ρ ρ' i T → Q i T < B i T) :
    ∃ s ∈ Ico 0 T, (∀ i, Out ρ ρ' i s → Q i s = B i s) ∧
      ∀ t ∈ Ioo s T, ∀ i, Act ρ i t → Q i t < B i t := by
  have hρc : ∀ i, ContinuousOn (ρ i) (Icc 0 T) :=
    fun i t ht => (hρ i t ht).continuousAt.continuousWithinAt
  have hρT : ∀ j, HasDerivAt (ρ j) (ρ' j T) T := fun j => hρ j T ⟨hT.le, le_rfl⟩
  -- strictness on a left neighbourhood of T
  have hevT : ∀ᶠ τ in 𝓝[<] T, ∀ i, Act ρ i τ → Q i τ < B i τ := by
    have h1 := inc_eventually hρT
    rw [Filter.eventually_all]
    intro i
    by_cases hinc : Inc ρ ρ' i T
    · have ht : Tendsto (fun τ => Q i τ - B i τ) (𝓝[<] T) (𝓝 (Q i T - B i T)) :=
        (sb_tendsto_left (hQ i) ⟨hT, le_rfl⟩).sub (sb_tendsto_left (hB i) ⟨hT, le_rfl⟩)
      have h2 := ht.eventually (gt_mem_nhds (sub_neg.mpr (hend i hinc)))
      filter_upwards [h2] with τ hτ _
      linarith
    · filter_upwards [h1] with τ hτ hact
      exact absurd (hτ i hact) hinc
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hevT
  have hl' : l < T := hl
  set L := max l 0 with hL
  have hLT : L < T := max_lt hl' hT
  have hnear : ∀ τ ∈ Ioo L T, ∀ i, Act ρ i τ → Q i τ < B i τ := fun τ hτ =>
    hlsub ⟨lt_of_le_of_lt (le_max_left _ _) hτ.1, hτ.2⟩
  set A : Set ℝ := {t | t ∈ Icc 0 T ∧ ∃ i, Act ρ i t ∧ B i t - Q i t ≤ 0} with hA
  have hAc : IsClosed A :=
    sb_isClosed_act (u := fun i t => B i t - Q i t) hρc (fun i => (hB i).sub (hQ i))
  set K : Set ℝ := A ∩ Icc 0 L with hK
  have hKc : IsClosed K := hAc.inter isClosed_Icc
  have hKcomp : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKc (fun t ht => ht.1.1)
  have hKne : K.Nonempty := by
    obtain ⟨t, ht, i, hi, hlt⟩ := hex
    have htL : t ≤ L := by
      by_contra hh
      push Not at hh
      have := hnear t ⟨hh, ht.2⟩ i (sb_act_of_out hi)
      linarith
    exact ⟨t, ⟨⟨⟨ht.1, ht.2.le⟩, i, sb_act_of_out hi, by linarith⟩, ht.1, htL⟩⟩
  have hsK : sSup K ∈ K := hKcomp.sSup_mem hKne
  have hsle : ∀ t ∈ K, t ≤ sSup K := fun t ht => le_csSup hKcomp.bddAbove ht
  set s := sSup K with hs
  obtain ⟨⟨hsI, k, hkact, hk⟩, hs0, hsL⟩ := hsK
  have hsT : s < T := lt_of_le_of_lt hsL hLT
  have hsIco : s ∈ Ico 0 T := ⟨hs0, hsT⟩
  have hρs : ∀ j, HasDerivAt (ρ j) (ρ' j s) s := fun j => hρ j s hsI
  have hafter : ∀ t ∈ Ioo s T, ∀ i, Act ρ i t → Q i t < B i t := by
    intro t ht i hi
    by_contra hneg
    push Not at hneg
    by_cases htL : t ≤ L
    · have hmem : t ∈ K := ⟨⟨⟨(hs0.trans ht.1.le), ht.2.le⟩, i, hi, by linarith⟩,
        hs0.trans ht.1.le, htL⟩
      have := hsle t hmem
      linarith [ht.1]
    · push Not at htL
      have := hnear t ⟨htL, ht.2⟩ i hi
      linarith
  have hlim : ∀ j, (∃ᶠ τ in 𝓝[>] s, Act ρ j τ) → Q j s ≤ B j s := by
    intro j hj
    have ht : Tendsto (fun τ => Q j τ - B j τ) (𝓝[>] s) (𝓝 (Q j s - B j s)) :=
      (sb_tendsto_right (hQ j) hsIco).sub (sb_tendsto_right (hB j) hsIco)
    have := sb_nonpos_of_frequently ht
      ((hj.and_eventually (Ioo_mem_nhdsGT hsT)).mono fun τ ⟨h1, h2⟩ => by
        have := hafter τ h2 j h1
        linarith)
    linarith
  have hle : ∀ i, Out ρ ρ' i s → Q i s ≤ B i s := by
    intro i hi
    have hact : Act ρ i s := sb_act_of_out hi
    by_cases hf : ∃ᶠ τ in 𝓝[>] s, Act ρ i τ
    · exact hlim i hf
    · obtain ⟨heq, hle', hev⟩ := sb_right_dichotomy i hρs hact hf
      have h1 := htie s hsI (!i) (by rw [Bool.not_not]; exact heq.symm)
        (by rw [Bool.not_not]; exact hle')
      rw [Bool.not_not] at h1
      have h2 := hlim (!i) hev.frequently
      have h3 := hBtie s hsI i heq
      linarith
  refine ⟨s, hsIco, ?_, hafter⟩
  intro i hi
  apply le_antisymm (hle i hi)
  rcases sb_bool k i with hki | hki
  · subst hki
    linarith
  · subst hki
    rcases hi with hlt | ⟨heq, hle'⟩
    · exfalso
      unfold Act at hkact
      rw [Bool.not_not] at hkact
      linarith
    · have h1 := htie s hsI _ heq hle'
      have h3 := hBtie s hsI _ heq
      linarith

end ACS4.Short
