import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest

/-! Pure real analysis (crossing test, zero counting). -/

noncomputable section
open Filter Topology Set
namespace ACS4.Two

/-- Monotone from a nonnegative derivative on a closed interval. -/
private theorem mono_of_hd {a b : ℝ} {g g' : ℝ → ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Icc a b, 0 ≤ g' t) : MonotoneOn g (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact h t (Ioo_subset_Icc_self ht)

/-- Antitone from a nonpositive derivative on a closed interval. -/
private theorem anti_of_hd {a b : ℝ} {g g' : ℝ → ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Icc a b, g' t ≤ 0) : AntitoneOn g (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact h t (Ioo_subset_Icc_self ht)

/-- Strictly monotone from a positive derivative on the interior. -/
private theorem strictMono_of_hd {a b : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Ioo a b, 0 < g' t) : StrictMonoOn g (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact h t ht

/-- A function positive on the left of `T` and continuous at `T` is nonnegative at `T`. -/
private theorem nonneg_of_pos_left {f : ℝ → ℝ} {a T : ℝ} (haT : a < T) (hc : ContinuousAt f T)
    (h : ∀ t ∈ Ioo a T, 0 < f t) : 0 ≤ f T := by
  have ht : Tendsto f (𝓝[<] T) (𝓝 (f T)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsLT haT) fun t htt => (h t htt).le)

/-- The contradiction at the heart of `cross_test`: `f > 0` on all of `[0,T)` is impossible. -/
private theorem cross_aux {f h W D Wl Pw : ℝ → ℝ} {τ T Dlow : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hh0 : h 0 = 0) (hDlow : 0 < Dlow)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (-(W t * h t)) t)
    (hh : ∀ t ∈ Icc 0 T, HasDerivAt h (D t * f t) t)
    (hW : ∀ t ∈ Icc 0 T, 0 < W t) (hD : ∀ t ∈ Icc 0 T, 0 < D t)
    (hDl : ∀ t ∈ Icc 0 τ, Dlow ≤ D t)
    (hWl : ∀ t ∈ Icc τ T, 0 ≤ Wl t ∧ Wl t ≤ W t)
    (hP : ∀ t ∈ Icc τ T, HasDerivAt Pw (Wl t) t)
    (hprod : 1 < Dlow * τ * (Pw T - Pw τ))
    (hpos : ∀ t ∈ Ico 0 T, 0 < f t) : False := by
  have hT0 : 0 < T := hτ.trans hτT
  have hfT : 0 ≤ f T := nonneg_of_pos_left hT0 (hf T ⟨hT0.le, le_rfl⟩).continuousAt
    (fun t ht => hpos t ⟨ht.1.le, ht.2⟩)
  have hfnn : ∀ t ∈ Icc 0 T, 0 ≤ f t := by
    intro t ht
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h']; exact hfT
    · exact (hpos t ⟨ht.1, h'⟩).le
  have hhmono : MonotoneOn h (Icc 0 T) :=
    mono_of_hd hh (fun t ht => mul_nonneg (hD t ht).le (hfnn t ht))
  have hhnn : ∀ t ∈ Icc 0 T, 0 ≤ h t := fun t ht => by
    have := hhmono ⟨le_rfl, hT0.le⟩ ht ht.1
    rwa [hh0] at this
  have hfanti : AntitoneOn f (Icc 0 T) := by
    apply anti_of_hd hf
    intro t ht
    have := mul_nonneg (hW t ht).le (hhnn t ht)
    linarith
  have hfτ : 0 < f τ := hpos τ ⟨hτ.le, hτT⟩
  have hτI : τ ∈ Icc 0 T := ⟨hτ.le, hτT.le⟩
  -- φ(t) = h t - f τ * Dlow * t is monotone on [0, τ]
  have hφ : MonotoneOn (fun t => h t - f τ * Dlow * t) (Icc 0 τ) := by
    apply mono_of_hd (g' := fun t => D t * f t - f τ * Dlow)
    · intro t ht
      exact ((hh t ⟨ht.1, ht.2.trans hτT.le⟩).sub
        ((hasDerivAt_id' t).const_mul (f τ * Dlow))).congr_deriv (by ring)
    · intro t ht
      have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hτT.le⟩
      have h1 : f τ ≤ f t := hfanti htT hτI ht.2
      have h2 : Dlow ≤ D t := hDl t ht
      have h3 : Dlow * f τ ≤ D t * f t :=
        mul_le_mul h2 h1 hfτ.le (hD t htT).le
      nlinarith
  have hhτ : f τ * Dlow * τ ≤ h τ := by
    have := hφ ⟨le_rfl, hτ.le⟩ ⟨hτ.le, le_rfl⟩ hτ.le
    simp only [hh0, mul_zero, sub_zero] at this
    linarith
  -- ψ(t) = f t + h τ * Pw t is antitone on [τ, T]
  have hψ : AntitoneOn (fun t => f t + h τ * Pw t) (Icc τ T) := by
    apply anti_of_hd (g' := fun t => -(W t * h t) + h τ * Wl t)
    · intro t ht
      exact (hf t ⟨hτ.le.trans ht.1, ht.2⟩).add ((hP t ht).const_mul (h τ))
    · intro t ht
      have htT : t ∈ Icc 0 T := ⟨hτ.le.trans ht.1, ht.2⟩
      have h1 : h τ ≤ h t := hhmono hτI htT ht.1
      have hh0' : 0 ≤ h τ := hhnn τ hτI
      obtain ⟨hl0, hlW⟩ := hWl t ht
      have h2 : Wl t * h t ≤ W t * h t := mul_le_mul_of_nonneg_right hlW (hhnn t htT)
      have h3 : Wl t * h τ ≤ Wl t * h t := mul_le_mul_of_nonneg_left h1 hl0
      nlinarith
  have hψT := hψ ⟨le_rfl, hτT.le⟩ ⟨hτT.le, le_rfl⟩ hτT.le
  simp only at hψT
  have hΔ : 0 < Pw T - Pw τ := by
    by_contra hcon
    have hcon' : Pw T - Pw τ ≤ 0 := not_lt.mp hcon
    have : Dlow * τ * (Pw T - Pw τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon'
    linarith
  have h1 : f τ * Dlow * τ * (Pw T - Pw τ) ≤ h τ * (Pw T - Pw τ) :=
    mul_le_mul_of_nonneg_right hhτ hΔ.le
  have h2 : f τ < f τ * (Dlow * τ * (Pw T - Pw τ)) := by
    have := mul_lt_mul_of_pos_left hprod hfτ
    linarith
  nlinarith

/-- Lemma 5.3, with the two integrals replaced by a constant lower
bound `Dlow` of `D` on `[0,τ]` and a primitive `Pw` of a minorant `Wl ≤ W` on `[τ,T]`. -/
theorem cross_test {f h W D Wl Pw : ℝ → ℝ} {τ T Dlow : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hf0 : 0 < f 0) (hh0 : h 0 = 0) (hDlow : 0 < Dlow)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (-(W t * h t)) t)
    (hh : ∀ t ∈ Icc 0 T, HasDerivAt h (D t * f t) t)
    (hW : ∀ t ∈ Icc 0 T, 0 < W t) (hD : ∀ t ∈ Icc 0 T, 0 < D t)
    (hDl : ∀ t ∈ Icc 0 τ, Dlow ≤ D t)
    (hWl : ∀ t ∈ Icc τ T, 0 ≤ Wl t ∧ Wl t ≤ W t)
    (hP : ∀ t ∈ Icc τ T, HasDerivAt Pw (Wl t) t)
    (hprod : 1 < Dlow * τ * (Pw T - Pw τ)) :
    ∃ σ ∈ Ioo 0 T, f σ = 0 ∧ (∀ t ∈ Ico 0 σ, 0 < f t) ∧ 0 < h σ := by
  have hT0 : 0 < T := hτ.trans hτT
  have hfc : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  set S : Set ℝ := {t ∈ Icc 0 T | f t ≤ 0} with hS
  have hSclosed : IsClosed S :=
    hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    refine cross_aux hτ hτT hh0 hDlow hf hh hW hD hDl hWl hP hprod (fun t ht => ?_)
    by_contra hle
    have : t ∈ S := ⟨⟨ht.1, ht.2.le⟩, not_lt.mp hle⟩
    rw [hne] at this
    exact this
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set σ := sInf S with hσ
  have hσS : σ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hσI : σ ∈ Icc 0 T := hσS.1
  have hfσ : f σ ≤ 0 := hσS.2
  have hlt : ∀ t ∈ Ico 0 σ, 0 < f t := by
    intro t ht
    by_contra hle
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hσI.2⟩, not_lt.mp hle⟩
    exact absurd (csInf_le hSbdd htS) (not_le.mpr ht.2)
  have hσ0 : 0 < σ := by
    rcases hσI.1.eq_or_lt with h' | h'
    · exfalso; rw [← h'] at hfσ; linarith
    · exact h'
  have hσT : σ < T := by
    rcases hσI.2.eq_or_lt with h' | h'
    · exfalso
      refine cross_aux hτ hτT hh0 hDlow hf hh hW hD hDl hWl hP hprod (fun t ht => hlt t ?_)
      rw [h']; exact ht
    · exact h'
  have hfσ0 : f σ = 0 := by
    have := nonneg_of_pos_left hσ0 (hf σ hσI).continuousAt (fun t ht => hlt t ⟨ht.1.le, ht.2⟩)
    linarith
  refine ⟨σ, ⟨hσ0, hσT⟩, hfσ0, hlt, ?_⟩
  have hmono : StrictMonoOn h (Icc 0 σ) := by
    apply strictMono_of_hd (g' := fun t => D t * f t)
    · intro t ht; exact hh t ⟨ht.1, ht.2.trans hσT.le⟩
    · intro t ht
      exact mul_pos (hD t ⟨ht.1.le, ht.2.le.trans hσT.le⟩) (hlt t ⟨ht.1.le, ht.2⟩)
  have := hmono ⟨le_rfl, hσ0.le⟩ ⟨hσ0.le, le_rfl⟩ hσ0
  rwa [hh0] at this

/-- A function with positive derivative that changes sign from negative to positive has
exactly one zero. -/
theorem unique_zero_pos {α β : ℝ} (hαβ : α < β) {A B : ℝ → ℝ}
    (hd : ∀ t ∈ Icc α β, HasDerivAt A (B t) t) (hB : ∀ t ∈ Icc α β, 0 < B t)
    (h1 : A α < 0) (h2 : 0 < A β) :
    ∃ t ∈ Ioo α β, A t = 0 ∧ ∀ s ∈ Icc α β, A s = 0 → s = t := by
  have hc : ContinuousOn A (Icc α β) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn A (Icc α β) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc α β) hc
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
    exact hB x (Ioo_subset_Icc_self hx)
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hαβ.le hc (show (0:ℝ) ∈ Icc (A α) (A β) from
    ⟨h1.le, h2.le⟩)
  have htα : t ≠ α := by rintro rfl; linarith
  have htβ : t ≠ β := by rintro rfl; linarith
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm htα), lt_of_le_of_ne ht.2 htβ⟩, hzero, ?_⟩
  intro s hs hs0
  exact hmono.injOn hs ht (hs0.trans hzero.symm)

/-- A function with negative derivative that changes sign from positive to negative has
exactly one zero. -/
theorem unique_zero_neg {α β : ℝ} (hαβ : α < β) {A B : ℝ → ℝ}
    (hd : ∀ t ∈ Icc α β, HasDerivAt A (B t) t) (hB : ∀ t ∈ Icc α β, B t < 0)
    (h1 : 0 < A α) (h2 : A β < 0) :
    ∃ t ∈ Ioo α β, A t = 0 ∧ ∀ s ∈ Icc α β, A s = 0 → s = t := by
  obtain ⟨t, ht, h0, hu⟩ := unique_zero_pos hαβ (A := fun t => -A t) (B := fun t => -B t)
    (fun t ht => (hd t ht).neg) (fun t ht => by simpa using hB t ht) (by simpa using h1)
    (by simpa using h2)
  exact ⟨t, ht, by simpa using h0, fun s hs h => hu s hs (by simpa using h)⟩

/-- Exactly two simple zeros: decreasing through zero on `[a₁,b₁]`, negative on the gap,
increasing through zero on `[a₂,b₂]` (end of Section 5.5). -/
theorem two_zeros {f f' : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₁₂ : b₁ < a₂) (h₂ : a₂ < b₂)
    (hd : ∀ t ∈ Icc a₁ b₂, HasDerivAt f (f' t) t)
    (hneg : ∀ t ∈ Icc a₁ b₁, f' t < 0) (hpos : ∀ t ∈ Icc a₂ b₂, 0 < f' t)
    (hfa : 0 < f a₁) (hgap : ∀ t ∈ Icc b₁ a₂, f t < 0) (hfb : 0 < f b₂) :
    ∃ t₁ t₂, a₁ < t₁ ∧ t₁ < b₁ ∧ a₂ < t₂ ∧ t₂ < b₂ ∧
      (∀ t ∈ Icc a₁ b₂, f t = 0 ↔ t = t₁ ∨ t = t₂) ∧ f' t₁ < 0 ∧ 0 < f' t₂ := by
  have hb₁ : f b₁ < 0 := hgap b₁ ⟨le_rfl, h₁₂.le⟩
  have ha₂ : f a₂ < 0 := hgap a₂ ⟨h₁₂.le, le_rfl⟩
  obtain ⟨t₁, ht₁, hz₁, hu₁⟩ := unique_zero_neg h₁
    (fun t ht => hd t ⟨ht.1, ht.2.trans (h₁₂.le.trans h₂.le)⟩) hneg hfa hb₁
  obtain ⟨t₂, ht₂, hz₂, hu₂⟩ := unique_zero_pos h₂
    (fun t ht => hd t ⟨(h₁.le.trans h₁₂.le).trans ht.1, ht.2⟩) hpos ha₂ hfb
  refine ⟨t₁, t₂, ht₁.1, ht₁.2, ht₂.1, ht₂.2, ?_, hneg t₁ (Ioo_subset_Icc_self ht₁),
    hpos t₂ (Ioo_subset_Icc_self ht₂)⟩
  intro t ht
  constructor
  · intro h0
    by_cases hc1 : t ≤ b₁
    · exact Or.inl (hu₁ t ⟨ht.1, hc1⟩ h0)
    · by_cases hc2 : t < a₂
      · exfalso
        have := hgap t ⟨(not_le.mp hc1).le, hc2.le⟩
        linarith
      · exact Or.inr (hu₂ t ⟨not_lt.mp hc2, ht.2⟩ h0)
  · rintro (rfl | rfl)
    · exact hz₁
    · exact hz₂

/-- After a simple zero with negative slope the function is negative on a right interval
(from `eventually_nhdsWithin_sign_eq_of_deriv_neg`, Mathlib DerivativeTest). -/
theorem neg_right_of_simple_zero {f : ℝ → ℝ} {σ d T : ℝ} (hσT : σ < T)
    (hd : HasDerivAt f d σ) (hneg : d < 0) (h0 : f σ = 0) :
    ∃ b ∈ Ioc σ T, ∀ t ∈ Ioc σ b, f t < 0 := by
  have hev := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := f) (x₀ := σ)
    (by rw [hd.deriv]; exact hneg) h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min T (σ + ε/2), ⟨lt_min hσT (by linarith), min_le_left _ _⟩, ?_⟩
  intro t ht
  have h1 : t ≤ σ + ε/2 := ht.2.trans (min_le_right _ _)
  have h2 : dist t σ < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1]
  have h3 : σ - t < 0 := by linarith [ht.1]
  have := hball h2
  rw [sign_neg h3] at this
  exact sign_eq_neg_one_iff.mp this

end ACS4.Two
