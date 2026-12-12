import ACS4.P2Field
import ACS4.P2Euler
import ACS4.P2Sturm
import ACS4.GenericOdd
import ACS4.GenericContinuation

/-!
# Universal `P₂`, same-letter case

For every positive mass triple and every body `i`, the raw word `![i, i]` is realizable: a
homothetic Euler collapse–ejection with `i` in the middle, a Sturm transverse variation with two
consecutive simple zeros, and the odd divided response of the area and its derivative give an
exactly zero-angular-momentum negative-energy orbit with exactly two area zeros, both
transversal, with body `i` in the middle.
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-! ### Real analysis: a transversal zero of a perturbation -/

theorem same_unique_zero_pos {α β : ℝ} (hαβ : α < β) {A B : ℝ → ℝ}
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

theorem same_unique_zero_neg {α β : ℝ} (hαβ : α < β) {A B : ℝ → ℝ}
    (hd : ∀ t ∈ Icc α β, HasDerivAt A (B t) t) (hB : ∀ t ∈ Icc α β, B t < 0)
    (h1 : 0 < A α) (h2 : A β < 0) :
    ∃ t ∈ Ioo α β, A t = 0 ∧ ∀ s ∈ Icc α β, A s = 0 → s = t := by
  obtain ⟨t, ht, h0, hu⟩ := same_unique_zero_pos hαβ (A := fun t => -A t) (B := fun t => -B t)
    (fun t ht => (hd t ht).neg) (fun t ht => by simpa using hB t ht) (by simpa using h1)
    (by simpa using h2)
  exact ⟨t, ht, by simpa using h0, fun s hs h => hu s hs (by simpa using h)⟩

theorem same_local_zero {α β a : ℝ} (hαβ : α < β) (haI : a ∈ Icc α β)
    {g g' A B : ℝ → ℝ} {ε m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (_hm₂ : 0 < m₂)
    (hε₁ : ε ≤ m₁) (hε₂ : ε ≤ m₂)
    (hg : ∀ t ∈ Icc α β, HasDerivAt g (g' t) t) (hga : g a = 0)
    (hsign : (∀ t ∈ Icc α β, m₁ < g' t) ∨ (∀ t ∈ Icc α β, g' t < -m₁))
    (hgα : m₂ ≤ |g α|) (hgβ : m₂ ≤ |g β|)
    (hd : ∀ t ∈ Icc α β, HasDerivAt A (B t) t)
    (hA : ∀ t ∈ Icc α β, |A t - g t| < ε) (hB : ∀ t ∈ Icc α β, |B t - g' t| < ε) :
    ∃ t ∈ Ioo α β, A t = 0 ∧ B t ≠ 0 ∧ ∀ s ∈ Icc α β, A s = 0 → s = t := by
  have hαI : α ∈ Icc α β := ⟨le_rfl, hαβ.le⟩
  have hβI : β ∈ Icc α β := ⟨hαβ.le, le_rfl⟩
  have hgc : ContinuousOn g (Icc α β) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  rcases hsign with hp | hn
  · have hmono : StrictMonoOn g (Icc α β) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc α β) hgc
      intro x hx
      rw [interior_Icc] at hx
      rw [(hg x (Ioo_subset_Icc_self hx)).deriv]
      exact hm₁.trans (hp x (Ioo_subset_Icc_self hx))
    have hgα0 : g α ≤ 0 := by rw [← hga]; exact hmono.monotoneOn hαI haI haI.1
    have hgβ0 : 0 ≤ g β := by rw [← hga]; exact hmono.monotoneOn haI hβI haI.2
    have h1 : g α ≤ -m₂ := by
      rw [abs_of_nonpos hgα0] at hgα; linarith
    have h2 : m₂ ≤ g β := by
      rw [abs_of_nonneg hgβ0] at hgβ; linarith
    have hAα := (abs_lt.1 (hA α hαI)).2
    have hAβ := (abs_lt.1 (hA β hβI)).1
    obtain ⟨t, ht, h0, hu⟩ := same_unique_zero_pos hαβ hd (fun t htI => by
      have := (abs_lt.1 (hB t htI)).1
      have := hp t htI
      linarith) (by linarith) (by linarith)
    refine ⟨t, ht, h0, ?_, hu⟩
    have := (abs_lt.1 (hB t (Ioo_subset_Icc_self ht))).1
    have := hp t (Ioo_subset_Icc_self ht)
    intro h; linarith
  · have hmono : StrictAntiOn g (Icc α β) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc α β) hgc
      intro x hx
      rw [interior_Icc] at hx
      rw [(hg x (Ioo_subset_Icc_self hx)).deriv]
      have := hn x (Ioo_subset_Icc_self hx)
      linarith
    have hgα0 : 0 ≤ g α := by rw [← hga]; exact hmono.antitoneOn hαI haI haI.1
    have hgβ0 : g β ≤ 0 := by rw [← hga]; exact hmono.antitoneOn haI hβI haI.2
    have h1 : m₂ ≤ g α := by
      rw [abs_of_nonneg hgα0] at hgα; linarith
    have h2 : g β ≤ -m₂ := by
      rw [abs_of_nonpos hgβ0] at hgβ; linarith
    have hAα := (abs_lt.1 (hA α hαI)).1
    have hAβ := (abs_lt.1 (hA β hβI)).2
    obtain ⟨t, ht, h0, hu⟩ := same_unique_zero_neg hαβ hd (fun t htI => by
      have := (abs_lt.1 (hB t htI)).2
      have := hn t htI
      linarith) (by linarith) (by linarith)
    refine ⟨t, ht, h0, ?_, hu⟩
    have := (abs_lt.1 (hB t (Ioo_subset_Icc_self ht))).2
    have := hn t (Ioo_subset_Icc_self ht)
    intro h; linarith

/-- Near a continuous function with exactly two simple zeros (and an `ε`-close derivative), a
`C¹` function has exactly two zeros, both transversal. -/
theorem same_zero_structure {lo hi a b : ℝ} {g g' : ℝ → ℝ} (hloa : lo < a) (hab : a < b)
    (hbhi : b < hi) (hg : ∀ t ∈ Icc lo hi, HasDerivAt g (g' t) t)
    (hg'c : ContinuousOn g' (Icc lo hi))
    (hz : ∀ t ∈ Icc lo hi, g t = 0 ↔ (t = a ∨ t = b)) (ha : g' a ≠ 0) (hb : g' b ≠ 0) :
    ∃ ε > 0, ∀ A B : ℝ → ℝ, (∀ t ∈ Icc lo hi, HasDerivAt A (B t) t) →
      (∀ t ∈ Icc lo hi, |A t - g t| < ε ∧ |B t - g' t| < ε) →
      ∃ ta tb, lo < ta ∧ ta < tb ∧ tb < hi ∧
        (∀ t ∈ Icc lo hi, A t = 0 ↔ (t = ta ∨ t = tb)) ∧ B ta ≠ 0 ∧ B tb ≠ 0 := by
  have haI : a ∈ Icc lo hi := ⟨hloa.le, by linarith⟩
  have hbI : b ∈ Icc lo hi := ⟨by linarith, hbhi.le⟩
  have hgc : ContinuousOn g (Icc lo hi) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hca : ContinuousAt g' a := hg'c.continuousAt (Icc_mem_nhds hloa (by linarith))
  have hcb : ContinuousAt g' b := hg'c.continuousAt (Icc_mem_nhds (by linarith) hbhi)
  have pa : 0 < |g' a| / 2 := by have := abs_pos.2 ha; positivity
  have pb : 0 < |g' b| / 2 := by have := abs_pos.2 hb; positivity
  obtain ⟨ra, hra, hra'⟩ := Metric.continuousAt_iff.1 hca _ pa
  obtain ⟨rb, hrb, hrb'⟩ := Metric.continuousAt_iff.1 hcb _ pb
  set ρ0 : ℝ := min (min ra rb) (min ((b - a) / 3) (min ((a - lo) / 2) ((hi - b) / 2))) with hρ0
  have hρ0pos : 0 < ρ0 := by
    simp only [hρ0, lt_min_iff]
    refine ⟨⟨hra, hrb⟩, by linarith, by linarith, by linarith⟩
  set r : ℝ := ρ0 / 2 with hr
  have hrpos : 0 < r := by positivity
  have hrlt : r < ρ0 := by linarith
  have hr1 : r < ra := lt_of_lt_of_le hrlt ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r < rb := lt_of_lt_of_le hrlt ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r < (b - a) / 3 := lt_of_lt_of_le hrlt ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r < (a - lo) / 2 :=
    lt_of_lt_of_le hrlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr5 : r < (hi - b) / 2 :=
    lt_of_lt_of_le hrlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the compact complement
  set K : Set ℝ := Icc lo hi \ (Ioo (a - r) (a + r) ∪ Ioo (b - r) (b + r)) with hK
  have hKc : IsCompact K := isCompact_Icc.diff (isOpen_Ioo.union isOpen_Ioo)
  have hloK : lo ∈ K := by
    refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
    rintro (h | h) <;> simp only [mem_Ioo] at h <;> linarith [h.1]
  have hKz : ∀ t ∈ K, g t ≠ 0 := by
    intro t ht h0
    rcases (hz t ht.1).1 h0 with rfl | rfl
    · exact ht.2 (Or.inl ⟨by linarith, by linarith⟩)
    · exact ht.2 (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨t₀, ht₀, hmin⟩ := hKc.exists_isMinOn ⟨lo, hloK⟩
    ((continuous_abs.comp_continuousOn (hgc.mono (fun t ht => ht.1))) : ContinuousOn (fun t => |g t|) K)
  set m₂ : ℝ := |g t₀|
  have hm₂pos : 0 < m₂ := abs_pos.2 (hKz t₀ ht₀)
  have hm₂le : ∀ t ∈ K, m₂ ≤ |g t| := fun t ht => hmin ht
  set m₁a : ℝ := |g' a| / 2 with hm₁a
  set m₁b : ℝ := |g' b| / 2 with hm₁b
  refine ⟨min (min m₁a m₁b) m₂, lt_min (lt_min pa pb) hm₂pos, ?_⟩
  intro A B hd hAB
  set ε : ℝ := min (min m₁a m₁b) m₂ with hε
  have hε1 : ε ≤ m₁a := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ m₁b := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ m₂ := min_le_right _ _
  -- membership facts
  have hIa : Icc (a - r) (a + r) ⊆ Icc lo hi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIb : Icc (b - r) (b + r) ⊆ Icc lo hi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hamr : a - r ∈ K := ⟨hIa ⟨le_rfl, by linarith⟩, by
    rintro (h | h) <;> simp only [mem_Ioo] at h <;> linarith [h.1]⟩
  have hapr : a + r ∈ K := ⟨hIa ⟨by linarith, le_rfl⟩, by
    rintro (h | h) <;> simp only [mem_Ioo] at h <;> linarith [h.1, h.2]⟩
  have hbmr : b - r ∈ K := ⟨hIb ⟨le_rfl, by linarith⟩, by
    rintro (h | h) <;> simp only [mem_Ioo] at h <;> linarith [h.1, h.2]⟩
  have hbpr : b + r ∈ K := ⟨hIb ⟨by linarith, le_rfl⟩, by
    rintro (h | h) <;> simp only [mem_Ioo] at h <;> linarith [h.1, h.2]⟩
  -- the zero near a
  have hsa : (∀ t ∈ Icc (a - r) (a + r), m₁a < g' t) ∨ (∀ t ∈ Icc (a - r) (a + r), g' t < -m₁a) := by
    rcases lt_or_gt_of_ne ha with h | h
    · right
      intro t ht
      have := hra' (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [Real.dist_eq, abs_lt] at this
      rw [hm₁a, abs_of_neg h] at *
      linarith [this.1, this.2]
    · left
      intro t ht
      have := hra' (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [Real.dist_eq, abs_lt] at this
      rw [hm₁a, abs_of_pos h] at *
      linarith [this.1, this.2]
  have hsb : (∀ t ∈ Icc (b - r) (b + r), m₁b < g' t) ∨ (∀ t ∈ Icc (b - r) (b + r), g' t < -m₁b) := by
    rcases lt_or_gt_of_ne hb with h | h
    · right
      intro t ht
      have := hrb' (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [Real.dist_eq, abs_lt] at this
      rw [hm₁b, abs_of_neg h] at *
      linarith [this.1, this.2]
    · left
      intro t ht
      have := hrb' (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [Real.dist_eq, abs_lt] at this
      rw [hm₁b, abs_of_pos h] at *
      linarith [this.1, this.2]
  obtain ⟨ta, hta, hta0, htaB, htau⟩ := same_local_zero (α := a - r) (β := a + r) (a := a)
    (by linarith) ⟨by linarith, by linarith⟩ (g := g) (g' := g') (A := A) (B := B) (ε := ε)
    (m₁ := m₁a) (m₂ := m₂) pa hm₂pos hε1 hε3 (fun t ht => hg t (hIa ht))
    (((hz a haI).2 (Or.inl rfl))) hsa (hm₂le _ hamr) (hm₂le _ hapr)
    (fun t ht => hd t (hIa ht)) (fun t ht => (hAB t (hIa ht)).1) (fun t ht => (hAB t (hIa ht)).2)
  obtain ⟨tb, htb, htb0, htbB, htbu⟩ := same_local_zero (α := b - r) (β := b + r) (a := b)
    (by linarith) ⟨by linarith, by linarith⟩ (g := g) (g' := g') (A := A) (B := B) (ε := ε)
    (m₁ := m₁b) (m₂ := m₂) pb hm₂pos hε2 hε3 (fun t ht => hg t (hIb ht))
    (((hz b hbI).2 (Or.inr rfl))) hsb (hm₂le _ hbmr) (hm₂le _ hbpr)
    (fun t ht => hd t (hIb ht)) (fun t ht => (hAB t (hIb ht)).1) (fun t ht => (hAB t (hIb ht)).2)
  refine ⟨ta, tb, by linarith [hta.1], by linarith [hta.2, htb.1], by linarith [htb.2], ?_, htaB,
    htbB⟩
  intro t ht
  constructor
  · intro h0
    by_cases h1 : t ∈ Icc (a - r) (a + r)
    · exact Or.inl (htau t h1 h0)
    · by_cases h2 : t ∈ Icc (b - r) (b + r)
      · exact Or.inr (htbu t h2 h0)
      · exfalso
        have htK : t ∈ K := by
          refine ⟨ht, ?_⟩
          rintro (h | h)
          · exact h1 ⟨h.1.le, h.2.le⟩
          · exact h2 ⟨h.1.le, h.2.le⟩
        have h3 := (hAB t ht).1
        rw [h0, zero_sub, abs_neg] at h3
        have := hm₂le t htK
        linarith
  · rintro (rfl | rfl)
    · exact hta0
    · exact htb0


/-! ### Shifted versions of the generic continuation and odd-response theorems -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem same_odd_shifted (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 2 F z) (R : E →L[ℝ] E)
    (hRnorm : ∀ z, ‖R z‖ = ‖z‖) (hFR : ∀ z ∈ U, F (R z) = R (F z))
    (γ v : ℝ → E) {lo hi η ε : ℝ} (hlohi : lo < hi) (hη : 0 < η) (hε : 0 < ε)
    (hγ : ∀ t ∈ Ioo (lo - η) (hi + η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U)
    (hRγ : ∀ t ∈ Icc lo hi, R (γ t) = γ t)
    (hv : ContinuousOn v (Icc lo hi))
    (dv : ∀ t ∈ Ico lo hi, HasDerivAt v ((fderiv ℝ F (γ t)) (v t)) t)
    (φ : E → ℝ) {O : Set E} (hO : IsOpen O) (hφ : ∀ z ∈ O, ContDiffAt ℝ 1 φ z)
    (hodd : ∀ z ∈ O, φ (R z) = -φ z) (hmem : ∀ t ∈ Icc lo hi, γ t ∈ O) :
    ∃ κ > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ Metric.ball (γ lo) δ, R x ∈ Metric.ball (γ lo) δ →
      ∀ p : ℝ, p ≠ 0 → ‖(2 * p)⁻¹ • (x - R x) - v lo‖ ≤ κ → ∀ ζ : ℝ → E,
      (∀ t ∈ Icc lo hi, HasDerivAt ζ (F (ζ t)) t) → ζ lo = x →
      ∀ t ∈ Icc lo hi, |φ (ζ t) / p - (fderiv ℝ φ (γ t)) (v t)| < ε := by
  have hT : 0 < hi - lo := by linarith
  have hsh : ∀ t ∈ Icc (0:ℝ) (hi - lo), t + lo ∈ Icc lo hi := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨κ, hκ, δ, hδ, h⟩ := Generic.odd_divided_approximation F U hU hF R hRnorm hFR
    (fun t => γ (t + lo)) (fun t => v (t + lo)) (T := hi - lo) (η := η) (ε := ε) hT hη hε
    (fun t ht => by
      have h1 := hγ (t + lo) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨h1.1.comp_add_const t lo, h1.2⟩)
    (fun t ht => hRγ (t + lo) (hsh t ht))
    (hv.comp (continuous_id.add continuous_const).continuousOn hsh)
    (fun t ht => (dv (t + lo) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_add_const t lo)
    φ hO hφ hodd (fun t ht => hmem (t + lo) (hsh t ht))
  simp only [zero_add] at h
  refine ⟨κ, hκ, δ, hδ, ?_⟩
  intro x hx hRx p hp hk ζ hζ hζ0 t ht
  have := h x hx hRx p hp hk (fun s => ζ (s + lo))
    (fun s hs => (hζ (s + lo) (hsh s hs)).comp_add_const s lo) (by simpa using hζ0) (t - lo)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using this

theorem same_cont_shifted (F : E → E) (U : Set E) (hU : IsOpen U)
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) (γ : ℝ → E) {lo hi η : ℝ} (hlohi : lo < hi)
    (hη : 0 < η)
    (hγ : ∀ t ∈ Ioo (lo - η) (hi + η), HasDerivAt γ (F (γ t)) t ∧ γ t ∈ U) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∃ ε > (0:ℝ), ∃ Ξ : E → ℝ → E, ∀ z ∈ Metric.ball (γ lo) δ, Ξ z lo = z ∧
      ∀ t ∈ Ioo (lo - ε) (hi + ε), Ξ z t ∈ U ∧ HasDerivAt (Ξ z) (F (Ξ z t)) t ∧
        (t ∈ Icc lo hi → dist (Ξ z t) (γ t) < ρ) := by
  have hT : 0 < hi - lo := by linarith
  have hγ' : ∀ t ∈ Ioo (-η) (hi - lo + η), HasDerivAt (fun t => γ (t + lo)) (F (γ (t + lo))) t ∧
      γ (t + lo) ∈ U := fun t ht => by
    have h1 := hγ (t + lo) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h1.1.comp_add_const t lo, h1.2⟩
  obtain ⟨δ₁, hδ₁, ε, hε, Ξ, hsol, -⟩ := Generic.reference_finite_continuation F U hU hF
    (fun t => γ (t + lo)) hT hη hγ'
  obtain ⟨δ₂, hδ₂, hprox⟩ := Generic.reference_all_solution_proximity F U hU hF
    (fun t => γ (t + lo)) hT hη hγ' hρ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ε, hε, fun z t => Ξ z (t - lo), ?_⟩
  intro z hz
  have hz1 : z ∈ Metric.ball (γ (0 + lo)) δ₁ := by
    rw [zero_add]; exact Metric.ball_subset_ball (min_le_left _ _) hz
  have hz2 : z ∈ Metric.ball (γ (0 + lo)) δ₂ := by
    rw [zero_add]; exact Metric.ball_subset_ball (min_le_right _ _) hz
  obtain ⟨hz0, hzs⟩ := hsol z hz1
  refine ⟨by simpa using hz0, ?_⟩
  intro t ht
  have ht' : t - lo ∈ Ioo (-ε) (hi - lo + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h1, h2⟩ := hzs (t - lo) ht'
  refine ⟨h1, h2.comp_sub_const t lo, ?_⟩
  intro htI
  have hIcc : ∀ s ∈ Icc (0:ℝ) (hi - lo), s ∈ Ioo (-ε) (hi - lo + ε) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := (hprox (Ξ z) (by rw [hz0]; exact hz2) (fun s hs => (hzs s (hIcc s hs)).2) (t - lo)
    ⟨by linarith [htI.1], by linarith [htI.2]⟩).2
  simpa using this

end Shift


/-! ### The area observable and its derivative -/


/-- Area as a function of the relative state: `-Im(conj u · v)`. -/
def sameφ1 (s : HState) : ℝ := -(s.1.re * s.2.2.1.im - s.1.im * s.2.2.1.re)

/-- Time derivative of `sameφ1` along `relField`. -/
def sameφ2 (s : HState) : ℝ :=
  -(s.2.1.re * s.2.2.1.im - s.2.1.im * s.2.2.1.re + (s.1.re * s.2.2.2.im - s.1.im * s.2.2.2.re))

theorem sameφ1_eq (s : HState) : sameφ1 s = -(star s.1 * s.2.2.1).im := by
  rw [star_mul_im]; rfl

theorem sameφ1_odd (s : HState) : sameφ1 (helioReflect s) = -sameφ1 s := by
  simp only [sameφ1, helioReflect_apply, Complex.conj_re, Complex.conj_im]; ring

theorem sameφ2_odd (s : HState) : sameφ2 (helioReflect s) = -sameφ2 s := by
  simp only [sameφ2, helioReflect_apply, Complex.conj_re, Complex.conj_im]; ring

/-- Coordinate projections of a heliocentric state. -/
def sameP1 : HState →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ)
def sameP2 : HState →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ))
def sameP3 : HState →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ)))
def sameP4 : HState →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ)))

def sameR (P : HState →L[ℝ] ℂ) : HState →L[ℝ] ℝ := Complex.reCLM.comp P
def sameI (P : HState →L[ℝ] ℂ) : HState →L[ℝ] ℝ := Complex.imCLM.comp P

theorem same_hasFDerivAt_φ1 (s : HState) :
    HasFDerivAt sameφ1
      (-((sameR sameP1 s) • sameI sameP3 + (sameI sameP3 s) • sameR sameP1 -
        ((sameI sameP1 s) • sameR sameP3 + (sameR sameP3 s) • sameI sameP1))) s := by
  have h := ((((sameR sameP1).hasFDerivAt (x := s)).mul ((sameI sameP3).hasFDerivAt (x := s))).sub
    (((sameI sameP1).hasFDerivAt (x := s)).mul ((sameR sameP3).hasFDerivAt (x := s)))).neg
  exact h

theorem same_fderiv_φ1 (s ξ : HState) :
    fderiv ℝ sameφ1 s ξ =
      -(s.1.re * ξ.2.2.1.im + s.2.2.1.im * ξ.1.re - (s.1.im * ξ.2.2.1.re + s.2.2.1.re * ξ.1.im)) := by
  rw [(same_hasFDerivAt_φ1 s).fderiv]
  simp [sameR, sameI, sameP1, sameP3]

theorem same_hasFDerivAt_φ2 (s : HState) :
    HasFDerivAt sameφ2
      (-((sameR sameP2 s) • sameI sameP3 + (sameI sameP3 s) • sameR sameP2 -
        ((sameI sameP2 s) • sameR sameP3 + (sameR sameP3 s) • sameI sameP2) +
        ((sameR sameP1 s) • sameI sameP4 + (sameI sameP4 s) • sameR sameP1 -
        ((sameI sameP1 s) • sameR sameP4 + (sameR sameP4 s) • sameI sameP1)))) s := by
  have h := (((((sameR sameP2).hasFDerivAt (x := s)).mul ((sameI sameP3).hasFDerivAt (x := s))).sub
    (((sameI sameP2).hasFDerivAt (x := s)).mul ((sameR sameP3).hasFDerivAt (x := s)))).add
    ((((sameR sameP1).hasFDerivAt (x := s)).mul ((sameI sameP4).hasFDerivAt (x := s))).sub
    (((sameI sameP1).hasFDerivAt (x := s)).mul ((sameR sameP4).hasFDerivAt (x := s))))).neg
  exact h

theorem same_fderiv_φ2 (s ξ : HState) :
    fderiv ℝ sameφ2 s ξ =
      -(s.2.1.re * ξ.2.2.1.im + s.2.2.1.im * ξ.2.1.re - (s.2.1.im * ξ.2.2.1.re + s.2.2.1.re * ξ.2.1.im) +
        (s.1.re * ξ.2.2.2.im + s.2.2.2.im * ξ.1.re - (s.1.im * ξ.2.2.2.re + s.2.2.2.re * ξ.1.im))) := by
  rw [(same_hasFDerivAt_φ2 s).fderiv]
  simp [sameR, sameI, sameP1, sameP2, sameP3, sameP4]

theorem same_contDiff_φ1 : ContDiff ℝ 1 sameφ1 :=
  (((sameR sameP1).contDiff.mul (sameI sameP3).contDiff).sub
    ((sameI sameP1).contDiff.mul (sameR sameP3).contDiff)).neg

theorem same_contDiff_φ2 : ContDiff ℝ 1 sameφ2 :=
  ((((sameR sameP2).contDiff.mul (sameI sameP3).contDiff).sub
    ((sameI sameP2).contDiff.mul (sameR sameP3).contDiff)).add
    (((sameR sameP1).contDiff.mul (sameI sameP4).contDiff).sub
    ((sameI sameP1).contDiff.mul (sameR sameP4).contDiff))).neg


theorem same_fderiv_φ1_hom (xu xv nu nv Rv Rv' zz zz' : ℝ) :
    fderiv ℝ sameφ1 (homState xu xv Rv Rv') (imagState nu nv zz zz') =
      -(xu * nv - xv * nu) * (Rv * zz) := by
  rw [same_fderiv_φ1]
  simp [homState, imagState]
  ring

theorem same_fderiv_φ2_hom (xu xv nu nv Rv Rv' zz zz' : ℝ) :
    fderiv ℝ sameφ2 (homState xu xv Rv Rv') (imagState nu nv zz zz') =
      -(xu * nv - xv * nu) * (Rv' * zz + Rv * zz') := by
  rw [same_fderiv_φ2]
  simp [homState, imagState]
  ring

theorem same_hasDerivAt_φ1 {m : Mass} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (relField m (ζ t)) t) :
    HasDerivAt (fun s => sameφ1 (ζ s)) (sameφ2 (ζ t)) t := by
  have hd : HasFDerivAt sameφ1 (fderiv ℝ sameφ1 (ζ t)) (ζ t) :=
    (same_hasFDerivAt_φ1 _).differentiableAt.hasFDerivAt
  have := hd.comp_hasDerivAt t h
  have e : fderiv ℝ sameφ1 (ζ t) (relField m (ζ t)) = sameφ2 (ζ t) := by
    rw [same_fderiv_φ1]
    simp only [relField, sameφ2]
    ring
  rw [e] at this
  exact this

theorem same_c_ne_zero {m : Mass} (hm : PositiveMass m) {xu xv lam : ℝ}
    (hE : IsEulerCC m xu xv lam) :
    -(xu * eulerNv m xu xv - xv * eulerNu m xu xv) ≠ 0 := by
  intro hc
  have hc' : xu * eulerNv m xu xv - xv * eulerNu m xu xv = 0 := by linarith
  have hB := massForm_eulerN m xu xv
  have hpos := massForm_self_pos hm (xv := xv) hE.1
  have key : xu * massForm m xu xv (eulerNu m xu xv) (eulerNv m xu xv) -
      eulerNu m xu xv * massForm m xu xv xu xv =
      (xu * eulerNv m xu xv - xv * eulerNu m xu xv) *
        (m 1 * m 2 * xv - m 0 * m 2 * (xu - xv)) := by
    unfold massForm; ring
  rw [hB, hc', zero_mul, mul_zero, zero_sub, neg_eq_zero] at key
  have hnu : eulerNu m xu xv = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd h hpos.ne'
  have hnv : eulerNv m xu xv = 0 := by
    rw [hnu, mul_zero, sub_zero] at hc'
    rcases mul_eq_zero.1 hc' with h | h
    · exact absurd h hE.1
    · exact h
  rcases eulerN_ne_zero hm hE.2.1 with h | h
  · exact h hnu
  · exact h hnv


/-! ### Energy, reconstruction and the middle-body conditions -/


theorem same_reconAt_eq (m : Mass) (u v : ℂ) : reconAt m u v = eulerRecon m u v := by
  funext j
  fin_cases j <;> simp [reconAt, eulerRecon, reconCenter, centreOf, add_comm]

theorem same_recon_eq (m : Mass) (s : HState) :
    recon m s = (eulerRecon m s.1 s.2.2.1, eulerRecon m s.2.1 s.2.2.2) := by
  simp only [recon, same_reconAt_eq]

theorem same_energy_formula (m : Mass) (s : HState) :
    energy m (recon m s).1 (recon m s).2 =
      (m 0 * ‖(recon m s).2 0‖ ^ 2 + m 1 * ‖(recon m s).2 1‖ ^ 2 + m 2 * ‖(recon m s).2 2‖ ^ 2) / 2 -
      (m 0 * m 1 / ‖s.1‖ + m 0 * m 2 / ‖s.2.2.1 - s.1‖ + m 1 * m 2 / ‖s.2.2.1‖) := by
  have e1 : (recon m s).1 1 - (recon m s).1 0 = -s.1 := by
    have h1 := reconAt_sub_zero_one m s.1 s.2.2.1
    show reconAt m s.1 s.2.2.1 1 - reconAt m s.1 s.2.2.1 0 = -s.1
    linear_combination (-1 : ℂ) * h1
  have e2 : (recon m s).1 2 - (recon m s).1 0 = s.2.2.1 - s.1 := by
    have h1 := reconAt_sub_zero_one m s.1 s.2.2.1
    have h2 := reconAt_sub_two_one m s.1 s.2.2.1
    show reconAt m s.1 s.2.2.1 2 - reconAt m s.1 s.2.2.1 0 = s.2.2.1 - s.1
    linear_combination h2 - h1
  have e3 : (recon m s).1 2 - (recon m s).1 1 = s.2.2.1 := reconAt_sub_two_one m s.1 s.2.2.1
  unfold energy
  simp only [Fin.sum_univ_three]
  have d01 : (0 : Fin 3) < 1 := by decide
  have d02 : (0 : Fin 3) < 2 := by decide
  have d12 : (1 : Fin 3) < 2 := by decide
  have d10 : ¬ (1 : Fin 3) < 0 := by decide
  have d20 : ¬ (2 : Fin 3) < 0 := by decide
  have d21 : ¬ (2 : Fin 3) < 1 := by decide
  simp only [d01, d02, d12, d10, d20, d21, lt_self_iff_false, ite_true, ite_false]
  rw [e1, e2, e3, norm_neg]
  ring

theorem same_energy_continuousAt (m : Mass) {s : HState} (hs : HelioFree s) :
    ContinuousAt (fun s => energy m (recon m s).1 (recon m s).2) s := by
  simp only [same_energy_formula]
  have hc : ∀ j : Body, Continuous (fun s : HState => (recon m s).2 j) := by
    intro j
    fin_cases j
    · show Continuous fun s : HState => reconAt m s.2.1 s.2.2.2 0
      simp only [reconAt, Matrix.cons_val_zero]; unfold reconCenter; fun_prop
    · show Continuous fun s : HState => reconAt m s.2.1 s.2.2.2 1
      simp only [reconAt, Matrix.cons_val_one]; unfold reconCenter; fun_prop
    · show Continuous fun s : HState => reconAt m s.2.1 s.2.2.2 2
      simp only [reconAt, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      unfold reconCenter; fun_prop
  have hk : Continuous (fun s : HState =>
      (m 0 * ‖(recon m s).2 0‖ ^ 2 + m 1 * ‖(recon m s).2 1‖ ^ 2 + m 2 * ‖(recon m s).2 2‖ ^ 2) / 2) := by
    exact (((continuous_const.mul ((hc 0).norm.pow 2)).add (continuous_const.mul
      ((hc 1).norm.pow 2))).add (continuous_const.mul ((hc 2).norm.pow 2))).div_const 2
  refine hk.continuousAt.sub ?_
  have n1 : ‖s.1‖ ≠ 0 := norm_ne_zero_iff.2 hs.1
  have n2 : ‖s.2.2.1 - s.1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hs.2.2)
  have n3 : ‖s.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hs.2.1
  refine ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_
  · exact continuousAt_const.div (by fun_prop) n1
  · exact continuousAt_const.div (by fun_prop) n2
  · exact continuousAt_const.div (by fun_prop) n3

/-- The open conditions detecting which body is in the middle of a nearly collinear state. -/
def sameMidP : Fin 3 → HState → Prop
  | 0, s => 0 < (star s.1 * s.2.2.1).re ∧ ‖s.1‖ < ‖s.2.2.1‖
  | 1, s => (star s.1 * s.2.2.1).re < 0
  | 2, s => 0 < (star s.1 * s.2.2.1).re ∧ ‖s.2.2.1‖ < ‖s.1‖

theorem same_isOpen_midP (i : Fin 3) : IsOpen {s : HState | sameMidP i s} := by
  have hre : Continuous (fun s : HState => (star s.1 * s.2.2.1).re) := by
    simp only [star_mul_re]; fun_prop
  have hn1 : Continuous (fun s : HState => ‖s.1‖) := by fun_prop
  have hn2 : Continuous (fun s : HState => ‖s.2.2.1‖) := by fun_prop
  match i with
  | 0 =>
    show IsOpen {s : HState | 0 < (star s.1 * s.2.2.1).re ∧ ‖s.1‖ < ‖s.2.2.1‖}
    exact (isOpen_lt (continuous_const : Continuous fun _ : HState => (0:ℝ)) hre).inter (isOpen_lt hn1 hn2)
  | 1 =>
    show IsOpen {s : HState | (star s.1 * s.2.2.1).re < 0}
    exact isOpen_lt hre (continuous_const : Continuous fun _ : HState => (0:ℝ))
  | 2 =>
    show IsOpen {s : HState | 0 < (star s.1 * s.2.2.1).re ∧ ‖s.2.2.1‖ < ‖s.1‖}
    exact (isOpen_lt (continuous_const : Continuous fun _ : HState => (0:ℝ)) hre).inter (isOpen_lt hn2 hn1)

theorem same_midP_ref {xu xv : ℝ} {i : Fin 3} (h : EulerMid i xu xv) {r : ℝ} (hr : 0 < r)
    (r' : ℝ) : sameMidP i (homState xu xv r r') := by
  have hre : (star (((r * xu : ℝ)) : ℂ) * ((r * xv : ℝ) : ℂ)).re = r * xu * (r * xv) := by
    rw [star_mul_re]; simp
  have hn : ∀ x : ℝ, ‖((r * x : ℝ) : ℂ)‖ = r * |x| := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  fin_cases i
  · simp only [EulerMid] at h
    show 0 < (star ((r * xu : ℝ) : ℂ) * ((r * xv : ℝ) : ℂ)).re ∧
      ‖((r * xu : ℝ) : ℂ)‖ < ‖((r * xv : ℝ) : ℂ)‖
    rw [hre, hn, hn]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨mul_pos (mul_pos hr h1) (mul_pos hr (h1.trans h2)), ?_⟩
      rw [abs_of_pos h1, abs_of_pos (h1.trans h2)]; exact mul_lt_mul_of_pos_left h2 hr
    · refine ⟨?_, ?_⟩
      · have : 0 < xu * xv := mul_pos_of_neg_of_neg (h2) (by linarith)
        nlinarith [mul_pos hr hr]
      · rw [abs_of_neg h2, abs_of_neg (h1.trans h2)]
        exact mul_lt_mul_of_pos_left (by linarith) hr
  · simp only [EulerMid] at h
    show (star ((r * xu : ℝ) : ℂ) * ((r * xv : ℝ) : ℂ)).re < 0
    rw [hre]
    have : xu * xv < 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_neg_of_neg_of_pos h1 h2
      · exact mul_neg_of_pos_of_neg h2 h1
    nlinarith [mul_pos hr hr]
  · simp only [EulerMid] at h
    show 0 < (star ((r * xu : ℝ) : ℂ) * ((r * xv : ℝ) : ℂ)).re ∧
      ‖((r * xv : ℝ) : ℂ)‖ < ‖((r * xu : ℝ) : ℂ)‖
    rw [hre, hn, hn]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨mul_pos (mul_pos hr (h1.trans h2)) (mul_pos hr h1), ?_⟩
      rw [abs_of_pos h1, abs_of_pos (h1.trans h2)]; exact mul_lt_mul_of_pos_left h2 hr
    · refine ⟨?_, ?_⟩
      · have : 0 < xu * xv := mul_pos_of_neg_of_neg (by linarith) h2
        nlinarith [mul_pos hr hr]
      · rw [abs_of_neg h2, abs_of_neg (h1.trans h2)]
        exact mul_lt_mul_of_pos_left (by linarith) hr

theorem same_middle_of_midP (m : Mass) {i : Fin 3} {s : HState} (hs : HelioFree s)
    (hP : sameMidP i s) (him : (star s.1 * s.2.2.1).im = 0) : Middle (recon m s).1 i := by
  have hq0 : (recon m s).1 0 - (recon m s).1 1 = s.1 := reconAt_sub_zero_one m s.1 s.2.2.1
  have hq2 : (recon m s).1 2 - (recon m s).1 1 = s.2.2.1 := reconAt_sub_two_one m s.1 s.2.2.1
  have hmc := middle_of_collinear hq0 hq2 hs.1 hs.2.1 hs.2.2 him
  fin_cases i
  · exact hmc.2.1 hP
  · exact hmc.1 hP
  · exact hmc.2.2 hP



/-! ### The core assembly and the same-letter word -/


theorem same_x_form (xu xv nu nv Rv Rv' zz zz' η : ℝ) :
    homState xu xv Rv Rv' + η • imagState nu nv zz zz' =
      (((Rv * xu : ℝ) : ℂ) + Complex.I * ((η * zz * nu : ℝ) : ℂ),
        ((Rv' * xu : ℝ) : ℂ) + Complex.I * ((η * zz' * nu : ℝ) : ℂ),
        ((Rv * xv : ℝ) : ℂ) + Complex.I * ((η * zz * nv : ℝ) : ℂ),
        ((Rv' * xv : ℝ) : ℂ) + Complex.I * ((η * zz' * nv : ℝ) : ℂ)) := by
  simp only [homState, imagState, Prod.smul_mk, Prod.mk_add_mk, Complex.real_smul]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> push_cast <;> ring

theorem same_reflect_hom (xu xv Rv Rv' : ℝ) :
    helioReflect (homState xu xv Rv Rv') = homState xu xv Rv Rv' := by
  simp [helioReflect_apply, homState]

theorem same_reflect_imag (nu nv zz zz' : ℝ) :
    helioReflect (imagState nu nv zz zz') = -imagState nu nv zz zz' := by
  simp [helioReflect_apply, imagState]


theorem same_core (m : Mass) (hm : PositiveMass m) (i : Fin 3)
    {xu xv lam : ℝ} (hE : IsEulerCC m xu xv lam) (hmid : EulerMid i xu xv)
    {t₀ t₁ : ℝ} {R R' : ℝ → ℝ} (hR : IsHomRef lam 1 t₀ t₁ R R') {z : ℝ → ℝ}
    (hzd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt z (deriv z t) t ∧
      HasDerivAt (deriv z) (-(kappa m xu xv lam / R t ^ 3) * z t) t)
    {lo a b hi : ℝ} (ht0 : t₀ < lo) (hlo : lo < a) (hab : a < b) (hbh : b < hi) (ht1 : hi < t₁)
    (hza : z a = 0) (hza' : deriv z a ≠ 0) (hzb : z b = 0) (hzb' : deriv z b ≠ 0)
    (hz0 : ∀ t ∈ Icc lo hi, z t = 0 → t = a ∨ t = b) :
    WordRealizable m ![i, i] := by
  classical
  set nu := eulerNu m xu xv with hnu
  set nv := eulerNv m xu xv with hnv
  set c : ℝ := -(xu * nv - xv * nu) with hc
  have hc0 : c ≠ 0 := same_c_ne_zero hm hE
  have hlohi : lo < hi := by linarith
  set γ : ℝ → HState := fun t => homState xu xv (R t) (R' t) with hγdef
  set ξ : ℝ → HState := fun t => imagState nu nv (z t) (deriv z t) with hξdef
  have hsub : Icc lo hi ⊆ Ioo t₀ t₁ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhom : ∀ t ∈ Ioo t₀ t₁, HasDerivAt γ (relField m (γ t)) t ∧ HelioFree (γ t) :=
    fun t ht => homothetic_solves hE hR t ht
  have hRpos : ∀ t ∈ Ioo t₀ t₁, 0 < R t := fun t ht => (hR.2.1 t ht).1
  -- Step 1: the limiting area profile and its two simple zeros
  set g : ℝ → ℝ := fun t => c * (R t * z t) with hgdef
  set g' : ℝ → ℝ := fun t => c * (R' t * z t + R t * deriv z t) with hg'def
  have hg : ∀ t ∈ Icc lo hi, HasDerivAt g (g' t) t := by
    intro t ht
    have ht' := hsub ht
    obtain ⟨_, hRd, _, _⟩ := hR.2.1 t ht'
    exact (hRd.mul (hzd t ht').1).const_mul c
  have hg'c : ContinuousOn g' (Icc lo hi) := by
    intro t ht
    have ht' := hsub ht
    obtain ⟨_, hRd, hR'd, _⟩ := hR.2.1 t ht'
    obtain ⟨hz1, hz2⟩ := hzd t ht'
    exact (continuousAt_const.mul ((hR'd.continuousAt.mul hz1.continuousAt).add
      (hRd.continuousAt.mul hz2.continuousAt))).continuousWithinAt
  have hgz : ∀ t ∈ Icc lo hi, g t = 0 ↔ (t = a ∨ t = b) := by
    intro t ht
    constructor
    · intro h
      have : z t = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h hc0
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h (hRpos t (hsub ht)).ne'
          · exact h
      exact hz0 t ht this
    · rintro (h | h)
      · rw [h]; simp [hgdef, hza]
      · rw [h]; simp [hgdef, hzb]
  have haI : a ∈ Icc lo hi := ⟨hlo.le, by linarith⟩
  have hbI : b ∈ Icc lo hi := ⟨by linarith, hbh.le⟩
  have hga' : g' a ≠ 0 := by
    simp only [hg'def, hza, mul_zero, zero_add]
    exact mul_ne_zero hc0 (mul_ne_zero (hRpos a (hsub haI)).ne' hza')
  have hgb' : g' b ≠ 0 := by
    simp only [hg'def, hzb, mul_zero, zero_add]
    exact mul_ne_zero hc0 (mul_ne_zero (hRpos b (hsub hbI)).ne' hzb')
  obtain ⟨ε, hε, hzs⟩ := same_zero_structure hlo hab hbh hg hg'c hgz hga' hgb'
  -- Step 2: tolerance for the middle-body test
  have hγc : ContinuousOn γ (Icc lo hi) := fun t ht =>
    (hhom t (hsub ht)).1.continuousAt.continuousWithinAt
  have hKc : IsCompact (γ '' Icc lo hi) := isCompact_Icc.image_of_continuousOn hγc
  obtain ⟨ρ, hρ, hth⟩ := hKc.exists_thickening_subset_open (same_isOpen_midP i) (by
    rintro _ ⟨t, ht, rfl⟩
    exact same_midP_ref hmid (hRpos t (hsub ht)) (R' t))
  -- Step 3: continuation
  set η : ℝ := min (lo - t₀) (t₁ - hi) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hγU : ∀ t ∈ Ioo (lo - η) (hi + η), HasDerivAt γ (relField m (γ t)) t ∧
      γ t ∈ {s : HState | HelioFree s} := by
    intro t ht
    have ht' : t ∈ Ioo t₀ t₁ :=
      ⟨by linarith [ht.1, min_le_left (lo - t₀) (t₁ - hi)],
       by linarith [ht.2, min_le_right (lo - t₀) (t₁ - hi)]⟩
    exact hhom t ht'
  have hF2 : ∀ w ∈ {s : HState | HelioFree s}, ContDiffAt ℝ 2 (relField m) w :=
    fun w hw => (contDiffAt_relField m w hw).of_le le_top
  have hF1 : ∀ w ∈ {s : HState | HelioFree s}, ContDiffAt ℝ 1 (relField m) w :=
    fun w hw => (contDiffAt_relField m w hw).of_le le_top
  obtain ⟨δc, hδc, εc, hεc, Ξ, hΞ⟩ := same_cont_shifted (relField m) {s : HState | HelioFree s}
    isOpen_helioFree hF1 γ hlohi hη hγU hρ
  -- Step 4: the odd response of the two observables
  have hξd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt ξ (fderiv ℝ (relField m) (γ t) (ξ t)) t :=
    transverse_variation hE hR hzd
  have hξc : ContinuousOn ξ (Icc lo hi) := fun t ht =>
    (hξd t (hsub ht)).continuousAt.continuousWithinAt
  have hRγ : ∀ t ∈ Icc lo hi, helioReflect (γ t) = γ t := fun t _ => same_reflect_hom _ _ _ _
  obtain ⟨κ₁, hκ₁, δ₁, hδ₁, h1⟩ := same_odd_shifted (relField m) {s : HState | HelioFree s}
    isOpen_helioFree hF2 helioReflect helioReflect_norm (fun w _ => relField_reflect m w) γ ξ
    hlohi hη hε (fun t ht => hγU t ht) hRγ hξc
    (fun t ht => hξd t (hsub (Ico_subset_Icc_self ht))) sameφ1 (O := univ) isOpen_univ
    (fun w _ => same_contDiff_φ1.contDiffAt) (fun w _ => sameφ1_odd w) (fun t _ => mem_univ _)
  obtain ⟨κ₂, hκ₂, δ₂, hδ₂, h2⟩ := same_odd_shifted (relField m) {s : HState | HelioFree s}
    isOpen_helioFree hF2 helioReflect helioReflect_norm (fun w _ => relField_reflect m w) γ ξ
    hlohi hη hε (fun t ht => hγU t ht) hRγ hξc
    (fun t ht => hξd t (hsub (Ico_subset_Icc_self ht))) sameφ2 (O := univ) isOpen_univ
    (fun w _ => same_contDiff_φ2.contDiffAt) (fun w _ => sameφ2_odd w) (fun t _ => mem_univ _)
  -- Step 5: the launch parameter
  set δ : ℝ := min (min δc δ₁) δ₂ with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδc hδ₁) hδ₂
  have hfreeγ : HelioFree (γ lo) := (hhom lo (hsub ⟨le_rfl, hlohi.le⟩)).2
  have hf : Continuous (fun e : ℝ => γ lo + e • ξ lo) := continuous_const.add
    (continuous_id.smul continuous_const)
  have hE0 : ∀ᶠ e in 𝓝 (0:ℝ), energy m (recon m (γ lo + e • ξ lo)).1
      (recon m (γ lo + e • ξ lo)).2 < 0 := by
    have hcont : ContinuousAt (fun e : ℝ => energy m (recon m (γ lo + e • ξ lo)).1
        (recon m (γ lo + e • ξ lo)).2) 0 :=
      (same_energy_continuousAt m hfreeγ).comp_of_eq (f := fun e : ℝ => γ lo + e • ξ lo)
        hf.continuousAt (by simp)
    have h0 : energy m (recon m (γ lo + (0:ℝ) • ξ lo)).1 (recon m (γ lo + (0:ℝ) • ξ lo)).2 < 0 := by
      rw [zero_smul, add_zero, same_recon_eq]
      exact homothetic_energy_neg hm hE hR one_pos (hsub ⟨le_rfl, hlohi.le⟩)
    exact hcont.eventually (gt_mem_nhds h0)
  have hsm : ∀ᶠ e in 𝓝 (0:ℝ), ‖e • ξ lo‖ < δ := by
    have hcont : ContinuousAt (fun e : ℝ => ‖e • ξ lo‖) 0 :=
      (continuous_id.smul continuous_const).norm.continuousAt
    exact hcont.eventually (gt_mem_nhds (by simpa using hδ))
  have hex : ∃ e : ℝ, e ≠ 0 ∧ energy m (recon m (γ lo + e • ξ lo)).1
      (recon m (γ lo + e • ξ lo)).2 < 0 ∧ ‖e • ξ lo‖ < δ := by
    have : ∀ᶠ e in 𝓝[≠] (0:ℝ), (energy m (recon m (γ lo + e • ξ lo)).1
        (recon m (γ lo + e • ξ lo)).2 < 0 ∧ ‖e • ξ lo‖ < δ) ∧ e ≠ 0 :=
      ((hE0.and hsm).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨e, ⟨h1, h2⟩, h3⟩ := this.exists
    exact ⟨e, h3, h1, h2⟩
  obtain ⟨η0, hη0, hEη, hnη⟩ := hex
  -- Step 6: the launched solution
  set x : HState := γ lo + η0 • ξ lo with hxdef
  have hRx : helioReflect x = γ lo - η0 • ξ lo := by
    rw [hxdef, map_add, map_smul, hRγ lo ⟨le_rfl, hlohi.le⟩]
    simp only [hξdef, same_reflect_imag, smul_neg, sub_eq_add_neg]
  have hdx : dist x (γ lo) < δ := by
    rw [dist_eq_norm, hxdef, add_sub_cancel_left]; exact hnη
  have hdRx : dist (helioReflect x) (γ lo) < δ := by
    rw [dist_eq_norm, hRx, sub_sub_cancel_left, norm_neg]; exact hnη
  have hx_c : x ∈ Metric.ball (γ lo) δc :=
    Metric.mem_ball.2 (lt_of_lt_of_le hdx ((min_le_left _ _).trans (min_le_left _ _)))
  have hx_1 : x ∈ Metric.ball (γ lo) δ₁ :=
    Metric.mem_ball.2 (lt_of_lt_of_le hdx ((min_le_left _ _).trans (min_le_right _ _)))
  have hx_2 : x ∈ Metric.ball (γ lo) δ₂ := Metric.mem_ball.2 (lt_of_lt_of_le hdx (min_le_right _ _))
  have hRx_1 : helioReflect x ∈ Metric.ball (γ lo) δ₁ :=
    Metric.mem_ball.2 (lt_of_lt_of_le hdRx ((min_le_left _ _).trans (min_le_right _ _)))
  have hRx_2 : helioReflect x ∈ Metric.ball (γ lo) δ₂ :=
    Metric.mem_ball.2 (lt_of_lt_of_le hdRx (min_le_right _ _))
  have hk : (2 * η0)⁻¹ • (x - helioReflect x) - ξ lo = 0 := by
    rw [hRx, hxdef, add_sub_sub_cancel]
    have : η0 • ξ lo + η0 • ξ lo = (2 * η0) • ξ lo := by module
    rw [this, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hη0), one_smul, sub_self]
  obtain ⟨hζ0, hζs⟩ := hΞ x hx_c
  set ζ : ℝ → HState := Ξ x with hζdef
  have hIcc : ∀ t ∈ Icc lo hi, t ∈ Ioo (lo - εc) (hi + εc) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hζder : ∀ t ∈ Ioo (lo - εc) (hi + εc), HasDerivAt ζ (relField m (ζ t)) t :=
    fun t ht => (hζs t ht).2.1
  have hζfree : ∀ t ∈ Ioo (lo - εc) (hi + εc), HelioFree (ζ t) := fun t ht => (hζs t ht).1
  have hk' : ‖(2 * η0)⁻¹ • (x - helioReflect x) - ξ lo‖ ≤ κ₁ := by rw [hk, norm_zero]; exact hκ₁.le
  have hk'' : ‖(2 * η0)⁻¹ • (x - helioReflect x) - ξ lo‖ ≤ κ₂ := by rw [hk, norm_zero]; exact hκ₂.le
  have a1 := h1 x hx_1 hRx_1 η0 hη0 hk' ζ (fun t ht => hζder t (hIcc t ht)) hζ0
  have a2 := h2 x hx_2 hRx_2 η0 hη0 hk'' ζ (fun t ht => hζder t (hIcc t ht)) hζ0
  set A : ℝ → ℝ := fun t => sameφ1 (ζ t) / η0 with hAdef
  set B : ℝ → ℝ := fun t => sameφ2 (ζ t) / η0 with hBdef
  have hdA : ∀ t ∈ Icc lo hi, HasDerivAt A (B t) t := fun t ht =>
    (same_hasDerivAt_φ1 (hζder t (hIcc t ht))).div_const η0
  have hAB : ∀ t ∈ Icc lo hi, |A t - g t| < ε ∧ |B t - g' t| < ε := by
    intro t ht
    have e1 : fderiv ℝ sameφ1 (γ t) (ξ t) = g t :=
      same_fderiv_φ1_hom xu xv nu nv (R t) (R' t) (z t) (deriv z t)
    have e2 : fderiv ℝ sameφ2 (γ t) (ξ t) = g' t :=
      same_fderiv_φ2_hom xu xv nu nv (R t) (R' t) (z t) (deriv z t)
    have h1' := a1 t ht
    have h2' := a2 t ht
    rw [e1] at h1'
    rw [e2] at h2'
    exact ⟨h1', h2'⟩
  obtain ⟨ta, tb, hta1, htab, htb2, hzero, hBa, hBb⟩ := hzs A B hdA hAB
  -- Step 7: the orbit and its window
  have hlo_mem : lo ∈ Ioo (lo - εc) (hi + εc) := hIcc lo ⟨le_rfl, hlohi.le⟩
  have hxform : x = (((R lo * xu : ℝ) : ℂ) + Complex.I * ((η0 * z lo * nu : ℝ) : ℂ),
        ((R' lo * xu : ℝ) : ℂ) + Complex.I * ((η0 * deriv z lo * nu : ℝ) : ℂ),
        ((R lo * xv : ℝ) : ℂ) + Complex.I * ((η0 * z lo * nv : ℝ) : ℂ),
        ((R' lo * xv : ℝ) : ℂ) + Complex.I * ((η0 * deriv z lo * nv : ℝ) : ℂ)) :=
    same_x_form xu xv nu nv (R lo) (R' lo) (z lo) (deriv z lo) η0
  have hL : angularMomentum m (recon m (ζ lo)).1 (recon m (ζ lo)).2 = 0 := by
    rw [hζ0, hxform, same_recon_eq]
    exact angular_zero_euler m hm xu xv (R lo) (R' lo) (z lo) (deriv z lo) η0
  have hEl : energy m (recon m (ζ lo)).1 (recon m (ζ lo)).2 < 0 := by
    rw [hζ0]; exact hEη
  set o : NegOrbit m := NegOrbit.ofRel hm hζder hζfree hlo_mem hL hEl with ho
  have hoq : ∀ t, o.q t = (recon m (ζ t)).1 := fun t => rfl
  have hare : ∀ t, area (o.q t) = sameφ1 (ζ t) := fun t => by
    rw [hoq, area_recon, ← sameφ1_eq]
  have hAeq : ∀ t, A t = 0 ↔ area (o.q t) = 0 := fun t => by
    rw [hare]; simp [hAdef, hη0]
  have hlo' : area (o.q lo) ≠ 0 := by
    intro h
    have h' := (hzero lo ⟨le_rfl, hlohi.le⟩).1 ((hAeq lo).2 h)
    rcases h' with h' | h' <;> linarith
  have hhi' : area (o.q hi) ≠ 0 := by
    intro h
    have h' := (hzero hi ⟨hlohi.le, le_rfl⟩).1 ((hAeq hi).2 h)
    rcases h' with h' | h' <;> linarith
  have hmono : StrictMono (![ta, tb] : Fin 2 → ℝ) :=
    Fin.strictMono_iff_lt_succ.2 (fun j => by fin_cases j; simpa using htab)
  have hin : ∀ j : Fin 2, lo < (![ta, tb] : Fin 2 → ℝ) j ∧ (![ta, tb] : Fin 2 → ℝ) j < hi := by
    intro j
    fin_cases j
    · exact ⟨hta1, by simpa using (htab.trans htb2)⟩
    · exact ⟨by simpa using (hta1.trans htab), by simpa using htb2⟩
  have hzero' : ∀ t ∈ Icc lo hi, area (o.q t) = 0 ↔ ∃ j : Fin 2, (![ta, tb] : Fin 2 → ℝ) j = t := by
    intro t ht
    rw [← hAeq, hzero t ht, Fin.exists_fin_two]
    simpa using or_congr eq_comm eq_comm
  have hmidt : ∀ t ∈ Icc lo hi, area (o.q t) = 0 → Middle (o.q t) i := by
    intro t ht h0
    rw [hare] at h0
    have him : (star (ζ t).1 * (ζ t).2.2.1).im = 0 := by
      rw [sameφ1_eq] at h0; linarith
    have hP : sameMidP i (ζ t) := hth (Metric.mem_thickening_iff.2
      ⟨γ t, mem_image_of_mem γ ht, (hζs t (hIcc t ht)).2.2 ht⟩)
    exact same_middle_of_midP m (hζfree t (hIcc t ht)) hP him
  have hdert : ∀ t ∈ Icc lo hi, B t ≠ 0 →
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => area (o.q t)) d t := by
    intro t ht hBt
    refine ⟨sameφ2 (ζ t), ?_, ?_⟩
    · intro h; apply hBt; simp [hBdef, h]
    · have : (fun t => area (o.q t)) = fun t => sameφ1 (ζ t) := funext hare
      rw [this]
      exact same_hasDerivAt_φ1 (hζder t (hIcc t ht))
  have hta : ta ∈ Icc lo hi := ⟨hta1.le, by linarith⟩
  have htb : tb ∈ Icc lo hi := ⟨by linarith, htb2.le⟩
  have hAta : area (o.q ta) = 0 := (hAeq ta).1 ((hzero ta hta).2 (Or.inl rfl))
  have hAtb : area (o.q tb) = 0 := (hAeq tb).1 ((hzero tb htb).2 (Or.inr rfl))
  refine wordRealizable_of_neg_window hm o (![i, i] : Fin 2 → Body) hlohi
    (fun t ht => hIcc t ht) hlo' hhi' (![ta, tb] : Fin 2 → ℝ) hmono hin hzero' ?_ ?_
  · intro j
    fin_cases j
    · exact hmidt ta hta hAta
    · exact hmidt tb htb hAtb
  · intro j
    fin_cases j
    · exact hdert ta hta hBa
    · exact hdert tb htb hBb


/-- Near a simple zero, a differentiable function has no other zero. -/
theorem same_simple_zero_isolated {z : ℝ → ℝ} {a : ℝ} (hz : HasDerivAt z (deriv z a) a)
    (hza : z a = 0) (hza' : deriv z a ≠ 0) :
    ∃ r > (0:ℝ), ∀ t, t ≠ a → |t - a| < r → z t ≠ 0 := by
  have h : ∀ᶠ t in 𝓝[≠] a, z t ≠ 0 := by
    have := (hz.tendsto_nhdsNE hza').eventually
      (eventually_mem_nhdsWithin (a := z a) (s := {z a}ᶜ))
    filter_upwards [this] with t ht
    rw [hza] at ht
    exact ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨r, hr, hr'⟩ := h
  exact ⟨r, hr, fun t ht1 ht2 => hr' (by rwa [Real.dist_eq]) ht1⟩

/-- **Same-letter case of universal `P₂`.** For every positive mass triple and every body `i`,
the raw word `ii` is realizable. -/
theorem same_word (m : Mass) (hm : PositiveMass m) (i : Body) : WordRealizable m ![i, i] := by
  obtain ⟨xu, xv, lam, hlam, hE, hmid⟩ := euler_exists hm i
  obtain ⟨t₀, t₁, R, R', hR⟩ := cyc_exists hlam one_pos
  have hκ : lam < kappa m xu xv lam := kappa_gt hm hE
  obtain ⟨C, hC, hCb⟩ := hR.endpoint_bound hlam one_pos
  have hRpos : ∀ t ∈ Ioo t₀ t₁, 0 < R t := fun t ht => (hR.2.1 t ht).1
  have hder : ∀ t ∈ Ioo t₀ t₁, deriv R t = R' t := fun t ht => (hR.2.1 t ht).2.1.deriv
  have hevd : ∀ t ∈ Ioo t₀ t₁, deriv R =ᶠ[𝓝 t] R' := fun t ht =>
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun s hs => hder s hs)
  obtain ⟨a, b, z, hta, hab, hbt, hzODE, hza, hza', hzb, hzb', hzne⟩ :=
    P2Sturm.exists_consecutive_simple_zeros (t₀ := t₀) (t₁ := t₁) (lam := lam)
      (κ := kappa m xu xv lam) (C := C) (Rmax := lam / 1) (R := R) hR.1 hlam hκ hRpos
      (fun t ht => (hR.2.1 t ht).2.1.differentiableAt)
      (fun t ht => ((hR.2.1 t ht).2.2.1.differentiableAt).congr_of_eventuallyEq (hevd t ht))
      (fun t ht => by
        rw [(hevd t ht).deriv_eq]; exact (hR.2.1 t ht).2.2.1.deriv)
      (fun t ht => hR.R_le hlam one_pos t ht)
      (fun t ht => (hCb t ht).1) (fun t ht => (hCb t ht).2)
  have hzd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt z (deriv z t) t ∧
      HasDerivAt (deriv z) (-(kappa m xu xv lam / R t ^ 3) * z t) t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hzODE t ht
    refine ⟨h1.hasDerivAt, ?_⟩
    have := h2.hasDerivAt
    rw [show deriv (deriv z) t = -(kappa m xu xv lam / R t ^ 3) * z t by linarith] at this
    exact this
  obtain ⟨ra, hra, hra'⟩ := same_simple_zero_isolated (hzd a ⟨hta, by linarith⟩).1 hza hza'
  obtain ⟨rb, hrb, hrb'⟩ := same_simple_zero_isolated (hzd b ⟨by linarith, hbt⟩).1 hzb hzb'
  set lo : ℝ := max (a - ra / 2) ((t₀ + a) / 2) with hlodef
  set hi : ℝ := min (b + rb / 2) ((b + t₁) / 2) with hhidef
  have hlo1 : t₀ < lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hlo2 : lo < a := max_lt (by linarith) (by linarith)
  have hhi1 : b < hi := lt_min (by linarith) (by linarith)
  have hhi2 : hi < t₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine same_core m hm i hE hmid hR hzd hlo1 hlo2 hab hhi1 hhi2 hza hza' hzb hzb' ?_
  intro t ht h0
  by_contra hne
  push Not at hne
  rcases lt_trichotomy t a with h | h | h
  · have : a - ra / 2 ≤ lo := le_max_left _ _
    exact hra' t hne.1 (by rw [abs_lt]; constructor <;> linarith [ht.1]) h0
  · exact hne.1 h
  · rcases lt_trichotomy t b with h' | h' | h'
    · exact hzne t ⟨h, h'⟩ h0
    · exact hne.2 h'
    · have : hi ≤ b + rb / 2 := min_le_left _ _
      exact hrb' t hne.2 (by rw [abs_lt]; constructor <;> linarith [ht.2]) h0


end ACS4
