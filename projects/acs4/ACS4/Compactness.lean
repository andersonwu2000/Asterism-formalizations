import Mathlib

/-!
# The compactness principle

The abstract form of the argument "a sequence of counterexamples with parameter tending to `0`
has a convergent subsequence, and a local exclusion theorem at the limit is contradicted".

`Bad t N` says that the pair `(t, N)` is a counterexample: `t > 0` is a small parameter (the mass
parameter `ε`, or a maximum of `ε` and another small quantity) and `N` lies in a proper space of
data. Hypothesis `hbd` is an a priori bound for small `t`; hypothesis `hloc` is a local exclusion
at every limit of counterexamples whose parameter tends to `0`.
-/

open Filter Topology

namespace ACS4

theorem compactness_principle {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    (Bad : ℝ → X → Prop) {t₁ R : ℝ} (ht₁ : 0 < t₁)
    (hbd : ∀ t N, 0 < t → t < t₁ → Bad t N → ‖N‖ ≤ R)
    (hloc : ∀ (tn : ℕ → ℝ) (Nn : ℕ → X) (Ns : X),
      (∀ n, 0 < tn n ∧ Bad (tn n) (Nn n)) → Tendsto tn atTop (𝓝 0) →
      Tendsto Nn atTop (𝓝 Ns) →
      ∃ δ > 0, ∀ t N, 0 < t → t < δ → ‖N - Ns‖ < δ → ¬ Bad t N) :
    ∃ t₀ > 0, ∀ t N, 0 < t → t < t₀ → ¬ Bad t N := by
  by_contra hcon
  push Not at hcon
  have hpick : ∀ n : ℕ, ∃ t N, 0 < t ∧ t < min t₁ (1 / ((n : ℝ) + 1)) ∧ Bad t N := fun n =>
    hcon _ (lt_min ht₁ (by positivity))
  choose tn Nn htn hlt hbad using hpick
  have htn0 : Tendsto tn atTop (𝓝 0) :=
    squeeze_zero (fun n => (htn n).le) (fun n => ((hlt n).trans_le (min_le_right _ _)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ n, Nn n ∈ Metric.closedBall (0 : X) R := fun n => by
    rw [mem_closedBall_zero_iff]
    exact hbd _ _ (htn n) ((hlt n).trans_le (min_le_left _ _)) (hbad n)
  obtain ⟨Ns, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨δ, hδ, hex⟩ := hloc (tn ∘ φ) (Nn ∘ φ) Ns (fun n => ⟨htn _, hbad _⟩)
    (htn0.comp hφt) hlim
  have h1 : ∀ᶠ n in atTop, tn (φ n) < δ :=
    (htn0.comp hφt).eventually (gt_mem_nhds hδ)
  have h2 : ∀ᶠ n in atTop, ‖Nn (φ n) - Ns‖ < δ := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually (gt_mem_nhds hδ)
    exact this
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact hex _ _ (htn _) hn1 hn2 (hbad _)

/-- The sequential form: no sequence of counterexamples has parameter tending to `0`. -/
theorem compactness_principle_seq {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    (Bad : ℝ → X → Prop) {t₁ R : ℝ} (ht₁ : 0 < t₁)
    (hbd : ∀ t N, 0 < t → t < t₁ → Bad t N → ‖N‖ ≤ R)
    (hloc : ∀ (tn : ℕ → ℝ) (Nn : ℕ → X) (Ns : X),
      (∀ n, 0 < tn n ∧ Bad (tn n) (Nn n)) → Tendsto tn atTop (𝓝 0) →
      Tendsto Nn atTop (𝓝 Ns) →
      ∃ δ > 0, ∀ t N, 0 < t → t < δ → ‖N - Ns‖ < δ → ¬ Bad t N)
    (tn : ℕ → ℝ) (Nn : ℕ → X) (hB : ∀ n, 0 < tn n ∧ Bad (tn n) (Nn n))
    (ht : Tendsto tn atTop (𝓝 0)) : False := by
  obtain ⟨t₀, ht₀, hno⟩ := compactness_principle Bad ht₁ hbd hloc
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds ht₀)).exists
  exact hno _ _ (hB n).1 hn (hB n).2

end ACS4
