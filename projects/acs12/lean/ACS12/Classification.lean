import ACS12.Deficits
import ACS12.Middle
import ACS12.Entropy
import ACS12.Separation

/-! The classification for all nonnegative exponents. -/

section Main

namespace ACS12

/-- Rigidity between exponents two and four, including both endpoints. -/
theorem Configuration.rigidity_two_four {n : ℕ} {α : ℝ} (F : Configuration n α)
    (hn : 5 ≤ n) (hp : 2 ≤ α) (hP : α ≤ 4) : IsEqualMassRegular F :=
  Analytic.two_four_of_pointwise hn hp hP F (fun _ hx => Analytic.entropy_point hp hP hx)

/-- Rigidity from the original equations, including the logarithmic force at zero. -/
theorem Configuration.rigidity_analytic {n : ℕ} {α : ℝ} (F : Configuration n α)
    (hn : 2 ≤ n) (hα : 0 ≤ α) : IsEqualMassRegular F := by
  rcases hα.eq_or_lt with h | hp
  · subst α
    exact logarithmic hn F
  by_cases h₂ : n = 2
  · subst n
    exact F.two_sites_regular hp.le
  by_cases h₃ : n = 3
  · subst n
    exact F.three_sites_regular hp.le
  by_cases h₄ : n = 4
  · subst n
    exact F.four_sites_regular hp
  have hn₅ : 5 ≤ n := by omega
  rcases le_total α 1 with h | h₁
  · exact F.analytic_rigidity_low hn hp h
  rcases le_total α (7 / 4) with h | h₇
  · exact F.rigidity_middle_analytic hn h₁ h
  rcases le_total α 2 with h | hp₂
  · exact Analytic.lower_weighted_range hn₅ h₇ h F
  rcases le_total α 4 with h | hp₄
  · exact F.rigidity_two_four hn₅ hp₂ h
  exact F.analytic_rigidity_atLeastFour_of_five hn₅ hp₄

/-- At any scale, the centered force equations hold exactly at the equal-mass
regular polygons. The labels may occur in any order. -/
theorem centered_cocircular_iff {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    (m : Fin n → ℝ) (z : Fin n → ℂ) (O : ℂ) (R : ℝ)
    (hm : ∀ i, 0 < m i) (hR : 0 < R)
    (hinj : Function.Injective z) (hcirc : ∀ i, ‖z i - O‖ = R) :
    ((∑ i, m i • (z i - O)) = 0 ∧
      ∃ c : ℝ, ∀ i,
        (∑ j ∈ Finset.univ.erase i, (m j / ‖z j - z i‖ ^ (α + 2)) • (z j - z i)) =
          (-c) • (z i - O)) ↔
    ((∃ b : ℝ, 0 < b ∧ ∀ i, m i = b) ∧
      ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n,
        z (σ k) = O + (R : ℂ) * Complex.exp (↑(θ + 2 * Real.pi * (k : ℝ) / (n : ℝ)) * Complex.I)) := by
  constructor
  · rintro ⟨hctr, c, hc⟩
    let F : Configuration n α := ⟨m, z, O, R, c, hm, hR, hinj, hcirc, hctr, hc⟩
    exact F.rigidity_analytic hn hα
  · rintro ⟨hmm, hz⟩
    obtain ⟨hctr, c, _, hc⟩ := regular_forces hn α m z O hR hmm hz
    exact ⟨hctr, c, hc⟩

end ACS12

end Main
