import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The collinear central configuration with `B` in the middle, in Jacobi form, by a
one-variable intermediate value argument (in place of the minimization in Section 5.4). Masses `a b c` = `m 0, m 1, m 2`.
With `u₀ = -1`, `Y₀ = s + α` (`α = a/(a+b)`, `β = b/(a+b)`): `d_A = s+1`, `d_B = s`. -/

noncomputable section
open Set
namespace ACS4.Two

private theorem cc_aux {μ c α β : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β)
    (h1 : α + β = 1) :
    ∃ s lam : ℝ, 0 < s ∧ 0 < lam ∧ μ + c / (1 + s) ^ 2 - c / s ^ 2 = lam ∧
      (μ + c) * (α / (1 + s) ^ 2 + β / s ^ 2) = lam * (s + α) := by
  set M := μ + c with hM
  set P : ℝ → ℝ := fun s => M * (α * s ^ 2 + β * (1 + s) ^ 2) -
    (s + α) * (μ * s ^ 2 * (1 + s) ^ 2 + c * s ^ 2 - c * (1 + s) ^ 2) with hP
  have hMpos : 0 < M := by positivity
  have hPc : Continuous P := by rw [hP]; fun_prop
  set s₂ : ℝ := 1 + (M + 2 * c) / μ with hs₂
  have hs₂1 : 1 ≤ s₂ := by rw [hs₂]; have : 0 ≤ (M + 2 * c) / μ := by positivity
                           linarith
  have hμs : μ * s₂ = μ + (M + 2 * c) := by rw [hs₂]; field_simp
  have hP0 : 0 < P 0 := by
    simp only [hP]; nlinarith [mul_pos hMpos hβ, mul_pos hα hc]
  have hP2 : P s₂ < 0 := by
    have hs0 : 0 < s₂ := by linarith
    have hq : M * (1 + s₂) ^ 2 < s₂ * (μ * s₂ ^ 2 * (1 + s₂) ^ 2 - c * (1 + 2 * s₂)) := by
      have h3 : M + 2 * c < μ * s₂ ^ 3 := by
        have : μ * s₂ ≤ μ * s₂ ^ 3 := by
          have : s₂ ≤ s₂ ^ 3 := by nlinarith [mul_pos hs0 hs0]
          exact mul_le_mul_of_nonneg_left this hμ.le
        nlinarith
      have h4 : c * (s₂ * (1 + 2 * s₂)) ≤ 2 * c * (1 + s₂) ^ 2 := by
        nlinarith [mul_pos hc hs0]
      have h5 : (M + 2 * c) * (1 + s₂) ^ 2 < μ * s₂ ^ 3 * (1 + s₂) ^ 2 :=
        mul_lt_mul_of_pos_right h3 (by positivity)
      nlinarith
    have hQ : 0 < μ * s₂ ^ 2 * (1 + s₂) ^ 2 - c * (1 + 2 * s₂) := by
      by_contra hn
      have := not_lt.1 hn
      have : s₂ * (μ * s₂ ^ 2 * (1 + s₂) ^ 2 - c * (1 + 2 * s₂)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs0.le this
      nlinarith [mul_pos hMpos (show 0 < (1 + s₂) ^ 2 by positivity)]
    simp only [hP]
    have e : μ * s₂ ^ 2 * (1 + s₂) ^ 2 + c * s₂ ^ 2 - c * (1 + s₂) ^ 2 =
        μ * s₂ ^ 2 * (1 + s₂) ^ 2 - c * (1 + 2 * s₂) := by ring
    rw [e]
    have hb : α * s₂ ^ 2 + β * (1 + s₂) ^ 2 ≤ (1 + s₂) ^ 2 := by
      have : s₂ ^ 2 ≤ (1 + s₂) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hα.le]
    have := mul_le_mul_of_nonneg_left hb hMpos.le
    nlinarith [mul_pos hα hQ]
  obtain ⟨s, ⟨hs0, hs2⟩, hPs⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ s₂)
    hPc.continuousOn ⟨hP2.le, hP0.le⟩
  have hspos : 0 < s := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h] at hPs; linarith
    · exact h
  have hs1 : 0 < 1 + s := by linarith
  refine ⟨s, μ + c / (1 + s) ^ 2 - c / s ^ 2, hspos, ?_, rfl, ?_⟩
  · have h2 : (μ + c) * (α / (1 + s) ^ 2 + β / s ^ 2) = (μ + c / (1 + s) ^ 2 - c / s ^ 2) * (s + α) := by
      field_simp
      simp only [hP] at hPs
      linear_combination hPs
    have hpos : 0 < (μ + c) * (α / (1 + s) ^ 2 + β / s ^ 2) := by positivity
    rw [h2] at hpos
    exact pos_of_mul_pos_left hpos (by linarith) |> fun h => by
      by_contra hn
      nlinarith [mul_nonneg (not_lt.1 hn |> fun x => neg_nonneg.2 x) (show 0 ≤ s + α by linarith)]
  · field_simp
    simp only [hP] at hPs
    linear_combination hPs

/-- `ü = -λ u₀` and `Ÿ = -λ Y₀` at the configuration `(u₀, Y₀) = (-1, s + α)`:
`(a+b) + c/(1+s)² - c/s² = λ` and `(a+b+c)(α/(1+s)² + β/s²) = λ (s + α)`.
Proof: clear denominators; the polynomial `P(s)` has `P(0) = Mβ + αc > 0` and
`P(s) < 0` for `s = 1 + (M + 2c)/(a+b)`; IVT on `[0, s₂]`; `λ > 0` from the second equation. -/
theorem cc_exists {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ s lam : ℝ, 0 < s ∧ 0 < lam ∧
      (a + b) + c / (1 + s) ^ 2 - c / s ^ 2 = lam ∧
      (a + b + c) * (a / (a + b) / (1 + s) ^ 2 + b / (a + b) / s ^ 2) =
        lam * (s + a / (a + b)) := by
  have hμ : 0 < a + b := by positivity
  exact cc_aux hμ hc (by positivity) (by positivity) (by field_simp)

end ACS4.Two
