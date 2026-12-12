import ACS4.SingularSequence

/-!
# Assembly of the dominant-middle exclusion

The singular-gap halves (`singular_exclusion_A`, `singular_exclusion_C`) are
proved. The comparable-gap half is isolated here as the explicit proposition
`ComparableGapExclusion`; it is **not** proved. The theorems below show that
it is the only missing input for `DominantMiddleExclusion` and hence for the
negative answer to universal P₃.
-/

noncomputable section
namespace ACS4

/-- The comparable-gap half of the dominant-middle exclusion: at a
body-1-middle syzygy whose two adjacent gaps are comparable (ratio bounded
below by `γ` both ways), small enough outer masses forbid B on both wings.
Stated, not proved. -/
def ComparableGapExclusion : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∀ γ : ℝ, 0 < γ → ∃ ε₀ > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb : ℝ),
      o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      γ*‖o.q t₀ 2-o.q t₀ 1‖ ≤ ‖o.q t₀ 0-o.q t₀ 1‖ →
      γ*‖o.q t₀ 0-o.q t₀ 1‖ ≤ ‖o.q t₀ 2-o.q t₀ 1‖ → False

/-- The comparable-gap half implies the full dominant-middle exclusion. -/
theorem dominantMiddleExclusion_of_comparable (h : ComparableGapExclusion) :
    DominantMiddleExclusion := by
  intro a c ha hc
  obtain ⟨ηA,hηA,hA⟩ := singular_exclusion_A a c ha hc
  obtain ⟨ηC,hηC,hC⟩ := singular_exclusion_C a c ha hc
  set γ := min ηA ηC with hγdef
  have hγ : 0 < γ := lt_min hηA hηC
  obtain ⟨ε₁,hε₁,hcomp⟩ := h a c ha hc γ hγ
  refine ⟨min γ ε₁,lt_min hγ hε₁,?_⟩
  intro ε hε hεlt hreal
  obtain ⟨o,ho⟩ := hreal
  obtain ⟨t₀,t₂,tb,hw,hwr⟩ := Realizes.bbb_wings ho
  have hεA : ε < ηA := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεC : ε < ηC := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε < ε₁ := hεlt.trans_le (min_le_right _ _)
  by_cases h1 : ‖o.q t₀ 0-o.q t₀ 1‖ < ηA*‖o.q t₀ 2-o.q t₀ 1‖
  · exact hA ε hε hεA _ rfl o t₀ t₂ tb hw hwr h1
  by_cases h2 : ‖o.q t₀ 2-o.q t₀ 1‖ < ηC*‖o.q t₀ 0-o.q t₀ 1‖
  · exact hC ε hε hεC _ rfl o t₀ t₂ tb hw hwr h2
  push_neg at h1 h2
  apply hcomp ε hε hε1 o t₀ t₂ tb hw hwr
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans h1
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h2

/-- The comparable-gap half implies the negative answer to universal P₃. -/
theorem not_universal_three_of_comparable (h : ComparableGapExclusion) :
    ¬ UniversalWords 3 :=
  not_universal_three_of_exclusion (dominantMiddleExclusion_of_comparable h)

end ACS4
