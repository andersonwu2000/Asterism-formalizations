import ACS4.P2Same
import ACS4.P2Distinct
import ACS4.P2Relabel
import ACS4.Main

/-!
# Universal P₂ and the sharp length threshold

Every raw word of length two is realizable at every positive mass triple
(`universal_two`), while universal P₃ is false (`not_universal_three`).
-/

noncomputable section

namespace ACS4

/-- The word `![1, 0]` from `![0, 1]` by exchanging the labels of bodies 0 and 1. -/
theorem distinct_word_10 (m : Mass) (hm : PositiveMass m) : WordRealizable m ![1, 0] := by
  have hpos : PositiveMass (m ∘ Equiv.swap (0 : Body) 1) := fun i => hm _
  have h := wordRealizable_relabel (Equiv.swap (0 : Body) 1) ![0, 1]
    (distinct_word_01 _ hpos)
  have hw : (Equiv.swap (0 : Body) 1 ∘ ![0, 1] : Fin 2 → Body) = ![1, 0] := by
    funext k; fin_cases k <;> rfl
  rw [hw] at h
  exact h

/-- **Universal P₂.** Every raw word of length two is realizable at every positive mass
triple. -/
theorem universal_two : UniversalWords 2 :=
  universal_two_of_cases same_word distinct_word_01 distinct_word_10

/-- **Sharp threshold.** Universal Pₙ holds for `n = 2` and fails for `n = 3`. -/
theorem universal_two_and_not_three : UniversalWords 2 ∧ ¬ UniversalWords 3 :=
  ⟨universal_two, not_universal_three⟩

end ACS4
