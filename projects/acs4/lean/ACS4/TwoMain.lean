import ACS4.TwoSame
import ACS4.TwoDistinct
import ACS4.P2Relabel

/-! Theorem C: every word of length two is realized (Section 5.1). -/

noncomputable section
namespace ACS4.Two

/-- `![i, i]` from `![1, 1]` by `swap 1 i` (`wordRealizable_relabel`). -/
theorem same_word (m : Mass) (hm : PositiveMass m) (i : Body) : WordRealizable m ![i, i] := by
  have h := ACS4.wordRealizable_relabel (Equiv.swap 1 i) ![1, 1]
    (same_word_one (m ∘ Equiv.swap 1 i) (ACS4.positiveMass_comp _ hm))
  have e : (Equiv.swap (1 : Body) i) ∘ (![1, 1] : Fin 2 → Body) = ![i, i] := by
    funext k; fin_cases k <;> simp
  rwa [e] at h

/-- `![0, 1]` from `![1, 0]` by `swap 0 1`. -/
theorem distinct_word_01 (m : Mass) (hm : PositiveMass m) : WordRealizable m ![0, 1] := by
  have h := ACS4.wordRealizable_relabel (Equiv.swap 0 1) ![1, 0]
    (distinct_word_10 (m ∘ Equiv.swap 0 1) (ACS4.positiveMass_comp _ hm))
  have e : (Equiv.swap (0 : Body) 1) ∘ (![1, 0] : Fin 2 → Body) = ![0, 1] := by
    funext k; fin_cases k <;> simp
  rwa [e] at h

/-- **Theorem C** (`universal_two_of_cases`). -/
theorem universal_two : UniversalWords 2 :=
  universal_two_of_cases same_word distinct_word_01 distinct_word_10

end ACS4.Two
