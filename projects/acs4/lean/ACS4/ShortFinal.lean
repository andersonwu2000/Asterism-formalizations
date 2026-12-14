import ACS4.ShortMain
import ACS4.TwoMain

/-! Final statements: every raw word of length two is realized at every positive mass triple
(Theorem C), and length three is not universal. -/

namespace ACS4.Short

theorem universal_two_and_not_three : UniversalWords 2 ∧ ¬ UniversalWords 3 :=
  ⟨ACS4.Two.universal_two, short_not_universal_three⟩

end ACS4.Short
