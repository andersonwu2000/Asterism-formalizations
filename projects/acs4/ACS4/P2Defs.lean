import ACS4.GenericOdd

/-!
# Relative equations of motion for arbitrary masses

Shared definition for the formalization of universal `P₂`. For an orbit at masses `m`, the
state `(u, du, v, dv)` with `u = q 0 - q 1`, `v = q 2 - q 1` solves `relField m`.
`helioField a c ε` is the special case `m = dominantMass a c ε`.
-/

noncomputable section

namespace ACS4

/-- Newton's equations for `u = q 0 - q 1` and `v = q 2 - q 1`, arbitrary masses. -/
def relField (m : Mass) (s : HState) : HState :=
  (s.2.1,
   -(m 0 + m 1) • kern s.1 + (m 2) • (kern (s.2.2.1 - s.1) - kern s.2.2.1),
   s.2.2.2,
   -(m 1 + m 2) • kern s.2.2.1 + (m 0) • (kern (s.1 - s.2.2.1) - kern s.1))

theorem relField_dominant (a c ε : ℝ) :
    relField (dominantMass a c ε) = helioField a c ε := by
  funext s
  have h0 : dominantMass a c ε 0 = ε * a := rfl
  have h1 : dominantMass a c ε 1 = 1 := rfl
  have h2 : dominantMass a c ε 2 = ε * c := rfl
  simp only [relField, helioField, h0, h1, h2]
  rw [add_comm (ε * a) 1]

end ACS4
