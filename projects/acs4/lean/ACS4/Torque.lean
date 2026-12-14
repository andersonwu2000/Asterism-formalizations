import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace ACS4

abbrev Plane := ℝ × ℝ

def cross (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def squareLength (u : Plane) : ℝ := u.1 ^ 2 + u.2 ^ 2

theorem angular_derivative (x y vx vy : ℝ → ℝ) (t ax ay : ℝ)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx ax t) (hvy : HasDerivAt vy ay t) :
    HasDerivAt (fun s => x s * vy s - y s * vx s)
      (x t * ay - y t * ax) t := by
  convert (hx.mul hvy).sub (hy.mul hvx) using 1 <;> ring

/-- The exact center-of-mass kinetic identity, before division by total mass. -/
theorem kinetic_identity (a b c : ℝ) (u v : Plane) :
    (a + b + c) * (a * squareLength u + c * squareLength v) -
      squareLength (a * u.1 + c * v.1, a * u.2 + c * v.2) =
    b * (a * squareLength u + c * squareLength v) +
      a * c * squareLength (u.1 - v.1, u.2 - v.2) := by
  simp only [squareLength]
  ring

theorem kinetic_lower_bound (a b c : ℝ) (u v : Plane)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    b * (a * squareLength u + c * squareLength v) ≤
    (a + b + c) * (a * squareLength u + c * squareLength v) -
      squareLength (a * u.1 + c * v.1, a * u.2 + c * v.2) := by
  rw [kinetic_identity]
  have h : 0 ≤ a * c * squareLength (u.1 - v.1, u.2 - v.2) := by
    unfold squareLength
    positivity
  linarith

/-- The heliocentric acceleration of A relative to B, with inverse-cube
distance factors left explicit. -/
def relativeAcceleration (a b c rAB rAC rBC : ℝ) (u v : Plane) : Plane :=
  (-(a + b) * rAB * u.1 + c * (rAC * (v.1 - u.1) - rBC * v.1),
   -(a + b) * rAB * u.2 + c * (rAC * (v.2 - u.2) - rBC * v.2))

theorem relative_torque (a b c rAB rAC rBC : ℝ) (u v : Plane) :
    cross u (relativeAcceleration a b c rAB rAC rBC u v) =
      c * cross u v * (rAC - rBC) := by
  simp only [cross, relativeAcceleration]
  ring

theorem relative_torque_neg (a b c rAB rAC rBC : ℝ) (u v : Plane)
    (hc : 0 < c) (huv : cross u v < 0) (hr : rBC < rAC) :
    cross u (relativeAcceleration a b c rAB rAC rBC u v) < 0 := by
  rw [relative_torque]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc huv) (sub_pos.mpr hr)

/-- Angular-momentum sign transfer at a change of nearest pair. -/
theorem switch_to_second (a c l₁ l₂ rhs : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hl : l₁ < 0) (hr : 0 ≤ rhs)
    (h : a * l₁ + c * l₂ = rhs) : 0 < l₂ := by
  have h₁ : a * l₁ < 0 := mul_neg_of_pos_of_neg ha hl
  have h₂ : 0 < c * l₂ := by linarith
  exact (mul_pos_iff.mp h₂).elim (fun h => h.2) (fun h => False.elim (not_lt_of_ge hc.le h.1))

theorem switch_to_first (a c l₁ l₂ rhs : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hl : 0 < l₂) (hr : rhs ≤ 0)
    (h : a * l₁ + c * l₂ = rhs) : l₁ < 0 := by
  have h₂ : 0 < c * l₂ := mul_pos hc hl
  have h₁ : a * l₁ < 0 := by linarith
  exact (mul_neg_iff.mp h₁).elim (fun h => h.2) (fun h => False.elim (not_lt_of_ge ha.le h.1))

end ACS4
