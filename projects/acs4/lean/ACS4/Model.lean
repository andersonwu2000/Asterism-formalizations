import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

noncomputable section

namespace ACS4

abbrev Body := Fin 3
abbrev Mass := Body → ℝ
abbrev State := Body → ℂ

def PositiveMass (m : Mass) : Prop := ∀ i, 0 < m i

def CollisionFree (q : State) : Prop := Function.Injective q

def area (q : State) : ℝ := (star (q 1 - q 0) * (q 2 - q 0)).im

/-- Strictly between the other two bodies, with physical labels retained. -/
def Middle (q : State) (i : Body) : Prop :=
  ∃ j k : Body, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ q i = (1 - θ) • q j + θ • q k

def force (m : Mass) (q : State) (i : Body) : ℂ :=
  ∑ j : Body, if j = i then 0 else (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

def energy (m : Mass) (q v : State) : ℝ :=
  (∑ i : Body, m i * ‖v i‖ ^ 2) / 2 -
    ∑ i : Body, ∑ j : Body, if i < j then m i * m j / ‖q j - q i‖ else 0

def angularMomentum (m : Mass) (q v : State) : ℝ :=
  ∑ i : Body, m i * (star (q i) * v i).im

/-- A collision-free Newtonian solution on an open time domain, with centre of mass at the
origin, zero momentum, zero angular momentum and energy `-1`. -/
structure Orbit (m : Mass) where
  domain : Set ℝ
  isOpen_domain : IsOpen domain
  q : ℝ → State
  v : ℝ → State
  noCollision : ∀ t ∈ domain, CollisionFree (q t)
  position_deriv : ∀ t ∈ domain, ∀ i, HasDerivAt (fun s => q s i) (v t i) t
  velocity_deriv : ∀ t ∈ domain, ∀ i,
    HasDerivAt (fun s => v s i) (force m (q t) i) t
  centered : ∀ t ∈ domain, ∑ i : Body, (m i) • q t i = 0
  zeroMomentum : ∀ t ∈ domain, ∑ i : Body, (m i) • v t i = 0
  zeroAngular : ∀ t ∈ domain, angularMomentum m (q t) (v t) = 0
  negativeEnergy : ∀ t ∈ domain, energy m (q t) (v t) = -1

theorem Orbit.distance_pos {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) {i j : Body} (hij : i ≠ j) :
    0 < ‖o.q t i - o.q t j‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact hij (o.noCollision t ht (sub_eq_zero.mp h))

theorem Orbit.relative_position_deriv {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) (i j : Body) :
    HasDerivAt (fun s => o.q s i - o.q s j) (o.v t i - o.v t j) t :=
  (o.position_deriv t ht i).sub (o.position_deriv t ht j)

theorem Orbit.relative_velocity_deriv {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) (i j : Body) :
    HasDerivAt (fun s => o.v s i - o.v s j)
      (force m (o.q t) i - force m (o.q t) j) t :=
  (o.velocity_deriv t ht i).sub (o.velocity_deriv t ht j)

/-- `o` realizes the word `w` on a compact interval `[lo, hi]`: the endpoints are not collinear,
and the syzygies in `[lo, hi]` are exactly the transverse instants `times i`, with middle
body `w i`. -/
def Realizes {m : Mass} (o : Orbit m) {n : ℕ} (w : Fin n → Body) : Prop :=
  ∃ lo hi : ℝ, lo < hi ∧ Set.Icc lo hi ⊆ o.domain ∧
    area (o.q lo) ≠ 0 ∧ area (o.q hi) ≠ 0 ∧
    ∃ times : Fin n → ℝ, StrictMono times ∧
      (∀ i, lo < times i ∧ times i < hi) ∧
      (∀ t ∈ Set.Icc lo hi, area (o.q t) = 0 ↔ ∃ i, times i = t) ∧
      (∀ i, Middle (o.q (times i)) (w i)) ∧
      (∀ i, ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => area (o.q t)) d (times i))

def WordRealizable (m : Mass) {n : ℕ} (w : Fin n → Body) : Prop :=
  ∃ o : Orbit m, Realizes o w

def UniversalWords (n : ℕ) : Prop :=
  ∀ m : Mass, PositiveMass m → ∀ w : Fin n → Body, WordRealizable m w

def dominantMass (a c ε : ℝ) : Mass := ![ε * a, 1, ε * c]

/-- For `a, c > 0` there is `ε₀ > 0` such that for `0 < ε < ε₀` the word `BBB` is not
realized at the masses `(ε a, 1, ε c)`. -/
def DominantMiddleExclusion : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ¬ WordRealizable (dominantMass a c ε) (fun _ : Fin 3 => (1 : Body))

theorem dominantMass_positive (a c ε : ℝ)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < ε) :
    PositiveMass (dominantMass a c ε) := by
  intro i
  fin_cases i <;> simp [dominantMass, mul_pos he ha, mul_pos he hc]

/-- `DominantMiddleExclusion` implies that not every word of length three is realized at every
positive mass triple. -/
theorem not_universal_three_of_exclusion (h : DominantMiddleExclusion) :
    ¬ UniversalWords 3 := by
  obtain ⟨e, he, hex⟩ := h 1 1 (by norm_num) (by norm_num)
  intro hall
  have hp : 0 < e / 2 := by positivity
  have hlt : e / 2 < e := by linarith
  exact hex (e / 2) hp hlt
    (hall (dominantMass 1 1 (e / 2))
      (dominantMass_positive 1 1 (e / 2) (by norm_num) (by norm_num) hp) _)

end ACS4
