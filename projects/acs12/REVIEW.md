# Centered Cocircular Central Configurations for Homogeneous and Logarithmic Potentials: formal statements

Paths are relative to the project directory. Positions in $\mathbb R^2$ are complex numbers, and the bodies are labelled by `Fin n`.

## 1. Main theorems

### Theorem 1.1

The force equations (1.1) and the circle condition (1.2) of the paper are

$$\sum_{j\ne i}m_j\frac{z_j-z_i}{|z_j-z_i|^{\alpha+2}}=-\lambda z_i\quad(1\le i\le n),\qquad |z_i|=R>0\quad(1\le i\le n),\qquad \sum_i m_i z_i=0.$$

> Let $n\ge2$ and $\alpha\ge0$. If positive masses at distinct positions satisfy (1.1) and (1.2), then all masses are equal and the positions are the vertices of a regular $n$-gon. Conversely, an equal-mass regular $n$-gon centered at the origin satisfies both equations for some $\lambda>0$. For $n=2$ the vertices are antipodal.

`ACS12.centered_cocircular_iff`, in `lean/ACS12/Classification.lean`:

```lean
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
        z (σ k) = O + (R : ℂ) * Complex.exp (↑(θ + 2 * Real.pi * (k : ℝ) / (n : ℝ)) * Complex.I))
```

`ACS12.regular_forces`, in `lean/ACS12/Circle.lean`:

```lean
theorem regular_forces {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (m : Fin n → ℝ)
    (z : Fin n → ℂ) (O : ℂ) {R : ℝ} (hR : 0 < R)
    (hm : ∃ b : ℝ, 0 < b ∧ ∀ i, m i = b)
    (hz : ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n,
      z (σ k) = O + (R:ℂ) * unitRay (θ+2*Real.pi*(k:ℝ)/(n:ℝ))) :
    (∑ i, m i • (z i - O)) = 0 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ i,
      (∑ j ∈ Finset.univ.erase i, (m j / ‖z j - z i‖ ^ (α+2)) • (z j - z i)) =
        (-c) • (z i - O)
```

The circle has center `O` and radius `R`; the paper translates `O` to the origin. The hypotheses outside the equivalence say that the bodies are distinct points with positive masses on the circle of radius `R > 0` about `O`; the left side of the equivalence is the centring condition of (1.2) together with (1.1) for some real multiplier `c` $=\lambda$; the sum over `Finset.univ.erase i` is the sum over $j\ne i$. The right side says that the masses are equal and positive and that, after the relabelling `σ`, the position of the body with label `σ k` is the $k$th vertex of a regular $n$-gon inscribed in the circle; for $n=2$ these are two antipodal points. The equivalence states both directions of Theorem 1.1, and `regular_forces` adds that the multiplier of the converse is positive; the two declarations are needed because requiring `0 < c` on the left of the equivalence would strengthen the forward hypothesis. At `α = 0` the equations are the force equations of the logarithmic potential, as in the paper.

## 2. Definitions

In namespace `CenteredCircle.AllN`, in `lean/ACS12/Circle.lean`:

```lean
noncomputable def unitRay (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
```

The point $e^{i\theta}$ of the unit circle, so `O + R * unitRay θ` is the point of the circle at angle $\theta$; the vertices in `regular_forces` are those of `centered_cocircular_iff`.

All other vocabulary is from Lean and Mathlib. `‖z j - z i‖ ^ (α + 2)` is the real power `Real.rpow` of the distance; its base is positive because the positions are distinct (for the vertices of a regular polygon this follows from `R > 0`), so the force terms are those of (1.1). The real scalar `•` multiplies a complex number by a real number.

## 3. Differences

Theorem 1.1 is `[exact]`. For the other numbered results, see `Paper.lean`.

## 4. Checking

```sh
cd lean
lake exe cache get
lake build
lake env lean ../Paper.lean
```

Each command exits with status 0. In `Paper.lean`, `#guard_msgs` checks that each of the two declarations of Section 1 prints

```
'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```
