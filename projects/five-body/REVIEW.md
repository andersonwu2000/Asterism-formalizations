# Finiteness of Planar Central Configurations for Five Positive Masses: formal statements

Paths are relative to the project directory. Bodies are labelled by `Fin n`, and body `k` has position $q_k=(x_k,y_k)$.

## 1. Main theorems

### Theorem 1.1

The equations (1) of the paper are

$$\lambda(q_i-c)=\sum_{j\ne i}m_j\frac{q_i-q_j}{|q_i-q_j|^3}\qquad(1\le i\le 5),$$

for distinct points $q_i\in\mathbb R^2$, a center $c\in\mathbb R^2$ and a multiplier $\lambda\in\mathbb R$. A proper similarity is $q\mapsto sOq+t$ with $s>0$ and $O\in\mathrm{SO}(2)$.

> For every fixed labelled mass vector $(m_1,\ldots,m_5)\in(0,\infty)^5$, the planar Newtonian central configurations have finitely many proper-similarity classes.

`CentralConfigurations.FiveBody.finite_physical_classes_of_five_positive_masses`, in `lean/CentralConfigurations/FiveBody/D2Regular/PositiveFiniteness.lean`:

```lean
theorem finite_physical_classes_of_five_positive_masses (m : Fin 5 → ℝ)
    (hm : ∀ i, 0<m i) : Finite (PhysicalSimilarityClass 5 m)
```

`Finite α` is Mathlib's statement that the type `α` has finitely many elements. `PhysicalSimilarityClass 5 m` is the type of solutions of (1) for the masses `m`, modulo proper similarity of their positions (Section 2). As in the paper, repeated masses and collinear configurations are included, and reflections and permutations of the labels are not part of the equivalence.

## 2. Definitions

All definitions are in namespace `CentralConfigurations`.

`squaredSeparation`, in `lean/CentralConfigurations/Model/Normalized.lean`:

```lean
def squaredSeparation {K : Type*} [CommRing K] {n : ℕ}
    (x y : Fin n → K) (i j : Fin n) : K :=
  (x i - x j) ^ 2 + (y i - y j) ^ 2
```

For `K = ℝ` this is $|q_i-q_j|^2$.

`physicalInverseDistance`, in `lean/CentralConfigurations/Model/PhysicalCoordinates.lean`:

```lean
noncomputable def physicalInverseDistance {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (Real.sqrt (squaredSeparation x y i j))⁻¹
```

The inverse distance $1/|q_i-q_j|$. At `i = j` the square root is `0` and Lean's convention `0⁻¹ = 0` makes it `0`, so the term `j = i` of the sums below vanishes and they are the sums over $j\ne i$ in (1).

`PhysicalCentralConfiguration`, in `lean/CentralConfigurations/Model/PhysicalCoordinates.lean`:

```lean
structure PhysicalCentralConfiguration (n : ℕ) (mass : Fin n → ℝ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  centerX : ℝ
  centerY : ℝ
  multiplier : ℝ
  separated : ∀ i j, i ≠ j → 0 < squaredSeparation x y i j
  force_x : ∀ i, multiplier * (x i - centerX) =
    ∑ j, mass j * physicalInverseDistance x y i j ^ 3 * (x i - x j)
  force_y : ∀ i, multiplier * (y i - centerY) =
    ∑ j, mass j * physicalInverseDistance x y i j ^ 3 * (y i - y j)
```

A solution of (1): positions `x, y`, center $c=$ `(centerX, centerY)`, a real multiplier $\lambda=$ `multiplier`, distinct points (`separated`), and the two coordinates of (1) (`force_x`, `force_y`). No sign of the multiplier and no position of the center is assumed; Lemma 2.1 derives them for positive masses.

`PlanarPoints` and `PlanarSimilar`, in `lean/CentralConfigurations/Model/PhysicalSimilarity.lean`:

```lean
abbrev PlanarPoints (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def PlanarSimilar {n : ℕ} (p q : PlanarPoints n) : Prop :=
  ∃ s a b tx ty : ℝ, 0 < s ∧ a ^ 2 + b ^ 2 = 1 ∧
    (∀ k, q.1 k = s * (a * p.1 k + b * p.2 k) + tx) ∧
    (∀ k, q.2 k = s * (-b * p.1 k + a * p.2 k) + ty)
```

An $n$-tuple of points is given by its two coordinate vectors. `PlanarSimilar p q` says $q_k=sOp_k+t$ for all $k$, with $s>0$, $t=$ `(tx, ty)` and $O=\begin{pmatrix}a&b\\-b&a\end{pmatrix}\in\mathrm{SO}(2)$.

`physicalSimilaritySetoid` and `PhysicalSimilarityClass`, in `lean/CentralConfigurations/Model/PhysicalSimilarity.lean`:

```lean
def physicalSimilaritySetoid (n : ℕ) (mass : Fin n → ℝ) :
    Setoid (PhysicalCentralConfiguration n mass) where
  r p q := PlanarSimilar (p.x, p.y) (q.x, q.y)
  iseqv := ⟨fun _ => PlanarSimilar.refl _, fun h => h.symm, fun h h' => h.trans h'⟩

abbrev PhysicalSimilarityClass (n : ℕ) (mass : Fin n → ℝ) :=
  Quotient (physicalSimilaritySetoid n mass)
```

Two solutions are equivalent when their positions are properly similar; `PlanarSimilar.refl`, `.symm` and `.trans`, proved in the same file, make this an equivalence relation. `PhysicalSimilarityClass n mass` is the quotient type. Since the relation compares positions only, its elements correspond to the proper-similarity classes of position tuples that solve (1) for some center and multiplier, which are the classes of Theorem 1.1.

Every other name in these definitions (for example `Fin`, `ℕ`, `ℝ`, `Type*`, `CommRing`, `Real.sqrt`, products `×`, sums `∑ j` over all of `Fin n`, `Setoid`, `Quotient` and `Finite`) is from Lean and Mathlib.

## 3. Differences

Theorem 1.1 is `[exact]`. For the other numbered results, see `Paper.lean`.

## 4. Checking

```sh
cd lean
lake exe cache get
lake build
lake env lean ../Paper.lean
```

Each command exits with status 0. In `Paper.lean`, `#guard_msgs` checks that the declaration of Section 1 prints

```
'CentralConfigurations.FiveBody.finite_physical_classes_of_five_positive_masses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
