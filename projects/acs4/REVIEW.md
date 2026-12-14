# A three-letter obstruction to syzygy realization in the three-body problem: formal statements

Paths are relative to the project directory. In Lean the bodies A, B, C are `0, 1, 2 : Fin 3`, so `Middle (o.q t) 1` says that B is in the middle at time `t`.

## 1. Main theorems

### Theorem A

> Let $a,c>0$ and $0<\varepsilon\le 1/(100(a+c))$, and let the masses of $A$, $B$, $C$ be $(\varepsilon a,1,\varepsilon c)$. No solution with zero angular momentum and nonpositive energy has three consecutive syzygies with $B$ in the middle.

`ACS4.Short.short_exclusion_consecutive`, in `lean/ACS4/ShortMain.lean`:

```lean
theorem short_exclusion_consecutive {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) (o : NegOrbit (dominantMass a c ε)) {t1 t2 t3 : ℝ}
    (h12 : t1 < t2) (h23 : t2 < t3) (hdom : Icc t1 t3 ⊆ o.domain)
    (z1 : area (o.q t1) = 0) (z2 : area (o.q t2) = 0) (z3 : area (o.q t3) = 0)
    (gap : ∀ t ∈ Ioo t1 t3, t ≠ t2 → area (o.q t) ≠ 0)
    (m1 : Middle (o.q t1) 1) (m2 : Middle (o.q t2) 1) (m3 : Middle (o.q t3) 1) : False
```

The syzygies `t1 < t2 < t3` are consecutive as defined before Theorem A: the solution is defined on $[t_1,t_3]$, and $t_2$ is its only syzygy in $(t_1,t_3)$.

### Corollary B

> Let $a$, $c$, $\varepsilon$ be as in Theorem A. At the masses $(\varepsilon a,1,\varepsilon c)$, no syzygy sequence containing three consecutive letters $B$ is realized by a collision-free solution in any of the three senses of ACS Problem 4, made precise in Definition 4.2. Hence, in each of the three senses, the statement that every syzygy sequence is realized at every positive mass triple is false.

`ACS4.Short.short_corollary_B`, in `lean/ACS4/ShortMain.lean`:

```lean
theorem short_corollary_B {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) :
    (∀ (o : NegOrbit (dominantMass a c ε)) (w : ℤ → Body),
        (∃ k : ℤ, w k = 1 ∧ w (k + 1) = 1 ∧ w (k + 2) = 1) →
        ¬ RealizesBiInfinite o w ∧ ¬ RealizesPeriodic o w) ∧
    (∀ (o : NegOrbit (dominantMass a c ε)) {n : ℕ} (w : Fin n → Body),
        (∃ (k : ℕ) (h : k + 2 < n), w ⟨k, by omega⟩ = 1 ∧ w ⟨k + 1, by omega⟩ = 1 ∧
          w ⟨k + 2, h⟩ = 1) →
        (∀ a' b' : ℝ, ¬ RealizesFiniteOn o w a' b') ∧ ¬ RealizesFiniteACS o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, ∃ o : NegOrbit m, RealizesBiInfinite o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, (∃ p : ℤ, 0 < p ∧ ∀ k, w (k + p) = w k) →
      ∃ o : NegOrbit m, RealizesPeriodic o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ (n : ℕ) (w : Fin n → Body),
      ∃ o : NegOrbit m, RealizesFiniteACS o w)
```

The first two conjuncts are the first sentence, for the bi-infinite, periodic and both finite notions; the last three are the second sentence.

### Theorem C

> Let $m_A,m_B,m_C>0$. Every word of length two is realized on a compact interval by a solution with zero angular momentum and negative energy.

`ACS4.Two.universal_two`, in `lean/ACS4/TwoMain.lean`:

```lean
theorem universal_two : UniversalWords 2
```

## 2. Definitions

All in namespace `ACS4`, in `lean/ACS4/Model.lean`:

```lean
abbrev Body := Fin 3
abbrev Mass := Body → ℝ
abbrev State := Body → ℂ
```

Bodies are `0, 1, 2`; masses are real and positions complex numbers.

```lean
def PositiveMass (m : Mass) : Prop := ∀ i, 0 < m i

def CollisionFree (q : State) : Prop := Function.Injective q

def area (q : State) : ℝ := (star (q 1 - q 0) * (q 2 - q 0)).im
```

All masses are positive; the three positions are distinct. `star` is complex conjugation, so `area q` is $(q_B-q_A)\times(q_C-q_A)$, the function $\operatorname{area}$ of Section 2.2.

```lean
def Middle (q : State) (i : Body) : Prop :=
  ∃ j k : Body, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ q i = (1 - θ) • q j + θ • q k
```

Body `i` lies on the open segment between the other two.

```lean
def force (m : Mass) (q : State) (i : Body) : ℂ :=
  ∑ j : Body, if j = i then 0 else (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

def energy (m : Mass) (q v : State) : ℝ :=
  (∑ i : Body, m i * ‖v i‖ ^ 2) / 2 -
    ∑ i : Body, ∑ j : Body, if i < j then m i * m j / ‖q j - q i‖ else 0

def angularMomentum (m : Mass) (q v : State) : ℝ :=
  ∑ i : Body, m i * (star (q i) * v i).im
```

The right-hand side of Newton's equations (1), the energy $H$ and the angular momentum $J$ of Section 2.1. Lean sets $x/0=0$; this case does not arise, since solutions below are collision-free.

```lean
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
```

A solution in the sense of Definition 2.1 with velocity `v`, $J=0$ and $H=-1$. The domain is an open set rather than an open interval; the realizations below use only a compact interval inside it, and on the component interval containing it `q` is a solution of Definition 2.1. By Lemma 2.2(iii), every solution of negative energy is rescaled to energy $-1$ without changing syzygies or middle bodies.

```lean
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
```

`Realizes o w` is the realization of the word $w_1\cdots w_n$ on the compact interval $[t',t'']=$ `[lo, hi]` defined before Theorem C: non-collinear endpoints, and the syzygies in the interval are exactly $n$ transverse instants in increasing order with $w_\nu$ in the middle. `UniversalWords n` says that at every positive mass triple every word of length $n$ is realized by a solution with $J=0$ and $H=-1$.

```lean
def dominantMass (a c ε : ℝ) : Mass := ![ε * a, 1, ε * c]
```

The masses $(\varepsilon a,1,\varepsilon c)$ of $(A,B,C)$.

In namespace `ACS4.Short`, in `lean/ACS4/ShortACSProblem4.lean`:

```lean
structure NegOrbit (m : Mass) where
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
  negativeEnergy : ∃ E : ℝ, E < 0 ∧ ∀ t ∈ domain, energy m (q t) (v t) = E
```

As `Orbit`, with a constant negative energy `E` in place of $-1$: the solutions with $J=0$ and $H<0$ of Theorem A and Definition 4.2.

```lean
def RealizesBiInfinite {m : Mass} (o : NegOrbit m) (w : ℤ → Body) : Prop :=
  o.domain = Set.univ ∧
    ∃ times : ℤ → ℝ, StrictMono times ∧
      (∀ t, area (o.q t) = 0 ↔ ∃ k, times k = t) ∧
      ∀ k, Middle (o.q (times k)) (w k)

def RealizesPeriodic {m : Mass} (o : NegOrbit m) (w : ℤ → Body) : Prop :=
  RealizesBiInfinite o w ∧ (∃ p : ℤ, 0 < p ∧ ∀ k, w (k + p) = w k) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ∀ t, o.q (t + T) = ω • o.q t ∧ o.v (t + T) = ω • o.v t
```

Definition 4.2(i) and (ii), with $\Omega=\mathbb R$, $\varpi=$ `T` and $\mathfrak r=$ `ω`. `RealizesPeriodic` also asks `o.v (t + T) = ω • o.v t`; since the domain is $\mathbb R$, this follows from the position condition by differentiation, so the notion is that of Definition 4.2(ii).

```lean
def RealizesFiniteOn {m : Mass} (o : NegOrbit m) {n : ℕ} (w : Fin n → Body) (a b : ℝ) : Prop :=
  a < b ∧ Ioo a b ⊆ o.domain ∧
    ∃ times : Fin n → ℝ, StrictMono times ∧ (∀ i, times i ∈ Ioo a b) ∧
      (∀ t ∈ Ioo a b, area (o.q t) = 0 ↔ ∃ i, times i = t) ∧
      ∀ i, Middle (o.q (times i)) (w i)

def EquilateralTotalCollisionAt {m : Mass} (o : NegOrbit m) (b : ℝ) : Prop :=
  (∀ i, Tendsto (fun t => o.q t i) (𝓝[<] b) (𝓝 0)) ∧
  Tendsto (fun t => ‖o.q t 0 - o.q t 1‖ / ‖o.q t 1 - o.q t 2‖) (𝓝[<] b) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 1 - o.q t 2‖ / ‖o.q t 2 - o.q t 0‖) (𝓝[<] b) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 2 - o.q t 0‖ / ‖o.q t 0 - o.q t 1‖) (𝓝[<] b) (𝓝 1)

def EquilateralTotalCollisionAtLeft {m : Mass} (o : NegOrbit m) (a : ℝ) : Prop :=
  (∀ i, Tendsto (fun t => o.q t i) (𝓝[>] a) (𝓝 0)) ∧
  Tendsto (fun t => ‖o.q t 0 - o.q t 1‖ / ‖o.q t 1 - o.q t 2‖) (𝓝[>] a) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 1 - o.q t 2‖ / ‖o.q t 2 - o.q t 0‖) (𝓝[>] a) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 2 - o.q t 0‖ / ‖o.q t 0 - o.q t 1‖) (𝓝[>] a) (𝓝 1)

def RealizesFiniteACS {m : Mass} (o : NegOrbit m) {n : ℕ} (w : Fin n → Body) : Prop :=
  ∃ a b : ℝ, RealizesFiniteOn o w a b ∧ EquilateralTotalCollisionAtLeft o a ∧
    EquilateralTotalCollisionAt o b
```

Definition 4.2(iii) on $I=(a,b)$: `RealizesFiniteOn` lists the syzygies in $I$, and `RealizesFiniteACS` adds that as $t\to a^+$ and $t\to b^-$ (the filters `𝓝[>] a` and `𝓝[<] b`) all bodies tend to the origin and the three ratios of mutual distances tend to $1$.

## 3. Differences

- Theorem A: for negative energy; $H=0$ is proved in the text only.

Corollary B and Theorem C are `[exact]`. For the other numbered results, see `Paper.lean`.

## 4. Checking

```sh
cd lean
lake exe cache get
lake build
lake env lean ../Paper.lean
```

Each command exits with status 0. In `Paper.lean`, `#guard_msgs` checks that each of the three declarations of Section 1 prints

```
'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```
