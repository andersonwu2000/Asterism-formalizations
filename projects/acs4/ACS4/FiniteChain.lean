import ACS4.Switching

noncomputable section
namespace ACS4
open Filter Topology

inductive NearestSide where
  | A | C
  deriving DecidableEq

def Orbit.nearestAt {m : Mass} (o : Orbit m) (side : NearestSide) (t : ℝ) : Prop :=
  match side with
  | .A => ‖o.q t 0-o.q t 1‖ ≤ ‖o.q t 2-o.q t 1‖
  | .C => ‖o.q t 2-o.q t 1‖ ≤ ‖o.q t 0-o.q t 1‖

def Orbit.coneAt {m : Mass} (o : Orbit m) (side : NearestSide) (t : ℝ) : Prop :=
  match side with
  | .A => o.angularSeparation t < Real.pi/3 ∧ o.innerAngular t < 0 ∧
      o.innerMagnitude t ≤ angleEnvelope (m 0/(m 0+m 1)) (Real.pi/12)
  | .C => o.angularSeparation t < Real.pi/3 ∧ 0 < o.outerAngular t ∧
      o.outerMagnitude t ≤ angleEnvelope (m 2/(m 2+m 1)) (Real.pi/12)

theorem Orbit.propagate_fixed_side {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    (side : NearestSide) {a b : ℝ} (hab : a ≤ b)
    (hdom : Set.Icc a b ⊆ o.domain)
    (hn : ∀ t ∈ Set.Icc a b, o.nearestAt side t)
    (hcross : ∀ t ∈ Set.Icc a b,
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hstart : o.coneAt side a) : ∀ t ∈ Set.Icc a b, o.coneAt side t := by
  cases side with
  | A =>
    have h := o.fixed_nearest_cone_invariance hm ha4 hab hdom hn hcross hstart.1 hstart.2.1 hstart.2.2
    intro t ht
    exact ⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2.trans hstart.2.2⟩
  | C =>
    have h := o.outer_fixed_nearest_cone_invariance hm hc4 hab hdom hn hcross hstart.1 hstart.2.1 hstart.2.2
    intro t ht
    exact ⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2.trans hstart.2.2⟩

theorem Orbit.transfer_side {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    (old new : NearestSide) {t : ℝ} (ht : t ∈ o.domain)
    (hold : o.nearestAt old t) (hnew : o.nearestAt new t)
    (hfuture : ∀ᶠ s in 𝓝[Set.Ioi t] t, o.nearestAt new s)
    (hcross : cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hstart : o.coneAt old t) : o.coneAt new t := by
  cases old <;> cases new
  · exact hstart
  · exact o.inner_to_outer_launch hm ha4 hc4 ht (le_antisymm hold hnew)
      hfuture hcross hstart.1 hstart.2.1 hstart.2.2
  · exact o.outer_to_inner_launch hm ha4 hc4 ht (le_antisymm hnew hold)
      hfuture hcross hstart.1 hstart.2.1 hstart.2.2
  · exact hstart

/-- Propagation through an arbitrary finite sequence of ordinary fixed-nearest
segments. Existence of such a partition is deliberately not assumed elsewhere
or hidden in an orbit definition. -/
theorem Orbit.finite_cone_chain {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    (n : ℕ) (time : ℕ → ℝ) (side : ℕ → NearestSide)
    (hstep : ∀ i < n, time i < time (i+1))
    (hdom : ∀ i < n, Set.Icc (time i) (time (i+1)) ⊆ o.domain)
    (hn : ∀ i < n, ∀ t ∈ Set.Icc (time i) (time (i+1)), o.nearestAt (side i) t)
    (hcross : ∀ i < n, ∀ t ∈ Set.Icc (time i) (time (i+1)),
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (hstart : o.coneAt (side 0) (time 0)) :
    ∀ i < n, ∀ t ∈ Set.Icc (time i) (time (i+1)), o.coneAt (side i) t := by
  have hentry : ∀ i < n, o.coneAt (side i) (time i) := by
    intro i
    induction i with
    | zero => intro _; exact hstart
    | succ i ih =>
      intro hi
      have hip : i < n := by omega
      have hprev := o.propagate_fixed_side hm ha4 hc4 (side i) (hstep i hip).le
        (hdom i hip) (hn i hip) (hcross i hip) (ih hip)
        (time (i+1)) ⟨(hstep i hip).le,le_rfl⟩
      have hright : time (i+1) < time (i+1+1) := hstep (i+1) hi
      have hfuture : ∀ᶠ s in 𝓝[Set.Ioi (time (i+1))] (time (i+1)),
          o.nearestAt (side (i+1)) s := by
        filter_upwards [Ioo_mem_nhdsGT hright] with s hs
        exact hn (i+1) hi s ⟨hs.1.le,hs.2.le⟩
      exact o.transfer_side hm ha4 hc4 (side i) (side (i+1))
        (hdom (i+1) hi ⟨le_rfl,hright.le⟩)
        (hn i hip _ ⟨(hstep i hip).le,le_rfl⟩)
        (hn (i+1) hi _ ⟨le_rfl,hright.le⟩) hfuture
        (hcross (i+1) hi _ ⟨le_rfl,hright.le⟩) hprev
  intro i hi
  exact o.propagate_fixed_side hm ha4 hc4 (side i) (hstep i hi).le
    (hdom i hi) (hn i hi) (hcross i hi) (hentry i hi)

end ACS4
