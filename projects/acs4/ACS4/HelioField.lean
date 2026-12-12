import ACS4.GenericContinuation
import ACS4.KeplerReference
import ACS4.Model

/-!
# Heliocentric (relative to body 1) vector field of the dominant-mass problem

State `(u, du, v, dv)` with `u = q 0 - q 1`, `v = q 2 - q 1`.  The field is `C¹` away from the
collisions `u = 0`, `v = 0`, `v = u`; orbits of `dominantMass a c ε` solve it; at `ε = 0` it
splits into two unit Kepler problems; and nearby solutions are continued and compared along a
reference solution of the `ε = 0` field.
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-- Heliocentric state `(u, du, v, dv)`. -/
abbrev HState := ℂ × ℂ × ℂ × ℂ

/-- `w / ‖w‖^3` (real scalar). -/
def kern (w : ℂ) : ℂ := ((‖w‖ ^ 3)⁻¹ : ℝ) • w

theorem kern_neg (w : ℂ) : kern (-w) = -kern w := by
  simp [kern]

/-- The heliocentric field. -/
def helioField (a c ε : ℝ) (s : HState) : HState :=
  (s.2.1,
   -(1 + ε * a) • kern s.1 + (ε * c) • (kern (s.2.2.1 - s.1) - kern s.2.2.1),
   s.2.2.2,
   -(1 + ε * c) • kern s.2.2.1 + (ε * a) • (kern (s.1 - s.2.2.1) - kern s.1))

/-- No collision: `u ≠ 0`, `v ≠ 0`, `v ≠ u`. -/
def HelioFree (s : HState) : Prop := s.1 ≠ 0 ∧ s.2.2.1 ≠ 0 ∧ s.2.2.1 ≠ s.1

/-- The collision-free set of `ℝ × HState`. -/
def helioDomain : Set (ℝ × HState) := {x | HelioFree x.2}

theorem isOpen_helioDomain : IsOpen helioDomain := by
  have h1 : IsOpen {x : ℝ × HState | x.2.1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × HState | x.2.2.2.1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have h3 : IsOpen {x : ℝ × HState | x.2.2.2.1 ≠ x.2.1} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem mem_helioDomain {x : ℝ × HState} :
    x ∈ helioDomain ↔ x.2.1 ≠ 0 ∧ x.2.2.2.1 ≠ 0 ∧ x.2.2.2.1 ≠ x.2.1 := Iff.rfl

theorem contDiffAt_kern {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ} {x : X}
    (hf : ContDiffAt ℝ 1 f x) (h : f x ≠ 0) : ContDiffAt ℝ 1 (fun y => kern (f y)) x := by
  have hn : ContDiffAt ℝ 1 (fun y => ‖f y‖) x := (contDiffAt_norm ℝ h).comp x hf
  have hn3 : ContDiffAt ℝ 1 (fun y => ‖f y‖ ^ 3) x := hn.pow 3
  have hne : ‖f x‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 h)
  exact hn3.inv hne |>.smul hf

theorem contDiffAt_helioField (a c : ℝ) (x : ℝ × HState) (hu : x.2.1 ≠ 0)
    (hv : x.2.2.2.1 ≠ 0) (huv : x.2.2.2.1 ≠ x.2.1) :
    ContDiffAt ℝ 1 (fun x : ℝ × HState => helioField a c x.1 x.2) x := by
  have cu : ContDiff ℝ 1 (fun x : ℝ × HState => x.2.1) := by fun_prop
  have cdu : ContDiff ℝ 1 (fun x : ℝ × HState => x.2.2.1) := by fun_prop
  have cv : ContDiff ℝ 1 (fun x : ℝ × HState => x.2.2.2.1) := by fun_prop
  have cdv : ContDiff ℝ 1 (fun x : ℝ × HState => x.2.2.2.2) := by fun_prop
  have ce : ContDiff ℝ 1 (fun x : ℝ × HState => x.1) := by fun_prop
  have ku := contDiffAt_kern (cu.contDiffAt (x := x)) hu
  have kv := contDiffAt_kern (cv.contDiffAt (x := x)) hv
  have kvu := contDiffAt_kern ((cv.sub cu).contDiffAt (x := x)) (sub_ne_zero.2 huv)
  have kuv := contDiffAt_kern ((cu.sub cv).contDiffAt (x := x))
    (sub_ne_zero.2 (Ne.symm huv))
  have hA : ContDiffAt ℝ 1 (fun x : ℝ × HState => 1 + x.1 * a) x :=
    (contDiffAt_const.add (ce.mul contDiff_const).contDiffAt)
  have hC : ContDiffAt ℝ 1 (fun x : ℝ × HState => 1 + x.1 * c) x :=
    (contDiffAt_const.add (ce.mul contDiff_const).contDiffAt)
  have hA' : ContDiffAt ℝ 1 (fun x : ℝ × HState => x.1 * a) x :=
    (ce.mul contDiff_const).contDiffAt
  have hC' : ContDiffAt ℝ 1 (fun x : ℝ × HState => x.1 * c) x :=
    (ce.mul contDiff_const).contDiffAt
  unfold helioField
  refine ContDiffAt.prodMk cdu.contDiffAt (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk
    cdv.contDiffAt ?_))
  · exact (hA.neg.smul ku).add (hC'.smul (kvu.sub kv))
  · exact (hC.neg.smul kv).add (hA'.smul (kuv.sub ku))

/-- For frozen `ε`, the field is `C¹` at collision-free states. -/
theorem contDiffAt_helioField_fixed (a c ε : ℝ) (s : HState) (h : HelioFree s) :
    ContDiffAt ℝ 1 (helioField a c ε) s := by
  have := contDiffAt_helioField a c (ε, s) h.1 h.2.1 h.2.2
  exact this.comp s (contDiffAt_const.prodMk contDiffAt_id)

/-! ### Orbit bridge -/

/-- Relative state of an orbit with respect to body 1. -/
def relState {m : Mass} (o : Orbit m) (t : ℝ) : HState :=
  (o.q t 0 - o.q t 1, o.v t 0 - o.v t 1, o.q t 2 - o.q t 1, o.v t 2 - o.v t 1)

theorem force_rel_dominant (a c ε : ℝ) (q : State) :
    (force (dominantMass a c ε) q 0 - force (dominantMass a c ε) q 1,
      force (dominantMass a c ε) q 2 - force (dominantMass a c ε) q 1) =
    ((helioField a c ε (q 0 - q 1, 0, q 2 - q 1, 0)).2.1,
      (helioField a c ε (q 0 - q 1, 0, q 2 - q 1, 0)).2.2.2) := by
  have hm : ∀ (r : ℝ) (w : ℂ), (r / ‖w‖ ^ 3) • w = r • kern w := by
    intro r w
    simp only [kern, div_eq_mul_inv, mul_smul]
  have k1 : kern (q 1 - q 0) = -kern (q 0 - q 1) := by
    rw [← kern_neg]; congr 1; ring
  have k4 : kern (q 1 - q 2) = -kern (q 2 - q 1) := by
    rw [← kern_neg]; congr 1; ring
  have k2 : kern (q 2 - q 0) = kern ((q 2 - q 1) - (q 0 - q 1)) := by
    congr 1; ring
  have k3 : kern (q 0 - q 2) = kern ((q 0 - q 1) - (q 2 - q 1)) := by
    congr 1; ring
  simp only [force, Fin.sum_univ_three, dominantMass, hm, helioField]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false, Fin.reduceEq, one_ne_zero]
  rw [k1, k2, k3, k4]
  refine Prod.ext ?_ ?_
  · simp only
    module
  · simp only
    module

theorem relState_hasDerivAt {a c ε : ℝ} (o : Orbit (dominantMass a c ε)) {t : ℝ}
    (ht : t ∈ o.domain) :
    HasDerivAt (relState o) (helioField a c ε (relState o t)) t := by
  have h0 := o.relative_position_deriv ht 0 1
  have h2 := o.relative_position_deriv ht 2 1
  have g0 := o.relative_velocity_deriv ht 0 1
  have g2 := o.relative_velocity_deriv ht 2 1
  have hf := force_rel_dominant a c ε (o.q t)
  have hf1 := congrArg Prod.fst hf
  have hf2 := congrArg Prod.snd hf
  have key : HasDerivAt (relState o)
      (o.v t 0 - o.v t 1, force (dominantMass a c ε) (o.q t) 0 -
        force (dominantMass a c ε) (o.q t) 1, o.v t 2 - o.v t 1,
        force (dominantMass a c ε) (o.q t) 2 - force (dominantMass a c ε) (o.q t) 1) t :=
    h0.prodMk (g0.prodMk (h2.prodMk g2))
  convert key using 1
  simp only [relState, helioField] at *
  rw [hf1, hf2]

theorem relState_free {a c ε : ℝ} (o : Orbit (dominantMass a c ε)) {t : ℝ}
    (ht : t ∈ o.domain) : HelioFree (relState o t) := by
  have inj := o.noCollision t ht
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : o.q t 0 = o.q t 1 := sub_eq_zero.1 h
    exact absurd (inj this) (by decide)
  · intro h
    have : o.q t 2 = o.q t 1 := sub_eq_zero.1 h
    exact absurd (inj this) (by decide)
  · intro h
    have : o.q t 2 = o.q t 0 := by
      have := sub_left_inj.1 h
      exact this
    exact absurd (inj this) (by decide)

/-! ### The `ε = 0` field: two unit Kepler problems -/

theorem kepler_pair_hasDerivAt (a c : ℝ) (X VX Y VY : ℝ → ℂ) (t : ℝ)
    (hX : HasDerivAt X (VX t) t) (hVX : HasDerivAt VX (-(1 / ‖X t‖ ^ 3) • X t) t)
    (hY : HasDerivAt Y (VY t) t) (hVY : HasDerivAt VY (-(1 / ‖Y t‖ ^ 3) • Y t) t) :
    HasDerivAt (fun s => (X s, VX s, Y s, VY s)) (helioField a c 0 (X t, VX t, Y t, VY t)) t := by
  have key := hX.prodMk (hVX.prodMk (hY.prodMk hVY))
  convert key using 1
  simp [helioField, kern, one_div, neg_smul]

/-! ### Comparison with a reference solution of the `ε = 0` field -/

/-- Uniqueness on `[0,T']` among collision-free solutions of `helioField a c ε`. -/
theorem helio_unique (a c ε : ℝ) {T' : ℝ} (hT' : 0 < T') (Z Z' : ℝ → HState)
    (hZ : ∀ t ∈ Icc (0:ℝ) T', HasDerivAt Z (helioField a c ε (Z t)) t)
    (hZ' : ∀ t ∈ Icc (0:ℝ) T', HasDerivAt Z' (helioField a c ε (Z' t)) t)
    (hf : ∀ t ∈ Icc (0:ℝ) T', HelioFree (Z t)) (h0 : Z 0 = Z' 0) :
    EqOn Z Z' (Icc 0 T') :=
  Generic.eqOn_Icc_of_solutions (helioField a c ε) hT' Z Z'
    (fun t ht => contDiffAt_helioField_fixed a c ε _ (hf t ht)) hZ hZ' h0

/-- Nearby solutions along a reference solution of the `ε = 0` field: for `|ε|` and the initial
distance small there is a collision-free solution on `[0,T]` within `ρ` of the reference, and
it is the only collision-free solution with that datum on any `[0,T']`, `T' ≤ T`. -/
theorem helio_comparison (a c : ℝ) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) (γ : ℝ → HState)
    (hγ : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt γ (helioField a c 0 (γ t)) t ∧ HelioFree (γ t))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∀ ε : ℝ, |ε| < δ → ∀ s₀ : HState, dist s₀ (γ 0) < δ →
      ∃ ζ : ℝ → HState, ζ 0 = s₀ ∧
        (∀ t ∈ Icc (0:ℝ) T, HasDerivAt ζ (helioField a c ε (ζ t)) t) ∧
        (∀ t ∈ Icc (0:ℝ) T, HelioFree (ζ t)) ∧
        (∀ t ∈ Icc (0:ℝ) T, dist (ζ t) (γ t) < ρ) ∧
        (∀ T' : ℝ, 0 < T' → T' ≤ T → ∀ ζ' : ℝ → HState, ζ' 0 = s₀ →
          (∀ t ∈ Icc (0:ℝ) T', HasDerivAt ζ' (helioField a c ε (ζ' t)) t) →
          (∀ t ∈ Icc (0:ℝ) T', HelioFree (ζ' t)) →
          EqOn ζ' ζ (Icc 0 T')) := by
  have hf : ∀ x ∈ helioDomain, ContDiffAt ℝ 1 (fun x : ℝ × HState => helioField a c x.1 x.2) x :=
    fun x hx => contDiffAt_helioField a c x hx.1 hx.2.1 hx.2.2
  have hγ' : ∀ t ∈ Ioo (-η) (T + η),
      HasDerivAt γ (helioField a c 0 (γ t)) t ∧ ((0:ℝ), γ t) ∈ helioDomain :=
    fun t ht => ⟨(hγ t ht).1, (hγ t ht).2⟩
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, Ξ, hsol, -⟩ := Generic.parameterized_finite_continuation
    (fun ε s => helioField a c ε s) helioDomain isOpen_helioDomain hf 0 γ hT hη hγ'
  obtain ⟨δ₂, hδ₂, hprox⟩ := Generic.parameterized_all_solution_proximity
    (fun ε s => helioField a c ε s) helioDomain isOpen_helioDomain hf 0 γ hT hη hγ' hρ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε s₀ hs₀ => ?_⟩
  have hεb : ε ∈ Metric.ball (0:ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hε (min_le_left _ _)
  have hεb2 : ε ∈ Metric.ball (0:ℝ) δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hε (min_le_right _ _)
  have hsb : s₀ ∈ Metric.ball (γ 0) δ₁ := lt_of_lt_of_le hs₀ (min_le_left _ _)
  have hsb2 : s₀ ∈ Metric.ball (γ 0) δ₂ := lt_of_lt_of_le hs₀ (min_le_right _ _)
  obtain ⟨h0, hd⟩ := hsol ε hεb s₀ hsb
  have hIcc : Icc (0:ℝ) T ⊆ Ioo (-ε₁) (T + ε₁) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hder : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt (Ξ ε s₀) (helioField a c ε (Ξ ε s₀ t)) t :=
    fun t ht => (hd t (hIcc ht)).2
  have hp := hprox ε hεb2 (Ξ ε s₀) (by rw [h0]; exact hsb2) hder
  refine ⟨Ξ ε s₀, h0, hder, fun t ht => (hp t ht).1, fun t ht => (hp t ht).2, ?_⟩
  intro T' hT' hT'T ζ' hζ0 hζ' hfree t ht
  exact helio_unique a c ε hT' ζ' (Ξ ε s₀) hζ' (fun t ht => hder t ⟨ht.1, ht.2.trans hT'T⟩)
    hfree (hζ0.trans h0.symm) ht

end ACS4
