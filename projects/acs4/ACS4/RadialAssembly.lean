import ACS4.SeparatedOrbit
import ACS4.SingularSequence

/-!
# Assembly of the radial exclusion from the simultaneous radial fall

`radial_wing_cases'` splits the radial limit data into the four separated cases and the identical
case.  The A-forward separated case is `separated_orbit_A`; the other three separated cases follow
by time reversal and by exchanging the outer bodies.  The remaining identical case is
`SimultaneousRadialExclusion` (stated, not proved here).
-/

noncomputable section
namespace ACS4

/-- The simultaneous radial fall (identical limiting radial states). Stated, not proved here. -/
def SimultaneousRadialExclusion : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∀ A : ℝ, A^2/2 - 2 ≤ 0 →
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-((1/2 : ℝ) : ℂ), (A : ℂ), ((1/2 : ℝ) : ℂ), ((-A : ℝ) : ℂ)) < δ → False

/-- Exclusion of a forward wing near a reference state (mass given by an equation). -/
def SepExcl (a c x₀ y₀ A B : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ → ∀ (m : Mass), m = dominantMass a c ε →
    ∀ (o : Orbit m) (t₀ t₂ x y : ℝ), 0 < x → 0 < y →
    o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
    o.BWing t₀ t₂ → (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
    dist (cState o t₀ x y) (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ)) < δ → False

/-- Exclusion of a doubly-winged orbit near a reference state. -/
def FullExcl (a c x₀ y₀ A B : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ → ∀ (m : Mass), m = dominantMass a c ε →
    ∀ (o : Orbit m) (t₀ t₂ tb x y : ℝ), 0 < x → 0 < y →
    o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
    o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) → (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
    dist (cState o t₀ x y) (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ)) < δ → False

theorem sepExcl_of_A (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (x₀ y₀ A B : ℝ)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hsum : x₀ + y₀ = 1) (hsep : RadialSepAFwd' x₀ y₀ A B) :
    SepExcl a c x₀ y₀ A B := by
  obtain ⟨δ, hδ, h⟩ := separated_orbit_A a c ha hc x₀ y₀ A B hx₀ hy₀ hsum hsep
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hlt m hm
  subst hm
  exact h ε hε hlt

theorem fullExcl_of_sep {a c x₀ y₀ A B : ℝ} (h : SepExcl a c x₀ y₀ A B) :
    FullExcl a c x₀ y₀ A B := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hlt m hm o t₀ t₂ tb x y hx hy h0 h2 hw _ hd
  exact h ε hε hlt m hm o t₀ t₂ x y hx hy h0 h2 hw hd

/-! ## Time reversal -/

/-- Negate the two velocity entries. -/
def negVel (p : HState) : HState := (p.1, -p.2.1, p.2.2.1, -p.2.2.2)

theorem dist_negVel (p q : HState) : dist (negVel p) (negVel q) = dist p q := by
  simp [negVel, Prod.dist_eq, dist_neg_neg]

theorem fullExcl_of_rev {a c x₀ y₀ A B : ℝ} (h : SepExcl a c x₀ y₀ A B) :
    FullExcl a c x₀ y₀ (-A) (-B) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hlt m hm o t₀ t₂ tb x y hx hy h0 h2 hw hr hd hdist
  refine h ε hε hlt m hm o.reverse (-t₀) (-tb) x y hx hy (o.reverse_q_diff_real h0 h2).1
    (o.reverse_q_diff_real h0 h2).2 hr ?_ ?_
  · have e : o.reverse.v (-t₀) = fun i => -o.v t₀ i := funext (Orbit.reverse_v_neg o t₀)
    rw [e]
    intro hz
    apply hd
    simp only [Complex.sub_im, Complex.neg_im] at hz ⊢
    linarith
  · have e : cState o.reverse (-t₀) x y = negVel (cState o t₀ x y) := cState_reverse o t₀ x y
    have e2 : (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ)) =
        negVel (-(x₀ : ℂ), ((-A : ℝ) : ℂ), (y₀ : ℂ), ((-B : ℝ) : ℂ)) := by
      simp [negVel]
    rw [e, e2, dist_negVel]
    exact hdist

/-! ## Exchange of the outer bodies -/

/-- The coordinate permutation induced by the exchange of the outer bodies. -/
def swapSt (p : HState) : HState :=
  (-star p.2.2.1, -star p.2.2.2, -star p.1, -star p.2.1)

theorem dist_swapSt (p q : HState) : dist (swapSt p) (swapSt q) = dist p q := by
  simp only [swapSt, Prod.dist_eq, dist_neg_neg, Complex.star_def, Complex.dist_conj_conj]
  ac_rfl

theorem Sf_pos (a c ε σ : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε) (h0 : 0 < σ) (h1 : σ < 1) :
    0 < Sf a c ε σ := by
  unfold Sf Kf
  have : 0 < 1 - σ := by linarith
  positivity

theorem im_v_ne_of_flip (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hw : o.BWing t₀ t₂) (hd : (o.v t₀ 0 - o.v t₀ 1).im ≠ 0) :
    (o.v t₀ 2 - o.v t₀ 1).im ≠ 0 := by
  obtain ⟨h1, -⟩ := orbit_facts a c ε ha hc he o hx hy h0 h2 hw hd
  have hS := Sf_pos a c ε (bmSigma x y) ha hc he (bmSigma_pos hx hy) (bmSigma_lt_one hx hy)
  have hr : 0 < bmLam x y / bmKapLam x y := div_pos (bmLam_pos hx hy) (bmKapLam_pos hx hy)
  have e1 : (cdv o t₀ x y).im = (bmLam x y / bmKapLam x y) * (o.v t₀ 2 - o.v t₀ 1).im := by
    unfold cdv
    rw [bmv_zero]
    simp [Complex.real_smul]
    ring
  have e2 : (bmdu o t₀ x y).im = (bmLam x y / bmKapLam x y) * (o.v t₀ 0 - o.v t₀ 1).im := by
    rw [bmdu_eq]
    simp [Complex.real_smul]
  intro hz
  rw [hz, mul_zero] at e1
  rw [e1, e2] at h1
  have hne : Sf a c ε (bmSigma x y) * ((bmLam x y / bmKapLam x y) *
      (o.v t₀ 0 - o.v t₀ 1).im) ≠ 0 :=
    mul_ne_zero hS.ne' (mul_ne_zero hr.ne' hd)
  exact hne h1.symm

/-- The exchanged orbit. -/
def exch {m : Mass} (o : Orbit m) : Orbit (flipMass m) :=
  o.flip.rotate (-1) (by simp)

theorem exch_q {m : Mass} (o : Orbit m) (t : ℝ) (i : Body) :
    (exch o).q t i = -star (o.q t (outerSwap i)) := by
  simp [exch, Orbit.rotate, Orbit.flip, flipState]

theorem exch_v {m : Mass} (o : Orbit m) (t : ℝ) (i : Body) :
    (exch o).v t i = -star (o.v t (outerSwap i)) := by
  simp [exch, Orbit.rotate, Orbit.flip, flipState]

theorem exch_wing {m : Mass} {o : Orbit m} {t₀ t₂ : ℝ} (h : o.BWing t₀ t₂) :
    (exch o).BWing t₀ t₂ :=
  h.flip.rotate (-1) (by simp)

theorem exch_reverse_wing {m : Mass} {o : Orbit m} {t₀ t₂ : ℝ} (h : o.reverse.BWing t₀ t₂) :
    (exch o).reverse.BWing t₀ t₂ :=
  (Orbit.reverse_flip_BWing h).rotate (-1) (by simp)

theorem exch_cState {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    cState (exch o) t₀ y x = swapSt (cState o t₀ x y) := by
  have hl : bmLam y x = bmLam x y := by unfold bmLam; rw [add_comm]
  have hk : bmKapLam y x = bmKapLam x y := by unfold bmKapLam; rw [hl]
  unfold cState swapSt
  simp only [bmq_zero, bmv_zero, hl, hk, Pi.smul_apply, exch_q, exch_v, Complex.real_smul,
    outerSwap_zero, outerSwap_one, outerSwap_two]
  simp [star_mul', star_sub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem fullExcl_of_flip {a c x₀ y₀ A B : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : FullExcl c a y₀ x₀ (-B) (-A)) : FullExcl a c x₀ y₀ A B := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hlt m hm o t₀ t₂ tb x y hx hy h0 h2 hw hr hd hdist
  subst hm
  have hq0 : (exch o).q t₀ 0 - (exch o).q t₀ 1 = -(y : ℂ) := by
    rw [exch_q, exch_q]
    simp only [outerSwap_zero, outerSwap_one]
    have : star (o.q t₀ 2) - star (o.q t₀ 1) = star (o.q t₀ 2 - o.q t₀ 1) := (star_sub _ _).symm
    rw [show -star (o.q t₀ 2) - -star (o.q t₀ 1) = -(star (o.q t₀ 2) - star (o.q t₀ 1)) by ring,
      this, h2]
    simp
  have hq2 : (exch o).q t₀ 2 - (exch o).q t₀ 1 = (x : ℂ) := by
    rw [exch_q, exch_q]
    simp only [outerSwap_two, outerSwap_one]
    have : star (o.q t₀ 0) - star (o.q t₀ 1) = star (o.q t₀ 0 - o.q t₀ 1) := (star_sub _ _).symm
    rw [show -star (o.q t₀ 0) - -star (o.q t₀ 1) = -(star (o.q t₀ 0) - star (o.q t₀ 1)) by ring,
      this, h0]
    simp
  have hmo : flipMass (dominantMass a c ε) = dominantMass c a ε := flipMass_dominantMass a c ε
  refine h ε hε hlt (flipMass (dominantMass a c ε)) hmo.symm.symm (exch o) t₀ t₂ tb y x hy hx hq0
    hq2 (exch_wing hw) (exch_reverse_wing hr) ?_ ?_
  · have hv : (exch o).v t₀ 0 - (exch o).v t₀ 1 = -star (o.v t₀ 2 - o.v t₀ 1) := by
      rw [exch_v, exch_v]
      simp only [outerSwap_zero, outerSwap_one, star_sub]
      ring
    rw [hv, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
    exact im_v_ne_of_flip a c ε ha hc hε o hx hy h0 h2 hw hd
  · have e1 := exch_cState o t₀ x y
    have e2 : (-(y₀ : ℂ), ((-B : ℝ) : ℂ), (x₀ : ℂ), ((-A : ℝ) : ℂ)) =
        swapSt (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ)) := by
      simp [swapSt]
    rw [e1, e2, dist_swapSt]
    exact hdist

/-! ## Conversion of the case predicates -/

theorem sepA_of_ABwd {x₀ y₀ A B : ℝ} (h : RadialSepABwd' x₀ y₀ A B) :
    RadialSepAFwd' x₀ y₀ (-A) (-B) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [neg_neg]; exact h1
  · rw [neg_neg]; exact h2
  · rw [neg_sq]; exact h3

theorem sepA_of_CFwd {x₀ y₀ A B : ℝ} (h : RadialSepCFwd' x₀ y₀ A B) :
    RadialSepAFwd' y₀ x₀ (-B) (-A) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [neg_neg]; exact h1
  · rw [neg_neg]; exact h2
  · rw [neg_sq]; exact h3

/-- The assembled exclusion at one reference point. -/
theorem fullExcl_of_cases {a c x₀ y₀ A B : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 < x₀)
    (hy : 0 < y₀) (hsum : x₀ + y₀ = 1) (hcase : RadialSepAFwd' x₀ y₀ A B ∨
      RadialSepABwd' x₀ y₀ A B ∨ RadialSepCFwd' x₀ y₀ A B ∨ RadialSepCBwd' x₀ y₀ A B) :
    FullExcl a c x₀ y₀ A B := by
  rcases hcase with h1 | h2 | h3 | h4
  · exact fullExcl_of_sep (sepExcl_of_A a c ha hc x₀ y₀ A B hx hy hsum h1)
  · have := fullExcl_of_rev (sepExcl_of_A a c ha hc x₀ y₀ (-A) (-B) hx hy hsum (sepA_of_ABwd h2))
    simpa only [neg_neg] using this
  · exact fullExcl_of_flip ha hc (fullExcl_of_sep (sepExcl_of_A c a hc ha y₀ x₀ (-B) (-A) hy hx
      (by linarith) (sepA_of_CFwd h3)))
  · have h4' : RadialSepAFwd' y₀ x₀ B A := h4
    have := fullExcl_of_rev (sepExcl_of_A c a hc ha y₀ x₀ B A hy hx (by linarith) h4')
    exact fullExcl_of_flip ha hc this

theorem comparableRadialExclusion_of_simultaneous (h : SimultaneousRadialExclusion) :
    ComparableRadialExclusion := by
  intro a c ha hc x₀ y₀ A B hx hy hsum hE
  have key : ∀ F : FullExcl a c x₀ y₀ A B, ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ)) < δ → False := by
    intro F
    obtain ⟨δ, hδ, hF⟩ := F
    exact ⟨δ, hδ, fun ε hε hlt o => hF ε hε hlt _ rfl o⟩
  rcases radial_wing_cases' x₀ y₀ A B a c hx hy ha hc hE with h1 | h2 | h3 | h4 | h5
  · exact key (fullExcl_of_cases ha hc hx hy hsum (Or.inl h1))
  · exact key (fullExcl_of_cases ha hc hx hy hsum (Or.inr (Or.inl h2)))
  · exact key (fullExcl_of_cases ha hc hx hy hsum (Or.inr (Or.inr (Or.inl h3))))
  · exact key (fullExcl_of_cases ha hc hx hy hsum (Or.inr (Or.inr (Or.inr h4))))
  · obtain ⟨hxy, hB⟩ := h5
    have hx2 : x₀ = 1 / 2 := by linarith
    have hy2 : y₀ = 1 / 2 := by linarith
    subst hx2 hy2 hB
    have hA : A ^ 2 / 2 - 2 ≤ 0 := by
      by_contra hcon0
      have hcon := not_le.1 hcon0
      norm_num [neg_sq] at hE
      nlinarith [mul_pos ha hcon, mul_pos hc hcon]
    obtain ⟨δ, hδ, hh⟩ := h a c ha hc A hA
    exact ⟨δ, hδ, fun ε hε hlt o t₀ t₂ tb x y hx' hy' h0 h2 hw hr hd =>
      hh ε hε hlt o t₀ t₂ tb x y hx' hy' h0 h2 hw hr hd⟩

theorem not_universal_three_of_simultaneous (h : SimultaneousRadialExclusion) :
    ¬ UniversalWords 3 :=
  not_universal_three_of_radial (comparableRadialExclusion_of_simultaneous h)

end ACS4
