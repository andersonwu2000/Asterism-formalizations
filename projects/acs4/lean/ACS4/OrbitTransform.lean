import ACS4.Model
import ACS4.Symmetry

noncomputable section
namespace ACS4

/-! ## Elementary helpers -/

theorem hasDerivAt_comp_neg_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (h : HasDerivAt f f' (-t)) :
    HasDerivAt (fun s => f (-s)) (-f') t := by
  have h2 := HasDerivAt.scomp t h (hasDerivAt_neg' t)
  rw [neg_smul, one_smul] at h2
  exact h2

theorem star_mul_self_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) : star ω * ω = 1 := by
  have h := Complex.normSq_eq_conj_mul_self (z := ω)
  rw [Complex.normSq_eq_norm_sq, hω] at h
  have h2 : star ω * ω = ((1 : ℝ) : ℂ) := by
    rw [Complex.star_def]; simpa using h.symm
  simpa using h2

/-- A map commuting with real affine combinations preserves `Middle`. -/
theorem Middle.map_affine {q : State} {j : Body} (f : ℂ → ℂ)
    (hf : ∀ (θ : ℝ) (a b : ℂ), f ((1 - θ) • a + θ • b) = (1 - θ) • f a + θ • f b)
    (h : Middle q j) : Middle (fun i => f (q i)) j := by
  obtain ⟨a, b, ha, hb, hab, θ, h0, h1, he⟩ := h
  exact ⟨a, b, ha, hb, hab, θ, h0, h1, by simp only [he, hf]⟩

/-! ## Area and `Middle` under rotation, conjugation, scaling -/

theorem area_rotate (ω : ℂ) (hω : ‖ω‖ = 1) (q : State) :
    area (fun i => ω * q i) = area q := by
  unfold area
  have : star (ω * q 1 - ω * q 0) * (ω * q 2 - ω * q 0)
      = star (q 1 - q 0) * (q 2 - q 0) := by
    rw [← mul_sub, ← mul_sub, star_mul']
    calc star ω * star (q 1 - q 0) * (ω * (q 2 - q 0))
        = (star ω * ω) * (star (q 1 - q 0) * (q 2 - q 0)) := by ring
      _ = _ := by rw [star_mul_self_of_norm_eq_one hω, one_mul]
  rw [this]

theorem area_star (q : State) : area (fun i => star (q i)) = -area q := by
  simp [area, Complex.mul_im]
  ring

theorem area_smul (c : ℝ) (q : State) : area (c • q) = c ^ 2 * area q := by
  simp [area, Complex.mul_im]
  ring

theorem middle_rotate_iff (ω : ℂ) (hω : ω ≠ 0) (q : State) (j : Body) :
    Middle (fun i => ω * q i) j ↔ Middle q j := by
  constructor
  · intro h
    have h' := Middle.map_affine (fun z => ω⁻¹ * z) (by
      intro θ a b; simp only [Complex.real_smul, mul_add]; ring) h
    simpa [← mul_assoc, inv_mul_cancel₀ hω] using h'
  · exact Middle.map_affine (fun z => ω * z) (by
      intro θ a b; simp only [Complex.real_smul, mul_add]; ring)

theorem middle_star_iff (q : State) (j : Body) :
    Middle (fun i => star (q i)) j ↔ Middle q j := by
  have hf : ∀ (θ : ℝ) (a b : ℂ), star ((1 - θ) • a + θ • b) = (1 - θ) • star a + θ • star b := by
    intro θ a b; simp [star_add, star_smul]
  constructor
  · intro h
    simpa using Middle.map_affine (fun z => star z) hf h
  · exact Middle.map_affine (fun z => star z) hf

theorem middle_smul_iff (c : ℝ) (hc : c ≠ 0) (q : State) (j : Body) :
    Middle (c • q) j ↔ Middle q j := by
  have hf : ∀ (c : ℝ) (θ : ℝ) (a b : ℂ),
      c • ((1 - θ) • a + θ • b) = (1 - θ) • (c • a) + θ • (c • b) := by
    intro c θ a b; simp only [smul_add, smul_comm c]
  constructor
  · intro h
    have h' := Middle.map_affine (fun z => c⁻¹ • z) (hf c⁻¹) h
    have : (fun i => c⁻¹ • (c • q) i) = q := by
      funext i; simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rwa [this] at h'
  · intro h
    exact Middle.map_affine (fun z => c • z) (hf c) h

theorem collisionFree_rotate_iff (ω : ℂ) (hω : ω ≠ 0) (q : State) :
    CollisionFree (fun i => ω * q i) ↔ CollisionFree q := by
  unfold CollisionFree
  constructor
  · intro h a b hab; exact h (by simp [hab])
  · intro h a b hab; exact h (mul_left_cancel₀ hω hab)

theorem collisionFree_star_iff (q : State) :
    CollisionFree (fun i => star (q i)) ↔ CollisionFree q := by
  unfold CollisionFree
  constructor
  · intro h a b hab; exact h (by simp [hab])
  · intro h a b hab; exact h (star_injective hab)

theorem collisionFree_smul_iff (c : ℝ) (hc : c ≠ 0) (q : State) :
    CollisionFree (c • q) ↔ CollisionFree q := by
  unfold CollisionFree
  constructor
  · intro h a b hab; exact h (by simp [hab])
  · intro h a b hab
    apply h
    have := congrFun (congrArg (fun f => c • f) rfl : (c • q) = (c • q)) a
    simpa [hc] using hab

/-! ## Force under the symmetries -/

theorem force_rotate (m : Mass) (ω : ℂ) (hω : ‖ω‖ = 1) (q : State) (i : Body) :
    force m (fun j => ω * q j) i = ω * force m q i := by
  unfold force
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h]
  · simp only [h, ite_false]
    rw [← mul_sub, norm_mul, hω, one_mul, mul_smul_comm]

theorem force_star (m : Mass) (q : State) (i : Body) :
    force m (fun j => star (q j)) i = star (force m q i) := by
  simp only [force, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp only [h, ite_true, star_zero]
  · simp only [h, ite_false]
    rw [← star_sub, norm_star, star_smul]
    simp only [star_trivial]

theorem force_smul_pos (m : Mass) (c : ℝ) (hc : 0 < c) (q : State) (i : Body) :
    force m (c • q) i = (c ^ 2)⁻¹ • force m q i := by
  unfold force
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h]
  · simp only [h, ite_false]
    have hn : ‖(c • q) j - (c • q) i‖ = c * ‖q j - q i‖ := by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc]
    rw [hn, Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_smul, smul_smul]
    congr 1
    rcases eq_or_ne ‖q j - q i‖ 0 with h0 | h0
    · simp [h0]
    · field_simp

/-! ## Energy / angular momentum -/

theorem energy_rotate (m : Mass) (ω : ℂ) (hω : ‖ω‖ = 1) (q v : State) :
    energy m (fun i => ω * q i) (fun i => ω * v i) = energy m q v := by
  simp only [energy, ← mul_sub, norm_mul, hω, one_mul]

theorem angularMomentum_rotate (m : Mass) (ω : ℂ) (hω : ‖ω‖ = 1) (q v : State) :
    angularMomentum m (fun i => ω * q i) (fun i => ω * v i) = angularMomentum m q v := by
  unfold angularMomentum
  apply Finset.sum_congr rfl
  intro i _
  have : star (ω * q i) * (ω * v i) = star (q i) * v i := by
    rw [star_mul']
    calc star ω * star (q i) * (ω * v i) = (star ω * ω) * (star (q i) * v i) := by ring
      _ = _ := by rw [star_mul_self_of_norm_eq_one hω, one_mul]
  rw [this]

theorem energy_star (m : Mass) (q v : State) :
    energy m (fun i => star (q i)) (fun i => star (v i)) = energy m q v := by
  simp only [energy, ← star_sub, norm_star]

theorem angularMomentum_star (m : Mass) (q v : State) :
    angularMomentum m (fun i => star (q i)) (fun i => star (v i)) = -angularMomentum m q v := by
  simp [angularMomentum, Fin.sum_univ_three, Complex.mul_im]
  ring

theorem energy_neg_velocity (m : Mass) (q v : State) :
    energy m q (fun i => -v i) = energy m q v := by
  simp only [energy, norm_neg]

theorem angularMomentum_neg_velocity (m : Mass) (q v : State) :
    angularMomentum m q (fun i => -v i) = -angularMomentum m q v := by
  unfold angularMomentum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_neg]
  ring

/-! ## Rotation -/

def Orbit.rotate {m : Mass} (o : Orbit m) (ω : ℂ) (hω : ‖ω‖ = 1) : Orbit m where
  domain := o.domain
  isOpen_domain := o.isOpen_domain
  q := fun t i => ω * o.q t i
  v := fun t i => ω * o.v t i
  noCollision := by
    intro t ht
    have hω0 : ω ≠ 0 := by intro h; rw [h] at hω; simp at hω
    exact (collisionFree_rotate_iff ω hω0 _).2 (o.noCollision t ht)
  position_deriv := by
    intro t ht i
    exact (o.position_deriv t ht i).const_mul ω
  velocity_deriv := by
    intro t ht i
    rw [force_rotate m ω hω]
    exact (o.velocity_deriv t ht i).const_mul ω
  centered := by
    intro t ht
    have := o.centered t ht
    calc ∑ i : Body, m i • (ω * o.q t i) = ω * ∑ i : Body, m i • o.q t i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => (mul_smul_comm _ _ _).symm)
      _ = 0 := by rw [this, mul_zero]
  zeroMomentum := by
    intro t ht
    have := o.zeroMomentum t ht
    calc ∑ i : Body, m i • (ω * o.v t i) = ω * ∑ i : Body, m i • o.v t i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => (mul_smul_comm _ _ _).symm)
      _ = 0 := by rw [this, mul_zero]
  zeroAngular := by
    intro t ht
    rw [angularMomentum_rotate m ω hω]; exact o.zeroAngular t ht
  negativeEnergy := by
    intro t ht
    rw [energy_rotate m ω hω]; exact o.negativeEnergy t ht

/-! ## Realizability transfer -/

theorem Realizes.transfer {m : Mass} {n : ℕ} {w : Fin n → Body} (o o' : Orbit m)
    (hdom : o'.domain = o.domain) (c : ℝ) (hc : c ≠ 0)
    (harea : ∀ t, area (o'.q t) = c * area (o.q t))
    (hmid : ∀ t j, Middle (o'.q t) j ↔ Middle (o.q t) j)
    (h : Realizes o w) : Realizes o' w := by
  obtain ⟨lo, hi, hlt, hsub, hlo, hhi, times, hmono, hb, hz, hm, hd⟩ := h
  refine ⟨lo, hi, hlt, hdom ▸ hsub, ?_, ?_, times, hmono, hb, ?_, ?_, ?_⟩
  · rw [harea]; exact mul_ne_zero hc hlo
  · rw [harea]; exact mul_ne_zero hc hhi
  · intro t ht
    rw [harea, mul_eq_zero]
    simp [hc, hz t ht]
  · intro i; exact (hmid _ _).2 (hm i)
  · intro i
    obtain ⟨d, hd0, hd'⟩ := hd i
    refine ⟨c * d, mul_ne_zero hc hd0, ?_⟩
    have : (fun t => area (o'.q t)) = fun t => c * area (o.q t) := funext harea
    rw [this]; exact hd'.const_mul c

theorem Realizes.rotate {m : Mass} {n : ℕ} {w : Fin n → Body} {o : Orbit m}
    (h : Realizes o w) (ω : ℂ) (hω : ‖ω‖ = 1) : Realizes (o.rotate ω hω) w := by
  have hω0 : ω ≠ 0 := by intro h; rw [h] at hω; simp at hω
  refine Realizes.transfer o _ rfl 1 one_ne_zero ?_ ?_ h
  · intro t; rw [one_mul]; exact area_rotate ω hω _
  · intro t j; exact middle_rotate_iff ω hω0 _ j

/-! ## Complex conjugation, labels kept -/

def Orbit.conj {m : Mass} (o : Orbit m) : Orbit m where
  domain := o.domain
  isOpen_domain := o.isOpen_domain
  q := fun t i => star (o.q t i)
  v := fun t i => star (o.v t i)
  noCollision := by
    intro t ht
    exact (collisionFree_star_iff _).2 (o.noCollision t ht)
  position_deriv := by
    intro t ht i
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (o.position_deriv t ht i)
  velocity_deriv := by
    intro t ht i
    rw [force_star]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (o.velocity_deriv t ht i)
  centered := by
    intro t ht
    have : ∑ i : Body, m i • star (o.q t i) = star (∑ i : Body, m i • o.q t i) := by
      simp [star_sum, star_smul]
    rw [this, o.centered t ht, star_zero]
  zeroMomentum := by
    intro t ht
    have : ∑ i : Body, m i • star (o.v t i) = star (∑ i : Body, m i • o.v t i) := by
      simp [star_sum, star_smul]
    rw [this, o.zeroMomentum t ht, star_zero]
  zeroAngular := by
    intro t ht
    rw [angularMomentum_star, o.zeroAngular t ht, neg_zero]
  negativeEnergy := by
    intro t ht
    rw [energy_star]; exact o.negativeEnergy t ht

theorem Realizes.conj {m : Mass} {n : ℕ} {w : Fin n → Body} {o : Orbit m}
    (h : Realizes o w) : Realizes o.conj w := by
  refine Realizes.transfer o _ rfl (-1) (by norm_num) ?_ ?_ h
  · intro t; rw [neg_one_mul]; exact area_star _
  · intro t j; exact middle_star_iff _ j

/-! ## Time reversal -/

def Orbit.reverse {m : Mass} (o : Orbit m) : Orbit m where
  domain := {t | -t ∈ o.domain}
  isOpen_domain := o.isOpen_domain.preimage continuous_neg
  q := fun t => o.q (-t)
  v := fun t i => -o.v (-t) i
  noCollision := by
    intro t ht
    exact o.noCollision (-t) ht
  position_deriv := by
    intro t ht i
    exact hasDerivAt_comp_neg_of (f := fun s => o.q s i) (o.position_deriv (-t) ht i)
  velocity_deriv := by
    intro t ht i
    have h3 := (hasDerivAt_comp_neg_of (f := fun s => o.v s i) (o.velocity_deriv (-t) ht i)).neg
    rw [neg_neg] at h3
    exact h3
  centered := by
    intro t ht
    exact o.centered (-t) ht
  zeroMomentum := by
    intro t ht
    have := o.zeroMomentum (-t) ht
    calc ∑ i : Body, m i • -o.v (-t) i = -∑ i : Body, m i • o.v (-t) i := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => smul_neg _ _)
      _ = 0 := by rw [this, neg_zero]
  zeroAngular := by
    intro t ht
    have := o.zeroAngular (-t) ht
    show angularMomentum m (o.q (-t)) (fun i => -o.v (-t) i) = 0
    rw [angularMomentum_neg_velocity, this, neg_zero]
  negativeEnergy := by
    intro t ht
    show energy m (o.q (-t)) (fun i => -o.v (-t) i) = -1
    rw [energy_neg_velocity]; exact o.negativeEnergy (-t) ht

theorem Realizes.reverse {m : Mass} {n : ℕ} {w : Fin n → Body} {o : Orbit m}
    (h : Realizes o w) : Realizes o.reverse (w ∘ Fin.rev) := by
  obtain ⟨lo, hi, hlt, hsub, hlo, hhi, times, hmono, hb, hz, hm, hd⟩ := h
  refine ⟨-hi, -lo, by linarith, ?_, ?_, ?_, fun i => -times (Fin.rev i), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    show -t ∈ o.domain
    exact hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · show area (o.q (-(-hi))) ≠ 0
    rw [neg_neg]; exact hhi
  · show area (o.q (-(-lo))) ≠ 0
    rw [neg_neg]; exact hlo
  · intro i j hij
    have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
    have := hmono this
    show -times (Fin.rev i) < -times (Fin.rev j)
    linarith
  · intro i
    have := hb (Fin.rev i)
    constructor <;> linarith [this.1, this.2]
  · intro t ht
    have hmem : -t ∈ Set.Icc lo hi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    show area (o.q (-t)) = 0 ↔ _
    rw [hz (-t) hmem]
    constructor
    · rintro ⟨i, hi'⟩
      exact ⟨Fin.rev i, by simp [hi']⟩
    · rintro ⟨i, hi'⟩
      refine ⟨Fin.rev i, ?_⟩
      have hi'' : -times (Fin.rev i) = t := hi'
      linarith
  · intro i
    show Middle (o.q (-(-times (Fin.rev i)))) (w (Fin.rev i))
    rw [neg_neg]; exact hm (Fin.rev i)
  · intro i
    obtain ⟨d, hd0, hd'⟩ := hd (Fin.rev i)
    refine ⟨-d, neg_ne_zero.2 hd0, ?_⟩
    have h2 : HasDerivAt (fun t => area (o.q t)) d (-(-times (Fin.rev i))) := by
      rw [neg_neg]; exact hd'
    exact hasDerivAt_comp_neg_of h2

/-! ## Word-level conveniences -/

theorem rev_constOne : (fun _ : Fin 3 => (1 : Body)) ∘ Fin.rev = fun _ => 1 := rfl

theorem WordRealizable.rotate_conj_reverse_constOne {m : Mass}
    (h : WordRealizable m (fun _ : Fin 3 => (1 : Body))) :
    (∀ (ω : ℂ) (hω : ‖ω‖ = 1), ∃ o : Orbit m, Realizes o (fun _ : Fin 3 => (1 : Body)) ∧
        ∃ o₀ : Orbit m, o = o₀.rotate ω hω) ∧
    (∃ o : Orbit m, Realizes o (fun _ : Fin 3 => (1 : Body))) ∧
    (∃ o : Orbit m, Realizes o (fun _ : Fin 3 => (1 : Body))) := by
  obtain ⟨o, ho⟩ := h
  refine ⟨fun ω hω => ⟨o.rotate ω hω, ho.rotate ω hω, o, rfl⟩, ⟨o.conj, ho.conj⟩, ?_⟩
  exact ⟨o.reverse, by simpa [rev_constOne] using ho.reverse⟩

/-! ## Raw Newton similarity -/

/-- `κ = λ √λ`, so `κ² = λ³`. -/
def simKappa (lam : ℝ) : ℝ := lam * Real.sqrt lam

theorem simKappa_pos {lam : ℝ} (h : 0 < lam) : 0 < simKappa lam :=
  mul_pos h (Real.sqrt_pos.2 h)

theorem simKappa_sq {lam : ℝ} (h : 0 < lam) : simKappa lam ^ 2 = lam ^ 3 := by
  unfold simKappa
  rw [mul_pow, Real.sq_sqrt h.le]; ring

theorem newton_similarity (m : Mass) {lam : ℝ} (hl : 0 < lam) (q v : ℝ → State)
    (D : Set ℝ)
    (h : ∀ t ∈ D, ∀ i, HasDerivAt (fun s => q s i) (v t i) t ∧
        HasDerivAt (fun s => v s i) (force m (q t) i) t)
    (t : ℝ) (ht : t / simKappa lam ∈ D) (i : Body) :
    HasDerivAt (fun s => (lam • q (s / simKappa lam)) i)
        ((lam / simKappa lam) • v (t / simKappa lam) i) t ∧
    HasDerivAt (fun s => ((lam / simKappa lam) • v (s / simKappa lam)) i)
        (force m (lam • q (t / simKappa lam)) i) t := by
  set κ := simKappa lam with hκ
  have hκ0 : 0 < κ := simKappa_pos hl
  have hκ2 : κ ^ 2 = lam ^ 3 := simKappa_sq hl
  have hd : HasDerivAt (fun s : ℝ => s / κ) (1 / κ) t := (hasDerivAt_id t).div_const κ
  obtain ⟨h1, h2⟩ := h _ ht i
  have e1 := (HasDerivAt.scomp t h1 hd).const_smul lam
  have e2 := (HasDerivAt.scomp t h2 hd).const_smul (lam / κ)
  refine ⟨?_, ?_⟩
  · refine e1.congr_deriv ?_
    rw [smul_smul]
    congr 1; ring
  · rw [force_smul_pos m lam hl]
    refine e2.congr_deriv ?_
    rw [smul_smul]
    congr 1
    have : (lam ^ 2)⁻¹ = lam / κ * (1 / κ) := by
      field_simp
      nlinarith [hκ2]
    rw [this]

/-! ## B-mark normal form -/

theorem middle_one_normal_form (q : State) (hq : CollisionFree q) (hmid : Middle q 1) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      q 0 - q 1 = -(x : ℂ) * e ∧ q 2 - q 1 = (y : ℂ) * e := by
  obtain ⟨j, k, hj, hk, hjk, θ, h0, h1, he⟩ := hmid
  have key : ∀ j k : Fin 3, j ≠ 1 → k ≠ 1 → j ≠ k → (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) := by
    decide
  have hcases : (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) := key j k hj hk hjk
  have hd : q 2 - q 0 ≠ 0 := by
    intro h; exact absurd (hq (sub_eq_zero.mp h)) (by decide)
  have hn : 0 < ‖q 2 - q 0‖ := norm_pos_iff.2 hd
  set d := q 2 - q 0 with hdd
  have hde : d = (‖d‖ : ℂ) * (d / ‖d‖) := by
    have : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hnorm : ‖d / (‖d‖ : ℂ)‖ = 1 := by
    rw [norm_div]; simp [hn.ne']
  refine ⟨d / ‖d‖, hnorm, ?_⟩
  have hθ1 : 0 < 1 - θ := by linarith
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨θ * ‖d‖, (1 - θ) * ‖d‖, mul_pos h0 hn, mul_pos hθ1 hn, ?_, ?_⟩
    · have : q 0 - q 1 = -(θ : ℂ) * d := by
        rw [he, hdd]; simp only [Complex.real_smul]; push_cast; ring
      rw [this]; conv_lhs => rw [hde]
      push_cast; ring
    · have : q 2 - q 1 = ((1 - θ : ℝ) : ℂ) * d := by
        rw [he, hdd]; simp only [Complex.real_smul]; push_cast; ring
      rw [this]; conv_lhs => rw [hde]
      push_cast; ring
  · refine ⟨(1 - θ) * ‖d‖, θ * ‖d‖, mul_pos hθ1 hn, mul_pos h0 hn, ?_, ?_⟩
    · have : q 0 - q 1 = -((1 - θ : ℝ) : ℂ) * d := by
        rw [he, hdd]; simp only [Complex.real_smul]; push_cast; ring
      rw [this]; conv_lhs => rw [hde]
      push_cast; ring
    · have : q 2 - q 1 = (θ : ℂ) * d := by
        rw [he, hdd]; simp only [Complex.real_smul]; push_cast; ring
      rw [this]; conv_lhs => rw [hde]
      push_cast; ring

/-- After rotating by `star e`, the two outer differences at a B mark are real. -/
theorem Orbit.exists_rotate_real_differences {m : Mass} (o : Orbit m) {t : ℝ}
    (ht : t ∈ o.domain) (hmid : Middle (o.q t) 1) :
    ∃ (ω : ℂ) (hω : ‖ω‖ = 1) (x y : ℝ), 0 < x ∧ 0 < y ∧
      (o.rotate ω hω).q t 0 - (o.rotate ω hω).q t 1 = -(x : ℂ) ∧
      (o.rotate ω hω).q t 2 - (o.rotate ω hω).q t 1 = (y : ℂ) := by
  obtain ⟨e, he, x, y, hx, hy, h0, h2⟩ := middle_one_normal_form _ (o.noCollision t ht) hmid
  have hee : star e * e = 1 := star_mul_self_of_norm_eq_one he
  have hs : ‖star e‖ = 1 := by rw [norm_star, he]
  refine ⟨star e, hs, x, y, hx, hy, ?_, ?_⟩
  · show star e * o.q t 0 - star e * o.q t 1 = _
    rw [← mul_sub, h0]
    calc star e * (-(x : ℂ) * e) = -(x : ℂ) * (star e * e) := by ring
      _ = _ := by rw [hee, mul_one]
  · show star e * o.q t 2 - star e * o.q t 1 = _
    rw [← mul_sub, h2]
    calc star e * ((y : ℂ) * e) = (y : ℂ) * (star e * e) := by ring
      _ = _ := by rw [hee, mul_one]


/-! ## The exchange-and-reflect flip -/

theorem area_flipState (q : State) : area (flipState q) = area q := by
  simp [area, flipState, Complex.mul_im]
  ring

@[simp] theorem outerSwap_outerSwap (i : Body) : outerSwap (outerSwap i) = i :=
  Equiv.swap_apply_self _ _ _

theorem flipState_flipState (q : State) : flipState (flipState q) = q := by
  funext i; simp [flipState]

theorem Middle.flipState_of {q : State} {i : Body} (h : Middle q i) :
    Middle (flipState q) (outerSwap i) := by
  obtain ⟨a, b, ha, hb, hab, θ, h0, h1, he⟩ := h
  refine ⟨outerSwap a, outerSwap b, ?_, ?_, ?_, θ, h0, h1, ?_⟩
  · exact fun h => ha (outerSwap.injective h)
  · exact fun h => hb (outerSwap.injective h)
  · exact fun h => hab (outerSwap.injective h)
  · have : q (outerSwap (outerSwap i)) = (1 - θ) • q (outerSwap (outerSwap a)) +
        θ • q (outerSwap (outerSwap b)) := by simpa using he
    simp only [flipState, this, star_add, star_smul, star_trivial]

theorem middle_flipState_iff (q : State) (j : Body) :
    Middle (flipState q) j ↔ Middle q (outerSwap j) := by
  constructor
  · intro h
    have := h.flipState_of
    rwa [flipState_flipState] at this
  · intro h
    have := h.flipState_of
    rwa [outerSwap_outerSwap] at this

theorem middle_one_flipState_iff (q : State) :
    Middle (flipState q) 1 ↔ Middle q 1 := by
  rw [middle_flipState_iff]; simp

theorem Realizes.transfer_word {m m' : Mass} {n : ℕ} {w w' : Fin n → Body}
    (o : Orbit m) (o' : Orbit m')
    (hdom : o'.domain = o.domain) (c : ℝ) (hc : c ≠ 0)
    (harea : ∀ t, area (o'.q t) = c * area (o.q t))
    (hmid : ∀ t i, Middle (o'.q t) (w' i) ↔ Middle (o.q t) (w i))
    (h : Realizes o w) : Realizes o' w' := by
  obtain ⟨lo, hi, hlt, hsub, hlo, hhi, times, hmono, hb, hz, hm, hd⟩ := h
  refine ⟨lo, hi, hlt, hdom ▸ hsub, ?_, ?_, times, hmono, hb, ?_, ?_, ?_⟩
  · rw [harea]; exact mul_ne_zero hc hlo
  · rw [harea]; exact mul_ne_zero hc hhi
  · intro t ht
    rw [harea, mul_eq_zero]
    simp [hc, hz t ht]
  · intro i; exact (hmid _ _).2 (hm i)
  · intro i
    obtain ⟨d, hd0, hd'⟩ := hd i
    refine ⟨c * d, mul_ne_zero hc hd0, ?_⟩
    have : (fun t => area (o'.q t)) = fun t => c * area (o.q t) := funext harea
    rw [this]; exact hd'.const_mul c

theorem Realizes.flip {m : Mass} {n : ℕ} {w : Fin n → Body} {o : Orbit m}
    (h : Realizes o w) : Realizes o.flip (fun i => outerSwap (w i)) := by
  refine Realizes.transfer_word o _ rfl 1 one_ne_zero ?_ ?_ h
  · intro t; rw [one_mul]; exact area_flipState _
  · intro t i
    show Middle (flipState (o.q t)) (outerSwap (w i)) ↔ _
    rw [middle_flipState_iff]; simp

theorem Realizes.flip_constOne {m : Mass} {o : Orbit m}
    (h : Realizes o (fun _ : Fin 3 => (1 : Body))) :
    Realizes o.flip (fun _ : Fin 3 => (1 : Body)) := by
  simpa using h.flip

theorem flipMass_dominantMass (a c ε : ℝ) :
    flipMass (dominantMass a c ε) = dominantMass c a ε := by
  funext i
  fin_cases i <;> simp [flipMass, dominantMass]

end ACS4
