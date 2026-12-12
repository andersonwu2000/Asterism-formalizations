import ACS4.P2Defs
import ACS4.ACSProblem4

/-!
# Infrastructure for universal `P₂`: the relative field for arbitrary masses

* smoothness and reflection symmetry of `relField m`;
* orbits (and negative-energy orbits) solve `relField m` in the coordinates `u = q 0 - q 1`,
  `v = q 2 - q 1`;
* reconstruction of centered positions/velocities from a solution of `relField m`
  (Newton's equations, collision freedom, centering, zero momentum);
* conservation of energy and angular momentum;
* building a `NegOrbit` from a solution of the relative field;
* area and middle body in relative coordinates;
* transfer of a window of a `NegOrbit` to `WordRealizable`.
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-! ### Smoothness and symmetry -/

theorem contDiffAt_relField (m : Mass) (s : HState) (h : HelioFree s) :
    ContDiffAt ℝ ⊤ (relField m) s := by
  have cu : ContDiff ℝ ⊤ (fun x : HState => x.1) := by fun_prop
  have cdu : ContDiff ℝ ⊤ (fun x : HState => x.2.1) := by fun_prop
  have cv : ContDiff ℝ ⊤ (fun x : HState => x.2.2.1) := by fun_prop
  have cdv : ContDiff ℝ ⊤ (fun x : HState => x.2.2.2) := by fun_prop
  have ku := contDiffAt_kern_n (cu.contDiffAt (x := s)) h.1
  have kv := contDiffAt_kern_n (cv.contDiffAt (x := s)) h.2.1
  have kvu := contDiffAt_kern_n ((cv.sub cu).contDiffAt (x := s)) (sub_ne_zero.2 h.2.2)
  have kuv := contDiffAt_kern_n ((cu.sub cv).contDiffAt (x := s))
    (sub_ne_zero.2 (Ne.symm h.2.2))
  unfold relField
  refine ContDiffAt.prodMk cdu.contDiffAt (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk
    cdv.contDiffAt ?_))
  · exact (ku.const_smul (-(m 0 + m 1))).add ((kvu.sub kv).const_smul (m 2))
  · exact (kv.const_smul (-(m 1 + m 2))).add ((kuv.sub ku).const_smul (m 0))

theorem relField_reflect (m : Mass) (s : HState) :
    relField m (helioReflect s) = helioReflect (relField m s) := by
  simp only [helioReflect_apply, relField, kern_conj, ← map_sub, Complex.real_smul]
  simp [kern, Complex.real_smul]

/-! ### The force in relative form -/

theorem force_two (m : Mass) (q : State) :
    force m q 2 = (m 0 / ‖q 0 - q 2‖ ^ 3) • (q 0 - q 2) +
      (m 1 / ‖q 1 - q 2‖ ^ 3) • (q 1 - q 2) := by
  simp [force, Fin.sum_univ_three]

theorem smul_div_norm_pow (r : ℝ) (w : ℂ) : (r / ‖w‖ ^ 3) • w = r • kern w := by
  simp only [kern, div_eq_mul_inv, mul_smul]

theorem force_zero_kern (m : Mass) (q : State) :
    force m q 0 = -(m 1) • kern (q 0 - q 1) + m 2 • kern ((q 2 - q 1) - (q 0 - q 1)) := by
  rw [force_zero, smul_div_norm_pow, smul_div_norm_pow]
  have k1 : kern (q 1 - q 0) = -kern (q 0 - q 1) := by
    rw [← kern_neg]; congr 1; ring
  have k2 : kern (q 2 - q 0) = kern ((q 2 - q 1) - (q 0 - q 1)) := by
    congr 1; ring
  rw [k1, k2]
  simp [neg_smul]

theorem force_one_kern (m : Mass) (q : State) :
    force m q 1 = m 0 • kern (q 0 - q 1) + m 2 • kern (q 2 - q 1) := by
  rw [force_one, smul_div_norm_pow, smul_div_norm_pow]

theorem force_two_kern (m : Mass) (q : State) :
    force m q 2 = -(m 1) • kern (q 2 - q 1) + m 0 • kern ((q 0 - q 1) - (q 2 - q 1)) := by
  rw [force_two, smul_div_norm_pow, smul_div_norm_pow]
  have k1 : kern (q 1 - q 2) = -kern (q 2 - q 1) := by
    rw [← kern_neg]; congr 1; ring
  have k2 : kern (q 0 - q 2) = kern ((q 0 - q 1) - (q 2 - q 1)) := by
    congr 1; ring
  rw [k1, k2]
  simp [neg_smul, add_comm]

/-- General version of `force_rel_dominant`. -/
theorem force_rel (m : Mass) (q : State) :
    (force m q 0 - force m q 1, force m q 2 - force m q 1) =
    ((relField m (q 0 - q 1, 0, q 2 - q 1, 0)).2.1,
      (relField m (q 0 - q 1, 0, q 2 - q 1, 0)).2.2.2) := by
  rw [force_zero_kern, force_one_kern, force_two_kern]
  refine Prod.ext ?_ ?_
  · simp only [relField]
    module
  · simp only [relField]
    module

/-! ### Orbits solve the relative field -/

/-- Relative state of a negative-energy orbit with respect to body 1. -/
def NegOrbit.relState {m : Mass} (o : NegOrbit m) (t : ℝ) : HState :=
  (o.q t 0 - o.q t 1, o.v t 0 - o.v t 1, o.q t 2 - o.q t 1, o.v t 2 - o.v t 1)

theorem hasDerivAt_rel_of_newton (m : Mass) (q v : ℝ → State) (t : ℝ)
    (hq : ∀ i, HasDerivAt (fun s => q s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (force m (q t) i) t) :
    HasDerivAt (fun s => ((q s 0 - q s 1, v s 0 - v s 1, q s 2 - q s 1, v s 2 - v s 1) : HState))
      (relField m (q t 0 - q t 1, v t 0 - v t 1, q t 2 - q t 1, v t 2 - v t 1)) t := by
  have h0 := (hq 0).sub (hq 1)
  have h2 := (hq 2).sub (hq 1)
  have g0 := (hv 0).sub (hv 1)
  have g2 := (hv 2).sub (hv 1)
  have hf := force_rel m (q t)
  have hf1 := congrArg Prod.fst hf
  have hf2 := congrArg Prod.snd hf
  have key := h0.prodMk (g0.prodMk (h2.prodMk g2))
  convert key using 1
  simp only [relField] at *
  rw [hf1, hf2]

theorem relState_hasDerivAt_relField {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain) :
    HasDerivAt (relState o) (relField m (relState o t)) t :=
  hasDerivAt_rel_of_newton m o.q o.v t (o.position_deriv t ht) (o.velocity_deriv t ht)

theorem NegOrbit.relState_hasDerivAt_relField {m : Mass} (o : NegOrbit m) {t : ℝ}
    (ht : t ∈ o.domain) :
    HasDerivAt o.relState (relField m (o.relState t)) t :=
  hasDerivAt_rel_of_newton m o.q o.v t (o.position_deriv t ht) (o.velocity_deriv t ht)

/-! ### Reconstruction of centered motion -/

/-- The position of body 1 (center of mass at the origin) from the differences `u`, `v`. -/
def reconCenter (m : Mass) (u v : ℂ) : ℂ :=
  -((m 0 + m 1 + m 2)⁻¹ • (m 0 • u + m 2 • v))

/-- Centered configuration with `q 0 - q 1 = u`, `q 2 - q 1 = v`. -/
def reconAt (m : Mass) (u v : ℂ) : State :=
  ![u + reconCenter m u v, reconCenter m u v, v + reconCenter m u v]

/-- Reconstructed (positions, velocities) from `(u, du, v, dv)`. -/
def recon (m : Mass) (s : HState) : State × State :=
  (reconAt m s.1 s.2.2.1, reconAt m s.2.1 s.2.2.2)

theorem mass_sum_ne {m : Mass} (hm : PositiveMass m) : m 0 + m 1 + m 2 ≠ 0 :=
  (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'

theorem reconAt_sub_zero_one (m : Mass) (u v : ℂ) : reconAt m u v 0 - reconAt m u v 1 = u := by
  simp [reconAt]

theorem reconAt_sub_two_one (m : Mass) (u v : ℂ) : reconAt m u v 2 - reconAt m u v 1 = v := by
  simp [reconAt]

theorem reconAt_collisionFree (m : Mass) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : v ≠ u) :
    CollisionFree (reconAt m u v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [reconAt] at h ⊢
  all_goals first | exact hu h | exact hu h.symm | exact hv h | exact hv h.symm | exact huv h | exact huv h.symm

theorem reconAt_centered {m : Mass} (hm : PositiveMass m) (u v : ℂ) :
    ∑ i : Body, (m i) • reconAt m u v i = 0 := by
  have hM : (m 0 : ℂ) + m 1 + m 2 ≠ 0 := by exact_mod_cast mass_sum_ne hm
  simp only [Fin.sum_univ_three, reconAt, reconCenter, Complex.real_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.ofReal_inv, Complex.ofReal_add]
  field_simp
  ring

theorem reconAt_hasDerivAt (m : Mass) {u v : ℝ → ℂ} {u' v' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (i : Body) :
    HasDerivAt (fun s => reconAt m (u s) (v s) i) (reconAt m u' v' i) t := by
  have hc : HasDerivAt (fun s => reconCenter m (u s) (v s)) (reconCenter m u' v') t :=
    (((hu.const_smul (m 0)).add (hv.const_smul (m 2))).const_smul (m 0 + m 1 + m 2)⁻¹).neg
  fin_cases i
  · exact hu.add hc
  · exact hc
  · exact hv.add hc

/-- Derivatives of the reconstruction along a curve in `HState`. -/
theorem recon_hasDerivAt (m : Mass) {ζ : ℝ → HState} {ζ' : HState} {t : ℝ}
    (h : HasDerivAt ζ ζ' t) (i : Body) :
    HasDerivAt (fun s => (recon m (ζ s)).1 i) (reconAt m ζ'.1 ζ'.2.2.1 i) t ∧
    HasDerivAt (fun s => (recon m (ζ s)).2 i) (reconAt m ζ'.2.1 ζ'.2.2.2 i) t := by
  have h1 := hasDerivAt_fst' h
  have h2 := hasDerivAt_fst' (hasDerivAt_snd' h)
  have h3 := hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' h))
  have h4 := hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' h))
  exact ⟨reconAt_hasDerivAt m h1 h3 i, reconAt_hasDerivAt m h2 h4 i⟩

/-- The accelerations of the reconstruction are the Newtonian forces. -/
theorem recon_relField_eq_force {m : Mass} (hm : PositiveMass m) (s : HState) (i : Body) :
    (recon m (relField m s)).2 i = force m (recon m s).1 i := by
  have hM : (m 0 : ℂ) + m 1 + m 2 ≠ 0 := by exact_mod_cast mass_sum_ne hm
  have d0 := reconAt_sub_zero_one m s.1 s.2.2.1
  have d2 := reconAt_sub_two_one m s.1 s.2.2.1
  have kk : kern (s.1 - s.2.2.1) = -kern (s.2.2.1 - s.1) := by
    rw [← kern_neg]; congr 1; ring
  fin_cases i
  · show reconAt m (relField m s).2.1 (relField m s).2.2.2 0 = force m (reconAt m s.1 s.2.2.1) 0
    rw [force_zero_kern, d0, d2]
    simp only [reconAt, reconCenter, relField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.real_smul, kk,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_neg]
    field_simp
    ring
  · show reconAt m (relField m s).2.1 (relField m s).2.2.2 1 = force m (reconAt m s.1 s.2.2.1) 1
    rw [force_one_kern, d0, d2]
    simp only [reconAt, reconCenter, relField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.real_smul, kk, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_neg]
    field_simp
    ring
  · show reconAt m (relField m s).2.1 (relField m s).2.2.2 2 = force m (reconAt m s.1 s.2.2.1) 2
    rw [force_two_kern, d0, d2]
    simp only [reconAt, reconCenter, relField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.real_smul, kk, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_neg]
    field_simp
    ring

section Newton

variable {m : Mass} {α β : ℝ} {ζ : ℝ → HState}

theorem recon_position_deriv (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t) :
    ∀ t ∈ Ioo α β, ∀ i, HasDerivAt (fun s => (recon m (ζ s)).1 i) ((recon m (ζ t)).2 i) t :=
  fun t ht i => (recon_hasDerivAt m (hζ t ht) i).1

theorem recon_velocity_deriv (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t) :
    ∀ t ∈ Ioo α β, ∀ i,
      HasDerivAt (fun s => (recon m (ζ s)).2 i) (force m (recon m (ζ t)).1 i) t := by
  intro t ht i
  have := (recon_hasDerivAt m (hζ t ht) i).2
  rw [← recon_relField_eq_force hm] at *
  exact this

theorem recon_collisionFree (hfree : ∀ t ∈ Ioo α β, HelioFree (ζ t)) :
    ∀ t ∈ Ioo α β, CollisionFree (recon m (ζ t)).1 :=
  fun t ht => reconAt_collisionFree m (hfree t ht).1 (hfree t ht).2.1 (hfree t ht).2.2

theorem recon_centered (hm : PositiveMass m) (t : ℝ) :
    ∑ i : Body, (m i) • (recon m (ζ t)).1 i = 0 :=
  reconAt_centered hm _ _

theorem recon_zeroMomentum (hm : PositiveMass m) (t : ℝ) :
    ∑ i : Body, (m i) • (recon m (ζ t)).2 i = 0 :=
  reconAt_centered hm _ _

end Newton

/-! ### Conservation laws for Newtonian motion -/

theorem hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_im' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem sq_norm_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

theorem hasDerivAt_norm_complex {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (h : HasDerivAt w w' t)
    (hw : w t ≠ 0) :
    HasDerivAt (fun s => ‖w s‖) (((w t).re * w'.re + (w t).im * w'.im) / ‖w t‖) t := by
  have hre := hasDerivAt_re' h
  have him := hasDerivAt_im' h
  have hf : HasDerivAt (fun s => (w s).re * (w s).re + (w s).im * (w s).im)
      (w'.re * (w t).re + (w t).re * w'.re + (w'.im * (w t).im + (w t).im * w'.im)) t :=
    (hre.mul hre).add (him.mul him)
  have hne : (w t).re * (w t).re + (w t).im * (w t).im ≠ 0 := by
    rw [← sq_norm_re_im]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have hs := hf.sqrt hne
  have hn : ‖w t‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hsq : Real.sqrt ((w t).re * (w t).re + (w t).im * (w t).im) = ‖w t‖ := by
    rw [← sq_norm_re_im, Real.sqrt_sq (norm_nonneg _)]
  have hfun : (fun s => ‖w s‖) = fun s =>
      Real.sqrt ((w s).re * (w s).re + (w s).im * (w s).im) := by
    funext s; rw [← sq_norm_re_im, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  refine hs.congr_deriv ?_
  rw [hsq]
  field_simp
  ring

theorem hasDerivAt_const_div_norm (c : ℝ) {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (h : HasDerivAt w w' t)
    (hw : w t ≠ 0) :
    HasDerivAt (fun s => c / ‖w s‖)
      (-(c * ((w t).re * w'.re + (w t).im * w'.im)) / ‖w t‖ ^ 3) t := by
  have hn : ‖w t‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have := ((hasDerivAt_norm_complex h hw).inv hn).const_mul c
  simp only [div_eq_mul_inv]
  refine this.congr_deriv ?_
  field_simp

theorem angularMomentum_eq (m : Mass) (q v : State) :
    angularMomentum m q v =
      ∑ i : Body, m i * ((q i).re * (v i).im - (q i).im * (v i).re) := by
  simp only [angularMomentum, Complex.mul_im]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem force_torque_zero (m : Mass) (q : State) :
    ∑ i : Body, m i * ((q i).re * (force m q i).im - (q i).im * (force m q i).re) = 0 := by
  rw [Fin.sum_univ_three, force_zero, force_one, force_two, norm_sub_rev (q 0) (q 1),
    norm_sub_rev (q 0) (q 2), norm_sub_rev (q 1) (q 2)]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul]
  ring

/-- Angular momentum is conserved by Newton's equations. -/
theorem angularMomentum_hasDerivAt (m : Mass) {q v : ℝ → State} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s => q s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (force m (q t) i) t) :
    HasDerivAt (fun s => angularMomentum m (q s) (v s)) 0 t := by
  have h : ∀ i : Body, HasDerivAt
      (fun s => m i * ((q s i).re * (v s i).im - (q s i).im * (v s i).re))
      (m i * ((v t i).re * (v t i).im + (q t i).re * (force m (q t) i).im -
        ((v t i).im * (v t i).re + (q t i).im * (force m (q t) i).re))) t := by
    intro i
    have a := hasDerivAt_re' (hq i)
    have b := hasDerivAt_im' (hq i)
    have c := hasDerivAt_re' (hv i)
    have d := hasDerivAt_im' (hv i)
    exact ((a.mul d).sub (b.mul c)).const_mul (m i)
  have key := (h 0).add ((h 1).add (h 2))
  have hfun : (fun s => angularMomentum m (q s) (v s)) = fun s =>
      m 0 * ((q s 0).re * (v s 0).im - (q s 0).im * (v s 0).re) +
      (m 1 * ((q s 1).re * (v s 1).im - (q s 1).im * (v s 1).re) +
        m 2 * ((q s 2).re * (v s 2).im - (q s 2).im * (v s 2).re)) := by
    funext s; rw [angularMomentum_eq, Fin.sum_univ_three, add_assoc]
  rw [hfun]
  refine key.congr_deriv ?_
  have := force_torque_zero m (q t)
  rw [Fin.sum_univ_three] at this
  linarith

theorem energy_three (m : Mass) (q v : State) :
    energy m q v = (m 0 * ‖v 0‖ ^ 2 + m 1 * ‖v 1‖ ^ 2 + m 2 * ‖v 2‖ ^ 2) / 2 -
      (m 0 * m 1 / ‖q 1 - q 0‖ + m 0 * m 2 / ‖q 2 - q 0‖ + m 1 * m 2 / ‖q 2 - q 1‖) := by
  simp [energy, Fin.sum_univ_three]

theorem force_power_zero (m : Mass) (q v : State) :
    ∑ i : Body, m i * ((v i).re * (force m q i).re + (v i).im * (force m q i).im) =
      -(m 0 * m 1 / ‖q 1 - q 0‖ ^ 3 *
          ((q 1 - q 0).re * (v 1 - v 0).re + (q 1 - q 0).im * (v 1 - v 0).im)) -
      m 0 * m 2 / ‖q 2 - q 0‖ ^ 3 *
          ((q 2 - q 0).re * (v 2 - v 0).re + (q 2 - q 0).im * (v 2 - v 0).im) -
      m 1 * m 2 / ‖q 2 - q 1‖ ^ 3 *
          ((q 2 - q 1).re * (v 2 - v 1).re + (q 2 - q 1).im * (v 2 - v 1).im) := by
  rw [Fin.sum_univ_three, force_zero, force_one, force_two, norm_sub_rev (q 0) (q 1),
    norm_sub_rev (q 0) (q 2), norm_sub_rev (q 1) (q 2)]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul]
  ring

/-- Energy is conserved by Newton's equations (away from collisions). -/
theorem energy_hasDerivAt (m : Mass) {q v : ℝ → State} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s => q s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (force m (q t) i) t)
    (hc : CollisionFree (q t)) :
    HasDerivAt (fun s => energy m (q s) (v s)) 0 t := by
  have hk : ∀ i : Body, HasDerivAt (fun s => m i * ‖v s i‖ ^ 2)
      (m i * (2 * ((v t i).re * (force m (q t) i).re + (v t i).im * (force m (q t) i).im))) t := by
    intro i
    have hre := hasDerivAt_re' (hv i)
    have him := hasDerivAt_im' (hv i)
    have key := ((hre.mul hre).add (him.mul him)).const_mul (m i)
    have hfun : (fun s => m i * ‖v s i‖ ^ 2) = fun s =>
        m i * ((v s i).re * (v s i).re + (v s i).im * (v s i).im) := by
      funext s; rw [sq_norm_re_im]
    rw [hfun]
    exact key.congr_deriv (by ring)
  have hp : ∀ i j : Body, i ≠ j → HasDerivAt (fun s => m i * m j / ‖q s j - q s i‖)
      (-(m i * m j * ((q t j - q t i).re * (v t j - v t i).re +
        (q t j - q t i).im * (v t j - v t i).im)) / ‖q t j - q t i‖ ^ 3) t := by
    intro i j hij
    have hne : q t j - q t i ≠ 0 := sub_ne_zero.2 (fun h => hij (hc h).symm)
    exact hasDerivAt_const_div_norm (m i * m j) ((hq j).sub (hq i)) hne
  have key := (((hk 0).add ((hk 1).add (hk 2))).div_const 2).sub
    ((hp 0 1 (by decide)).add ((hp 0 2 (by decide)).add (hp 1 2 (by decide))))
  have hfun : (fun s => energy m (q s) (v s)) = fun s =>
      (m 0 * ‖v s 0‖ ^ 2 + (m 1 * ‖v s 1‖ ^ 2 + m 2 * ‖v s 2‖ ^ 2)) / 2 -
      (m 0 * m 1 / ‖q s 1 - q s 0‖ + (m 0 * m 2 / ‖q s 2 - q s 0‖ +
        m 1 * m 2 / ‖q s 2 - q s 1‖)) := by
    funext s; rw [energy_three]; ring
  rw [hfun]
  refine key.congr_deriv ?_
  have hP := force_power_zero m (q t) (v t)
  rw [Fin.sum_univ_three] at hP
  linear_combination hP

section Conservation

variable {m : Mass} {α β : ℝ} {ζ : ℝ → HState}

theorem const_of_hasDerivAt_zero {f : ℝ → ℝ} (h : ∀ t ∈ Ioo α β, HasDerivAt f 0 t) :
    ∀ s ∈ Ioo α β, ∀ t ∈ Ioo α β, f s = f t := by
  intro s hs t ht
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo ?_ ?_ hs ht
  · exact fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  · intro x hx; simpa using (h x hx).deriv

theorem recon_angularMomentum_hasDerivAt (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t) :
    ∀ t ∈ Ioo α β,
      HasDerivAt (fun s => angularMomentum m (recon m (ζ s)).1 (recon m (ζ s)).2) 0 t :=
  fun t ht => angularMomentum_hasDerivAt m (q := fun s => (recon m (ζ s)).1)
    (v := fun s => (recon m (ζ s)).2) (recon_position_deriv hm hζ t ht)
    (recon_velocity_deriv hm hζ t ht)

theorem recon_energy_hasDerivAt (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t)
    (hfree : ∀ t ∈ Ioo α β, HelioFree (ζ t)) :
    ∀ t ∈ Ioo α β,
      HasDerivAt (fun s => energy m (recon m (ζ s)).1 (recon m (ζ s)).2) 0 t :=
  fun t ht => energy_hasDerivAt m (q := fun s => (recon m (ζ s)).1)
    (v := fun s => (recon m (ζ s)).2) (recon_position_deriv hm hζ t ht)
    (recon_velocity_deriv hm hζ t ht) (recon_collisionFree hfree t ht)

theorem recon_angularMomentum_const (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t) :
    ∀ s ∈ Ioo α β, ∀ t ∈ Ioo α β,
      angularMomentum m (recon m (ζ s)).1 (recon m (ζ s)).2 =
        angularMomentum m (recon m (ζ t)).1 (recon m (ζ t)).2 :=
  const_of_hasDerivAt_zero (recon_angularMomentum_hasDerivAt hm hζ)

theorem recon_energy_const (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t)
    (hfree : ∀ t ∈ Ioo α β, HelioFree (ζ t)) :
    ∀ s ∈ Ioo α β, ∀ t ∈ Ioo α β,
      energy m (recon m (ζ s)).1 (recon m (ζ s)).2 =
        energy m (recon m (ζ t)).1 (recon m (ζ t)).2 :=
  const_of_hasDerivAt_zero (recon_energy_hasDerivAt hm hζ hfree)

/-! ### Building a `NegOrbit` from a solution of the relative field -/

/-- The negative-energy orbit reconstructed from a collision-free solution `ζ` of `relField m`
on `Ioo α β` whose reconstruction has zero angular momentum and negative energy at `t₁`. -/
def NegOrbit.ofRel (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t)
    (hfree : ∀ t ∈ Ioo α β, HelioFree (ζ t)) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo α β)
    (hL : angularMomentum m (recon m (ζ t₁)).1 (recon m (ζ t₁)).2 = 0)
    (hE : energy m (recon m (ζ t₁)).1 (recon m (ζ t₁)).2 < 0) : NegOrbit m where
  domain := Ioo α β
  isOpen_domain := isOpen_Ioo
  q := fun t => (recon m (ζ t)).1
  v := fun t => (recon m (ζ t)).2
  noCollision := recon_collisionFree hfree
  position_deriv := recon_position_deriv hm hζ
  velocity_deriv := recon_velocity_deriv hm hζ
  centered := fun t _ => recon_centered hm t
  zeroMomentum := fun t _ => recon_zeroMomentum hm t
  zeroAngular := fun t ht => (recon_angularMomentum_const hm hζ t ht t₁ ht₁).trans hL
  negativeEnergy := ⟨_, hE, fun t ht => recon_energy_const hm hζ hfree t ht t₁ ht₁⟩

theorem NegOrbit.ofRel_domain (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t)
    (hfree : ∀ t ∈ Ioo α β, HelioFree (ζ t)) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo α β)
    (hL : angularMomentum m (recon m (ζ t₁)).1 (recon m (ζ t₁)).2 = 0)
    (hE : energy m (recon m (ζ t₁)).1 (recon m (ζ t₁)).2 < 0) :
    (NegOrbit.ofRel hm hζ hfree ht₁ hL hE).domain = Ioo α β := rfl

theorem NegOrbit.ofRel_q (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo α β, HasDerivAt ζ (relField m (ζ t)) t)
    (hfree : ∀ t ∈ Ioo α β, HelioFree (ζ t)) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo α β)
    (hL : angularMomentum m (recon m (ζ t₁)).1 (recon m (ζ t₁)).2 = 0)
    (hE : energy m (recon m (ζ t₁)).1 (recon m (ζ t₁)).2 < 0) (t : ℝ) :
    (NegOrbit.ofRel hm hζ hfree ht₁ hL hE).q t = (recon m (ζ t)).1 := rfl

end Conservation

/-! ### Area and middle body in relative coordinates -/

theorem area_eq_relative (q : State) : area q = -(star (q 0 - q 1) * (q 2 - q 1)).im := by
  simp only [area, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem area_recon (m : Mass) (s : HState) :
    area (recon m s).1 = -(star s.1 * s.2.2.1).im := by
  rw [area_eq_relative]
  show -(star (reconAt m s.1 s.2.2.1 0 - reconAt m s.1 s.2.2.1 1) *
    (reconAt m s.1 s.2.2.1 2 - reconAt m s.1 s.2.2.1 1)).im = _
  rw [reconAt_sub_zero_one, reconAt_sub_two_one]

theorem star_mul_re (u v : ℂ) : (star u * v).re = u.re * v.re + u.im * v.im := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem star_mul_im (u v : ℂ) : (star u * v).im = u.re * v.im - u.im * v.re := by
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Collinear with `u ≠ 0`: `v` is a real multiple of `u`. -/
theorem exists_real_smul_of_im_eq_zero {u v : ℂ} (hu : u ≠ 0) (him : (star u * v).im = 0) :
    ∃ ρ : ℝ, v = ρ • u ∧ (star u * v).re = ρ * ‖u‖ ^ 2 := by
  have hn : u.re * u.re + u.im * u.im ≠ 0 := by
    have := Complex.normSq_pos.2 hu
    rw [Complex.normSq_apply] at this
    exact this.ne'
  rw [star_mul_im] at him
  refine ⟨(u.re * v.re + u.im * v.im) / (u.re * u.re + u.im * u.im), ?_, ?_⟩
  · apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination (-u.im) * him
    · simp only [Complex.smul_im, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination (u.re) * him
  · rw [star_mul_re, sq_norm_re_im, div_mul_cancel₀ _ hn]

theorem middle_one_of_re_neg {q : State} {u v : ℂ} (hq0 : q 0 - q 1 = u) (hq2 : q 2 - q 1 = v)
    (hu : u ≠ 0) (him : (star u * v).im = 0) (hre : (star u * v).re < 0) : Middle q 1 := by
  obtain ⟨ρ, hv, hr⟩ := exists_real_smul_of_im_eq_zero hu him
  have hnu : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  have hρ : ρ < 0 := by
    rw [hr] at hre
    by_contra h
    replace h := not_lt.1 h
    exact absurd hre (not_lt.2 (mul_nonneg h hnu.le))
  have h1 : 0 < 1 - ρ := by linarith
  refine ⟨0, 2, by decide, by decide, by decide, 1 / (1 - ρ), by positivity, ?_, ?_⟩
  · rw [div_lt_one h1]; linarith
  · have e0 : q 0 = q 1 + u := by rw [← hq0]; ring
    have e2 : q 2 = q 1 + ρ • u := by rw [← hv, ← hq2]; ring
    rw [e0, e2]
    simp only [Complex.real_smul]
    have : (1 - (ρ : ℂ)) ≠ 0 := by
      have : (1 - ρ : ℝ) ≠ 0 := h1.ne'
      exact_mod_cast this
    push_cast
    field_simp
    ring

theorem middle_zero_of_re_pos {q : State} {u v : ℂ} (hq0 : q 0 - q 1 = u) (hq2 : q 2 - q 1 = v)
    (hu : u ≠ 0) (him : (star u * v).im = 0) (hre : 0 < (star u * v).re)
    (hlt : ‖u‖ < ‖v‖) : Middle q 0 := by
  obtain ⟨ρ, hv, hr⟩ := exists_real_smul_of_im_eq_zero hu him
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hρ : 0 < ρ := by
    rw [hr] at hre
    by_contra h
    replace h := not_lt.1 h
    exact absurd hre (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h (by positivity)))
  have hρ1 : 1 < ρ := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hlt
    exact (lt_mul_iff_one_lt_left hnu).1 hlt
  refine ⟨1, 2, by decide, by decide, by decide, 1 / ρ, by positivity, ?_, ?_⟩
  · rw [div_lt_one hρ]; exact hρ1
  · have e0 : q 0 = q 1 + u := by rw [← hq0]; ring
    have e2 : q 2 = q 1 + ρ • u := by rw [← hv, ← hq2]; ring
    rw [e0, e2]
    simp only [Complex.real_smul]
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    push_cast
    field_simp
    ring

theorem middle_two_of_re_pos {q : State} {u v : ℂ} (hq0 : q 0 - q 1 = u) (hq2 : q 2 - q 1 = v)
    (hu : u ≠ 0) (him : (star u * v).im = 0) (hre : 0 < (star u * v).re)
    (hlt : ‖v‖ < ‖u‖) : Middle q 2 := by
  obtain ⟨ρ, hv, hr⟩ := exists_real_smul_of_im_eq_zero hu him
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hρ : 0 < ρ := by
    rw [hr] at hre
    by_contra h
    replace h := not_lt.1 h
    exact absurd hre (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h (by positivity)))
  have hρ1 : ρ < 1 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hlt
    exact (mul_lt_iff_lt_one_left hnu).1 hlt
  refine ⟨1, 0, by decide, by decide, by decide, ρ, hρ, hρ1, ?_⟩
  have e0 : q 0 = q 1 + u := by rw [← hq0]; ring
  have e2 : q 2 = q 1 + ρ • u := by rw [← hv, ← hq2]; ring
  rw [e0, e2]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Criteria for the middle body, in relative coordinates (`u = q 0 - q 1`, `v = q 2 - q 1`). -/
theorem middle_of_collinear {q : State} {u v : ℂ} (hq0 : q 0 - q 1 = u) (hq2 : q 2 - q 1 = v)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : v ≠ u) (him : (star u * v).im = 0) :
    ((star u * v).re < 0 → Middle q 1) ∧
    ((0 < (star u * v).re ∧ ‖u‖ < ‖v‖) → Middle q 0) ∧
    ((0 < (star u * v).re ∧ ‖v‖ < ‖u‖) → Middle q 2) :=
  ⟨fun h => middle_one_of_re_neg hq0 hq2 hu him h,
   fun h => middle_zero_of_re_pos hq0 hq2 hu him h.1 h.2,
   fun h => middle_two_of_re_pos hq0 hq2 hu him h.1 h.2⟩

/-! ### From a window of a negative-energy orbit to `WordRealizable` -/

theorem wordRealizable_of_neg_window {m : Mass} (hm : PositiveMass m) (o : NegOrbit m)
    {n : ℕ} (w : Fin n → Body) {lo hi : ℝ} (hlohi : lo < hi) (hsub : Icc lo hi ⊆ o.domain)
    (hlo : area (o.q lo) ≠ 0) (hhi : area (o.q hi) ≠ 0) (times : Fin n → ℝ)
    (hmono : StrictMono times) (hin : ∀ i, lo < times i ∧ times i < hi)
    (hzero : ∀ t ∈ Icc lo hi, area (o.q t) = 0 ↔ ∃ i, times i = t)
    (hmid : ∀ i, Middle (o.q (times i)) (w i))
    (hder : ∀ i, ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => area (o.q t)) d (times i)) :
    WordRealizable m w := by
  obtain ⟨o₁, κ, lam, hκ, hl, hdom, hq⟩ := o.exists_normalized
  have hmem : ∀ t, κ * t ∈ o₁.domain ↔ t ∈ o.domain := by
    intro t; rw [hdom, mul_div_cancel_left₀ _ hκ.ne']
  have har : ∀ t, area (o₁.q t) = lam ^ 2 * area (o.q (t / κ)) := by
    intro t; rw [hq]; exact area_smul _ _
  have har' : ∀ t, area (o₁.q (κ * t)) = lam ^ 2 * area (o.q t) := by
    intro t; rw [har, mul_div_cancel_left₀ _ hκ.ne']
  refine ⟨o₁, κ * lo, κ * hi, mul_lt_mul_of_pos_left hlohi hκ, ?_, ?_, ?_, fun i => κ * times i,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t / κ ∈ Icc lo hi :=
      ⟨by rw [le_div_iff₀ hκ]; linarith [ht.1], by rw [div_le_iff₀ hκ]; linarith [ht.2]⟩
    rw [hdom]; exact hsub ht'
  · rw [har']; exact mul_ne_zero (pow_ne_zero 2 hl.ne') hlo
  · rw [har']; exact mul_ne_zero (pow_ne_zero 2 hl.ne') hhi
  · intro i j hij
    exact mul_lt_mul_of_pos_left (hmono hij) hκ
  · intro i
    exact ⟨mul_lt_mul_of_pos_left (hin i).1 hκ, mul_lt_mul_of_pos_left (hin i).2 hκ⟩
  · intro t ht
    have ht' : t / κ ∈ Icc lo hi :=
      ⟨by rw [le_div_iff₀ hκ]; linarith [ht.1], by rw [div_le_iff₀ hκ]; linarith [ht.2]⟩
    rw [har t]
    constructor
    · intro h
      have h0 : area (o.q (t / κ)) = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h (pow_ne_zero 2 hl.ne')
        · exact h
      obtain ⟨i, hi⟩ := (hzero _ ht').1 h0
      exact ⟨i, by show κ * times i = t; rw [hi]; field_simp⟩
    · rintro ⟨i, hi⟩
      have : times i = t / κ := by rw [eq_div_iff hκ.ne', mul_comm]; exact hi
      rw [(hzero _ ht').2 ⟨i, this⟩, mul_zero]
  · intro i
    have e : o₁.q (κ * times i) = lam • o.q (times i) := by
      rw [hq, mul_div_cancel_left₀ _ hκ.ne']
    rw [e]
    exact (middle_smul_iff lam hl.ne' _ _).2 (hmid i)
  · intro i
    obtain ⟨d, hd0, hd⟩ := hder i
    have h1 : HasDerivAt (fun t : ℝ => t / κ) (1 / κ) (κ * times i) := by
      simpa using (hasDerivAt_id (κ * times i)).div_const κ
    have h2 : HasDerivAt (fun t => area (o.q t)) d (κ * times i / κ) := by
      rw [mul_div_cancel_left₀ _ hκ.ne']; exact hd
    have h3 := (h2.comp (κ * times i) h1).const_mul (lam ^ 2)
    refine ⟨lam ^ 2 * (d * (1 / κ)), ?_, ?_⟩
    · have : 1 / κ ≠ 0 := by positivity
      exact mul_ne_zero (pow_ne_zero 2 hl.ne') (mul_ne_zero hd0 this)
    · have hfun : (fun t => area (o₁.q t)) =
          fun t => lam ^ 2 * (fun t => area (o.q t)) (t / κ) := by
        funext t; exact har t
      rw [hfun]
      exact h3

end ACS4
