import ACS4.Jacobi

noncomputable section
namespace ACS4

def newtonKernel (z : ℂ) : ℂ := (‖z‖^3)⁻¹ • z

theorem newtonKernel_neg (z : ℂ) : newtonKernel (-z) = -newtonKernel z := by
  simp [newtonKernel]

def jacobiExterior (a b : ℝ) (u v : ℂ) : ℂ := v-(a/(a+b)) • u

def jacobiInnerPerturbation (a b c : ℝ) (u y : ℂ) : ℂ :=
  c • (newtonKernel (y-(b/(a+b)) • u)-newtonKernel (y+(a/(a+b)) • u))

def jacobiOuterAcceleration (a b c : ℝ) (u y : ℂ) : ℂ :=
  (-(a+b+c)/(a+b)) •
    (b • newtonKernel (y+(a/(a+b)) • u)+a • newtonKernel (y-(b/(a+b)) • u))

theorem jacobi_exterior_distances (a b : ℝ) (u v : ℂ) (hab : a+b ≠ 0) :
    jacobiExterior a b u v+(a/(a+b)) • u = v ∧
    jacobiExterior a b u v-(b/(a+b)) • u = v-u := by
  constructor
  · simp [jacobiExterior]
  · apply Complex.ext <;>
      simp only [jacobiExterior, Complex.sub_re, Complex.sub_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> field_simp <;> ring

theorem force_kernel_form (m : Mass) (q : State) (i : Body) :
    force m q i = ∑ j : Body, if j=i then 0 else m j • newtonKernel (q j-q i) := by
  simp only [force, newtonKernel, smul_smul, div_eq_mul_inv]

theorem force_kernel_three (m : Mass) (q : State) :
    force m q 0 = -(m 1) • newtonKernel (q 0-q 1)+m 2 • newtonKernel (q 2-q 0) ∧
    force m q 1 = m 0 • newtonKernel (q 0-q 1)+m 2 • newtonKernel (q 2-q 1) ∧
    force m q 2 = -(m 0) • newtonKernel (q 2-q 0)-(m 1) • newtonKernel (q 2-q 1) := by
  have h01 : q 1-q 0 = -(q 0-q 1) := by abel
  have h02 : q 0-q 2 = -(q 2-q 0) := by abel
  have h12 : q 1-q 2 = -(q 2-q 1) := by abel
  simp only [force_kernel_form, Fin.sum_univ_three]
  norm_num
  rw [h01, h02, h12, newtonKernel_neg, newtonKernel_neg, newtonKernel_neg]
  constructor <;> ring

/-- The inner Jacobi equation is derived directly from the original force
sum. In particular the exterior vector is not frozen. -/
theorem force_jacobi_inner (m : Mass) (q : State) (hm : m 0+m 1 ≠ 0) :
    force m q 0-force m q 1 = -(m 0+m 1) • newtonKernel (q 0-q 1)+
      jacobiInnerPerturbation (m 0) (m 1) (m 2) (q 0-q 1)
        (jacobiExterior (m 0) (m 1) (q 0-q 1) (q 2-q 1)) := by
  obtain ⟨hv, hvu⟩ := jacobi_exterior_distances (m 0) (m 1) (q 0-q 1) (q 2-q 1) hm
  have hdiff : q 2-q 1-(q 0-q 1) = q 2-q 0 := by abel
  rw [jacobiInnerPerturbation, hv, hvu, hdiff,
    (force_kernel_three m q).1, (force_kernel_three m q).2.1]
  module

theorem force_jacobi_outer (m : Mass) (q : State) (hm : m 0+m 1 ≠ 0) :
    (force m q 2-force m q 1)-(m 0/(m 0+m 1)) • (force m q 0-force m q 1) =
      jacobiOuterAcceleration (m 0) (m 1) (m 2) (q 0-q 1)
        (jacobiExterior (m 0) (m 1) (q 0-q 1) (q 2-q 1)) := by
  obtain ⟨hv, hvu⟩ := jacobi_exterior_distances (m 0) (m 1) (q 0-q 1) (q 2-q 1) hm
  have hdiff : q 2-q 1-(q 0-q 1) = q 2-q 0 := by abel
  rw [jacobiOuterAcceleration, hv, hvu, hdiff,
    (force_kernel_three m q).1, (force_kernel_three m q).2.1, (force_kernel_three m q).2.2]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> field_simp <;> ring

theorem Orbit.jacobi_inner_velocity_deriv {m : Mass} (o : Orbit m)
    (hm : PositiveMass m) {t : ℝ} (ht : t ∈ o.domain) :
    HasDerivAt (fun s => o.v s 0-o.v s 1)
      (-(m 0+m 1) • newtonKernel (o.q t 0-o.q t 1)+
        jacobiInnerPerturbation (m 0) (m 1) (m 2) (o.q t 0-o.q t 1)
          (jacobiExterior (m 0) (m 1) (o.q t 0-o.q t 1) (o.q t 2-o.q t 1))) t := by
  rw [← force_jacobi_inner m (o.q t) (ne_of_gt (add_pos (hm 0) (hm 1)))]
  exact o.relative_velocity_deriv ht 0 1

theorem Orbit.jacobi_outer_position_deriv {m : Mass} (o : Orbit m)
    {t : ℝ} (ht : t ∈ o.domain) :
    HasDerivAt (fun s => jacobiExterior (m 0) (m 1) (o.q s 0-o.q s 1) (o.q s 2-o.q s 1))
      (jacobiExterior (m 0) (m 1) (o.v t 0-o.v t 1) (o.v t 2-o.v t 1)) t := by
  exact (o.relative_position_deriv ht 2 1).sub
    ((o.relative_position_deriv ht 0 1).const_smul (m 0/(m 0+m 1)))

theorem Orbit.jacobi_outer_velocity_deriv {m : Mass} (o : Orbit m)
    (hm : PositiveMass m) {t : ℝ} (ht : t ∈ o.domain) :
    HasDerivAt (fun s => jacobiExterior (m 0) (m 1) (o.v s 0-o.v s 1) (o.v s 2-o.v s 1))
      (jacobiOuterAcceleration (m 0) (m 1) (m 2) (o.q t 0-o.q t 1)
        (jacobiExterior (m 0) (m 1) (o.q t 0-o.q t 1) (o.q t 2-o.q t 1))) t := by
  rw [← force_jacobi_outer m (o.q t) (ne_of_gt (add_pos (hm 0) (hm 1)))]
  exact (o.relative_velocity_deriv ht 2 1).sub
    ((o.relative_velocity_deriv ht 0 1).const_smul (m 0/(m 0+m 1)))

/-- The two exterior denominators in the Jacobi chart are precisely the
original exterior distances, so neither vanishes on an ordinary orbit. -/
theorem Orbit.jacobi_exterior_distances_ne_zero {m : Mass} (o : Orbit m)
    (hm : PositiveMass m) {t : ℝ} (ht : t ∈ o.domain) :
    let u := o.q t 0-o.q t 1
    let y := jacobiExterior (m 0) (m 1) u (o.q t 2-o.q t 1)
    y+(m 0/(m 0+m 1)) • u ≠ 0 ∧ y-(m 1/(m 0+m 1)) • u ≠ 0 := by
  dsimp only
  obtain ⟨hv,hvu⟩ := jacobi_exterior_distances (m 0) (m 1)
    (o.q t 0-o.q t 1) (o.q t 2-o.q t 1) (ne_of_gt (add_pos (hm 0) (hm 1)))
  rw [hv,hvu]
  have hdiff : o.q t 2-o.q t 1-(o.q t 0-o.q t 1) = o.q t 2-o.q t 0 := by abel
  rw [hdiff]
  exact ⟨norm_pos_iff.mp (o.distance_pos ht (by decide)),
    norm_pos_iff.mp (o.distance_pos ht (by decide))⟩

end ACS4
