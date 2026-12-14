import ACS4.ShortCalc
import ACS4.ShortACSProblem4

/-! Jacobi coordinates (Sections 5.2 and 5.3). State `s = (u, u̇, Y, Ẏ) : Short.HS`; `K`, `cr`, `dt`, `revS` from ShortDefs. -/

noncomputable section
open Filter Topology Set
namespace ACS4.Two
open ACS4.Short

/-! ### Mass combinations (paper: `mu` = m_AB, `Mt` = M, `al` = λ_A, `be` = λ_B, `nu` = m̂₁,
`eta` = m̂₂) -/
def mu (m : Mass) : ℝ := m 0 + m 1
def Mt (m : Mass) : ℝ := m 0 + m 1 + m 2
def al (m : Mass) : ℝ := m 0 / mu m
def be (m : Mass) : ℝ := m 1 / mu m
def nu (m : Mass) : ℝ := m 0 * m 1 / mu m
def eta (m : Mass) : ℝ := m 2 * mu m / Mt m

private theorem mu_pos {m : Mass} (hm : PositiveMass m) : 0 < mu m := add_pos (hm 0) (hm 1)
private theorem Mt_pos {m : Mass} (hm : PositiveMass m) : 0 < Mt m :=
  add_pos (add_pos (hm 0) (hm 1)) (hm 2)

theorem al_add_be {m : Mass} (hm : PositiveMass m) : al m + be m = 1 := by
  have h : mu m ≠ 0 := (mu_pos hm).ne'
  unfold al be
  rw [← add_div]
  exact div_self h

private theorem nu_pos {m : Mass} (hm : PositiveMass m) : 0 < nu m :=
  div_pos (mul_pos (hm 0) (hm 1)) (mu_pos hm)
private theorem eta_pos {m : Mass} (hm : PositiveMass m) : 0 < eta m :=
  div_pos (mul_pos (hm 2) (mu_pos hm)) (Mt_pos hm)
private theorem al_pos {m : Mass} (hm : PositiveMass m) : 0 < al m := div_pos (hm 0) (mu_pos hm)
private theorem be_pos {m : Mass} (hm : PositiveMass m) : 0 < be m := div_pos (hm 1) (mu_pos hm)

/-! ### Small algebraic helpers -/
private theorem K_neg (w : ℂ) : K (-w) = -K w := by
  simp [K, norm_neg]

private theorem smul_div_K (r : ℝ) (w : ℂ) : (r / ‖w‖ ^ 3) • w = r • K w := by
  simp only [K, div_eq_mul_inv, mul_smul]

private theorem star_mul_re' (u v : ℂ) : (star u * v).re = u.re * v.re + u.im * v.im := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem star_mul_im' (u v : ℂ) : (star u * v).im = u.re * v.im - u.im * v.re := by
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem sq_norm_re_im' (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

private theorem cr_anti (z w : ℂ) : cr z w = -cr w z := by
  simp only [cr, star_mul_im']; ring

private theorem dt_comm (z w : ℂ) : dt z w = dt w z := by
  simp only [dt, star_mul_re']; ring

private theorem cr_def' (z w : ℂ) : cr z w = z.re * w.im - z.im * w.re := star_mul_im' z w
private theorem dt_def' (z w : ℂ) : dt z w = z.re * w.re + z.im * w.im := star_mul_re' z w

private theorem dt_eq_neg_norm_mul {z w : ℂ} (hc : cr z w = 0) (hd : dt z w < 0) :
    dt z w = -(‖z‖ * ‖w‖) := by
  have h := dt_sq_add_cr_sq z w
  rw [hc] at h
  have hp : 0 ≤ ‖z‖ * ‖w‖ := by positivity
  have h2 : (dt z w + ‖z‖ * ‖w‖) * (dt z w - ‖z‖ * ‖w‖) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exfalso; linarith

private theorem dt_eq_norm_mul {z w : ℂ} (hc : cr z w = 0) (hd : 0 < dt z w) :
    dt z w = ‖z‖ * ‖w‖ := by
  have h := dt_sq_add_cr_sq z w
  rw [hc] at h
  have hp : 0 ≤ ‖z‖ * ‖w‖ := by positivity
  have h2 : (dt z w + ‖z‖ * ‖w‖) * (dt z w - ‖z‖ * ‖w‖) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exfalso; linarith
  · linarith

/-! ### The field (11) -/
def jf (m : Mass) (s : HS) : HS :=
  (s.2.1,
   -(mu m) • K s.1 + m 2 • (K (s.2.2.1 - be m • s.1) - K (s.2.2.1 + al m • s.1)),
   s.2.2.2,
   -(Mt m) • (al m • K (s.2.2.1 - be m • s.1) + be m • K (s.2.2.1 + al m • s.1)))

/-- `r ≠ 0`, `d_A ≠ 0`, `d_B ≠ 0`. -/
def JFree (m : Mass) (s : HS) : Prop :=
  s.1 ≠ 0 ∧ s.2.2.1 - be m • s.1 ≠ 0 ∧ s.2.2.1 + al m • s.1 ≠ 0

theorem isOpen_JFree (m : Mass) : IsOpen {s : HS | JFree m s} := by
  have h1 : IsOpen {s : HS | s.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have h2 : IsOpen {s : HS | s.2.2.1 - be m • s.1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have h3 : IsOpen {s : HS | s.2.2.1 + al m • s.1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- `Short.K` is smooth away from `0`. -/
theorem contDiffAt_K' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    {x : X} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => K (f y)) x := by
  have hn : ContDiffAt ℝ n (fun y => ‖f y‖) x := (contDiffAt_norm ℝ h).comp x hf
  have hn3 : ContDiffAt ℝ n (fun y => ‖f y‖ ^ 3) x := hn.pow 3
  have hne : ‖f x‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 h)
  exact hn3.inv hne |>.smul hf

theorem contDiffAt_jf (m : Mass) {s : HS} (h : JFree m s) : ContDiffAt ℝ 1 (jf m) s := by
  have cu : ContDiff ℝ 1 (fun x : HS => x.1) := by fun_prop
  have cdu : ContDiff ℝ 1 (fun x : HS => x.2.1) := by fun_prop
  have cdY : ContDiff ℝ 1 (fun x : HS => x.2.2.2) := by fun_prop
  have cA : ContDiff ℝ 1 (fun x : HS => x.2.2.1 - be m • x.1) := by fun_prop
  have cB : ContDiff ℝ 1 (fun x : HS => x.2.2.1 + al m • x.1) := by fun_prop
  have ku := contDiffAt_K' (cu.contDiffAt (x := s)) h.1
  have kA := contDiffAt_K' (cA.contDiffAt (x := s)) h.2.1
  have kB := contDiffAt_K' (cB.contDiffAt (x := s)) h.2.2
  unfold jf
  refine ContDiffAt.prodMk cdu.contDiffAt (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk
    cdY.contDiffAt ?_))
  · exact (ku.const_smul (-(mu m))).add ((kA.sub kB).const_smul (m 2))
  · exact ((kA.const_smul (al m)).add (kB.const_smul (be m))).const_smul (-(Mt m))

/-- Velocity reversal as a continuous linear map (`revL s = revS s`). -/
def revL : HS →L[ℝ] HS :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap ((-ContinuousLinearMap.id ℝ ℂ).prodMap
    ((ContinuousLinearMap.id ℝ ℂ).prodMap (-ContinuousLinearMap.id ℝ ℂ)))

theorem revL_apply (s : HS) : revL s = revS s := by
  ext <;> simp [revL, revS]
theorem jf_revS (m : Mass) (s : HS) : jf m (revS s) = -revS (jf m s) := by
  ext <;> simp [jf, revS]
theorem JFree_revS (m : Mass) (s : HS) : JFree m (revS s) ↔ JFree m s := by
  simp [JFree, revS]

/-! ### Reconstruction of the three bodies (mass centre at 0) -/
def jpos (m : Mass) (u Y : ℂ) : State :=
  ![-(m 2 / Mt m) • Y + be m • u, -(m 2 / Mt m) • Y - al m • u, -(m 2 / Mt m) • Y + Y]
def jq (m : Mass) (s : HS) : State := jpos m s.1 s.2.2.1
def jv (m : Mass) (s : HS) : State := jpos m s.2.1 s.2.2.2

theorem jpos_sub10 {m : Mass} (hm : PositiveMass m) (u Y : ℂ) :
    jpos m u Y 1 - jpos m u Y 0 = -u := by
  have h := al_add_be hm
  have hb : be m = 1 - al m := by linarith
  simp only [jpos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hb]; module
theorem jpos_sub20 (m : Mass) (u Y : ℂ) : jpos m u Y 2 - jpos m u Y 0 = Y - be m • u := by
  simp only [jpos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  module
theorem jpos_sub21 (m : Mass) (u Y : ℂ) : jpos m u Y 2 - jpos m u Y 1 = Y + al m • u := by
  simp only [jpos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  module
theorem jpos_centered {m : Mass} (hm : PositiveMass m) (u Y : ℂ) :
    ∑ i : Body, (m i) • jpos m u Y i = 0 := by
  have hmu : mu m ≠ 0 := (mu_pos hm).ne'
  have hM : Mt m ≠ 0 := (Mt_pos hm).ne'
  have h1 : m 0 * be m - m 1 * al m = 0 := by unfold be al; ring
  have h2 : m 2 - (m 0 + m 1 + m 2) * (m 2 / Mt m) = 0 := by
    have : Mt m = m 0 + m 1 + m 2 := rfl
    rw [← this]
    have h3 : Mt m * (m 2 / Mt m) = m 2 := by field_simp
    rw [h3]; ring
  have e : ∑ i : Body, (m i) • jpos m u Y i =
      (m 0 * be m - m 1 * al m) • u + (m 2 - (m 0 + m 1 + m 2) * (m 2 / Mt m)) • Y := by
    simp only [Fin.sum_univ_three, jpos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    module
  rw [e, h1, h2]; simp

private theorem jq_sub10 {m : Mass} (hm : PositiveMass m) (s : HS) :
    jq m s 1 - jq m s 0 = -s.1 := jpos_sub10 hm _ _
private theorem jq_sub20 (m : Mass) (s : HS) : jq m s 2 - jq m s 0 = s.2.2.1 - be m • s.1 :=
  jpos_sub20 m _ _
private theorem jq_sub21 (m : Mass) (s : HS) : jq m s 2 - jq m s 1 = s.2.2.1 + al m • s.1 :=
  jpos_sub21 m _ _
private theorem jq_sub01 {m : Mass} (hm : PositiveMass m) (s : HS) :
    jq m s 0 - jq m s 1 = s.1 := by
  rw [← neg_sub, jq_sub10 hm, neg_neg]
private theorem jq_sub02 (m : Mass) (s : HS) :
    jq m s 0 - jq m s 2 = -(s.2.2.1 - be m • s.1) := by
  rw [← neg_sub, jq_sub20]
private theorem jq_sub12 (m : Mass) (s : HS) :
    jq m s 1 - jq m s 2 = -(s.2.2.1 + al m • s.1) := by
  rw [← neg_sub, jq_sub21]

theorem jq_collisionFree {m : Mass} (hm : PositiveMass m) {s : HS} (h : JFree m s) :
    CollisionFree (jq m s) := by
  have d10 : jq m s 1 - jq m s 0 ≠ 0 := by rw [jq_sub10 hm]; exact neg_ne_zero.2 h.1
  have d20 : jq m s 2 - jq m s 0 ≠ 0 := by rw [jq_sub20]; exact h.2.1
  have d21 : jq m s 2 - jq m s 1 ≠ 0 := by rw [jq_sub21]; exact h.2.2
  have n01 : jq m s 0 ≠ jq m s 1 := fun e => d10 (by rw [e]; ring)
  have n02 : jq m s 0 ≠ jq m s 2 := fun e => d20 (by rw [e]; ring)
  have n12 : jq m s 1 ≠ jq m s 2 := fun e => d21 (by rw [e]; ring)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hij n01 | exact absurd hij.symm n01
    | exact absurd hij n02 | exact absurd hij.symm n02
    | exact absurd hij n12 | exact absurd hij.symm n12

theorem jpos_hasDerivAt (m : Mass) {u Y : ℝ → ℂ} {u' Y' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hY : HasDerivAt Y Y' t) (i : Body) :
    HasDerivAt (fun s => jpos m (u s) (Y s) i) (jpos m u' Y' i) t := by
  have hc : HasDerivAt (fun s => -(m 2 / Mt m) • Y s) (-(m 2 / Mt m) • Y') t :=
    hY.const_smul (-(m 2 / Mt m))
  fin_cases i
  · exact hc.add (hu.const_smul (be m))
  · exact hc.sub (hu.const_smul (al m))
  · exact hc.add hY

private theorem force_two' (m : Mass) (q : State) :
    force m q 2 = (m 0 / ‖q 0 - q 2‖ ^ 3) • (q 0 - q 2) +
      (m 1 / ‖q 1 - q 2‖ ^ 3) • (q 1 - q 2) := by
  simp [force, Fin.sum_univ_three]

/-- Newton's equations (1) from (11). -/
theorem jpos_jf_eq_force {m : Mass} (hm : PositiveMass m) (s : HS) (i : Body) :
    jpos m (jf m s).2.1 (jf m s).2.2.2 i = force m (jq m s) i := by
  have hmu : (m 0 : ℂ) + m 1 ≠ 0 := by exact_mod_cast (mu_pos hm).ne'
  have hM : (m 0 : ℂ) + m 1 + m 2 ≠ 0 := by exact_mod_cast (Mt_pos hm).ne'
  fin_cases i
  · show jpos m (jf m s).2.1 (jf m s).2.2.2 0 = force m (jq m s) 0
    rw [force_zero, jq_sub10 hm, jq_sub20]
    simp only [smul_div_K, K_neg]
    simp only [jpos, jf, Matrix.cons_val_zero]
    generalize K s.1 = a
    generalize K (s.2.2.1 - be m • s.1) = b
    generalize K (s.2.2.1 + al m • s.1) = c
    simp only [mu, Mt, al, be, Complex.real_smul, smul_neg, neg_smul]
    push_cast
    field_simp
    ring
  · show jpos m (jf m s).2.1 (jf m s).2.2.2 1 = force m (jq m s) 1
    rw [force_one, jq_sub01 hm, jq_sub21]
    simp only [smul_div_K, K_neg]
    simp only [jpos, jf, Matrix.cons_val_one, Matrix.head_cons]
    generalize K s.1 = a
    generalize K (s.2.2.1 - be m • s.1) = b
    generalize K (s.2.2.1 + al m • s.1) = c
    simp only [mu, Mt, al, be, Complex.real_smul, smul_neg, neg_smul]
    push_cast
    field_simp
    ring
  · show jpos m (jf m s).2.1 (jf m s).2.2.2 2 = force m (jq m s) 2
    rw [force_two', jq_sub02, jq_sub12]
    simp only [smul_div_K, K_neg]
    simp only [jpos, jf, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    generalize K s.1 = a
    generalize K (s.2.2.1 - be m • s.1) = b
    generalize K (s.2.2.1 + al m • s.1) = c
    simp only [mu, Mt, al, be, Complex.real_smul, smul_neg, neg_smul]
    push_cast
    field_simp
    ring

/-! ### Conserved quantities and area in Jacobi form -/
def Jang (m : Mass) (s : HS) : ℝ := nu m * cr s.1 s.2.1 + eta m * cr s.2.2.1 s.2.2.2
def energyJ (m : Mass) (s : HS) : ℝ :=
  (nu m * ‖s.2.1‖ ^ 2 + eta m * ‖s.2.2.2‖ ^ 2) / 2 -
    (m 0 * m 1 / ‖s.1‖ + m 0 * m 2 / ‖s.2.2.1 - be m • s.1‖ +
      m 1 * m 2 / ‖s.2.2.1 + al m • s.1‖)

private theorem angularMomentum_eq' (m : Mass) (q v : State) :
    angularMomentum m q v =
      ∑ i : Body, m i * ((q i).re * (v i).im - (q i).im * (v i).re) := by
  simp only [angularMomentum, Complex.mul_im]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem energy_three' (m : Mass) (q v : State) :
    energy m q v = (m 0 * ‖v 0‖ ^ 2 + m 1 * ‖v 1‖ ^ 2 + m 2 * ‖v 2‖ ^ 2) / 2 -
      (m 0 * m 1 / ‖q 1 - q 0‖ + m 0 * m 2 / ‖q 2 - q 0‖ + m 1 * m 2 / ‖q 2 - q 1‖) := by
  simp [energy, Fin.sum_univ_three]

theorem angularMomentum_jq {m : Mass} (hm : PositiveMass m) (s : HS) :
    angularMomentum m (jq m s) (jv m s) = Jang m s := by
  have hmu : mu m ≠ 0 := (mu_pos hm).ne'
  have hM : Mt m ≠ 0 := (Mt_pos hm).ne'
  rw [angularMomentum_eq']
  simp only [Fin.sum_univ_three, jq, jv, jpos, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.neg_re, Complex.neg_im, Jang, cr_def']
  simp only [nu, eta, al, be, mu, Mt] at *
  field_simp
  ring

theorem energy_jq {m : Mass} (hm : PositiveMass m) (s : HS) :
    energy m (jq m s) (jv m s) = energyJ m s := by
  have hmu : mu m ≠ 0 := (mu_pos hm).ne'
  have hM : Mt m ≠ 0 := (Mt_pos hm).ne'
  have hk : m 0 * ‖jv m s 0‖ ^ 2 + m 1 * ‖jv m s 1‖ ^ 2 + m 2 * ‖jv m s 2‖ ^ 2 =
      nu m * ‖s.2.1‖ ^ 2 + eta m * ‖s.2.2.2‖ ^ 2 := by
    simp only [jv, jpos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sq_norm_re_im', Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    simp only [nu, eta, al, be, mu, Mt] at *
    field_simp
    ring
  rw [energy_three', hk, jq_sub10 hm, jq_sub20, jq_sub21, norm_neg]
  rfl

/-- Signed double area `= Y × u = R r f`. -/
theorem area_jq {m : Mass} (hm : PositiveMass m) (s : HS) : area (jq m s) = cr s.2.2.1 s.1 := by
  unfold area
  rw [jq_sub10 hm, jq_sub20]
  simp only [cr_def', star_mul_im', Complex.neg_re, Complex.neg_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-! ### Middle body -/

private theorem exists_real_smul_of_im_eq_zero {u v : ℂ} (hu : u ≠ 0) (him : (star u * v).im = 0) :
    ∃ ρ : ℝ, v = ρ • u ∧ (star u * v).re = ρ * ‖u‖ ^ 2 := by
  have hn : u.re * u.re + u.im * u.im ≠ 0 := by
    have := Complex.normSq_pos.2 hu
    rw [Complex.normSq_apply] at this
    exact this.ne'
  rw [star_mul_im'] at him
  refine ⟨(u.re * v.re + u.im * v.im) / (u.re * u.re + u.im * u.im), ?_, ?_⟩
  · apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination (-u.im) * him
    · simp only [Complex.smul_im, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination (u.re) * him
  · rw [star_mul_re', sq_norm_re_im', div_mul_cancel₀ _ hn]

private theorem middle_one_of_re_neg {q : State} {u v : ℂ} (hq0 : q 0 - q 1 = u)
    (hq2 : q 2 - q 1 = v)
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

private theorem middle_zero_of_re_pos {q : State} {u v : ℂ} (hq0 : q 0 - q 1 = u)
    (hq2 : q 2 - q 1 = v)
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

/-- `g = -1`, `R > α r`: `B` in the middle (Lemma 5.2(b)). -/
theorem middle_one_jq {m : Mass} (hm : PositiveMass m) {s : HS} (h : JFree m s)
    (hc : cr s.2.2.1 s.1 = 0) (hd : dt s.2.2.1 s.1 < 0) (hR : al m * ‖s.1‖ < ‖s.2.2.1‖) :
    Middle (jq m s) 1 := by
  have hn : 0 < ‖s.1‖ := norm_pos_iff.2 h.1
  have hdt := dt_eq_neg_norm_mul hc hd
  refine middle_one_of_re_neg (jq_sub01 hm s) (jq_sub21 m s) h.1 ?_ ?_
  · rw [star_mul_im']
    simp only [cr_def'] at hc
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linarith
  · rw [star_mul_re']
    simp only [dt_def'] at hdt
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have e : ‖s.1‖ ^ 2 = s.1.re * s.1.re + s.1.im * s.1.im := sq_norm_re_im' _
    have e2 : s.1.re * (s.2.2.1.re + al m * s.1.re) + s.1.im * (s.2.2.1.im + al m * s.1.im) =
        (s.2.2.1.re * s.1.re + s.2.2.1.im * s.1.im) + al m * ‖s.1‖ ^ 2 := by rw [e]; ring
    rw [e2, hdt]
    nlinarith [mul_pos hn (sub_pos.2 hR)]

/-- `g = 1`, `R > β r`: `A` in the middle (Lemma 5.2(b)). -/
theorem middle_zero_jq {m : Mass} (hm : PositiveMass m) {s : HS} (h : JFree m s)
    (hc : cr s.2.2.1 s.1 = 0) (hd : 0 < dt s.2.2.1 s.1) (hR : be m * ‖s.1‖ < ‖s.2.2.1‖) :
    Middle (jq m s) 0 := by
  have hn : 0 < ‖s.1‖ := norm_pos_iff.2 h.1
  have hdt := dt_eq_norm_mul hc hd
  have hal := al_pos hm
  have hab := al_add_be hm
  have hre : (star s.1 * (s.2.2.1 + al m • s.1)).re = ‖s.2.2.1‖ * ‖s.1‖ + al m * ‖s.1‖ ^ 2 := by
    rw [star_mul_re']
    simp only [dt_def'] at hdt
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have e : ‖s.1‖ ^ 2 = s.1.re * s.1.re + s.1.im * s.1.im := sq_norm_re_im' _
    nlinarith
  have him : (star s.1 * (s.2.2.1 + al m • s.1)).im = 0 := by
    rw [star_mul_im']
    simp only [cr_def'] at hc
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linarith
  have hp : ‖s.1‖ ^ 2 < (star s.1 * (s.2.2.1 + al m • s.1)).re := by
    rw [hre]; nlinarith [mul_pos hn (sub_pos.2 hR)]
  refine middle_zero_of_re_pos (jq_sub01 hm s) (jq_sub21 m s) h.1 him (lt_trans (pow_pos hn 2) hp) ?_
  have hsq := dt_sq_add_cr_sq s.1 (s.2.2.1 + al m • s.1)
  have hdt' : dt s.1 (s.2.2.1 + al m • s.1) = (star s.1 * (s.2.2.1 + al m • s.1)).re := rfl
  by_contra hge
  replace hge := not_lt.1 hge
  have h2 : ‖s.2.2.1 + al m • s.1‖ ^ 2 ≤ ‖s.1‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hge 2
  have hu2 : 0 < ‖s.1‖ ^ 2 := by positivity
  rw [hdt'] at hsq
  nlinarith [mul_le_mul_of_nonneg_left h2 hu2.le, sq_nonneg (cr s.1 (s.2.2.1 + al m • s.1))]

/-! ### The quantities of (13) -/
def fA (s : HS) : ℝ := cr s.2.2.1 s.1 / (‖s.2.2.1‖ * ‖s.1‖)
def gA (s : HS) : ℝ := dt s.2.2.1 s.1 / (‖s.2.2.1‖ * ‖s.1‖)
def hA (s : HS) : ℝ := cr s.1 s.2.1
def WA (m : Mass) (s : HS) : ℝ := -gA s * (1 / ‖s.1‖ ^ 2 + nu m / (eta m * ‖s.2.2.1‖ ^ 2))
def DA (m : Mass) (s : HS) : ℝ :=
  m 2 * ‖s.1‖ * ‖s.2.2.1‖ * (1 / ‖s.2.2.1 + al m • s.1‖ ^ 3 - 1 / ‖s.2.2.1 - be m • s.1‖ ^ 3)
/-- Rate of `fA` along any curve whose position components move with the state's own
velocity components (true for `jf` and for the δ-scaled field). -/
def fdot (s : HS) : ℝ :=
  (cr s.2.2.2 s.1 + cr s.2.2.1 s.2.1) / (‖s.2.2.1‖ * ‖s.1‖) -
    fA s * (dt s.2.2.1 s.2.2.2 / ‖s.2.2.1‖ ^ 2 + dt s.1 s.2.1 / ‖s.1‖ ^ 2)

theorem fA_sq_add_gA_sq {s : HS} (hu : s.1 ≠ 0) (hY : s.2.2.1 ≠ 0) : fA s ^ 2 + gA s ^ 2 = 1 := by
  have hR : ‖s.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hr : ‖s.1‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have h : cr s.2.2.1 s.1 ^ 2 + dt s.2.2.1 s.1 ^ 2 = (‖s.2.2.1‖ * ‖s.1‖) ^ 2 := by
    have := dt_sq_add_cr_sq s.2.2.1 s.1
    rw [mul_pow]; linarith
  unfold fA gA
  rw [div_pow, div_pow, ← add_div, h, div_self (pow_ne_zero 2 (mul_ne_zero hR hr))]

private theorem cA_fA {s : HS} (hu : s.1 ≠ 0) (hY : s.2.2.1 ≠ 0) : ContinuousAt fA s := by
  have hn : ‖s.2.2.1‖ * ‖s.1‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hY) (norm_ne_zero_iff.2 hu)
  have := (ctsAt_cr (s := s) cA_c3 cA_c1).div ((cA_norm (s := s) cA_c3).mul (cA_norm cA_c1)) hn
  exact this

private theorem cA_gA {s : HS} (hu : s.1 ≠ 0) (hY : s.2.2.1 ≠ 0) : ContinuousAt gA s := by
  have hn : ‖s.2.2.1‖ * ‖s.1‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hY) (norm_ne_zero_iff.2 hu)
  have := (ctsAt_dt (s := s) cA_c3 cA_c1).div ((cA_norm (s := s) cA_c3).mul (cA_norm cA_c1)) hn
  exact this

theorem continuousOn_fA : ContinuousOn fA {s : HS | s.1 ≠ 0 ∧ s.2.2.1 ≠ 0} :=
  fun _ hs => (cA_fA hs.1 hs.2).continuousWithinAt
theorem continuousOn_gA : ContinuousOn gA {s : HS | s.1 ≠ 0 ∧ s.2.2.1 ≠ 0} :=
  fun _ hs => (cA_gA hs.1 hs.2).continuousWithinAt
theorem continuousOn_fdot : ContinuousOn fdot {s : HS | s.1 ≠ 0 ∧ s.2.2.1 ≠ 0} := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  have hR : ‖s.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hs.2
  have hr : ‖s.1‖ ≠ 0 := norm_ne_zero_iff.2 hs.1
  have hn : ‖s.2.2.1‖ * ‖s.1‖ ≠ 0 := mul_ne_zero hR hr
  have n1 := (cA_norm (s := s) cA_c3).pow 2
  have n2 := (cA_norm (s := s) cA_c1).pow 2
  have t1 := ((ctsAt_cr (s := s) cA_c4 cA_c1).add (ctsAt_cr (s := s) cA_c3 cA_c2)).div
    ((cA_norm (s := s) cA_c3).mul (cA_norm cA_c1)) hn
  have t2 := ((ctsAt_dt (s := s) cA_c3 cA_c4).div n1 (pow_ne_zero 2 hR)).add
    ((ctsAt_dt (s := s) cA_c1 cA_c2).div n2 (pow_ne_zero 2 hr))
  have := t1.sub ((cA_fA hs.1 hs.2).mul t2)
  exact this
theorem continuousOn_WA (m : Mass) : ContinuousOn (WA m) {s : HS | JFree m s ∧ s.2.2.1 ≠ 0} := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  have hR : ‖s.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hs.2
  have hr : ‖s.1‖ ≠ 0 := norm_ne_zero_iff.2 hs.1.1
  have hg := (cA_gA hs.1.1 hs.2).neg
  have n1 := (cA_norm (s := s) cA_c3).pow 2
  have n2 := (cA_norm (s := s) cA_c1).pow 2
  have t1 := (continuousAt_const (y := (1 : ℝ))).div n2 (pow_ne_zero 2 hr)
  have t2 : ContinuousAt (fun s : HS => nu m / (eta m * ‖s.2.2.1‖ ^ 2)) s := by
    by_cases he : eta m = 0
    · simp only [he, zero_mul, div_zero]; exact continuousAt_const
    · exact (continuousAt_const (y := nu m)).div
        ((continuousAt_const (y := eta m)).mul n1) (mul_ne_zero he (pow_ne_zero 2 hR))
  have := hg.mul (t1.add t2)
  exact this
theorem continuousOn_DA (m : Mass) : ContinuousOn (DA m) {s : HS | JFree m s} := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  have hA := (cA_c3 (s := s)).sub ((cA_c1 (s := s)).const_smul (be m))
  have hB := (cA_c3 (s := s)).add ((cA_c1 (s := s)).const_smul (al m))
  have nA := (cA_norm hA).pow 3
  have nB := (cA_norm hB).pow 3
  have tA := (continuousAt_const (y := (1 : ℝ))).div nA (pow_ne_zero 3 (norm_ne_zero_iff.2 hs.2.1))
  have tB := (continuousAt_const (y := (1 : ℝ))).div nB (pow_ne_zero 3 (norm_ne_zero_iff.2 hs.2.2))
  have := (((continuousAt_const (y := m 2)).mul (cA_norm (s := s) cA_c1)).mul
    (cA_norm (s := s) cA_c3)).mul (tB.sub tA)
  exact this

theorem hasDerivAt_fA {ζ : ℝ → HS} {ζ' : HS} {t : ℝ} (h : HasDerivAt ζ ζ' t)
    (h1 : ζ'.1 = (ζ t).2.1) (h3 : ζ'.2.2.1 = (ζ t).2.2.2)
    (hu : (ζ t).1 ≠ 0) (hY : (ζ t).2.2.1 ≠ 0) :
    HasDerivAt (fun t => fA (ζ t)) (fdot (ζ t)) t := by
  obtain ⟨d1, d2, d3, d4⟩ := hs_comp h
  have hN := hasDerivAt_cross' d3 d1
  have hR := hasDerivAt_norm_cplx' d3 hY
  have hr := hasDerivAt_norm_cplx' d1 hu
  have hD := hR.mul hr
  have hne : ‖(ζ t).2.2.1‖ * ‖(ζ t).1‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 hY) (norm_ne_zero_iff.2 hu)
  have hq := hN.div hD hne
  refine hq.congr_deriv ?_
  have hR0 : ‖(ζ t).2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hr0 : ‖(ζ t).1‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [h1, h3]
  simp only [Pi.mul_apply, fdot, fA, cr, dt, Complex.add_im, Complex.add_re]
  field_simp

private theorem fdot_key {u Y du dY : ℂ} (hu : u ≠ 0) (hY : Y ≠ 0) :
    (cr dY u + cr Y du) - cr Y u * (dt Y dY / ‖Y‖ ^ 2 + dt u du / ‖u‖ ^ 2) =
      dt Y u * (cr u du / ‖u‖ ^ 2 - cr Y dY / ‖Y‖ ^ 2) := by
  have h1 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  have h2 : ‖Y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hY)
  obtain ⟨a, ha⟩ : ∃ a, a = ‖u‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖Y‖ ^ 2 := ⟨_, rfl⟩
  rw [← ha] at h1 ⊢
  rw [← hb] at h2 ⊢
  have ha' : a = u.re * u.re + u.im * u.im := by rw [ha, sq_norm_re_im']
  have hb' : b = Y.re * Y.re + Y.im * Y.im := by rw [hb, sq_norm_re_im']
  simp only [cr_def', dt_def']
  field_simp
  subst ha' hb'
  ring

/-- `ḟ = -W h` under `J = 0` ((13), first identity). -/
theorem fdot_eq {m : Mass} (hm : PositiveMass m) {s : HS} (hu : s.1 ≠ 0) (hY : s.2.2.1 ≠ 0)
    (hJ : Jang m s = 0) : fdot s = -(WA m s * hA s) := by
  have hR : ‖s.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hr : ‖s.1‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have heta : eta m ≠ 0 := (eta_pos hm).ne'
  have k := fdot_key (du := s.2.1) (dY := s.2.2.2) hu hY
  have hJ' : cr s.2.2.1 s.2.2.2 = -(nu m * cr s.1 s.2.1) / eta m := by
    unfold Jang at hJ
    field_simp
    linarith
  have e1 : fdot s = ((cr s.2.2.2 s.1 + cr s.2.2.1 s.2.1) -
      cr s.2.2.1 s.1 * (dt s.2.2.1 s.2.2.2 / ‖s.2.2.1‖ ^ 2 + dt s.1 s.2.1 / ‖s.1‖ ^ 2)) /
      (‖s.2.2.1‖ * ‖s.1‖) := by
    unfold fdot fA; ring
  rw [e1, k, hJ']
  unfold WA gA hA
  field_simp
  ring

/-- `ḣ = D f` ((13), second identity). -/
theorem hasDerivAt_hA {m : Mass} {ζ : ℝ → HS} {t : ℝ} (h : HasDerivAt ζ (jf m (ζ t)) t)
    (hf : JFree m (ζ t)) (hY : (ζ t).2.2.1 ≠ 0) :
    HasDerivAt (fun t => hA (ζ t)) (DA m (ζ t) * fA (ζ t)) t := by
  obtain ⟨d1, d2, d3, d4⟩ := hs_comp h
  have hc := hasDerivAt_cross' d1 d2
  refine hc.congr_deriv ?_
  have hR : ‖(ζ t).2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hr : ‖(ζ t).1‖ ≠ 0 := norm_ne_zero_iff.2 hf.1
  have hA' : (jf m (ζ t)).1 = (ζ t).2.1 := rfl
  have e : cr (ζ t).1 (jf m (ζ t)).2.1 = DA m (ζ t) * fA (ζ t) := by
    have : (jf m (ζ t)).2.1 = -(mu m) • K (ζ t).1 +
        m 2 • (K ((ζ t).2.2.1 - be m • (ζ t).1) - K ((ζ t).2.2.1 + al m • (ζ t).1)) := rfl
    rw [this]
    simp only [cr_add_right, cr_smul_right, cr_sub_right, cr_K, cr_K_right, cr_add_right,
      cr_self, mul_zero, sub_zero, add_zero]
    rw [cr_anti (ζ t).1 (ζ t).2.2.1]
    unfold DA fA
    field_simp
    ring
  have e1 : (star (jf m (ζ t)).1 * (ζ t).2.1 + star (ζ t).1 * (jf m (ζ t)).2.1).im =
      cr (jf m (ζ t)).1 (ζ t).2.1 + cr (ζ t).1 (jf m (ζ t)).2.1 := by
    simp only [cr, Complex.add_im]
  beta_reduce
  rw [e1, hA', cr_self, zero_add, e]

/-- Area derivative along any curve; at an area zero it equals `R r ḟ`. -/
theorem hasDerivAt_area {ζ : ℝ → HS} {ζ' : HS} {t : ℝ} (h : HasDerivAt ζ ζ' t)
    (h1 : ζ'.1 = (ζ t).2.1) (h3 : ζ'.2.2.1 = (ζ t).2.2.2) :
    HasDerivAt (fun t => cr (ζ t).2.2.1 (ζ t).1)
      (cr (ζ t).2.2.2 (ζ t).1 + cr (ζ t).2.2.1 (ζ t).2.1) t := by
  obtain ⟨d1, d2, d3, d4⟩ := hs_comp h
  have hN := hasDerivAt_cross' d3 d1
  refine hN.congr_deriv ?_
  rw [h1, h3]
  simp only [cr, Complex.add_im]
theorem area_rate_at_zero {s : HS} (hu : s.1 ≠ 0) (hY : s.2.2.1 ≠ 0)
    (hc : cr s.2.2.1 s.1 = 0) :
    cr s.2.2.2 s.1 + cr s.2.2.1 s.2.1 = ‖s.2.2.1‖ * ‖s.1‖ * fdot s := by
  have hn : ‖s.2.2.1‖ * ‖s.1‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 hY) (norm_ne_zero_iff.2 hu)
  have h0 : fA s = 0 := by unfold fA; rw [hc, zero_div]
  unfold fdot
  rw [h0, zero_mul, sub_zero]
  field_simp
theorem cr_eq_fA {s : HS} : cr s.2.2.1 s.1 = ‖s.2.2.1‖ * ‖s.1‖ * fA s := by
  unfold fA
  by_cases hn : ‖s.2.2.1‖ * ‖s.1‖ = 0
  · rw [hn, zero_mul]
    rcases mul_eq_zero.1 hn with h | h
    · have : s.2.2.1 = 0 := norm_eq_zero.1 h
      rw [this]; simp [cr]
    · have : s.1 = 0 := norm_eq_zero.1 h
      rw [this]; simp [cr]
  · have hR : ‖s.2.2.1‖ ≠ 0 := fun h => hn (by rw [h, zero_mul])
    have hr : ‖s.1‖ ≠ 0 := fun h => hn (by rw [h, mul_zero])
    field_simp
theorem dt_eq_gA {s : HS} : dt s.2.2.1 s.1 = ‖s.2.2.1‖ * ‖s.1‖ * gA s := by
  unfold gA
  by_cases hn : ‖s.2.2.1‖ * ‖s.1‖ = 0
  · rw [hn, zero_mul]
    rcases mul_eq_zero.1 hn with h | h
    · have : s.2.2.1 = 0 := norm_eq_zero.1 h
      rw [this]; simp [dt]
    · have : s.1 = 0 := norm_eq_zero.1 h
      rw [this]; simp [dt]
  · have hR : ‖s.2.2.1‖ ≠ 0 := fun h => hn (by rw [h, zero_mul])
    have hr : ‖s.1‖ ≠ 0 := fun h => hn (by rw [h, mul_zero])
    field_simp

end ACS4.Two
