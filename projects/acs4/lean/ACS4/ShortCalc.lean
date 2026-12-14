import ACS4.ShortDefs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# ShortCalc: derivatives and continuity along a trajectory

The calculus behind Lemma 3.8(d) (`r̈`), (7) (`θ̇_i`, `ḣ_i`) and `Ṗ` (Lemma 3.8(c)).  Every
derivative is an explicit
continuous function of the state (needed by `two_branch`).
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS}


/-! ### Auxiliary calculus and algebra -/

theorem hs_comp {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : ℝ → E × F × G × H} {g' : E × F × G × H} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s).1) g'.1 t ∧
    HasDerivAt (fun s => (g s).2.1) g'.2.1 t ∧
    HasDerivAt (fun s => (g s).2.2.1) g'.2.2.1 t ∧
    HasDerivAt (fun s => (g s).2.2.2) g'.2.2.2 t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := F × G × H) (p := g t)).comp_hasDerivAt t h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := F × G × H) (p := g t)).comp_hasDerivAt t h
  have h21 := (hasFDerivAt_fst (𝕜 := ℝ) (E := F) (F := G × H) (p := (g t).2)).comp_hasDerivAt t h2
  have h22 := (hasFDerivAt_snd (𝕜 := ℝ) (E := F) (F := G × H) (p := (g t).2)).comp_hasDerivAt t h2
  have h221 := (hasFDerivAt_fst (𝕜 := ℝ) (E := G) (F := H) (p := (g t).2.2)).comp_hasDerivAt t h22
  have h222 := (hasFDerivAt_snd (𝕜 := ℝ) (E := G) (F := H) (p := (g t).2.2)).comp_hasDerivAt t h22
  exact ⟨h1, h21, h221, h222⟩

theorem hasDerivAt_norm_cplx' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t)
    (hf : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) ((star (f t) * f').re / ‖f t‖) t := by
  have hn : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hf)
  have h3 := h.norm_sq.sqrt hn
  have e1 : (fun s => Real.sqrt (‖f s‖ ^ 2)) = fun s => ‖f s‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [e1] at h3
  convert h3 using 1
  have hr : Real.sqrt (‖f t‖ ^ 2) = ‖f t‖ := Real.sqrt_sq (norm_nonneg _)
  rw [hr]
  have : ‖f t‖ ≠ 0 := norm_ne_zero_iff.2 hf
  have hi : inner ℝ (f t) f' = (star (f t) * f').re := by
    simp [Complex.inner]; ring
  rw [hi]
  field_simp

theorem hasDerivAt_cross' {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (star (f s) * g s).im) ((star f' * g t + star (f t) * g').im) t := by
  have H := (HasDerivAt.star hf).mul hg
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H)

theorem hasDerivAt_dot' {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (star (f s) * g s).re) ((star f' * g t + star (f t) * g').re) t := by
  have H := (HasDerivAt.star hf).mul hg
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H)

theorem K_star (w : ℂ) : K (star w) = star (K w) := by
  simp [K, star_smul]

theorem dt_smul_self (c : ℝ) (u : ℂ) : dt u (c • u) = c * ‖u‖ ^ 2 := by
  simp only [dt, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem cr_smul_self (c : ℝ) (u : ℂ) : cr u (c • u) = 0 := by
  simp only [cr, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dt_K (u : ℂ) (hu : u ≠ 0) : dt u (K u) = 1 / ‖u‖ := by
  have : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  simp only [K, dt_smul_self]
  field_simp

theorem cr_K (u : ℂ) : cr u (K u) = 0 := cr_smul_self _ u

theorem cr_add_right (a b c : ℂ) : cr a (b + c) = cr a b + cr a c := by
  simp [cr, mul_add]
theorem dt_add_right (a b c : ℂ) : dt a (b + c) = dt a b + dt a c := by
  simp [dt, mul_add]
theorem cr_sub_right (a b c : ℂ) : cr a (b - c) = cr a b - cr a c := by
  simp [cr, mul_sub]
theorem cr_smul_right (r : ℝ) (a b : ℂ) : cr a (r • b) = r * cr a b := by
  simp only [cr, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
theorem dt_smul_right (r : ℝ) (a b : ℂ) : dt a (r • b) = r * dt a b := by
  simp only [dt, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
theorem cr_smul_right' (r : ℝ) (a b : ℂ) : cr a (r • b) = r * cr a b := cr_smul_right r a b

/-- `K` evaluated against `w`: the cross product of `w` with `K v`. -/
theorem cr_K_right (a v : ℂ) : cr a (K v) = (‖v‖ ^ 3)⁻¹ * cr a v := by
  simp only [K]; exact cr_smul_right _ _ _

theorem continuousAt_K {w : ℂ} (hw : w ≠ 0) : ContinuousAt K w := by
  have h1 : ContinuousAt (fun z : ℂ => ((‖z‖ ^ 3)⁻¹ : ℝ)) w :=
    ((continuous_norm.continuousAt.pow 3).inv₀ (pow_ne_zero 3 (norm_ne_zero_iff.2 hw)))
  exact h1.smul continuousAt_id

theorem hasDerivAt_view {f' : HS} {t : ℝ} (h : HasDerivAt ζ f' t) :
    HasDerivAt (fun τ => view true (ζ τ)) (view true f') t := by
  obtain ⟨h1, h2, h3, h4⟩ := hs_comp h
  exact h3.star.prodMk (h4.star.prodMk (h1.star.prodMk h2.star))

theorem continuous_view : Continuous (view true) := by
  unfold view
  fun_prop

theorem field_swap (x y : ℝ) (s : HS) : field y x (view true s) = view true (field x y s) := by
  simp only [field, view_true, ← K_star, star_sub, star_add, star_smul, star_neg, star_trivial]

private theorem Traj.swap (hT : Traj x y I ζ) : Traj y x I (fun t => view true (ζ t)) := by
  refine ⟨hT.isOpen, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have := hasDerivAt_view (hT.deriv t ht)
    rwa [← field_swap] at this
  · intro t ht; exact (Free_view _).2 (hT.free t ht)
  · intro t ht
    have h := hT.zam t ht
    simp only [ZAM, view_true, cr, star_star, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  · intro t ht
    have h := hT.energy t ht
    simp only [EnergyBd, view_true, norm_star, ← star_sub, norm_sub_rev] at h ⊢
    convert h using 1 <;> ring


theorem cr_self (u : ℂ) : cr u u = 0 := by
  simp only [cr, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

theorem re_star_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

theorem im_star_self (z : ℂ) : (star z * z).im = 0 := by
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

theorem dt_sq_add_cr_sq (u w : ℂ) : dt u w ^ 2 + cr u w ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  simp only [dt, cr, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- `fpert` in the `false` view. -/
theorem fpert_false (x y : ℝ) (s : HS) :
    fpert x y false s = y • (K (s.2.2.1 - s.1) - K s.2.2.1) := rfl

theorem field_fst (x y : ℝ) (s : HS) : (field x y s).1 = s.2.1 := rfl
theorem field_snd1 (x y : ℝ) (s : HS) :
    (field x y s).2.1 = -(1 + x) • K s.1 + fpert x y false s := rfl

theorem dt_field (x y : ℝ) (s : HS) (hu : s.1 ≠ 0) :
    dt s.1 (field x y s).2.1 = -(1 + x) / ‖s.1‖ + dt s.1 (fpert x y false s) := by
  rw [field_snd1, dt_add_right, dt_smul_right, dt_K _ hu]
  ring

theorem cr_field (x y : ℝ) (s : HS) :
    cr s.1 (field x y s).2.1 = cr s.1 (fpert x y false s) := by
  rw [field_snd1, cr_add_right, cr_smul_right, cr_K]
  ring

theorem cr_fpert (x y : ℝ) (s : HS) :
    cr s.1 (fpert x y false s) =
      y * cr s.1 s.2.2.1 * (1 / ‖s.2.2.1 - s.1‖ ^ 3 - 1 / ‖s.2.2.1‖ ^ 3) := by
  rw [fpert_false, cr_smul_right, cr_sub_right, cr_K_right, cr_K_right, cr_sub_right, cr_self]
  simp only [sub_zero, one_div]
  ring

/-! ### Derivatives in the `false` view -/

section FalseView
variable {t : ℝ}

theorem hasDerivAt_r_false (hd : HasDerivAt ζ (field x y (ζ t)) t) (hf : Free (ζ t)) :
    HasDerivAt (fun τ => r false (ζ τ)) (rdot false (ζ t)) t :=
  hasDerivAt_norm_cplx' (hs_comp hd).1 hf.1

theorem hasDerivAt_rdot_false (hd : HasDerivAt ζ (field x y (ζ t)) t) (hf : Free (ζ t)) :
    HasDerivAt (fun τ => rdot false (ζ τ)) (rddot x y false (ζ t)) t := by
  obtain ⟨h1, h2, -, -⟩ := hs_comp hd
  have hu := hf.1
  have hr : ‖(ζ t).1‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have H1 := hasDerivAt_dot' h1 h2
  have H2 := hasDerivAt_norm_cplx' h1 hu
  have H := H1.div H2 hr
  have e : (fun τ => rdot false (ζ τ)) =
      fun τ => (star (ζ τ).1 * (ζ τ).2.1).re / ‖(ζ τ).1‖ := rfl
  rw [e]
  convert H using 1
  have hd2 : (star (field x y (ζ t)).1 * (ζ t).2.1 + star (ζ t).1 * (field x y (ζ t)).2.1).re =
      ‖(ζ t).2.1‖ ^ 2 + (-(1 + x) / ‖(ζ t).1‖ + dt (ζ t).1 (fpert x y false (ζ t))) := by
    rw [Complex.add_re, field_fst, re_star_self]
    congr 1
    exact dt_field x y (ζ t) hu
  rw [hd2]
  have key := dt_sq_add_cr_sq (ζ t).1 (ζ t).2.1
  simp only [rddot, h, r, view_false, mI_false]
  have e3 : (star (ζ t).1 * (field x y (ζ t)).1).re = dt (ζ t).1 (ζ t).2.1 := rfl
  rw [e3]
  generalize ‖(ζ t).1‖ = r at *
  generalize ‖(ζ t).2.1‖ = n at *
  generalize dt (ζ t).1 (fpert x y false (ζ t)) = F
  have e2 : (star (ζ t).1 * (ζ t).2.1).re = dt (ζ t).1 (ζ t).2.1 := rfl
  rw [e2]
  generalize dt (ζ t).1 (ζ t).2.1 = P at *
  generalize cr (ζ t).1 (ζ t).2.1 = C at *
  have hn : n ^ 2 = (P ^ 2 + C ^ 2) / r ^ 2 := by
    field_simp; linarith
  rw [hn]
  field_simp
  ring

theorem hasDerivAt_h_false (hd : HasDerivAt ζ (field x y (ζ t)) t) (_hf : Free (ζ t)) :
    HasDerivAt (fun τ => h false (ζ τ)) (hdot x y false (ζ t)) t := by
  obtain ⟨h1, h2, -, -⟩ := hs_comp hd
  have H := (hasDerivAt_cross' h1 h2).neg
  have e : (fun τ => h false (ζ τ)) = fun τ => -(star (ζ τ).1 * (ζ τ).2.1).im := rfl
  rw [e]
  convert H using 1
  have h0 : (star (field x y (ζ t)).1 * (ζ t).2.1).im = 0 := im_star_self _
  have h3 : (star (ζ t).1 * (field x y (ζ t)).2.1).im = cr (ζ t).1 (field x y (ζ t)).2.1 := rfl
  rw [Complex.add_im, h0, h3, cr_field, cr_fpert]
  simp only [hdot, view_false, mJ_false]
  ring

theorem hasDerivAt_crUU_false (hd : HasDerivAt ζ (field x y (ζ t)) t) :
    HasDerivAt (fun τ => cr (ζ τ).1 (ζ τ).2.2.1)
      (cr (ζ t).2.1 (ζ t).2.2.1 + cr (ζ t).1 (ζ t).2.2.2) t := by
  obtain ⟨h1, -, h3, h4⟩ := hs_comp hd
  exact hasDerivAt_cross' h1 h3

end FalseView

section Transfer
variable {t : ℝ}

theorem traj_deriv (hT : Traj x y I ζ) (ht : t ∈ I) : HasDerivAt ζ (field x y (ζ t)) t :=
  hT.deriv t ht

end Transfer

theorem hasDerivAt_r (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    HasDerivAt (fun τ => r i (ζ τ)) (rdot i (ζ t)) t := by
  cases i
  · exact hasDerivAt_r_false (hT.deriv t ht) (hT.free t ht)
  · have H := hasDerivAt_r_false (hT.swap.deriv t ht) (hT.swap.free t ht)
    simp only [← r_swap, ← rdot_swap] at H
    exact H
theorem hasDerivAt_rdot (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    HasDerivAt (fun τ => rdot i (ζ τ)) (rddot x y i (ζ t)) t := by -- Lemma 3.8(d)
  cases i
  · exact hasDerivAt_rdot_false (hT.deriv t ht) (hT.free t ht)
  · have H := hasDerivAt_rdot_false (hT.swap.deriv t ht) (hT.swap.free t ht)
    simp only [← rdot_swap, ← rddot_swap] at H
    exact H
theorem hasDerivAt_h (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    HasDerivAt (fun τ => h i (ζ τ)) (hdot x y i (ζ t)) t := by -- (7), second identity
  cases i
  · exact hasDerivAt_h_false (hT.deriv t ht) (hT.free t ht)
  · have H := hasDerivAt_h_false (hT.swap.deriv t ht) (hT.swap.free t ht)
    simp only [← h_swap, ← hdot_swap] at H
    exact H
/-! ### The angle `θ_i` -/

theorem cr_w (u du Y Y' : ℂ) :
    cr (-(star u) * Y) (-(star du) * Y + -(star u) * Y') =
      -‖Y‖ ^ 2 * cr u du + ‖u‖ ^ 2 * cr Y Y' := by
  simp only [cr, Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im]
  ring

theorem cr_Y_formula (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (u du U dU : ℂ)
    (hz : x * cr u du + y * cr U dU + x * y * cr (U - u) (dU - du) = 0) :
    cr (U - (alpha x : ℂ) * u) (dU - (alpha x : ℂ) * du) =
      -(cr u du) * x * (1 + x + y) / (y * (1 + x) ^ 2) := by
  have h1x : (1 + x) ≠ 0 := by positivity
  have e : cr (U - (alpha x : ℂ) * u) (dU - (alpha x : ℂ) * du) =
      cr U dU - alpha x * (cr U du + cr u dU) + alpha x ^ 2 * cr u du := by
    simp only [cr, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e2 : cr (U - u) (dU - du) = cr U dU - (cr U du + cr u dU) + cr u du := by
    simp only [cr, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [e]
  rw [e2] at hz
  unfold alpha
  generalize cr U dU = c2 at *
  generalize cr U du + cr u dU = X at *
  generalize cr u du = c1 at *
  field_simp
  linear_combination (1 + x) * hz

theorem slit_aux {s : HS} {m : ℝ} (hm : 0 ≤ m) (hg : Good s) :
    -(star s.1) * Yj m s ∈ Complex.slitPlane := by
  have ha : 0 ≤ alpha m := div_nonneg hm (by linarith)
  have hre : (-(star s.1) * Yj m s).re = -dt s.1 s.2.2.1 + alpha m * ‖s.1‖ ^ 2 := by
    simp only [dt, Yj, Complex.sq_norm, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (-(star s.1) * Yj m s).im = -cr s.1 s.2.2.1 := by
    simp only [cr, Yj, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.mem_slitPlane_iff]
  obtain ⟨h1, h2⟩ := hg
  rcases h1.lt_or_eq with h | h
  · right; rw [him]; linarith
  · left; rw [hre]
    have := h2 h
    nlinarith [mul_nonneg ha (sq_nonneg ‖s.1‖)]

theorem slit_of_good {s : HS} (hf : Free s) (hg : Good s) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Bool) :
    -(star (view i s).1) * Yj (mI x y i) (view i s) ∈ Complex.slitPlane ∧
    -(star s.1 * s.2.2.1) ∈ Complex.slitPlane := by
  refine ⟨?_, ?_⟩
  · cases i
    · exact slit_aux hx hg
    · exact slit_aux hy ((Good_view s).2 hg)
  · have h := slit_aux (s := s) (m := 0) le_rfl hg
    have e : -(star s.1) * Yj 0 s = -(star s.1 * s.2.2.1) := by
      simp [Yj, alpha]
    rwa [e] at h

theorem hasDerivAt_arg_comp {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (hw : HasDerivAt w w' t)
    (hs : w t ∈ Complex.slitPlane) :
    HasDerivAt (fun τ => Complex.arg (w τ)) (cr (w t) w' / ‖w t‖ ^ 2) t := by
  have L := hw.clog_real hs
  have I := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t L
  have e : (fun τ => Complex.arg (w τ)) =
      (Complex.imCLM ∘ fun τ => Complex.log (w τ)) := by
    funext τ; simp [Complex.log_im]
  rw [e]
  refine I.congr_deriv ?_
  have hw0 : w t ≠ 0 := Complex.slitPlane_ne_zero hs
  have hn : Complex.normSq (w t) ≠ 0 := (Complex.normSq_pos.2 hw0).ne'
  simp only [Complex.imCLM_apply, cr, Complex.sq_norm, Complex.div_im, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

theorem alpha_lt_one {m : ℝ} (hm : 0 ≤ m) : alpha m < 1 := by
  unfold alpha
  rw [div_lt_one (by linarith)]
  linarith

theorem alpha_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ alpha m := div_nonneg hm (by linarith)

theorem one_sub_sq_pos {m : ℝ} (hm : 0 ≤ m) (z : ℝ) : 0 < 1 - (alpha m * Real.sin z) ^ 2 := by
  have h1 := alpha_lt_one hm
  have h2 := alpha_nonneg hm
  have h3 : (alpha m * Real.sin z) ^ 2 ≤ alpha m ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one z)
  nlinarith

theorem hasDerivAt_Fz_aux {m : ℝ} (hm : 0 ≤ m) (z : ℝ) : HasDerivAt (Fz m) (Fd m z) z := by
  have hp := one_sub_sq_pos hm z
  have hs : HasDerivAt (fun z => alpha m * Real.sin z) (alpha m * Real.cos z) z :=
    (Real.hasDerivAt_sin z).const_mul _
  have h1 : alpha m * Real.sin z ≠ -1 := by
    intro h; rw [h] at hp; norm_num at hp
  have h2 : alpha m * Real.sin z ≠ 1 := by
    intro h; rw [h] at hp; norm_num at hp
  have h0 := Real.hasDerivAt_arcsin h1 h2
  have ha := HasDerivAt.comp (h := fun z => alpha m * Real.sin z) z h0 hs
  have H := (hasDerivAt_id z).add ha
  have e : Fz m = (fun z => id z + (Real.arcsin ∘ fun z => alpha m * Real.sin z) z) := rfl
  rw [e]
  refine H.congr_deriv ?_
  simp only [Fd]
  ring

theorem hasDerivAt_theta_false (hx : 0 < x) (hy : 0 < y)
    (hd : HasDerivAt ζ (field x y (ζ t)) t) (hf : Free (ζ t)) (hz : ZAM x y (ζ t))
    (hg : Good (ζ t)) :
    HasDerivAt (fun τ => theta x y false (ζ τ)) (thetaRate x y false (ζ t) * h false (ζ t)) t := by
  obtain ⟨h1, -, h3, h4⟩ := hs_comp hd
  obtain ⟨hs, -⟩ := slit_of_good hf hg hx.le hy.le false
  have hu := hf.1
  have hw : HasDerivAt (fun τ => -(star (ζ τ).1) * ((ζ τ).2.2.1 - (alpha x : ℂ) * (ζ τ).1))
      (-(star (field x y (ζ t)).1) * ((ζ t).2.2.1 - (alpha x : ℂ) * (ζ t).1) +
        -(star (ζ t).1) * ((field x y (ζ t)).2.2.1 - (alpha x : ℂ) * (field x y (ζ t)).1)) t :=
    (h1.star.neg).mul (h3.sub (h1.const_mul (alpha x : ℂ)))
  have H := hasDerivAt_arg_comp hw hs
  have e : (fun τ => theta x y false (ζ τ)) =
      fun τ => Complex.arg (-(star (ζ τ).1) * ((ζ τ).2.2.1 - (alpha x : ℂ) * (ζ τ).1)) := rfl
  rw [e]
  refine H.congr_deriv ?_
  have hY : (ζ t).2.2.1 - (alpha x : ℂ) * (ζ t).1 ≠ 0 := by
    intro h0
    have : -(star (ζ t).1) * ((ζ t).2.2.1 - (alpha x : ℂ) * (ζ t).1) = 0 := by rw [h0, mul_zero]
    exact Complex.slitPlane_ne_zero hs this
  rw [show (field x y (ζ t)).2.2.1 = (ζ t).2.2.2 from rfl, show (field x y (ζ t)).1 = (ζ t).2.1 from rfl,
    cr_w, cr_Y_formula x y hx hy _ _ _ _ hz]
  have hnY : ‖(ζ t).2.2.1 - (alpha x : ℂ) * (ζ t).1‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hnu : ‖(ζ t).1‖ ≠ 0 := norm_ne_zero_iff.2 hu
  simp only [thetaRate, h, r, Yj, view_false, mI_false, mJ_false, norm_mul, norm_neg, norm_star]
  have hx1 : (1 + x) ≠ 0 := by positivity
  have hy0 : y ≠ 0 := hy.ne'
  generalize ‖(ζ t).1‖ = a at *
  generalize ‖(ζ t).2.2.1 - (alpha x : ℂ) * (ζ t).1‖ = b at *
  generalize cr (ζ t).1 (ζ t).2.1 = c
  field_simp
  ring

theorem hasDerivAt_Ftheta_false (hx : 0 < x) (hy : 0 < y)
    (hd : HasDerivAt ζ (field x y (ζ t)) t) (hf : Free (ζ t)) (hz : ZAM x y (ζ t))
    (hg : Good (ζ t)) :
    HasDerivAt (fun τ => Fz (mI x y false) (theta x y false (ζ τ)))
      (Fd (mI x y false) (theta x y false (ζ t)) *
        (thetaRate x y false (ζ t) * h false (ζ t))) t :=
  (hasDerivAt_Fz_aux hx.le _).comp t (hasDerivAt_theta_false hx hy hd hf hz hg)

theorem Bf_ge_one {m : ℝ} (hm : 0 ≤ m) (z : ℝ) : 1 ≤ 1 + m * (1 + Real.cos z) := by
  have := Real.neg_one_le_cos z
  nlinarith

theorem hasDerivAt_P_false (hx : 0 < x) (hy : 0 < y)
    (hd : HasDerivAt ζ (field x y (ζ t)) t) (hf : Free (ζ t)) (hz : ZAM x y (ζ t))
    (hg : Good (ζ t)) :
    HasDerivAt (fun τ => P x y false (ζ τ)) (Pdot x y false (ζ t)) t := by
  have hF := hasDerivAt_Ftheta_false hx hy hd hf hz hg
  have hB : HasDerivAt (fun τ => Bf x y false (ζ τ))
      (x * (-Real.sin (Fz x (theta x y false (ζ t))) *
        (Fd x (theta x y false (ζ t)) * (thetaRate x y false (ζ t) * h false (ζ t))))) t := by
    have := ((hF.cos).const_add 1).const_mul x
    exact this.const_add 1
  have hh := (hasDerivAt_h_false hd hf).const_mul (x + y)
  have hBf : Bf x y false (ζ t) ≠ 0 := by
    have := Bf_ge_one hx.le (Fz x (theta x y false (ζ t)))
    simp only [Bf, mI_false]
    linarith
  have H := hh.div (hB.const_mul y) (mul_ne_zero hy.ne' hBf)
  have e : (fun τ => P x y false (ζ τ)) = fun τ =>
      (x + y) * h false (ζ τ) / (y * Bf x y false (ζ τ)) := rfl
  rw [e]
  refine H.congr_deriv ?_
  simp only [Pdot, mI_false, mJ_false]
  field_simp
  ring


/-! ### Continuity at the state level -/

section StateCont

theorem contAt_swap {F G : HS → ℝ} {s : HS} (hFG : ∀ s, F s = G (view true s))
    (hG : ContinuousAt G (view true s)) : ContinuousAt F s := by
  have : F = G ∘ view true := funext hFG
  rw [this]; exact hG.comp continuous_view.continuousAt

variable {s : HS}

theorem cA_c1 : ContinuousAt (fun s : HS => s.1) s := continuous_fst.continuousAt
theorem cA_c2 : ContinuousAt (fun s : HS => s.2.1) s :=
  (continuous_fst.comp continuous_snd).continuousAt
theorem cA_c3 : ContinuousAt (fun s : HS => s.2.2.1) s :=
  (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
theorem cA_c4 : ContinuousAt (fun s : HS => s.2.2.2) s :=
  (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt

theorem ctsAt_dt {f g : HS → ℂ} (hf : ContinuousAt f s) (hg : ContinuousAt g s) :
    ContinuousAt (fun s => dt (f s) (g s)) s :=
  Complex.continuous_re.continuousAt.comp (hf.star.mul hg)

theorem ctsAt_cr {f g : HS → ℂ} (hf : ContinuousAt f s) (hg : ContinuousAt g s) :
    ContinuousAt (fun s => cr (f s) (g s)) s :=
  Complex.continuous_im.continuousAt.comp (hf.star.mul hg)

theorem ctsAt_K {f : HS → ℂ} (hf : ContinuousAt f s) (h0 : f s ≠ 0) :
    ContinuousAt (fun s => K (f s)) s := (continuousAt_K h0).comp hf

theorem cA_norm {f : HS → ℂ} (hf : ContinuousAt f s) : ContinuousAt (fun s => ‖f s‖) s :=
  continuous_norm.continuousAt.comp hf

theorem cA_r_false : ContinuousAt (fun s : HS => r false s) s := cA_norm cA_c1

theorem cA_h_false : ContinuousAt (fun s : HS => h false s) s :=
  (ctsAt_cr cA_c1 cA_c2).neg

theorem cA_fpert_false (x y : ℝ) (hf : Free s) :
    ContinuousAt (fun s : HS => fpert x y false s) s := by
  have h1 := ctsAt_K ((cA_c3 (s := s)).sub (cA_c1 (s := s))) (sub_ne_zero.2 hf.2.2)
  have h2 := ctsAt_K (cA_c3 (s := s)) hf.2.1
  exact (h1.sub h2).const_smul y

theorem cA_rdot_false (hf : Free s) : ContinuousAt (fun s : HS => rdot false s) s :=
  (ctsAt_dt cA_c1 cA_c2).div cA_r_false (norm_ne_zero_iff.2 hf.1)

theorem cA_rddot_false (x y : ℝ) (hf : Free s) :
    ContinuousAt (fun s : HS => rddot x y false s) s := by
  have hr : r false s ≠ 0 := norm_ne_zero_iff.2 hf.1
  have e1 : ContinuousAt (fun s : HS => h false s ^ 2 / r false s ^ 3) s :=
    (cA_h_false.pow 2).div (cA_r_false.pow 3) (pow_ne_zero 3 hr)
  have e2 : ContinuousAt (fun s : HS => (1 + mI x y false) / r false s ^ 2) s :=
    continuousAt_const.div (cA_r_false.pow 2) (pow_ne_zero 2 hr)
  have e3 : ContinuousAt (fun s : HS => dt (view false s).1 (fpert x y false s) / r false s) s :=
    (ctsAt_dt cA_c1 (cA_fpert_false x y hf)).div cA_r_false hr
  exact (e1.sub e2).add e3

theorem cA_hdot_false (x y : ℝ) (hf : Free s) :
    ContinuousAt (fun s : HS => hdot x y false s) s := by
  have h1 : ContinuousAt (fun s : HS => ‖s.2.2.1 - s.1‖ ^ 3) s :=
    (cA_norm ((cA_c3 (s := s)).sub (cA_c1 (s := s)))).pow 3
  have h2 : ContinuousAt (fun s : HS => ‖s.2.2.1‖ ^ 3) s := (cA_norm (cA_c3 (s := s))).pow 3
  have n1 : ‖s.2.2.1 - s.1‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 (sub_ne_zero.2 hf.2.2))
  have n2 : ‖s.2.2.1‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 hf.2.1)
  have h3 : ContinuousAt (fun s : HS => 1 / ‖s.2.2.1 - s.1‖ ^ 3 - 1 / ‖s.2.2.1‖ ^ 3) s :=
    (continuousAt_const.div h1 n1).sub (continuousAt_const.div h2 n2)
  have h4 : ContinuousAt (fun s : HS => cr s.1 s.2.2.1) s := ctsAt_cr cA_c1 cA_c3
  exact (continuousAt_const.mul h4).mul h3

theorem cA_Zsq_false (x y : ℝ) (hf : Free s) :
    ContinuousAt (fun s : HS => Zsq x y false s) s := by
  have hr : r false s ≠ 0 := norm_ne_zero_iff.2 hf.1
  have h1 : ContinuousAt (fun s : HS => ‖s.2.1‖ ^ 2) s := (cA_norm (cA_c2 (s := s))).pow 2
  have h2 : ContinuousAt (fun s : HS => 1 / r false s) s :=
    continuousAt_const.div cA_r_false hr
  exact h1.add (continuousAt_const.mul (continuousAt_const.sub h2))

theorem cA_fpertNorm_false (x y : ℝ) (hf : Free s) :
    ContinuousAt (fun s : HS => ‖fpert x y false s‖) s :=
  cA_norm (cA_fpert_false x y hf)

end StateCont

section StateCont2

variable {s : HS}

theorem continuous_Fz (m : ℝ) : Continuous (Fz m) := by
  unfold Fz
  fun_prop

theorem continuousAt_Fd_aux {m : ℝ} (hm : 0 ≤ m) (z : ℝ) : ContinuousAt (Fd m) z := by
  have hp := one_sub_sq_pos hm z
  unfold Fd
  have h1 : ContinuousAt (fun z : ℝ => Real.sqrt (1 - (alpha m * Real.sin z) ^ 2)) z := by
    have : Continuous (fun z : ℝ => Real.sqrt (1 - (alpha m * Real.sin z) ^ 2)) := by fun_prop
    exact this.continuousAt
  have h2 : ContinuousAt (fun z : ℝ => alpha m * Real.cos z) z := by
    have : Continuous (fun z : ℝ => alpha m * Real.cos z) := by fun_prop
    exact this.continuousAt
  exact continuousAt_const.add (h2.div h1 (Real.sqrt_pos.2 hp).ne')

theorem cA_theta_false (x y : ℝ) (hx : 0 ≤ x) (hg : Good s) :
    ContinuousAt (fun s : HS => theta x y false s) s := by
  have hs := slit_aux (s := s) hx hg
  have hw : ContinuousAt (fun s : HS => -(star s.1) * Yj x s) s := by
    have h3 : ContinuousAt (fun s : HS => s.2.2.1 - (alpha x : ℂ) * s.1) s :=
      (cA_c3 (s := s)).sub (continuousAt_const.mul (cA_c1 (s := s)))
    exact (((cA_c1 (s := s)).star).neg).mul h3
  exact ContinuousAt.comp (g := Complex.arg) (f := fun s : HS => -(star s.1) * Yj x s)
    (Complex.continuousAt_arg hs) hw

theorem Yj_ne {s : HS} {m : ℝ} (hm : 0 ≤ m) (hg : Good s) : Yj m s ≠ 0 := by
  intro h0
  have hs := slit_aux (s := s) hm hg
  rw [h0, mul_zero] at hs
  exact Complex.slitPlane_ne_zero hs rfl

theorem cA_thetaRate_false (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hf : Free s) (hg : Good s) :
    ContinuousAt (fun s : HS => thetaRate x y false s) s := by
  have hr : r false s ≠ 0 := norm_ne_zero_iff.2 hf.1
  have hY : ‖Yj x s‖ ≠ 0 := norm_ne_zero_iff.2 (Yj_ne hx.le hg)
  have h1x : (1 + x) ≠ 0 := by positivity
  have hYc : ContinuousAt (fun s : HS => ‖Yj x s‖ ^ 2) s := by
    have h3 : ContinuousAt (fun s : HS => Yj x s) s :=
      (cA_c3 (s := s)).sub (continuousAt_const.mul (cA_c1 (s := s)))
    exact (cA_norm h3).pow 2
  have e1 : ContinuousAt (fun s : HS => 1 / r false s ^ 2) s :=
    continuousAt_const.div (cA_r_false.pow 2) (pow_ne_zero 2 hr)
  have e2 : ContinuousAt (fun s : HS => x * (1 + x + y) / (y * (1 + x) ^ 2 * ‖Yj x s‖ ^ 2)) s :=
    continuousAt_const.div (continuousAt_const.mul hYc)
      (mul_ne_zero (mul_ne_zero hy.ne' (pow_ne_zero 2 h1x)) (pow_ne_zero 2 hY))
  exact e1.add e2

theorem cA_Ftheta_false (x y : ℝ) (hx : 0 ≤ x) (hg : Good s) :
    ContinuousAt (fun s : HS => Fz (mI x y false) (theta x y false s)) s :=
  (continuous_Fz x).continuousAt.comp (cA_theta_false x y hx hg)

theorem cA_Fdtheta_false (x y : ℝ) (hx : 0 ≤ x) (hg : Good s) :
    ContinuousAt (fun s : HS => Fd (mI x y false) (theta x y false s)) s :=
  (continuousAt_Fd_aux hx _).comp (cA_theta_false x y hx hg)

theorem cA_Bf_false (x y : ℝ) (hx : 0 ≤ x) (hg : Good s) :
    ContinuousAt (fun s : HS => Bf x y false s) s := by
  have h1 : ContinuousAt (fun s : HS => Real.cos (Fz x (theta x y false s))) s :=
    Real.continuous_cos.continuousAt.comp (cA_Ftheta_false x y hx hg)
  exact continuousAt_const.add (continuousAt_const.mul (continuousAt_const.add h1))

theorem Bf_ne (x y : ℝ) (hx : 0 ≤ x) (s : HS) : Bf x y false s ≠ 0 := by
  have := Bf_ge_one hx (Fz x (theta x y false s))
  simp only [Bf, mI_false]
  linarith

theorem cA_P_false (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hg : Good s) :
    ContinuousAt (fun s : HS => P x y false s) s := by
  have h1 : ContinuousAt (fun s : HS => (x + y) * h false s) s :=
    continuousAt_const.mul cA_h_false
  have h2 : ContinuousAt (fun s : HS => y * Bf x y false s) s :=
    continuousAt_const.mul (cA_Bf_false x y hx.le hg)
  exact h1.div h2 (mul_ne_zero hy.ne' (Bf_ne x y hx.le s))

theorem cA_Pdot_false (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hf : Free s) (hg : Good s) :
    ContinuousAt (fun s : HS => Pdot x y false s) s := by
  have hB := cA_Bf_false x y hx.le hg
  have hBn := Bf_ne x y hx.le s
  have e1 : ContinuousAt (fun s : HS => hdot x y false s / Bf x y false s) s :=
    (cA_hdot_false x y hf).div hB hBn
  have hsin : ContinuousAt (fun s : HS => Real.sin (Fz x (theta x y false s))) s :=
    Real.continuous_sin.continuousAt.comp (cA_Ftheta_false x y hx.le hg)
  have e2 : ContinuousAt (fun s : HS => h false s * x * Real.sin (Fz x (theta x y false s)) *
      Fd x (theta x y false s) * (thetaRate x y false s * h false s) / Bf x y false s ^ 2) s :=
    ((((cA_h_false.mul continuousAt_const).mul hsin).mul (cA_Fdtheta_false x y hx.le hg)).mul
      ((cA_thetaRate_false x y hx hy hf hg).mul cA_h_false)).div (hB.pow 2) (pow_ne_zero 2 hBn)
  exact continuousAt_const.mul (e1.add e2)

end StateCont2

section StateContGen

variable {x y : ℝ} {s : HS}

theorem sc_r (i : Bool) : ContinuousAt (fun s : HS => r i s) s := by
  cases i
  · exact cA_r_false
  · exact contAt_swap (G := fun s => r false s) (fun s => r_swap s) cA_r_false

theorem sc_rdot (hf : Free s) (i : Bool) : ContinuousAt (fun s : HS => rdot i s) s := by
  cases i
  · exact cA_rdot_false hf
  · exact contAt_swap (G := fun s => rdot false s) (fun s => rdot_swap s)
      (cA_rdot_false ((Free_view s).2 hf))

theorem sc_rddot (hf : Free s) (i : Bool) : ContinuousAt (fun s : HS => rddot x y i s) s := by
  cases i
  · exact cA_rddot_false x y hf
  · exact contAt_swap (G := fun s => rddot y x false s) (fun s => rddot_swap x y s)
      (cA_rddot_false y x ((Free_view s).2 hf))

theorem sc_h (i : Bool) : ContinuousAt (fun s : HS => h i s) s := by
  cases i
  · exact cA_h_false
  · exact contAt_swap (G := fun s => h false s) (fun s => h_swap s) cA_h_false

theorem sc_hdot (hf : Free s) (i : Bool) : ContinuousAt (fun s : HS => hdot x y i s) s := by
  cases i
  · exact cA_hdot_false x y hf
  · exact contAt_swap (G := fun s => hdot y x false s) (fun s => hdot_swap x y s)
      (cA_hdot_false y x ((Free_view s).2 hf))

theorem sc_fpertNorm (hf : Free s) (i : Bool) :
    ContinuousAt (fun s : HS => ‖fpert x y i s‖) s := by
  cases i
  · exact cA_fpertNorm_false x y hf
  · exact contAt_swap (G := fun s => ‖fpert y x false s‖) (fun s => by rw [fpert_swap])
      (cA_fpertNorm_false y x ((Free_view s).2 hf))

theorem sc_Zsq (hf : Free s) (i : Bool) : ContinuousAt (fun s : HS => Zsq x y i s) s := by
  cases i
  · exact cA_Zsq_false x y hf
  · exact contAt_swap (G := fun s => Zsq y x false s) (fun s => Zsq_swap x y s)
      (cA_Zsq_false y x ((Free_view s).2 hf))

theorem sc_theta (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : Good s) (i : Bool) :
    ContinuousAt (fun s : HS => theta x y i s) s := by
  cases i
  · exact cA_theta_false x y hx hg
  · exact contAt_swap (G := fun s => theta y x false s) (fun s => theta_swap x y s)
      (cA_theta_false y x hy ((Good_view s).2 hg))

theorem sc_thetaRate (hx : 0 < x) (hy : 0 < y) (hf : Free s) (hg : Good s) (i : Bool) :
    ContinuousAt (fun s : HS => thetaRate x y i s) s := by
  cases i
  · exact cA_thetaRate_false x y hx hy hf hg
  · exact contAt_swap (G := fun s => thetaRate y x false s) (fun s => thetaRate_swap x y s)
      (cA_thetaRate_false y x hy hx ((Free_view s).2 hf) ((Good_view s).2 hg))

theorem sc_Ftheta (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : Good s) (i : Bool) :
    ContinuousAt (fun s : HS => Fz (mI x y i) (theta x y i s)) s := by
  cases i
  · exact cA_Ftheta_false x y hx hg
  · exact contAt_swap (G := fun s => Fz (mI y x false) (theta y x false s))
      (fun s => Fz_theta_swap x y s) (cA_Ftheta_false y x hy ((Good_view s).2 hg))

theorem sc_Fdtheta (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : Good s) (i : Bool) :
    ContinuousAt (fun s : HS => Fd (mI x y i) (theta x y i s)) s := by
  cases i
  · exact cA_Fdtheta_false x y hx hg
  · exact contAt_swap (G := fun s => Fd (mI y x false) (theta y x false s))
      (fun s => rfl) (cA_Fdtheta_false y x hy ((Good_view s).2 hg))

theorem sc_P (hx : 0 < x) (hy : 0 < y) (hg : Good s) (i : Bool) :
    ContinuousAt (fun s : HS => P x y i s) s := by
  cases i
  · exact cA_P_false x y hx hy hg
  · exact contAt_swap (G := fun s => P y x false s) (fun s => P_swap x y s)
      (cA_P_false y x hy hx ((Good_view s).2 hg))

theorem sc_Pdot (hx : 0 < x) (hy : 0 < y) (hf : Free s) (hg : Good s) (i : Bool) :
    ContinuousAt (fun s : HS => Pdot x y i s) s := by
  cases i
  · exact cA_Pdot_false x y hx hy hf hg
  · exact contAt_swap (G := fun s => Pdot y x false s) (fun s => Pdot_swap x y s)
      (cA_Pdot_false y x hy hx ((Free_view s).2 hf) ((Good_view s).2 hg))

theorem sc_Theta (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : Good s) :
    ContinuousAt (fun s : HS => Theta x y s) s :=
  (sc_Ftheta hx hy hg false).max (sc_Ftheta hx hy hg true)

theorem sc_dmin : ContinuousAt (fun s : HS => dmin s) s :=
  (cA_norm (cA_c1 (s := s))).min (cA_norm (cA_c3 (s := s)))

end StateContGen

section TrajCont
variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS} {t : ℝ}

theorem Traj.cont (hT : Traj x y I ζ) (ht : t ∈ I) : ContinuousAt ζ t :=
  (hT.deriv t ht).continuousAt

end TrajCont

theorem hasDerivAt_theta (hx : 0 < x) (hy : 0 < y) (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I)
    (hg : Good (ζ t)) (i : Bool) :
    HasDerivAt (fun τ => theta x y i (ζ τ)) (thetaRate x y i (ζ t) * h i (ζ t)) t := by -- (7), first identity
  cases i
  · exact hasDerivAt_theta_false hx hy (hT.deriv t ht) (hT.free t ht) (hT.zam t ht) hg
  · exact hasDerivAt_theta_false hy hx (hT.swap.deriv t ht) (hT.swap.free t ht)
      (hT.swap.zam t ht) ((Good_view _).2 hg)
theorem hasDerivAt_Ftheta (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (hg : Good (ζ t)) (i : Bool) :
    HasDerivAt (fun τ => Fz (mI x y i) (theta x y i (ζ τ)))
      (Fd (mI x y i) (theta x y i (ζ t)) * (thetaRate x y i (ζ t) * h i (ζ t))) t := by
  cases i
  · exact hasDerivAt_Ftheta_false hx hy (hT.deriv t ht) (hT.free t ht) (hT.zam t ht) hg
  · exact hasDerivAt_Ftheta_false hy hx (hT.swap.deriv t ht) (hT.swap.free t ht)
      (hT.swap.zam t ht) ((Good_view _).2 hg)
theorem hasDerivAt_P (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hT : Traj x y I ζ)
    {t : ℝ} (ht : t ∈ I) (hg : Good (ζ t)) (i : Bool) :
    HasDerivAt (fun τ => P x y i (ζ τ)) (Pdot x y i (ζ t)) t := by
  cases i
  · exact hasDerivAt_P_false hx hy (hT.deriv t ht) (hT.free t ht) (hT.zam t ht) hg
  · exact hasDerivAt_P_false hy hx (hT.swap.deriv t ht) (hT.swap.free t ht)
      (hT.swap.zam t ht) ((Good_view _).2 hg)
theorem hasDerivAt_crUU (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ => cr (ζ τ).1 (ζ τ).2.2.1)
      (cr (ζ t).2.1 (ζ t).2.2.1 + cr (ζ t).1 (ζ t).2.2.2) t :=
  hasDerivAt_crUU_false (hT.deriv t ht)

theorem Traj.continuousOn (hT : Traj x y I ζ) : ContinuousOn ζ I :=
  fun t ht => (hT.deriv t ht).continuousAt.continuousWithinAt

/-! ### Continuity of the explicit derivative formulas (needed for `two_branch`) -/

theorem continuousAt_r (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    ContinuousAt (fun τ => r i (ζ τ)) t :=
  (sc_r i).comp (hT.cont ht)
theorem continuousAt_rdot (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    ContinuousAt (fun τ => rdot i (ζ τ)) t :=
  (sc_rdot (hT.free t ht) i).comp (hT.cont ht)
theorem continuousAt_rddot (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    ContinuousAt (fun τ => rddot x y i (ζ τ)) t :=
  (sc_rddot (hT.free t ht) i).comp (hT.cont ht)
theorem continuousAt_h (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    ContinuousAt (fun τ => h i (ζ τ)) t :=
  (sc_h i).comp (hT.cont ht)
theorem continuousAt_hdot (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    ContinuousAt (fun τ => hdot x y i (ζ τ)) t :=
  (sc_hdot (hT.free t ht) i).comp (hT.cont ht)
theorem continuousAt_dmin (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt (fun τ => dmin (ζ τ)) t :=
  sc_dmin.comp (hT.cont ht)
theorem continuousAt_fpert_norm (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    ContinuousAt (fun τ => ‖fpert x y i (ζ τ)‖) t :=
  (sc_fpertNorm (hT.free t ht) i).comp (hT.cont ht)
theorem continuousAt_Zsq (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (i : Bool) :
    ContinuousAt (fun τ => Zsq x y i (ζ τ)) t :=
  (sc_Zsq (hT.free t ht) i).comp (hT.cont ht)
theorem continuousAt_theta (hx : 0 < x) (hy : 0 < y) (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I)
    (hg : Good (ζ t)) (i : Bool) : ContinuousAt (fun τ => theta x y i (ζ τ)) t :=
  (sc_theta hx.le hy.le hg i).comp (hT.cont ht)
theorem continuousAt_thetaRate (hx : 0 < x) (hy : 0 < y) (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I)
    (hg : Good (ζ t)) (i : Bool) : ContinuousAt (fun τ => thetaRate x y i (ζ τ)) t :=
  (sc_thetaRate hx hy (hT.free t ht) hg i).comp (hT.cont ht)
theorem continuousAt_Ftheta (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (hg : Good (ζ t)) (i : Bool) :
    ContinuousAt (fun τ => Fz (mI x y i) (theta x y i (ζ τ))) t :=
  (sc_Ftheta hx.le hy.le hg i).comp (hT.cont ht)
theorem continuousAt_Fdtheta (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    (hT : Traj x y I ζ) {t : ℝ} (ht : t ∈ I) (hg : Good (ζ t)) (i : Bool) :
    ContinuousAt (fun τ => Fd (mI x y i) (theta x y i (ζ τ))) t :=
  (sc_Fdtheta hx.le hy.le hg i).comp (hT.cont ht)
theorem continuousAt_P (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hT : Traj x y I ζ)
    {t : ℝ} (ht : t ∈ I) (hg : Good (ζ t)) (i : Bool) :
    ContinuousAt (fun τ => P x y i (ζ τ)) t :=
  (sc_P hx hy hg i).comp (hT.cont ht)
theorem continuousAt_Pdot (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hT : Traj x y I ζ)
    {t : ℝ} (ht : t ∈ I) (hg : Good (ζ t)) (i : Bool) :
    ContinuousAt (fun τ => Pdot x y i (ζ τ)) t :=
  (sc_Pdot hx hy (hT.free t ht) hg i).comp (hT.cont ht)
theorem continuousAt_Theta (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) (hT : Traj x y I ζ)
    {t : ℝ} (ht : t ∈ I) (hg : Good (ζ t)) :
    ContinuousAt (fun τ => Theta x y (ζ τ)) t :=
  (sc_Theta hx.le hy.le hg).comp (hT.cont ht)

end ACS4.Short
