import ACS4.ShortDefs

/-!
# ShortSymm: symmetries of trajectories

Lemma 2.2 for `Traj`: the reductions of Section 3.1 (time reversal, and the reflection that makes
`u_A × u_C < 0` inside a BB interval), the exchange of the outer labels, and the change of units
that normalizes `d(a) = 1` before (9).
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS}

/-! ### Auxiliary algebra -/

private theorem hdHS {f : ℝ → HS} {d : HS} {t : ℝ} :
    HasDerivAt f d t ↔ HasDerivAt (fun τ => (f τ).1) d.1 t ∧
      HasDerivAt (fun τ => (f τ).2.1) d.2.1 t ∧ HasDerivAt (fun τ => (f τ).2.2.1) d.2.2.1 t ∧
      HasDerivAt (fun τ => (f τ).2.2.2) d.2.2.2 t := by
  constructor
  · intro h
    have h1 : HasDerivAt (fun τ => (f τ).1) d.1 t :=
      (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t h
    have h2 : HasDerivAt (fun τ => (f τ).2) d.2 t :=
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t h
    have h21 : HasDerivAt (fun τ => (f τ).2.1) d.2.1 t :=
      (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t h2
    have h22 : HasDerivAt (fun τ => (f τ).2.2) d.2.2 t :=
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t h2
    have h221 : HasDerivAt (fun τ => (f τ).2.2.1) d.2.2.1 t :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h22
    have h222 : HasDerivAt (fun τ => (f τ).2.2.2) d.2.2.2 t :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h22
    exact ⟨h1, h21, h221, h222⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))

private theorem hdStar {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun τ => star (f τ)) (star d) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

private theorem K_star (w : ℂ) : K (star w) = star (K w) := by
  simp [K]

private theorem K_conj (w : ℂ) : K (starRingEnd ℂ w) = starRingEnd ℂ (K w) := K_star w

private theorem K_neg (w : ℂ) : K (-w) = -K w := by simp [K]

private theorem K_smul_pos {c : ℝ} (hc : 0 < c) (w : ℂ) : K (c • w) = (c ^ 2)⁻¹ • K w := by
  by_cases hw : w = 0
  · simp [hw, K]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [K, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    field_simp

private theorem cr_star (a b : ℂ) : cr (star a) (star b) = -cr a b := by
  simp [cr, Complex.mul_im]; ring

private theorem dt_star (a b : ℂ) : dt (star a) (star b) = dt a b := by
  simp [dt, Complex.mul_re]

private theorem cr_smul' (c d : ℝ) (a b : ℂ) : cr (c • a) (d • b) = c * d * cr a b := by
  simp [cr, Complex.mul_im, Complex.real_smul, Complex.mul_re]; ring

private theorem dt_smul' (c d : ℝ) (a b : ℂ) : dt (c • a) (d • b) = c * d * dt a b := by
  simp [dt, Complex.mul_re, Complex.real_smul, Complex.mul_im]; ring

private theorem cr_neg_right (a b : ℂ) : cr a (-b) = -cr a b := by simp [cr]
private theorem dt_neg_right (a b : ℂ) : dt a (-b) = -dt a b := by simp [dt]

private theorem cr_conj' (a b : ℂ) : cr (starRingEnd ℂ a) (starRingEnd ℂ b) = -cr a b := cr_star a b
private theorem dt_conj' (a b : ℂ) : dt (starRingEnd ℂ a) (starRingEnd ℂ b) = dt a b := dt_star a b
private theorem cr_neg_left (a b : ℂ) : cr (-a) b = -cr a b := by simp [cr]
private theorem cr_anti (a b : ℂ) : cr a b = -cr b a := by
  simp [cr, Complex.mul_im]; ring

private theorem pm_le {p : ℝ} (hp : 0 < p) (c : ℝ) : p * c ≤ 0 ↔ c ≤ 0 := by
  constructor <;> intro h <;> nlinarith
private theorem pm_lt {p : ℝ} (hp : 0 < p) (c : ℝ) : p * c < 0 ↔ c < 0 := by
  constructor <;> intro h <;> nlinarith
private theorem pm_eq {p : ℝ} (hp : 0 < p) (c : ℝ) : p * c = 0 ↔ c = 0 := by
  simp [hp.ne']

private theorem view_sclS (lam : ℝ) (i : Bool) (s : HS) :
    view i (sclS lam s) = sclS lam (view i s) := by
  cases i <;> simp [view, sclS, star_smul]

private theorem arg_scl {lam : ℝ} (hl : 0 < lam) (α : ℝ) (u U : ℂ) :
    Complex.arg (-(star (lam • u)) * (lam • U - (α : ℂ) * (lam • u))) =
      Complex.arg (-(star u) * (U - (α : ℂ) * u)) := by
  have : -(star (lam • u)) * (lam • U - (α : ℂ) * (lam • u)) =
      ((lam * lam : ℝ) : ℂ) * (-(star u) * (U - (α : ℂ) * u)) := by
    simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [this, Complex.arg_ofReal_mul (mul_pos hl hl) _]

private theorem field_view (x y : ℝ) (s : HS) :
    field y x (view true s) = view true (field x y s) := by
  simp [field, view, K_conj, ← map_sub]

private theorem field_conj (x y : ℝ) (s : HS) : field x y (conjS s) = conjS (field x y s) := by
  simp [field, conjS, K_conj, ← map_sub]

private theorem field_rev (x y : ℝ) (s : HS) :
    field x y (revS s) = (-(field x y s).1, (field x y s).2.1, -(field x y s).2.2.1,
      (field x y s).2.2.2) := rfl

private theorem field_sclS {lam : ℝ} (hl : 0 < lam) (x y : ℝ) (s : HS) :
    field x y (sclS lam s) = ((Real.sqrt lam)⁻¹ • (field x y s).1, (lam ^ 2)⁻¹ • (field x y s).2.1,
      (Real.sqrt lam)⁻¹ • (field x y s).2.2.1, (lam ^ 2)⁻¹ • (field x y s).2.2.2) := by
  simp only [field, sclS, ← smul_sub, K_smul_pos hl]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)) <;>
  · simp only [Complex.real_smul]; push_cast; ring

private theorem sc1 {lam : ℝ} (hl : 0 < lam) :
    lam * (1 / (lam * Real.sqrt lam)) = (Real.sqrt lam)⁻¹ := by
  have := Real.sqrt_pos.2 hl
  field_simp

private theorem sc2 {lam : ℝ} (hl : 0 < lam) :
    (Real.sqrt lam)⁻¹ * (1 / (lam * Real.sqrt lam)) = (lam ^ 2)⁻¹ := by
  have := Real.sqrt_pos.2 hl
  have h2 := Real.sq_sqrt hl.le
  field_simp
  nlinarith [h2]

private theorem ZAM_view (x y : ℝ) (s : HS) : ZAM y x (view true s) ↔ ZAM x y s := by
  have e : ∀ a b c d : ℂ, cr (star c - star a) (star d - star b) = -cr (c - a) (d - b) := by
    intro a b c d; rw [← star_sub, ← star_sub, cr_star]
  have e2 : cr (s.1 - s.2.2.1) (s.2.1 - s.2.2.2) = cr (s.2.2.1 - s.1) (s.2.2.2 - s.2.1) := by
    rw [← neg_sub s.2.2.1 s.1, ← neg_sub s.2.2.2 s.2.1]; simp [cr, Complex.mul_im]; ring
  simp only [ZAM, view_true, cr_star, e, e2]
  constructor <;> intro h <;> linarith

private theorem ZAM_conj (x y : ℝ) (s : HS) : ZAM x y (conjS s) ↔ ZAM x y s := by
  have e : ∀ a b c d : ℂ, cr (star c - star a) (star d - star b) = -cr (c - a) (d - b) := by
    intro a b c d; rw [← star_sub, ← star_sub, cr_star]
  simp only [ZAM, conjS, cr_star, e]
  constructor <;> intro h <;> linarith

private theorem ZAM_rev (x y : ℝ) (s : HS) : ZAM x y (revS s) ↔ ZAM x y s := by
  have e : (-s.2.2.2 - -s.2.1) = -(s.2.2.2 - s.2.1) := by ring
  simp only [ZAM, revS, e, cr_neg_right]
  constructor <;> intro h <;> linarith

private theorem ZAM_scl {lam : ℝ} (x y : ℝ) (s : HS) (h : ZAM x y s) : ZAM x y (sclS lam s) := by
  simp only [ZAM, sclS, ← smul_sub, cr_smul'] at h ⊢
  have : x * (lam * (Real.sqrt lam)⁻¹ * cr s.1 s.2.1) + y * (lam * (Real.sqrt lam)⁻¹ * cr s.2.2.1 s.2.2.2) +
      x * y * (lam * (Real.sqrt lam)⁻¹ * cr (s.2.2.1 - s.1) (s.2.2.2 - s.2.1)) =
      lam * (Real.sqrt lam)⁻¹ * (x * cr s.1 s.2.1 + y * cr s.2.2.1 s.2.2.2 +
        x * y * cr (s.2.2.1 - s.1) (s.2.2.2 - s.2.1)) := by ring
  rw [this, h, mul_zero]

private theorem Energy_view (x y : ℝ) (s : HS) : EnergyBd y x (view true s) ↔ EnergyBd x y s := by
  have e : ‖star s.1 - star s.2.2.1‖ = ‖s.2.2.1 - s.1‖ := by
    rw [← star_sub, norm_star, norm_sub_rev]
  simp only [EnergyBd, view_true, norm_star, e]
  constructor <;> intro h <;> convert h using 1 <;> ring

private theorem Energy_conj (x y : ℝ) (s : HS) : EnergyBd x y (conjS s) ↔ EnergyBd x y s := by
  have e : ‖star s.2.2.1 - star s.1‖ = ‖s.2.2.1 - s.1‖ := by
    rw [← star_sub, norm_star]
  simp only [EnergyBd, conjS, norm_star, e]

private theorem Energy_rev (x y : ℝ) (s : HS) : EnergyBd x y (revS s) ↔ EnergyBd x y s := by
  simp only [EnergyBd, revS, norm_neg]

private theorem Energy_scl {lam : ℝ} (hl : 0 < lam) (x y : ℝ) (s : HS) (h : EnergyBd x y s) :
    EnergyBd x y (sclS lam s) := by
  have hs := Real.sqrt_pos.2 hl
  have h2 := Real.sq_sqrt hl.le
  have hu : ‖lam • s.1‖ = lam * ‖s.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hU : ‖lam • s.2.2.1‖ = lam * ‖s.2.2.1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hd : ‖lam • s.2.2.1 - lam • s.1‖ = lam * ‖s.2.2.1 - s.1‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hv : ‖(Real.sqrt lam)⁻¹ • s.2.1‖ ^ 2 = lam⁻¹ * ‖s.2.1‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), mul_pow, inv_pow, h2]
  have hV : ‖(Real.sqrt lam)⁻¹ • s.2.2.2‖ ^ 2 = lam⁻¹ * ‖s.2.2.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), mul_pow, inv_pow, h2]
  simp only [EnergyBd, sclS, hu, hU, hd, hv, hV] at h ⊢
  have hl' := hl.ne'
  have key : ∀ A B : ℝ, A ≤ B → lam⁻¹ * A ≤ lam⁻¹ * B := fun A B hAB =>
    mul_le_mul_of_nonneg_left hAB (inv_nonneg.2 hl.le)
  have := key _ _ h
  convert this using 1
  · ring
  · field_simp

/-! ### The symmetries of `Traj` -/

theorem Traj.swap (hT : Traj x y I ζ) : Traj y x I (fun t => view true (ζ t)) := by
  refine ⟨hT.isOpen, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hdHS.mp (hT.deriv t ht)
    rw [field_view]
    exact hdHS.mpr ⟨(hdStar h3), (hdStar h4), (hdStar h1), (hdStar h2)⟩
  · exact (Free_view _).2 (hT.free t ht)
  · exact (ZAM_view x y _).2 (hT.zam t ht)
  · exact (Energy_view x y _).2 (hT.energy t ht)

theorem Traj.conj (hT : Traj x y I ζ) : Traj x y I (fun t => conjS (ζ t)) := by
  refine ⟨hT.isOpen, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hdHS.mp (hT.deriv t ht)
    rw [field_conj]
    exact hdHS.mpr ⟨(hdStar h1), (hdStar h2), (hdStar h3), (hdStar h4)⟩
  · obtain ⟨a, b, c⟩ := hT.free t ht
    simp only [Free, conjS, ne_eq, star_eq_zero, star_inj]
    exact ⟨a, b, c⟩
  · exact (ZAM_conj x y _).2 (hT.zam t ht)
  · exact (Energy_conj x y _).2 (hT.energy t ht)

theorem Traj.reverse (c : ℝ) (hT : Traj x y I ζ) :
    Traj x y {t | c - t ∈ I} (fun t => revS (ζ (c - t))) := by
  refine ⟨hT.isOpen.preimage (by fun_prop), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hg : HasDerivAt (fun τ : ℝ => c - τ) (-1) t := (hasDerivAt_id t).const_sub c
    obtain ⟨h1, h2, h3, h4⟩ := hdHS.mp (HasDerivAt.scomp t (hT.deriv (c - t) ht) hg)
    rw [field_rev]
    refine hdHS.mpr ⟨?_, ?_, ?_, ?_⟩
    · exact h1.congr_deriv (by simp [field])
    · exact h2.neg.congr_deriv (by simp [field])
    · exact h3.congr_deriv (by simp [field])
    · exact h4.neg.congr_deriv (by simp [field])
  · exact hT.free (c - t) ht
  · exact (ZAM_rev x y _).2 (hT.zam (c - t) ht)
  · exact (Energy_rev x y _).2 (hT.energy (c - t) ht)

theorem Traj.shift (t0 : ℝ) (hT : Traj x y I ζ) :
    Traj x y {t | t0 + t ∈ I} (fun t => ζ (t0 + t)) := by
  refine ⟨hT.isOpen.preimage (by fun_prop), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hg : HasDerivAt (fun τ : ℝ => t0 + τ) 1 t := (hasDerivAt_id t).const_add t0
    have h := HasDerivAt.scomp t (hT.deriv (t0 + t) ht) hg
    rw [one_smul] at h
    exact h
  · exact hT.free _ ht
  · exact hT.zam _ ht
  · exact hT.energy _ ht

theorem Traj.affine {lam : ℝ} (hl : 0 < lam) (t0 : ℝ) (hT : Traj x y I ζ) :
    Traj x y {t | t0 + t / (lam * Real.sqrt lam) ∈ I}
      (fun t => sclS lam (ζ (t0 + t / (lam * Real.sqrt lam)))) := by
  refine ⟨hT.isOpen.preimage (by fun_prop), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hg : HasDerivAt (fun τ : ℝ => t0 + τ / (lam * Real.sqrt lam)) (1 / (lam * Real.sqrt lam)) t :=
      ((hasDerivAt_id t).div_const (lam * Real.sqrt lam)).const_add t0
    obtain ⟨h1, h2, h3, h4⟩ := hdHS.mp (HasDerivAt.scomp t (hT.deriv _ ht) hg)
    rw [field_sclS hl]
    refine hdHS.mpr ⟨?_, ?_, ?_, ?_⟩
    · exact (h1.const_smul lam).congr_deriv (by
        simp only [Prod.smul_fst, smul_smul, sc1 hl])
    · exact (h2.const_smul (Real.sqrt lam)⁻¹).congr_deriv (by
        simp only [Prod.smul_snd, Prod.smul_fst, smul_smul, sc2 hl])
    · exact (h3.const_smul lam).congr_deriv (by
        simp only [Prod.smul_snd, Prod.smul_fst, smul_smul, sc1 hl])
    · exact (h4.const_smul (Real.sqrt lam)⁻¹).congr_deriv (by
        simp only [Prod.smul_snd, smul_smul, sc2 hl])
  · obtain ⟨a, b, c⟩ := hT.free _ ht
    simp only [Free, sclS, ne_eq, smul_eq_zero, hl.ne', false_or]
    refine ⟨a, b, fun e => c (smul_right_injective ℂ hl.ne' e)⟩
  · exact ZAM_scl x y _ (hT.zam _ ht)
  · exact Energy_scl hl x y _ (hT.energy _ ht)

theorem BB.swap {b : ℝ} (hB : BB x y I ζ b) : BB y x I (fun t => view true (ζ t)) b := by
  refine ⟨hB.traj.swap, hB.pos, hB.sub, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · rw [cr_view true]; exact hB.inside t ht
  · rw [cr_view true, dt_view true]; exact hB.syz0
  · rw [cr_view true, dt_view true]; exact hB.syzb
  · have := hB.trans0
    simp only [view_true, cr_star]
    intro h; apply this
    linarith [cr_anti (ζ 0).2.2.2 (ζ 0).1, cr_anti (ζ 0).2.2.1 (ζ 0).2.1]
  · have := hB.transb
    simp only [view_true, cr_star]
    intro h; apply this
    linarith [cr_anti (ζ b).2.2.2 (ζ b).1, cr_anti (ζ b).2.2.1 (ζ b).2.1]

theorem BB.reverse {b : ℝ} (hB : BB x y I ζ b) :
    BB x y {t | b - t ∈ I} (fun t => revS (ζ (b - t))) b := by
  refine ⟨hB.traj.reverse b, hB.pos, fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · exact hB.sub ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact hB.inside (b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have := hB.syzb
    simpa [revS] using this
  · have := hB.syz0
    simpa [revS] using this
  · have := hB.transb
    simp only [sub_zero, revS, cr_neg_right, cr_neg_left]
    intro h; apply this; linarith
  · have := hB.trans0
    simp only [sub_self, revS, cr_neg_right, cr_neg_left]
    intro h; apply this; linarith

/-! ### Invariance and scaling of the per-label quantities -/

theorem r_conjS (i : Bool) (s : HS) : r i (conjS s) = r i s := by
  cases i <;> simp [r, view, conjS]
theorem rdot_conjS (i : Bool) (s : HS) : rdot i (conjS s) = rdot i s := by
  cases i <;> simp [rdot, r, view, conjS, dt_conj']
theorem cr_conjS (s : HS) : cr (conjS s).1 (conjS s).2.2.1 = -cr s.1 s.2.2.1 := cr_star _ _
theorem dt_conjS (s : HS) : dt (conjS s).1 (conjS s).2.2.1 = dt s.1 s.2.2.1 := dt_star _ _

theorem r_revS (i : Bool) (s : HS) : r i (revS s) = r i s := by
  cases i <;> simp [r, view, revS]
theorem rdot_revS (i : Bool) (s : HS) : rdot i (revS s) = -rdot i s := by
  cases i <;> simp [rdot, r, view, revS, dt_neg_right, neg_div]
theorem h_revS (i : Bool) (s : HS) : h i (revS s) = -h i s := by
  cases i <;> simp [h, view, revS, cr_neg_right]
theorem theta_revS (x y : ℝ) (i : Bool) (s : HS) : theta x y i (revS s) = theta x y i s := by
  cases i <;> simp [theta, view, revS, Yj]
theorem phi_revS (s : HS) : phi (revS s) = phi s := rfl
theorem Theta_revS (x y : ℝ) (s : HS) : Theta x y (revS s) = Theta x y s := by
  simp only [Theta, theta_revS]
theorem P_revS (x y : ℝ) (i : Bool) (s : HS) : P x y i (revS s) = -P x y i s := by
  simp only [P, Bf, theta_revS, h_revS]
  ring
theorem Good_revS (s : HS) : Good (revS s) ↔ Good s := Iff.rfl

theorem r_sclS {lam : ℝ} (hl : 0 < lam) (i : Bool) (s : HS) : r i (sclS lam s) = lam * r i s := by
  cases i <;> simp [r, view, sclS, norm_smul, abs_of_pos hl]
theorem rdot_sclS {lam : ℝ} (hl : 0 < lam) (i : Bool) (s : HS) :
    rdot i (sclS lam s) = rdot i s / Real.sqrt lam := by
  have hs := Real.sqrt_pos.2 hl
  simp only [rdot, r]
  rw [view_sclS]
  generalize view i s = v
  simp only [sclS, dt_smul', norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  rcases eq_or_ne ‖v.1‖ 0 with h0 | h0
  · simp [h0]
  · field_simp
theorem h_sclS {lam : ℝ} (hl : 0 < lam) (i : Bool) (s : HS) :
    h i (sclS lam s) = Real.sqrt lam * h i s := by
  have hs := Real.sqrt_pos.2 hl
  have h2 := Real.sq_sqrt hl.le
  have hh : lam * (Real.sqrt lam)⁻¹ = Real.sqrt lam := by
    field_simp; nlinarith [h2]
  simp only [h]
  rw [view_sclS]
  generalize view i s = v
  simp only [sclS, cr_smul', hh]
  ring
theorem theta_sclS {lam : ℝ} (hl : 0 < lam) (x y : ℝ) (i : Bool) (s : HS) :
    theta x y i (sclS lam s) = theta x y i s := by
  simp only [theta, Yj]
  rw [view_sclS]
  generalize view i s = v
  simp only [sclS]
  exact arg_scl hl _ _ _
theorem phi_sclS {lam : ℝ} (hl : 0 < lam) (s : HS) : phi (sclS lam s) = phi s := by
  simp only [phi, sclS]
  have : -(star (lam • s.1) * (lam • s.2.2.1)) = ((lam * lam : ℝ) : ℂ) * (-(star s.1 * s.2.2.1)) := by
    simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [this, Complex.arg_ofReal_mul (mul_pos hl hl) _]
theorem Theta_sclS {lam : ℝ} (hl : 0 < lam) (x y : ℝ) (s : HS) :
    Theta x y (sclS lam s) = Theta x y s := by
  simp only [Theta, theta_sclS hl]
theorem Bf_sclS {lam : ℝ} (hl : 0 < lam) (x y : ℝ) (i : Bool) (s : HS) :
    Bf x y i (sclS lam s) = Bf x y i s := by
  simp only [Bf, theta_sclS hl]
theorem P_sclS {lam : ℝ} (hl : 0 < lam) (x y : ℝ) (i : Bool) (s : HS) :
    P x y i (sclS lam s) = Real.sqrt lam * P x y i s := by
  simp only [P, Bf_sclS hl, h_sclS hl]
  ring
theorem dmin_sclS {lam : ℝ} (hl : 0 < lam) (s : HS) : dmin (sclS lam s) = lam * dmin s := by
  simp only [dmin, sclS, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  rw [mul_min_of_nonneg _ _ hl.le]
theorem Good_sclS {lam : ℝ} (hl : 0 < lam) (s : HS) : Good (sclS lam s) ↔ Good s := by
  have hp := mul_pos hl hl
  simp only [Good, sclS, cr_smul', dt_smul', pm_le hp, pm_eq hp, pm_lt hp]

/-! ### `Act` / `Out` / `Inc` are invariant under positive scaling and shifts -/

theorem act_scale {ρ : Bool → ℝ → ℝ} {c : ℝ} (hc : 0 < c) (i : Bool) (t : ℝ) :
    Act (fun j σ => c * ρ j σ) i t ↔ Act ρ i t := by
  simp only [Act, mul_le_mul_iff_right₀ hc]
theorem out_scale {ρ ρ' : Bool → ℝ → ℝ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (i : Bool) (t : ℝ) :
    Out (fun j σ => c * ρ j σ) (fun j σ => c' * ρ' j σ) i t ↔ Out ρ ρ' i t := by
  simp only [Out, mul_lt_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc', mul_right_inj' hc.ne']
theorem inc_scale {ρ ρ' : Bool → ℝ → ℝ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (i : Bool) (t : ℝ) :
    Inc (fun j σ => c * ρ j σ) (fun j σ => c' * ρ' j σ) i t ↔ Inc ρ ρ' i t := by
  simp only [Inc, mul_lt_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc', mul_right_inj' hc.ne']
theorem act_shift {ρ : Bool → ℝ → ℝ} (t0 : ℝ) (i : Bool) (t : ℝ) :
    Act (fun j σ => ρ j (t0 + σ)) i t ↔ Act ρ i (t0 + t) := Iff.rfl
theorem out_shift {ρ ρ' : Bool → ℝ → ℝ} (t0 : ℝ) (i : Bool) (t : ℝ) :
    Out (fun j σ => ρ j (t0 + σ)) (fun j σ => ρ' j (t0 + σ)) i t ↔ Out ρ ρ' i (t0 + t) := Iff.rfl
theorem inc_shift {ρ ρ' : Bool → ℝ → ℝ} (t0 : ℝ) (i : Bool) (t : ℝ) :
    Inc (fun j σ => ρ j (t0 + σ)) (fun j σ => ρ' j (t0 + σ)) i t ↔ Inc ρ ρ' i (t0 + t) := Iff.rfl

end ACS4.Short
