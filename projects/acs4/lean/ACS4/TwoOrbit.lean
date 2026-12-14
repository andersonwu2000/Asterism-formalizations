import ACS4.TwoJacobi

/-! From a collision-free solution of `jf m` to
`WordRealizable` (reconstruction, conservation, energy normalization, window transfer). -/

noncomputable section
open Filter Topology Set
namespace ACS4.Two
open ACS4.Short

private theorem force_two (m : Mass) (q : State) :
    force m q 2 = (m 0 / ‖q 0 - q 2‖ ^ 3) • (q 0 - q 2) +
      (m 1 / ‖q 1 - q 2‖ ^ 3) • (q 1 - q 2) := by
  simp [force, Fin.sum_univ_three]

private theorem hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private theorem hasDerivAt_im' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

private theorem sq_norm_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

private theorem hasDerivAt_norm_complex {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (h : HasDerivAt w w' t)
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

private theorem hasDerivAt_const_div_norm (c : ℝ) {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (h : HasDerivAt w w' t)
    (hw : w t ≠ 0) :
    HasDerivAt (fun s => c / ‖w s‖)
      (-(c * ((w t).re * w'.re + (w t).im * w'.im)) / ‖w t‖ ^ 3) t := by
  have hn : ‖w t‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have := ((hasDerivAt_norm_complex h hw).inv hn).const_mul c
  simp only [div_eq_mul_inv]
  refine this.congr_deriv ?_
  field_simp

private theorem angularMomentum_eq (m : Mass) (q v : State) :
    angularMomentum m q v =
      ∑ i : Body, m i * ((q i).re * (v i).im - (q i).im * (v i).re) := by
  simp only [angularMomentum, Complex.mul_im]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem force_torque_zero (m : Mass) (q : State) :
    ∑ i : Body, m i * ((q i).re * (force m q i).im - (q i).im * (force m q i).re) = 0 := by
  rw [Fin.sum_univ_three, force_zero, force_one, force_two, norm_sub_rev (q 0) (q 1),
    norm_sub_rev (q 0) (q 2), norm_sub_rev (q 1) (q 2)]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul]
  ring

private theorem const_of_hasDerivAt_zero {f : ℝ → ℝ} {α β : ℝ}
    (h : ∀ t ∈ Ioo α β, HasDerivAt f 0 t) :
    ∀ s ∈ Ioo α β, ∀ t ∈ Ioo α β, f s = f t := by
  intro s hs t ht
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo ?_ ?_ hs ht
  · exact fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  · intro x hx; simpa using (h x hx).deriv

private theorem energy_three (m : Mass) (q v : State) :
    energy m q v = (m 0 * ‖v 0‖ ^ 2 + m 1 * ‖v 1‖ ^ 2 + m 2 * ‖v 2‖ ^ 2) / 2 -
      (m 0 * m 1 / ‖q 1 - q 0‖ + m 0 * m 2 / ‖q 2 - q 0‖ + m 1 * m 2 / ‖q 2 - q 1‖) := by
  simp [energy, Fin.sum_univ_three]

private theorem force_power_zero (m : Mass) (q v : State) :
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

/-- Calculus along Newton's equations (`hasDerivAt_re'`, `hasDerivAt_im'`, `sq_norm_re_im`,
`hasDerivAt_norm_complex`, `hasDerivAt_const_div_norm`, `angularMomentum_eq`,
`force_torque_zero`, `energy_three`, `force_power_zero`, `force_two`), giving: -/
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


section
variable {m : Mass} {a b : ℝ} {ζ : ℝ → HS}

theorem jq_position_deriv (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t) :
    ∀ t ∈ Ioo a b, ∀ i, HasDerivAt (fun s => jq m (ζ s) i) (jv m (ζ t) i) t := by
  intro t ht i
  obtain ⟨d1, d2, d3, d4⟩ := hs_comp (hζ t ht)
  exact jpos_hasDerivAt m d1 d3 i
theorem jv_velocity_deriv (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t) :
    ∀ t ∈ Ioo a b, ∀ i, HasDerivAt (fun s => jv m (ζ s) i) (force m (jq m (ζ t)) i) t := by
  intro t ht i
  obtain ⟨d1, d2, d3, d4⟩ := hs_comp (hζ t ht)
  exact (jpos_hasDerivAt m d2 d4 i).congr_deriv (jpos_jf_eq_force hm _ i)

/-- Conservation of `J` and `H` along `jf`. -/
theorem Jang_const (hm : PositiveMass m) (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, Jang m (ζ s) = Jang m (ζ t) := by
  have h0 : ∀ t ∈ Ioo a b, HasDerivAt (fun s => Jang m (ζ s)) 0 t := by
    intro t ht
    have := angularMomentum_hasDerivAt m (q := fun s => jq m (ζ s)) (v := fun s => jv m (ζ s))
      (jq_position_deriv hζ t ht) (jv_velocity_deriv hm hζ t ht)
    have hf : (fun s => angularMomentum m (jq m (ζ s)) (jv m (ζ s))) = fun s => Jang m (ζ s) :=
      funext fun s => angularMomentum_jq hm _
    rwa [hf] at this
  exact const_of_hasDerivAt_zero h0
theorem energyJ_const (hm : PositiveMass m) (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t)
    (hfree : ∀ t ∈ Ioo a b, JFree m (ζ t)) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, energyJ m (ζ s) = energyJ m (ζ t) := by
  have h0 : ∀ t ∈ Ioo a b, HasDerivAt (fun s => energyJ m (ζ s)) 0 t := by
    intro t ht
    have := energy_hasDerivAt m (q := fun s => jq m (ζ s)) (v := fun s => jv m (ζ s))
      (jq_position_deriv hζ t ht) (jv_velocity_deriv hm hζ t ht) (jq_collisionFree hm (hfree t ht))
    have hf : (fun s => energy m (jq m (ζ s)) (jv m (ζ s))) = fun s => energyJ m (ζ s) :=
      funext fun s => energy_jq hm _
    rwa [hf] at this
  exact const_of_hasDerivAt_zero h0

/-- The negative-energy orbit (`Short.NegOrbit`) of a solution of (11). -/
def negOrbitOfJac (hm : PositiveMass m) (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t)
    (hfree : ∀ t ∈ Ioo a b, JFree m (ζ t)) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b)
    (hJ : Jang m (ζ t₁) = 0) (hH : energyJ m (ζ t₁) < 0) : NegOrbit m where
  domain := Ioo a b
  isOpen_domain := isOpen_Ioo
  q := fun t => jq m (ζ t)
  v := fun t => jv m (ζ t)
  noCollision := fun t ht => jq_collisionFree hm (hfree t ht)
  position_deriv := jq_position_deriv hζ
  velocity_deriv := jv_velocity_deriv hm hζ
  centered := fun t _ => jpos_centered hm _ _
  zeroMomentum := fun t _ => jpos_centered hm _ _
  zeroAngular := fun t ht =>
    (angularMomentum_jq hm _).trans ((Jang_const hm hζ t ht t₁ ht₁).trans hJ)
  negativeEnergy := ⟨energyJ m (ζ t₁), hH, fun t ht =>
    (energy_jq hm _).trans (energyJ_const hm hζ hfree t ht t₁ ht₁)⟩

theorem negOrbitOfJac_domain (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t) (hfree : ∀ t ∈ Ioo a b, JFree m (ζ t))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (hJ : Jang m (ζ t₁) = 0) (hH : energyJ m (ζ t₁) < 0) :
    (negOrbitOfJac hm hζ hfree ht₁ hJ hH).domain = Ioo a b := rfl
theorem negOrbitOfJac_q (hm : PositiveMass m)
    (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t) (hfree : ∀ t ∈ Ioo a b, JFree m (ζ t))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (hJ : Jang m (ζ t₁) = 0) (hH : energyJ m (ζ t₁) < 0) (t : ℝ) :
    (negOrbitOfJac hm hζ hfree ht₁ hJ hH).q t = jq m (ζ t) := rfl
end

/-- A word realized by a `Short.NegOrbit` is realized at energy `-1` (Lemma 2.2(iii)), using
`NegOrbit.exists_normalized`, `area_smul` and `middle_smul_iff`. -/
theorem wordRealizable_of_neg_window {m : Mass} (o : NegOrbit m)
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


/-- **Bridge** used by both constructions: a window of a collision-free solution of (11)
with `J = 0`, `H < 0`, stated in Jacobi terms (`area = Y × u`). -/
theorem wordRealizable_of_jac {m : Mass} (hm : PositiveMass m) {a b : ℝ} {ζ : ℝ → HS}
    (hζ : ∀ t ∈ Ioo a b, HasDerivAt ζ (jf m (ζ t)) t) (hfree : ∀ t ∈ Ioo a b, JFree m (ζ t))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (hJ : Jang m (ζ t₁) = 0) (hH : energyJ m (ζ t₁) < 0)
    {n : ℕ} (w : Fin n → Body) {lo hi : ℝ} (hlohi : lo < hi) (hsub : Icc lo hi ⊆ Ioo a b)
    (hlo : cr (ζ lo).2.2.1 (ζ lo).1 ≠ 0) (hhi : cr (ζ hi).2.2.1 (ζ hi).1 ≠ 0)
    (times : Fin n → ℝ) (hmono : StrictMono times) (hin : ∀ i, lo < times i ∧ times i < hi)
    (hzero : ∀ t ∈ Icc lo hi, cr (ζ t).2.2.1 (ζ t).1 = 0 ↔ ∃ i, times i = t)
    (hmid : ∀ i, Middle (jq m (ζ (times i))) (w i))
    (hder : ∀ i, ∃ d : ℝ, d ≠ 0 ∧
      HasDerivAt (fun t => cr (ζ t).2.2.1 (ζ t).1) d (times i)) :
    WordRealizable m w := by
  have hq := negOrbitOfJac_q hm hζ hfree ht₁ hJ hH
  have hdom := negOrbitOfJac_domain hm hζ hfree ht₁ hJ hH
  have har : ∀ t, area ((negOrbitOfJac hm hζ hfree ht₁ hJ hH).q t) =
      cr (ζ t).2.2.1 (ζ t).1 := fun t => by rw [hq, area_jq hm]
  refine wordRealizable_of_neg_window (negOrbitOfJac hm hζ hfree ht₁ hJ hH) w hlohi
    (by rw [hdom]; exact hsub) (by rw [har]; exact hlo) (by rw [har]; exact hhi) times hmono hin
    (fun t ht => by rw [har]; exact hzero t ht) (fun i => by rw [hq]; exact hmid i) ?_
  intro i
  obtain ⟨d, hd0, hd⟩ := hder i
  refine ⟨d, hd0, ?_⟩
  have hf : (fun t => area ((negOrbitOfJac hm hζ hfree ht₁ hJ hH).q t)) =
      fun t => cr (ζ t).2.2.1 (ζ t).1 := funext har
  rw [hf]; exact hd

end ACS4.Two
