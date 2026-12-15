import ACS12.Rows

/-! Weighted radial rows, ranks in circular order, and their moments. -/

section NativeCellEnergy

namespace ACS12.NativeCells

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaMeasure (gammaDensity gammaDensity_pos gammaDensity_cosh_moment)

theorem cellEntry_integral {n : ℕ} {edge : ℕ → ℝ} (he : StrictMonoOn edge (Icc (0 : ℕ) n))
    (h0 : edge 0 = 0) (hN : edge n = 2 * Real.pi) {p : ℝ} (hp : 0 < p) (i j : Fin n) :
    let a (i : Fin n) := center edge i
    IntegrableOn (fun s => 2 * gammaDensity p s * cellEntry s edge i j) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, 2 * gammaDensity p s * cellEntry s edge i j) = angularCost p (halfArc a i j) := by
  let a (i : Fin n) := center edge i
  by_cases h : i = j
  · subst j
    simp only [cellEntry, if_true, mul_zero, halfArc_self, angularCost, Real.sin_zero,
      Real.zero_rpow hp.ne', div_zero, integral_zero]
    exact ⟨integrable_zero ℝ ℝ _, trivial⟩
  have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
  have hMono : StrictMono a := center_strictMono he
  have hi := center_mem he h0 hN i
  have hj := center_mem he h0 hN j
  change a i ∈ Ioo 0 (2 * Real.pi) at hi
  change a j ∈ Ioo 0 (2 * Real.pi) at hj
  have hD : 0 < |a j - a i| := abs_pos.mpr (sub_ne_zero.mpr (hMono.injective.ne (Ne.symm h)))
  have hU : |a j - a i| < 2 * Real.pi := by
    apply abs_lt.mpr
    constructor
    · linarith only [hi.2,hj.1]
    · linarith only [hj.2,hi.1]
  have hy : |Real.pi - abs (a j - a i)| < Real.pi := by
    exact abs_lt.mpr ⟨by linarith only [hU], by linarith only [hD]⟩
  have hArc : Real.sin (halfArc a i j) = Real.cos ((Real.pi - |a j - a i|) / 2) := by
    rw [show (Real.pi - |a j - a i|) / 2 = Real.pi / 2 - |a j - a i| / 2 by ring,
      Real.cos_pi_div_two_sub]
    rcases lt_or_gt_of_ne h with hlt | hlt
    · rw [abs_of_pos (sub_pos.mpr (hMono hlt)), halfArc, if_neg (not_lt_of_gt hlt), add_zero]
    · rw [abs_of_neg (sub_neg.mpr (hMono hlt)), halfArc, if_pos hlt]
      have hA : (a j - a i + 2 * Real.pi) / 2 = Real.pi - (-(a j - a i)) / 2 := by ring
      rw [hA, Real.sin_pi_sub]
  have hs : 0 < Real.sin (halfArc a i j) := by
    have hP := halfArc_mem hMono (fun k => (center_mem he h0 hN k).1.le)
      (fun k => (center_mem he h0 hN k).2) (Ne.symm h)
    exact Real.sin_pos_of_pos_of_lt_pi hP.1 hP.2
  simp only [cellEntry, if_neg hn]
  refine ⟨gammaCosh_integrable hp hy, ?_⟩
  rw [gammaDensity_cosh_moment hp hy, ← hArc, angularCost, Real.rpow_neg hs.le, one_div]

theorem cellEnergy_le {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hw₁ : ∀ i, w i < 1)
    (hW : (∑ i, w i) = 1) {p : ℝ} (hp : 0 < p) (v : Fin n → ℝ) :
    angularEnergy p v (fun i => center (massCells w) i) ≤ ∑ i, v i ^ 2 * analyticRow p (w i)⁻¹ := by
  let edge := massCells w
  let a (i : Fin n) := center edge i
  let f (i j : Fin n) (s : ℝ) := v i * v j * (2 * gammaDensity p s * cellEntry s edge i j)
  let g (i : Fin n) (s : ℝ) := v i ^ 2 * (2 * gammaDensity p s * rowAtFrequency (w i) s)
  have he := massCells_strictMonoOn hw
  have h0 := massCells_zero w
  have hN := massCells_end hW
  have hF (i j : Fin n) : IntegrableOn (f i j) (Ioi 0) :=
    (cellEntry_integral he h0 hN hp i j).1.const_mul _
  have hG (i : Fin n) : IntegrableOn (g i) (Ioi 0) := by
    have h := (analyticRow_integrable hp ((one_lt_inv₀ (hw i)).mpr (hw₁ i))).const_mul (v i ^ 2)
    simpa only [g, inv_inv, IntegrableOn] using h
  have hF' (i : Fin n) : IntegrableOn (fun s => ∑ j : Fin n, f i j s) (Ioi 0) :=
    integrable_finsetSum _ (fun j _ => hF i j)
  have hFI : IntegrableOn (fun s => ∑ i : Fin n, ∑ j : Fin n, f i j s) (Ioi 0) :=
    integrable_finsetSum _ (fun i _ => hF' i)
  have hGI : IntegrableOn (fun s => ∑ i : Fin n, g i s) (Ioi 0) :=
    integrable_finsetSum _ (fun i _ => hG i)
  have h := integral_mono_ae hFI hGI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have h := cellEnergy_frequency_le he h0 hN v hs₀
    simp only [massCells_halfWidth] at h
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (gammaDensity_pos hp s).le)
    simp only [Finset.mul_sum] at h'
    convert h' using 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · apply Finset.sum_congr rfl
      intro j _
      unfold f
      ring
    · unfold g rowAtFrequency
      ring)
  have hFE : (∫ s : ℝ in Ioi 0, ∑ i : Fin n, ∑ j : Fin n, f i j s) = angularEnergy p v a := by
    rw [integral_finsetSum _ (fun i _ => hF' i)]
    unfold angularEnergy
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hF i j)]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [integral_const_mul, (cellEntry_integral he h0 hN hp i j).2]
  have hGE : (∫ s : ℝ in Ioi 0, ∑ i : Fin n, g i s) = ∑ i, v i ^ 2 * analyticRow p (w i)⁻¹ := by
    rw [integral_finsetSum _ (fun i _ => hG i)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g]
    rw [integral_const_mul, analyticRow, inv_inv]
  rwa [hFE,hGE] at h

end ACS12.NativeCells

end NativeCellEnergy

section JointEnergy

namespace ACS12

open scoped BigOperators
open Set
open CenteredCircle.AllN (unitRay)
set_option backward.isDefEq.respectTransparency false

private noncomputable def angularLogCost (α t : ℝ) : ℝ :=
  -α * Real.log (Real.sin t)

private theorem exp_logCost {α t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    Real.exp (angularLogCost α t) = angularCost α t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [angularLogCost, angularCost, neg_mul, Real.exp_neg, one_div,
    Real.rpow_def_of_pos hs, mul_comm]

private theorem logCost_deriv (α : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    HasDerivAt (angularLogCost α) (-α * angularKernel 0 t) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h := ((Real.hasDerivAt_sin t).log hs.ne').const_mul (-α)
  refine h.congr_deriv ?_
  simp only [angularKernel, zero_add, Real.rpow_one]

private theorem logCost_tangent {α x y : ℝ} (hα : 0 < α)
    (hx : x ∈ Ioo 0 Real.pi) (hy : y ∈ Ioo 0 Real.pi) :
    -α * angularKernel 0 x * (y - x) ≤ angularLogCost α y - angularLogCost α x := by
  have hmv {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a < b) :
      ∃ c ∈ Ioo a b, -α * angularKernel 0 c = (angularLogCost α b - angularLogCost α a) / (b - a) := by
    have hcc : Icc a b ⊆ Ioo 0 Real.pi := fun _ hz => ⟨ha.1.trans_le hz.1, hz.2.trans_lt hb.2⟩
    obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope (angularLogCost α) hab
      (fun z hz => (logCost_deriv α (hcc hz)).continuousAt.continuousWithinAt)
      (fun z hz => (logCost_deriv α (hcc (Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt)
    exact ⟨c, hc, (logCost_deriv α (hcc (Ioo_subset_Icc_self hc))).deriv.symm.trans h⟩
  have hmono : StrictMonoOn (fun t => -α * angularKernel 0 t) (Ioo 0 Real.pi) := by
    intro a ha b hb hab
    exact mul_lt_mul_of_neg_left (angularKernel_strictAnti 0 le_rfl ha hb hab) (neg_lt_zero.mpr hα)
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨c, hc, hder⟩ := hmv hx hy h
    have hc' : c ∈ Ioo 0 Real.pi := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    exact ((lt_div_iff₀ (sub_pos.mpr h)).mp ((hmono hx hc' hc.1).trans_eq hder)).le
  · simp
  · obtain ⟨c, hc, hder⟩ := hmv hy hx h
    have hc' : c ∈ Ioo 0 Real.pi := ⟨hy.1.trans hc.1, hc.2.trans hx.2⟩
    have hlt := (div_lt_iff₀ (sub_pos.mpr h)).mp (hder.symm.trans_lt (hmono hc' hx hc.2))
    linarith

private theorem angularCost_symm {n : ℕ} (α : ℝ) (a : Fin n → ℝ) (i j : Fin n) :
    angularCost α (halfArc a j i) = angularCost α (halfArc a i j) := by
  by_cases h : i = j
  · subst j; rfl
  · rw [halfArc_reverse a h, angularCost, Real.sin_pi_sub, angularCost]

private theorem cost_mul_cot {α t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    angularCost α t * angularKernel 0 t = angularKernel α t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [angularCost, angularKernel, angularKernel, zero_add, Real.rpow_one,
    Real.rpow_add hs, Real.rpow_one]
  ring

/-- The exact joint trial inequality. The row and torque hypotheses refer
to the same source and the log-mass displacement has zero original mass mean. -/
theorem angularEnergy_joint_min {n : ℕ} {α C : ℝ} (hα : 0 < α) (m v a b : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (hv : ∀ i, 0 < v i)
    (ha : ∀ i j, j ≠ i → halfArc a i j ∈ Ioo 0 Real.pi)
    (hb : ∀ i j, j ≠ i → halfArc b i j ∈ Ioo 0 Real.pi)
    (hRad : ∀ i, (∑ j, m j * angularCost α (halfArc a i j)) = C)
    (hTorque : ∀ i, (∑ j ∈ Finset.univ.erase i, m j * angularKernel α (halfArc a i j)) = 0)
    (hBalanced : (∑ i, m i * Real.log (v i / m i)) = 0) :
    angularEnergy α m a ≤ angularEnergy α v b := by
  let ell (i : Fin n) := Real.log (v i / m i)
  let d (i : Fin n) := b i - a i
  let e (i j : Fin n) := m i * m j * angularCost α (halfArc a i j)
  let T (i j : Fin n) := m i * m j * angularKernel α (halfArc a i j) * (d j - d i)
  have hFull (i : Fin n) : (∑ j, m j * angularKernel α (halfArc a i j)) = 0 := by
    have h := hTorque i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h
    simpa only [halfArc_self, angularKernel, Real.sin_zero, Real.zero_rpow (by linarith : α + 1 ≠ 0),
      div_zero, mul_zero, sub_zero] using h
  have hT : (∑ i, ∑ j, T i j) = 0 := torque_work_zero hα m a d hFull
  have hMleft : (∑ i, ∑ j, e i j * ell i) = 0 := by
    have hterm (i : Fin n) : (∑ j, e i j * ell i) = C * (m i * ell i) := by
      have hh : (∑ j, e i j * ell i) = (m i * ell i) * ∑ j, m j * angularCost α (halfArc a i j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by dsimp only [e]; ring)
      rw [hh, hRad, mul_comm]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, show (∑ i, m i * ell i) = 0 from hBalanced,
      mul_zero]
  have hMright : (∑ i, ∑ j, e i j * ell j) = 0 := by
    rw [Finset.sum_comm]
    have hh (i j : Fin n) : e j i = e i j := by
      dsimp only [e]
      rw [angularCost_symm α a i j, mul_comm (m j)]
    exact (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      congrArg (· * ell i) (hh i j)))).trans hMleft
  have hpair (i j : Fin n) :
      e i j + e i j * ell i + e i j * ell j - α / 2 * T i j ≤
        v i * v j * angularCost α (halfArc b i j) := by
    by_cases hji : j = i
    · subst j
      simp only [e, T, halfArc_self, angularCost, Real.sin_zero, Real.zero_rpow hα.ne',
        div_zero, mul_zero, zero_mul, add_zero, sub_self, le_refl]
    have ht := ha i j hji
    have ht' := hb i j hji
    let x := halfArc a i j
    let y := halfArc b i j
    let L := ell i + ell j + (angularLogCost α y - angularLogCost α x)
    have hd : y - x = (d j - d i) / 2 := by
      dsimp only [x, y, d, halfArc]
      ring
    have hlin : 1 + ell i + ell j - α * angularKernel 0 x * (y - x) ≤ Real.exp L := by
      have h := logCost_tangent hα ht ht'
      dsimp only [L]
      linarith only [h, Real.add_one_le_exp (ell i + ell j + (angularLogCost α y - angularLogCost α x))]
    have hbase : 0 < e i j := mul_pos (mul_pos (hm i) (hm j))
      (one_div_pos.mpr (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) α))
    have hEq : e i j * Real.exp L = v i * v j * angularCost α y := by
      dsimp only [e, L, ell]
      rw [Real.exp_add, Real.exp_add, Real.exp_sub, exp_logCost ht, exp_logCost ht',
        Real.exp_log (div_pos (hv i) (hm i)), Real.exp_log (div_pos (hv j) (hm j))]
      have hC : angularCost α x ≠ 0 :=
        (one_div_pos.mpr (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) α)).ne'
      change m i * m j * angularCost α x * ((v i / m i * (v j / m j)) *
        (angularCost α y / angularCost α x)) = _
      field_simp [(hm i).ne', (hm j).ne', hC]
    have h := mul_le_mul_of_nonneg_left hlin hbase.le
    rw [hEq, hd] at h
    have hcost : angularCost α x * angularKernel 0 x = angularKernel α x := cost_mul_cot ht
    calc
      _ = e i j * (1 + ell i + ell j - α * angularKernel 0 x * ((d j - d i) / 2)) := by
        change m i * m j * angularCost α x + m i * m j * angularCost α x * ell i +
          m i * m j * angularCost α x * ell j -
          α / 2 * (m i * m j * angularKernel α x * (d j - d i)) = _
        rw [← hcost]
        dsimp only [e, x]
        ring
      _ ≤ _ := h
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hMleft, hMright,
    hT, mul_zero, add_zero, sub_zero] at hh
  exact hh

namespace Configuration

variable {n : ℕ} {α : ℝ} (F : Configuration n α)

/-- The physical source is minimal among ordered joint trials whose log-mass
increment has zero mean under the original mass weights. -/
theorem joint_trial_energy_le (hα : 0 < α) (a b v : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (ha : StrictMono a) (ha0 : ∀ i, 0 ≤ a i) (ha2π : ∀ i, a i < 2 * Real.pi)
    (hphase : ∀ i, F.position (σ i) = F.center + (F.radius : ℂ) * unitRay (a i))
    (hb : StrictMono b) (hb0 : ∀ i, 0 ≤ b i) (hb2π : ∀ i, b i < 2 * Real.pi)
    (hv : ∀ i, 0 < v i) (hBalanced : (∑ i, F.mass (σ i) * Real.log (v i / F.mass (σ i))) = 0) :
    angularEnergy α (F.mass ∘ σ) a ≤ angularEnergy α v b := by
  exact angularEnergy_joint_min hα (F.mass ∘ σ) v a b (fun i => F.mass_pos _) hv
    (fun _ _ h => halfArc_mem ha ha0 ha2π h) (fun _ _ h => halfArc_mem hb hb0 hb2π h)
    (F.weighted_radial_row hα a σ ha ha0 ha2π hphase)
    (F.weighted_angular_row a σ ha ha0 ha2π hphase) hBalanced

end Configuration

end ACS12

end JointEnergy

section Rank

namespace ACS12.Rank

open scoped BigOperators
open CenteredCircle.AllN (positiveAngle_range)
set_option backward.isDefEq.respectTransparency false

/-- For any positive masses and positive chord lengths, the weighted power
mean controls the sum of the mass-weighted inverse powers. -/
theorem root_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ℝ} (ha : 0 ≤ a) (m d : ι → ℝ)
    (hm : ∀ i ∈ s, 0 < m i) (hd : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, m i ^ (1 / (a + 1))) ^ (a + 1) / (∑ i ∈ s, d i) ^ a ≤
      ∑ i ∈ s, m i / d i ^ a := by
  let D := ∑ i ∈ s, d i
  have hD : 0 < D := Finset.sum_pos hd hs
  let w : ι → ℝ := fun i => d i / D
  let z : ι → ℝ := fun i => m i ^ (1 / (a + 1)) / d i
  have hw (i : ι) (hi : i ∈ s) : 0 ≤ w i := (div_pos (hd i hi) hD).le
  have hz (i : ι) (hi : i ∈ s) : 0 ≤ z i :=
    (div_pos (Real.rpow_pos_of_pos (hm i hi) _) (hd i hi)).le
  have hw1 : (∑ i ∈ s, w i) = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hD.ne'
  have h := Real.rpow_arith_mean_le_arith_mean_rpow s w z hw hw1 hz (p := a + 1) (by linarith)
  have hterm (i : ι) (hi : i ∈ s) : w i * z i = m i ^ (1 / (a + 1)) / D := by
    dsimp only [w, z]
    field_simp [(hd i hi).ne']
  have hterm' (i : ι) (hi : i ∈ s) :
      w i * z i ^ (a + 1) = (m i / d i ^ a) / D := by
    dsimp only [w, z]
    rw [Real.div_rpow (Real.rpow_nonneg (hm i hi).le _) (hd i hi).le,
      ← Real.rpow_mul (hm i hi).le, one_div_mul_cancel (by linarith : a + 1 ≠ 0), Real.rpow_one,
      Real.rpow_add (hd i hi) a 1, Real.rpow_one]
    field_simp [(hd i hi).ne', (Real.rpow_pos_of_pos (hd i hi) a).ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hterm',
    ← Finset.sum_div, ← Finset.sum_div,
    Real.div_rpow (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hm i hi).le _) hD.le,
    Real.rpow_add hD a 1, Real.rpow_one, ← div_div] at h
  exact (div_le_div_iff_of_pos_right hD).mp h

/-- Jensen's bound for the chord sine on an entire cyclic rank. -/
theorem sine_sum_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (t : ι → ℝ)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc 0 Real.pi) :
    (∑ i ∈ s, Real.sin (t i)) ≤ (s.card : ℝ) * Real.sin ((∑ i ∈ s, t i) / s.card) := by
  have hsR : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have h := ConcaveOn.le_map_sum (StrictConcaveOn.concaveOn strictConcaveOn_sin_Icc)
    (t := s) (w := fun _ => 1 / (s.card : ℝ)) (p := t)
    (fun _ _ => (one_div_pos.mpr hsR).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hsR.ne'])
    ht
  simp only [smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div] at h
  simpa only [mul_comm] using (div_le_iff₀ hsR).mp h

private theorem uniform_halfArc (n : ℕ) [NeZero n] (i k : Fin n) :
    halfArc (fun j => 2 * Real.pi * (j : ℝ) / (n : ℝ)) i (i + k) =
      Real.pi * (k : ℝ) / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hi := i.isLt
  have hk := k.isLt
  by_cases h : n ≤ i.val + k.val
  · have hv : (i + k).val = i.val + k.val - n := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have hwrap : i + k < i := by
      change (i + k).val < i.val
      omega
    have hreal : ((i + k : Fin n) : ℝ) = (i : ℝ) + (k : ℝ) - (n : ℝ) := by
      apply eq_sub_iff_add_eq.mpr
      exact_mod_cast (show (i + k).val + n = i.val + k.val by omega)
    simp only [halfArc, if_pos hwrap, hreal]
    field_simp [hn]
    ring
  · have hv : (i + k).val = i.val + k.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    have hwrap : ¬ i + k < i := by
      change ¬ (i + k).val < i.val
      omega
    have hreal : ((i + k : Fin n) : ℝ) = (i : ℝ) + (k : ℝ) := by exact_mod_cast hv
    simp only [halfArc, if_neg hwrap, hreal, add_zero]
    ring

theorem halfArc_rank_sum (n : ℕ) [NeZero n] (a : Fin n → ℝ) (k : Fin n) :
    (∑ i, halfArc a i (i + k)) = (n : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ)) := by
  let b : Fin n → ℝ := fun j => 2 * Real.pi * (j : ℝ) / (n : ℝ)
  have hterm (i : Fin n) : halfArc a i (i + k) =
      halfArc b i (i + k) + ((a (i + k) - b (i + k)) - (a i - b i)) / 2 := by
    unfold halfArc
    ring
  have hperm : (∑ i : Fin n, (a (i + k) - b (i + k))) = ∑ i : Fin n, (a i - b i) :=
    Equiv.sum_comp (Equiv.addRight k) (fun i => a i - b i)
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, hperm, sub_self, zero_div, add_zero]
  simp only [b, uniform_halfArc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

noncomputable def meanRoot {n : ℕ} (α : ℝ) (m : Fin n → ℝ) : ℝ :=
  (∑ i, m i ^ (1 / (α + 1))) / (n : ℝ)

noncomputable def referenceRow {n : ℕ} [NeZero n] (α R : ℝ) (m : Fin n → ℝ) : ℝ :=
  ∑ k ∈ (Finset.univ : Finset (Fin n)).erase 0,
    meanRoot α m ^ (α + 1) / (2 * R * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ α

/-- The complete original radial row dominates the regular rank comparison.
Every nonzero rank, including the even antipodal rank, is included once. -/
theorem referenceRow_le {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 ≤ α) (F : Configuration n α) :
    referenceRow α F.radius F.mass ≤ 2 * F.coefficient * F.radius ^ 2 := by
  classical
  let σ := Tuple.sort F.phase
  let a : Fin n → ℝ := F.phase ∘ σ
  have ha : StrictMono a := (Tuple.monotone_sort F.phase).strictMono_of_injective
    (F.phase_injective.comp σ.injective)
  have ha0 (i : Fin n) : 0 ≤ a i := (positiveAngle_range _).1
  have ha2π (i : Fin n) : a i < 2 * Real.pi := (positiveAngle_range _).2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hR := F.radius_pos
  let f : Fin n → Fin n → ℝ := fun i j =>
    F.mass (σ j) / ‖F.position (σ j) - F.position (σ i)‖ ^ α
  have hrow (i : Fin n) : (∑ j ∈ Finset.univ.erase i, f i j) = 2 * F.coefficient * F.radius ^ 2 := by
    let g : Fin n → ℝ := fun j => F.mass j / ‖F.position j - F.position (σ i)‖ ^ α
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    change (∑ j, g (σ j)) - g (σ i) = _
    rw [Equiv.sum_comp σ g, ← Finset.sum_erase_eq_sub (Finset.mem_univ (σ i))]
    exact F.radial_row (σ i)
  have hreindex (i : Fin n) :
      (∑ k ∈ (Finset.univ : Finset (Fin n)).erase 0, f i (i + k)) =
        ∑ j ∈ Finset.univ.erase i, f i j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), Finset.sum_erase_eq_sub (Finset.mem_univ i),
      add_zero]
    exact congrArg (fun x => x - f i i) (Equiv.sum_comp (Equiv.addLeft i) (f i))
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hrank (k : Fin n) (hk : k ∈ (Finset.univ : Finset (Fin n)).erase 0) :
      (n : ℝ) * (meanRoot α F.mass ^ (α + 1) /
        (2 * F.radius * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ α) ≤
        ∑ i : Fin n, f i (i + k) := by
    let t : Fin n → ℝ := fun i => halfArc a i (i + k)
    let d : Fin n → ℝ := fun i => ‖F.position (σ (i + k)) - F.position (σ i)‖
    let D := 2 * F.radius * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hki (i : Fin n) : i + k ≠ i := fun he => hk0 (add_left_cancel (he.trans (add_zero i).symm))
    have ht (i : Fin n) : t i ∈ Set.Ioo 0 Real.pi := halfArc_mem ha ha0 ha2π (hki i)
    have hd (i : Fin n) : 0 < d i := F.chord_pos (σ.injective.ne (hki i))
    have heq (i : Fin n) : d i = 2 * F.radius * Real.sin (t i) :=
      F.chord_eq_halfArc a σ (fun i => F.phase_eq (σ i)) (ht i)
    have hsum : (∑ i, d i) ≤ (n : ℝ) * D := by
      have hb := sine_sum_bound Finset.univ hs t (fun i _ => Set.Ioo_subset_Icc_self (ht i))
      rw [Finset.card_univ, Fintype.card_fin, show (∑ i, t i) = _ from halfArc_rank_sum n a k,
        mul_div_cancel_left₀ _ hn.ne'] at hb
      rw [Finset.sum_congr rfl (fun i _ => heq i), ← Finset.mul_sum]
      calc
        _ ≤ (2 * F.radius) * ((n : ℝ) * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by dsimp [D]; ring
    have hS : 0 < (∑ i, d i) := Finset.sum_pos (fun i _ => hd i) hs
    have hD : 0 < D := by
      have hh : 0 < (n : ℝ) * D := hS.trans_le hsum
      exact pos_of_mul_pos_right hh hn.le
    have hx : 0 ≤ meanRoot α F.mass :=
      div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (F.mass_pos i).le _) hn.le
    have hmass : (∑ i : Fin n, F.mass (σ (i + k)) ^ (1 / (α + 1))) =
        (n : ℝ) * meanRoot α F.mass := by
      calc
        _ = ∑ i : Fin n, F.mass i ^ (1 / (α + 1)) :=
          Equiv.sum_comp ((Equiv.addRight k).trans σ) (fun i => F.mass i ^ (1 / (α + 1)))
        _ = _ := by unfold meanRoot; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn.ne']
    have hbound := root_bound Finset.univ hs hα (fun i => F.mass (σ (i + k))) d
      (fun i _ => F.mass_pos _) (fun i _ => hd i)
    rw [hmass] at hbound
    apply le_trans _ hbound
    calc
      _ = ((n : ℝ) * meanRoot α F.mass) ^ (α + 1) / ((n : ℝ) * D) ^ α := by
        change (n : ℝ) * (meanRoot α F.mass ^ (α + 1) / D ^ α) = _
        rw [Real.mul_rpow hn.le hx, Real.mul_rpow hn.le hD.le,
          Real.rpow_add hn α 1, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hn α).ne', (Real.rpow_pos_of_pos hD α).ne']
      _ ≤ _ := by
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (mul_nonneg hn.le hx) _)
          (Real.rpow_pos_of_pos hS _) (Real.rpow_le_rpow hS.le hsum hα)
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    (n : ℝ) * referenceRow α F.radius F.mass =
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase 0,
          (n : ℝ) * (meanRoot α F.mass ^ (α + 1) /
            (2 * F.radius * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ α) := by
      rw [referenceRow, Finset.mul_sum]
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)).erase 0, ∑ i : Fin n, f i (i + k) :=
      Finset.sum_le_sum hrank
    _ = (n : ℝ) * (2 * F.coefficient * F.radius ^ 2) := by
      rw [Finset.sum_comm]
      simp only [hreindex, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]

end ACS12.Rank

end Rank

section NativeCellTrial

namespace ACS12.NativeCells

open CenteredCircle.AllN Set
open Pressure (massTotal massTotal_pos massWeight massWeight_sum_one)

private theorem massWeight_lt_one {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (i : Fin n) : massWeight m i < 1 := by
  classical
  have hi : (Finset.univ.erase i : Finset (Fin n)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  have h := Finset.sum_pos (s := Finset.univ.erase i) (fun j _ => hm j) hi
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h
  unfold massWeight
  exact (div_lt_one (massTotal_pos (by omega) hm)).mpr (sub_pos.mp h)

noncomputable def logRowMean {n : ℕ} (p : ℝ) (m : Fin n → ℝ) : ℝ :=
  Real.exp (∑ i, massWeight m i * Real.log (m i * analyticRow p (massWeight m i)⁻¹))

theorem logRowMean_pos {n : ℕ} (p : ℝ) (m : Fin n → ℝ) : 0 < logRowMean p m :=
  Real.exp_pos _

theorem logRowMean_permute {n : ℕ} (p : ℝ) (m : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    logRowMean p (m ∘ σ) = logRowMean p m := by
  have hM : massTotal (m ∘ σ) = massTotal m := Equiv.sum_comp σ m
  simp only [logRowMean, massWeight, hM]
  refine congrArg Real.exp ?_
  exact Equiv.sum_comp σ (fun i => m i / massTotal m * Real.log (m i * analyticRow p (m i / massTotal m)⁻¹))

/-- The trial is balanced in the original masses and its entire cell row has exactly
the advertised weighted geometric mean. -/
theorem exists_balanced_trial {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (∑ i, m i * Real.log (v i / m i)) = 0 ∧
      (∑ i, v i ^ 2 * analyticRow p (massWeight m i)⁻¹) = massTotal m * logRowMean p m := by
  let w := massWeight m
  let S (i : Fin n) := analyticRow p (w i)⁻¹
  let b (i : Fin n) := Real.log (m i * S i)
  let A := ∑ i, w i * b i
  let ell (i : Fin n) := (A - b i) / 2
  let v (i : Fin n) := m i * Real.exp (ell i)
  have hM := massTotal_pos (by omega) hm
  have hw (i : Fin n) : 0 < w i := div_pos (hm i) hM
  have hS (i : Fin n) : 0 < S i :=
    analyticRow_pos hp ((one_lt_inv₀ (hw i)).mpr (massWeight_lt_one hn hm i))
  have hMW (i : Fin n) : massTotal m * w i = m i := by
    unfold w massWeight
    field_simp [hM.ne']
  have hA : (∑ i, m i * b i) = massTotal m * A := by
    dsimp only [A]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,hMW]
  refine ⟨v, fun i => mul_pos (hm i) (Real.exp_pos _), ?_, ?_⟩
  · have hE (i : Fin n) : Real.log (v i / m i) = ell i := by
      dsimp only [v]
      rw [mul_comm,mul_div_cancel_right₀ _ (hm i).ne',Real.log_exp]
    have hTerm (i : Fin n) : m i * ell i = (m i * A - m i * b i) / 2 := by
      dsimp only [ell]
      ring
    simp only [hE,hTerm,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,hA]
    change (massTotal m * A - massTotal m * A) / 2 = 0
    simp
  · have hV (i : Fin n) : v i ^ 2 * S i = m i * Real.exp A := by
      dsimp only [v,ell]
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) * ((A - b i) / 2) = A - b i by ring,
        Real.exp_sub, Real.exp_log (mul_pos (hm i) (hS i))]
      field_simp [(hm i).ne', (hS i).ne']
    change (∑ i, v i ^ 2 * S i) = _
    simp only [hV, ← Finset.sum_mul]
    rfl

theorem commonRow_le_logRowMean {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (F : Configuration n p) :
    (2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2) ≤ logRowMean p F.mass := by
  let σ := Tuple.sort F.phase
  let a := F.phase ∘ σ
  let m := F.mass ∘ σ
  let w := massWeight m
  let b (i : Fin n) := center (massCells w) i
  have ha : StrictMono a := (Tuple.monotone_sort F.phase).strictMono_of_injective
    (F.phase_injective.comp σ.injective)
  have ha₀ (i : Fin n) : 0 ≤ a i := (positiveAngle_range _).1
  have haU (i : Fin n) : a i < 2 * Real.pi := (positiveAngle_range _).2
  have hm (i : Fin n) : 0 < m i := F.mass_pos _
  have hM := massTotal_pos (by omega) hm
  have hw (i : Fin n) : 0 < w i := div_pos (hm i) hM
  have hwU (i : Fin n) : w i < 1 := massWeight_lt_one hn hm i
  have hW := massWeight_sum_one (by omega) hm
  have he := massCells_strictMonoOn hw
  have hb (i : Fin n) : b i ∈ Ioo 0 (2 * Real.pi) :=
    center_mem he (massCells_zero w) (massCells_end hW) i
  obtain ⟨v,hv,hBal,hComparisonBound⟩ := exists_balanced_trial hn hp hm
  have hTrial := F.joint_trial_energy_le hp a b v σ ha ha₀ haU (fun i => F.phase_eq (σ i))
    (center_strictMono he) (fun i => (hb i).1.le) (fun i => (hb i).2) hv hBal
  have hCell := cellEnergy_le hw hwU hW hp v
  rw [hComparisonBound] at hCell
  have hInitial : angularEnergy p m a = massTotal m * ((2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2)) := by
    unfold angularEnergy
    have hRow (i : Fin n) : (∑ j, m i * m j * angularCost p (halfArc a i j)) =
        m i * ((2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2)) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      change m i * (∑ j, F.mass (σ j) * angularCost p (halfArc a i j)) = _
      rw [F.weighted_radial_row hp a σ ha ha₀ haU (fun i => F.phase_eq (σ i)) i]
      ring
    simp only [hRow, ← Finset.sum_mul]
    rfl
  rw [hInitial] at hTrial
  rw [← logRowMean_permute p F.mass σ]
  exact (mul_le_mul_iff_right₀ hM).mp (hTrial.trans hCell)

end ACS12.NativeCells

end NativeCellTrial

section NativeRegularRow

namespace ACS12.NativeCells

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaMeasure (gammaDensity)

private theorem massCells_uniform {n j : ℕ} (hj : j ≤ n) :
    massCells (fun _ : Fin n => (n : ℝ)⁻¹) j = 2 * Real.pi * ((j : ℝ) * (n : ℝ)⁻¹) := by
  let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have h0 : massCells w 0 = 2 * Real.pi * ((0 : ℝ) * (n : ℝ)⁻¹) := by simp [w]
  induction j with
  | zero => simpa only [Nat.cast_zero] using h0
  | succ j ih =>
    let i : Fin n := ⟨j, by omega⟩
    have h := massCells_halfWidth (w := w) i
    change (massCells w (j + 1) - massCells w j) / 2 = Real.pi * (n : ℝ)⁻¹ at h
    push_cast
    change massCells w (j + 1) = 2 * Real.pi * (((j : ℝ) + 1) * (n : ℝ)⁻¹)
    linarith only [h,ih (by omega)]

theorem analyticRow_integer {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    analyticRow p (n : ℝ) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase 0, angularCost p (Real.pi * (j : ℝ) / (n : ℝ)) := by
  let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  let edge := massCells w
  let a (i : Fin n) := center edge i
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw (_ : Fin n) : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn₀
  have hW : (∑ i, w i) = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn₀.ne']
  have he := massCells_strictMonoOn (w := w) hw
  have h0 := massCells_zero w
  have hN := massCells_end hW
  have hWidth (i : Fin n) : halfWidth edge i = Real.pi * (n : ℝ)⁻¹ := massCells_halfWidth i
  have hRow (s : ℝ) (hs : 0 < s) : rowAtFrequency (n : ℝ)⁻¹ s = ∑ j : Fin n, cellEntry s edge 0 j := by
    have h := cellEntry_row he h0 hN s (0 : Fin n)
    change (∑ j : Fin n, Real.sinh (s * halfWidth edge j) * cellEntry s edge 0 j) =
      Real.sinh (s * (Real.pi - halfWidth edge (0 : Fin n))) at h
    simp only [hWidth,← Finset.mul_sum] at h
    have hPos := Real.sinh_pos_iff.mpr (mul_pos hs (mul_pos Real.pi_pos (inv_pos.mpr hn₀)))
    unfold rowAtFrequency
    exact (eq_div_iff hPos.ne').mpr (by rw [mul_comm]; exact h) |>.symm
  have hArc (j : Fin n) : halfArc a 0 j = Real.pi * (j : ℝ) / (n : ℝ) := by
    have h0Lt : 0 + 1 ≤ n := by omega
    have hz : ¬ j < (0 : Fin n) := fun h => (Nat.not_lt_zero j.val) (by simpa only [Fin.lt_def,Fin.val_zero] using h)
    simp only [halfArc,if_neg hz,add_zero,a,center,edge,Fin.val_zero]
    rw [massCells_uniform j.isLt.le,massCells_uniform j.isLt,
      massCells_uniform (show 0 ≤ n by omega),massCells_uniform h0Lt]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hI (j : Fin n) : IntegrableOn (fun s => 2 * gammaDensity p s * cellEntry s edge 0 j) (Ioi 0) :=
    (cellEntry_integral he h0 hN hp 0 j).1
  unfold analyticRow
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => by rw [hRow s hs,Finset.mul_sum]),
    integral_finsetSum _ (fun j _ => hI j)]
  have hVal (j : Fin n) : (∫ s : ℝ in Ioi 0, 2 * gammaDensity p s * cellEntry s edge 0 j) =
      angularCost p (Real.pi * (j : ℝ) / (n : ℝ)) :=
    (cellEntry_integral he h0 hN hp 0 j).2.trans (congrArg (angularCost p) (hArc j))
  simp only [hVal]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  simp [angularCost,Real.zero_rpow hp.ne']

noncomputable def rootRow {n : ℕ} (p : ℝ) (m : Fin n → ℝ) : ℝ :=
  analyticRow p (n : ℝ) * Rank.meanRoot p m ^ (p + 1)

theorem rootRow_le_commonRow {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (F : Configuration n p) :
    rootRow p F.mass ≤ (2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2) := by
  letI : NeZero n := ⟨by omega⟩
  have hR : 0 < 2 * F.radius := by have := F.radius_pos; positivity
  have hRp := Real.rpow_pos_of_pos hR p
  have h := mul_le_mul_of_nonneg_left (Rank.referenceRow_le hp.le F) hRp.le
  have hEq : (2 * F.radius) ^ p * Rank.referenceRow p F.radius F.mass = rootRow p F.mass := by
    rw [Rank.referenceRow,rootRow,analyticRow_integer hn hp,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hz =>
      (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa only [Fin.val_zero] using hz)))
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjn : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
    have ht : Real.pi * (j : ℝ) / (n : ℝ) ∈ Ioo 0 Real.pi := ⟨by positivity,
      (div_lt_iff₀ hn₀).mpr (mul_lt_mul_of_pos_left hjn Real.pi_pos)⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [angularCost,Real.mul_rpow hR.le hs.le]
    field_simp [hRp.ne',(Real.rpow_pos_of_pos hs p).ne']
  rwa [hEq] at h

end ACS12.NativeCells

end NativeRegularRow

section PressurePairLaw

namespace ACS12.Pressure

open Set CenteredCircle.AllN

noncomputable def sortedPressureMass {n : ℕ} {p : ℝ} (F : Configuration n p) : Fin n → ℝ :=
  F.mass ∘ Tuple.sort F.phase

noncomputable def sortedPressureAngle {n : ℕ} {p : ℝ} (F : Configuration n p) : Fin n → ℝ :=
  F.phase ∘ Tuple.sort F.phase

noncomputable def originalPressureRow {n : ℕ} {p : ℝ} (F : Configuration n p) : ℝ :=
  (2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2)

theorem originalPressureRow_pos {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (F : Configuration n p) :
    0 < originalPressureRow F := by
  have hR := F.radius_pos
  have hC := F.coefficient_pos hn
  unfold originalPressureRow
  positivity

theorem sortedPressureAngle_mem {n : ℕ} {p : ℝ} (F : Configuration n p) {i j : Fin n} (h : j ≠ i) :
    halfArc (sortedPressureAngle F) i j ∈ Ioo 0 Real.pi := by
  have hθ : StrictMono (sortedPressureAngle F) := (Tuple.monotone_sort F.phase).strictMono_of_injective
    (F.phase_injective.comp (Tuple.sort F.phase).injective)
  exact halfArc_mem hθ (fun i => (positiveAngle_range _).1) (fun i => (positiveAngle_range _).2) h

theorem sortedPressure_radial {n : ℕ} {p : ℝ} (hp : 0 < p) (F : Configuration n p) (i : Fin n) :
    (∑ j, sortedPressureMass F j * angularCost p (halfArc (sortedPressureAngle F) i j)) =
      originalPressureRow F := by
  let σ := Tuple.sort F.phase
  have hθ : StrictMono (sortedPressureAngle F) := (Tuple.monotone_sort F.phase).strictMono_of_injective
    (F.phase_injective.comp σ.injective)
  exact F.weighted_radial_row hp (sortedPressureAngle F) σ hθ
    (fun i => (positiveAngle_range _).1) (fun i => (positiveAngle_range _).2) (fun i => F.phase_eq (σ i)) i

end ACS12.Pressure

end PressurePairLaw

section ChordLog

namespace ACS12.Analytic
open Set Real

private theorem convex_lc : ConvexOn ℝ univ (fun x : ℝ => Real.log (Real.cosh x)) := by
  have hc (x : ℝ) : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    ((Real.continuous_cosh.log hc).continuousOn)
    (f' := fun x => Real.sinh x / Real.cosh x)
    (f'' := fun x => (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x^2)
    (fun x _ => ((Real.hasDerivAt_cosh x).log (hc x)).hasDerivWithinAt)
    (fun x _ => ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (hc x)).hasDerivWithinAt)
    (fun x _ => div_nonneg (by linarith only [Real.cosh_sq x]) (sq_nonneg _))

private theorem doubled_log {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ Real.log 2) :
    10 * Real.log (Real.cosh u) ≤ 3 * Real.log (Real.cosh (2*u)) := by
  let z := Real.cosh u
  have hz : 1 ≤ z := Real.one_le_cosh _
  have hz₀ := zero_lt_one.trans_le hz
  have hz₁ : z ≤ 5/4 := by
    have h := Real.cosh_le_cosh.mpr (show |u| ≤ |Real.log 2| by
      rw [abs_of_nonneg hu,abs_of_nonneg (hu.trans hu')]; exact hu')
    rw [Real.cosh_log (by norm_num : (0:ℝ)<2)] at h
    exact h.trans (by norm_num)
  let x := z-1
  have hx : 0 ≤ x := sub_nonneg.mpr hz
  have hx' : x ≤ 1/4 := by unfold x; linarith only [hz₁]
  have h₁ : z ≤ ((z+2)/3)^3 := by
    linarith only [mul_nonneg (sq_nonneg (z-1)) (by positivity : 0 ≤ z+8)]
  have h₂ : z^3 * ((z+2)/3) ≤ Real.cosh (2*u) := by
    have hpos : 0 ≤ 2-6*x-6*x^2-x^3 := by
      linarith only [hx',pow_le_pow_left₀ hx hx' 2,pow_le_pow_left₀ hx hx' 3]
    have h := mul_nonneg hx hpos
    unfold x z at h
    unfold z
    linarith only [h,Real.cosh_two_mul u,Real.cosh_sq u]
  have h₃ : z^10 ≤ Real.cosh (2*u)^3 := by
    calc
      _ = z^9*z := by ring
      _ ≤ z^9*((z+2)/3)^3 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = (z^3*((z+2)/3))^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h₂ 3
  have h := Real.log_le_log (pow_pos hz₀ 10) h₃
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

theorem rank_cosh_log {P v : ℝ} (hP : 11/4 ≤ P) (hv : 0 ≤ v) (hv' : 2*v ≤ Real.log 20) :
    Real.cosh (6 / (5 * P) * v) ^ P ≤ Real.cosh (4 / 5 * v) := by
  let u := 2/5*v
  let f := fun x : ℝ => Real.log (Real.cosh x)
  have hp : 0 < P := by linarith
  have hu : 0 ≤ u := by unfold u;positivity
  have hu' : u ≤ Real.log 2 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<20) (by norm_num : (20:ℝ) ≤ 2^5)
    rw [Real.log_pow] at hh
    norm_num at hh
    unfold u
    linarith only [hv',hh]
  have h₂ : 10 * f u ≤ 3 * f (2*u) := doubled_log hu hu'
  have h₁ : 11*f (12/11*u) ≤ 10*f u + f (2*u) := by
    have h := convex_lc.2 (Set.mem_univ u) (Set.mem_univ (2*u))
      (by norm_num : (0:ℝ) ≤ 10/11) (by norm_num : (0:ℝ) ≤ 1/11) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 10/11*u+1/11*(2*u) = 12/11*u by ring] at h
    unfold f
    linarith only [h]
  have h₀ : P*f (6/(5*P)*v) ≤ 11/4 * f (12/11*u) := by
    have hle : 11/(4*P) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h := convex_lc.2 (Set.mem_univ (12/11*u)) (Set.mem_univ (0:ℝ))
      (by positivity : (0:ℝ) ≤ 11/(4*P)) (sub_nonneg.mpr hle) (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.cosh_zero,Real.log_one] at h
    rw [show 11/(4*P)*(12/11*u) = 6/(5*P)*v by unfold u; field_simp;ring] at h
    refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
    unfold f
    field_simp
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (Real.cosh_pos _) _) (Real.cosh_pos _)).mp
  rw [Real.log_rpow (Real.cosh_pos _),show 4/5*v = 2*u by unfold u; ring]
  change P * f (6 / (5 * P) * v) ≤ f (2*u)
  linarith only [h₀,h₁,h₂]

end ACS12.Analytic

end ChordLog

section RankPair

namespace ACS12.Analytic
open Real

/-- The geometric mean factors out of both sides, leaving one log ratio. -/
theorem rank_pair {P x y : ℝ} (hP : 11/4 ≤ P)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ 20*y) (hyx : y ≤ 20*x) :
    (x ^ (6 / (5 * P)) + y ^ (6 / (5 * P))) / 2 ≤
      ((x ^ (1/5:ℝ) * y + y ^ (1/5:ℝ) * x) / 2) ^ (1/P) := by
  let t := (Real.log x - Real.log y)/2
  let u := (Real.log x + Real.log y)/2
  let s := 6 / (5 * P)
  have hp : 0 < P := by linarith only [hP]
  have hs : 0 < s := by unfold s; positivity
  have hb : 2 * |t| ≤ Real.log 20 := by
    have h1 := Real.log_le_log hx hxy
    have h2 := Real.log_le_log hy hyx
    rw [Real.log_mul (by norm_num) hy.ne'] at h1
    rw [Real.log_mul (by norm_num) hx.ne'] at h2
    rw [← abs_of_pos (show (0:ℝ)<2 by norm_num), ← abs_mul, abs_le]
    unfold t
    constructor <;> linarith only [h1,h2]
  have h := rank_cosh_log hP (abs_nonneg t) hb
  change Real.cosh (s * |t|) ^ P ≤ _ at h
  rw [← abs_of_pos hs, ← abs_mul, Real.cosh_abs,
      ← abs_of_pos (show 0 < (4:ℝ)/5 by norm_num), ← abs_mul, Real.cosh_abs] at h
  have hsum : (x^s+y^s)/2 = Real.exp (u*s) * Real.cosh (s*t) := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add,
      Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy,
      show u*s+s*t = Real.log x * s by unfold u t; ring,
      show u*s+-(s*t) = Real.log y * s by unfold u t; ring]
  have hpair : (x^(1/5:ℝ)*y+y^(1/5:ℝ)*x)/2 =
      Real.exp (u*s*P) * Real.cosh (4/5*t) := by
    have he : u*s*P = u*(6/5) := by unfold s; field_simp
    rw [he,Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add,
      Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy,
      show u*(6/5)+4/5*t = Real.log y*(1/5)+Real.log x by unfold u t; ring,
      show u*(6/5)+-(4/5*t) = Real.log x*(1/5)+Real.log y by unfold u t; ring,
      Real.exp_add, Real.exp_add, Real.exp_log hx, Real.exp_log hy, add_comm]
  rw [hsum, hpair]
  have hh : (Real.exp (u*s)*Real.cosh (s*t))^P ≤ Real.exp (u*s*P)*Real.cosh (4/5*t) := by
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.cosh_pos _).le,
      ← Real.exp_mul]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have h' := Real.rpow_le_rpow (by positivity) hh (show 0 ≤ 1/P by positivity)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one] at h'
  exact h'

end ACS12.Analytic

end RankPair

section RankMean

namespace ACS12.Analytic
open ACS12.Pressure

open Set CenteredCircle.AllN
open NativeCells (analyticRow analyticRow_pos analyticRow_integer)

noncomputable def fifthRegularRankArc {n : ℕ} (k : Fin n) : ℝ := Real.pi * (k : ℝ) / (n : ℝ)

noncomputable def fifthRegularRankWeight {n : ℕ} (p : ℝ) (k : Fin n) : ℝ :=
  angularCost p (fifthRegularRankArc k) / analyticRow p (n : ℝ)

private theorem fifthRegularRankArc_mem {n : ℕ} {k : Fin n} [NeZero n] (hk : k ≠ 0) :
    fifthRegularRankArc k ∈ Ioo 0 Real.pi := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hk (Fin.ext h)))
  have hk₁ : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
  refine ⟨div_pos (mul_pos Real.pi_pos hk₀) hn,?_⟩
  apply (div_lt_iff₀ hn).mpr
  exact mul_lt_mul_of_pos_left hk₁ Real.pi_pos

private theorem fifthRegularRankWeight_zero {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) :
    fifthRegularRankWeight p (0 : Fin n) = 0 := by
  simp [fifthRegularRankWeight,fifthRegularRankArc,angularCost,Real.zero_rpow hp.ne']

private theorem fifthRegularRankWeight_sum_one {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    (hn : 2 ≤ n) : (∑ k : Fin n, fifthRegularRankWeight p k) = 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin n)),fifthRegularRankWeight_zero hp,add_zero]
  unfold fifthRegularRankWeight fifthRegularRankArc
  rw [← Finset.sum_div,← analyticRow_integer hn hp]
  exact div_self (analyticRow_pos hp (Nat.one_lt_cast.mpr (by omega))).ne'

noncomputable def fifthRankWeight {n : ℕ} [NeZero n] (p : ℝ) (i j : Fin n) : ℝ :=
  fifthRegularRankWeight p (j - i)

noncomputable def fifthRankMean {n : ℕ} [NeZero n] (p : ℝ) (f : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, fifthRankWeight p i j * f i j) / (n : ℝ)

private theorem fifthRankMean_cyclic {n : ℕ} [NeZero n] (p : ℝ) (f : Fin n → Fin n → ℝ) :
    fifthRankMean p f =
      ∑ k : Fin n, fifthRegularRankWeight p k * ((∑ i : Fin n, f i (i + k)) / (n : ℝ)) := by
  unfold fifthRankMean
  have hShift (i : Fin n) : (∑ j : Fin n, fifthRankWeight p i j * f i j) =
      ∑ k : Fin n, fifthRegularRankWeight p k * f i (i + k) := by
    calc
      _ = ∑ k : Fin n, fifthRankWeight p i (i + k) * f i (i + k) :=
        (Equiv.sum_comp (Equiv.addLeft i) (fun j => fifthRankWeight p i j * f i j)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [fifthRankWeight,add_comm i k,add_sub_cancel_right]
  simp only [hShift]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum,mul_div_assoc]

/-- The full rank mean for any positive symmetric source matrix. -/
theorem fifthRankMean_rpow_le {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) (hn : 2 ≤ n)
    (F : Configuration n p) (b : Fin n → Fin n → ℝ) (hb : ∀ i j, 0 < b i j)
    (hArc : ∀ k : Fin n, (∑ i, halfArc (sortedPressureAngle F) i (i + k)) =
      (n : ℝ) * fifthRegularRankArc k) :
    fifthRankMean p (fun i j => b i j ^ (1 / (p + 1))) ^ (p + 1) ≤
      (∑ i : Fin n, ∑ j : Fin n, b i j * angularCost p (halfArc (sortedPressureAngle F) i j)) /
        ((n : ℝ) * analyticRow p (n : ℝ)) := by
  let θ := sortedPressureAngle F
  let S := analyticRow p (n : ℝ)
  let a := 1 / (p + 1)
  let f (k : Fin n) := (∑ i, b i (i + k) ^ a) / (n : ℝ)
  let ω := fifthRegularRankWeight (n := n) p
  let c (i j : Fin n) := b i j * angularCost p (halfArc θ i j)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS : 0 < S := analyticRow_pos hp (Nat.one_lt_cast.mpr (by omega))
  have hF (k : Fin n) : 0 ≤ f k :=
    div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hb i (i + k)).le _) hN.le
  have hW (k : Fin n) : 0 ≤ ω k := by
    by_cases h : k = 0
    · subst k
      exact (fifthRegularRankWeight_zero hp).ge
    have h := fifthRegularRankArc_mem h
    exact div_nonneg (div_nonneg zero_le_one
      (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).le _)) hS.le
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ ω f (fun k _ => hW k)
    (fifthRegularRankWeight_sum_one hp hn) (fun k _ => hF k) (p := p + 1) (by linarith only [hp])
  have hK (k : Fin n) : ω k * f k ^ (p + 1) ≤ (∑ i : Fin n, c i (i + k)) / ((n : ℝ) * S) := by
    by_cases h : k = 0
    · subst k
      simp [ω,fifthRegularRankWeight_zero hp,c,halfArc_self,angularCost,Real.zero_rpow hp.ne']
    let d (i : Fin n) := Real.sin (halfArc θ i (i + k))
    let D := Real.sin (fifthRegularRankArc k)
    have hK (i : Fin n) : i + k ≠ i := fun e => h (add_left_cancel (e.trans (add_zero i).symm))
    have hT (i : Fin n) := sortedPressureAngle_mem F (hK i)
    have hd (i : Fin n) : 0 < d i := Real.sin_pos_of_pos_of_lt_pi (hT i).1 (hT i).2
    have hD : 0 < D := Real.sin_pos_of_pos_of_lt_pi (fifthRegularRankArc_mem h).1 (fifthRegularRankArc_mem h).2
    have hNon : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0,Finset.mem_univ _⟩
    have hSum := Rank.sine_sum_bound Finset.univ hNon (fun i => halfArc θ i (i + k))
      (fun i _ => Ioo_subset_Icc_self (hT i))
    rw [Finset.card_univ,Fintype.card_fin,hArc k,mul_div_cancel_left₀ _ hN.ne'] at hSum
    have hSD : 0 < ∑ i, d i := Finset.sum_pos (fun i _ => hd i) hNon
    have hB := Rank.root_bound Finset.univ hNon hp.le (fun i => b i (i + k)) d
      (fun i _ => hb i (i + k)) (fun i _ => hd i)
    have hRoot : (n : ℝ) * f k ^ (p + 1) / D ^ p ≤ ∑ i : Fin n, c i (i + k) := by
      have hM : (∑ i, b i (i + k) ^ a) = (n : ℝ) * f k := by
        unfold f
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hN.ne']
      have hQ : ((n : ℝ) * f k) ^ (p + 1) / ((n : ℝ) * D) ^ p =
          (n : ℝ) * f k ^ (p + 1) / D ^ p := by
        rw [Real.mul_rpow hN.le (hF k),Real.mul_rpow hN.le hD.le,
          Real.rpow_add hN,Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hN p).ne',(Real.rpow_pos_of_pos hD p).ne']
      rw [← hQ,← hM]
      have hNum : 0 ≤ (∑ i : Fin n, b i (i + k) ^ a) ^ (p + 1) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hb i (i + k)).le a) _
      have hR := div_le_div_of_nonneg_left hNum
        (Real.rpow_pos_of_pos hSD p) (Real.rpow_le_rpow hSD.le hSum hp.le)
      exact hR.trans (by simpa only [a,c,d,angularCost,div_eq_mul_inv,one_mul] using hB)
    apply (le_div_iff₀ (mul_pos hN hS)).mpr
    change (1 / D ^ p / S * f k ^ (p + 1)) * ((n : ℝ) * S) ≤ _
    have hEq : (1 / D ^ p / S * f k ^ (p + 1)) * ((n : ℝ) * S) =
        (n : ℝ) * f k ^ (p + 1) / D ^ p := by
      field_simp [hS.ne',(Real.rpow_pos_of_pos hD p).ne']
    exact hEq.le.trans hRoot
  have hReindex : (∑ k : Fin n, ∑ i : Fin n, c i (i + k)) = ∑ i : Fin n, ∑ j : Fin n, c i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (Equiv.addLeft i) (c i)
  rw [fifthRankMean_cyclic]
  refine hJ.trans ?_
  have h := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) => hK k)
  rwa [← Finset.sum_div,hReindex] at h

private theorem fifthRankMean_pair_mean {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) (hn : 2 ≤ n)
    (u : Fin n → ℝ) :
    fifthRankMean p (fun i j => (u i + u j) / 2) = (∑ i, u i) / (n : ℝ) := by
  rw [fifthRankMean_cyclic]
  have hU (k : Fin n) : (∑ i : Fin n, (u i + u (i + k)) / 2) = ∑ i, u i := by
    rw [← Finset.sum_div,Finset.sum_add_distrib,show (∑ i, u (i + k)) = ∑ i, u i from
      Equiv.sum_comp (Equiv.addRight k) u,← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [hU,← Finset.sum_mul,fifthRegularRankWeight_sum_one hp hn,one_mul]

private theorem fifthRank_source_sum {n : ℕ} {p : ℝ} (hp : 0 < p) (F : Configuration n p)
    (u : Fin n → ℝ) :
    let m := sortedPressureMass F
    let θ := sortedPressureAngle F
    (∑ i : Fin n, ∑ j : Fin n, ((u i * m j + u j * m i) / 2) *
      angularCost p (halfArc θ i j)) = (∑ i, u i) * originalPressureRow F := by
  dsimp only
  let m := sortedPressureMass F
  let θ := sortedPressureAngle F
  let K (i j : Fin n) := angularCost p (halfArc θ i j)
  have hSym (i j : Fin n) : K j i = K i j := by
    by_cases h : i = j
    · subst j
      rfl
    unfold K
    rw [halfArc_reverse θ h,angularCost,Real.sin_pi_sub,angularCost]
  have hOne : (∑ i : Fin n, ∑ j : Fin n, u i * (m j * K i j)) = (∑ i, u i) * originalPressureRow F := by
    simp only [← Finset.mul_sum,show ∀ i : Fin n, (∑ j, m j * K i j) = originalPressureRow F from
      sortedPressure_radial hp F,← Finset.sum_mul]
  have hTwo : (∑ i : Fin n, ∑ j : Fin n, u j * (m i * K i j)) = (∑ i, u i) * originalPressureRow F := by
    rw [Finset.sum_comm]
    simp only [hSym]
    exact hOne
  have hEq (i j : Fin n) :
      ((u i * m j + u j * m i) / 2) * K i j = (u i * (m j * K i j) + u j * (m i * K i j)) / 2 := by ring
  change (∑ i : Fin n, ∑ j : Fin n, ((u i * m j + u j * m i) / 2) * K i j) = _
  simp only [hEq,← Finset.sum_div,Finset.sum_add_distrib,hOne,hTwo]
  ring

noncomputable def avgPow {n : ℕ} (m : Fin n → ℝ) (a : ℝ) : ℝ :=
  (∑ i, m i ^ a) / (n : ℝ)

theorem avgPow_pos {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (a : ℝ) : 0 < avgPow m a := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact div_pos (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hm i) a)
    Finset.univ_nonempty) (Nat.cast_pos.mpr hn)

theorem weighted_rank {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 7/4 ≤ p) (F : Configuration n p)
    (hc : ∀ i j, F.mass i ≤ 20 * F.mass j) :
    let m := sortedPressureMass F
    avgPow m (6/(5*(p+1))) ^ (p+1) ≤ avgPow m (1/5) *
      (originalPressureRow F / analyticRow p (n:ℝ)) := by
  letI : NeZero n := ⟨by omega⟩
  let m := sortedPressureMass F
  let r := (1/5:ℝ)
  let s := 6/(5*(p+1))
  let b (i j : Fin n) := (m i ^ r * m j + m j ^ r * m i) / 2
  let f (i j : Fin n) := b i j ^ (1/(p+1))
  have hp0 : 0 < p := by linarith
  have hn0 : 0 < n := by omega
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  have hm (i : Fin n) : 0 < m i := F.mass_pos _
  have hb (i j : Fin n) : 0 < b i j :=
    half_pos (add_pos (mul_pos (Real.rpow_pos_of_pos (hm i) _) (hm j))
      (mul_pos (Real.rpow_pos_of_pos (hm j) _) (hm i)))
  have hArc (k : Fin n) : (∑ i, halfArc (sortedPressureAngle F) i (i+k)) =
      (n:ℝ)*fifthRegularRankArc k := Rank.halfArc_rank_sum n (sortedPressureAngle F) k
  have hR := fifthRankMean_rpow_le hp0 hn F b hb hArc
  have hpair (i j : Fin n) : (m i ^ s + m j ^ s)/2 ≤ f i j :=
    rank_pair (P:=p+1) (by linarith) (hm i) (hm j)
      (hc _ _) (hc _ _)
  have hMean : avgPow m s ≤ fifthRankMean p f := by
    change (∑ i, m i ^ s) / (n:ℝ) ≤ _
    rw [← fifthRankMean_pair_mean hp0 hn (fun i => m i ^ s),fifthRankMean_cyclic,
      fifthRankMean_cyclic]
    refine Finset.sum_le_sum ?_
    intro k _
    have hw : 0 ≤ fifthRegularRankWeight p k := by
      by_cases hk : k = 0
      · subst k
        exact (fifthRegularRankWeight_zero hp0).ge
      have ht := fifthRegularRankArc_mem hk
      exact div_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg
          (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le _))
        (analyticRow_pos hp0 (Nat.one_lt_cast.mpr (by omega))).le
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hpair i (i+k))) hN.le) hw
  have he := fifthRank_source_sum hp0 F (fun i => m i ^ r)
  have hS : 0 < analyticRow p (n:ℝ) := analyticRow_pos hp0 (Nat.one_lt_cast.mpr (by omega))
  refine (Real.rpow_le_rpow (avgPow_pos hn0 hm s).le hMean
    (by linarith : 0 ≤ p+1)).trans (hR.trans_eq ?_)
  unfold b
  rw [he]
  unfold avgPow
  dsimp [m,r]
  ring

end ACS12.Analytic

end RankMean
