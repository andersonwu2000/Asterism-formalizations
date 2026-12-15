import ACS12.FixedStep
import ACS12.Pressure
import ACS12.Minimum

/-! Dilation of the least-mass cell and the radial maximum. -/

section AdjacentRatios

namespace ACS12

open Set CenteredCircle.AllN

private theorem circlePower_strict_tangent {p L x y : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hx : x ∈ Ioo 0 L) (hy : y ∈ Ioo 0 L) (hne : x ≠ y) :
    -p * (Real.pi / L) ^ (p + 1) * circleTorque p L x * (y - x) <
      circlePower p L y - circlePower p L x := by
  let k := Real.pi / L
  have hk : 0 < k := div_pos Real.pi_pos hL
  have hK : k * L = Real.pi := div_mul_cancel₀ _ hL.ne'
  have hx' : k * x ∈ Ioo 0 Real.pi := ⟨mul_pos hk hx.1,
    hK ▸ mul_lt_mul_of_pos_left hx.2 hk⟩
  have hy' : k * y ∈ Ioo 0 Real.pi := ⟨mul_pos hk hy.1,
    hK ▸ mul_lt_mul_of_pos_left hy.2 hk⟩
  have h := mul_lt_mul_of_pos_left (angularCost_tangent_strict hp hx' hy'
    (mul_right_injective₀ hk.ne' |>.ne hne)) (Real.rpow_pos_of_pos hk p)
  have hArg (z : ℝ) : Real.pi * z / L = k * z := by dsimp only [k]; ring
  simp only [circleTorque,circlePower,hArg]
  change -p * k ^ (p + 1) * angularKernel p (k * x) * (y - x) <
    k ^ p / Real.sin (k * y) ^ p - k ^ p / Real.sin (k * x) ^ p
  rw [Real.rpow_add hk,Real.rpow_one]
  unfold angularCost at h
  simp only [mul_sub,div_eq_mul_inv]
  linear_combination h

private theorem circlePower_flip {p L x : ℝ} (hL : 0 < L) :
    circlePower p L (L - x) = circlePower p L x ∧ circleTorque p L (L - x) = -circleTorque p L x := by
  have h : Real.pi * (L - x) / L = Real.pi - Real.pi * x / L := by
    field_simp [hL.ne']
  simp only [circlePower,circleTorque,h,angularKernel,Real.sin_pi_sub,Real.cos_pi_sub,neg_div, true_and]

private theorem mul_cos_lt_sin {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi) :
    x * Real.cos x < Real.sin x := by
  let f (t : ℝ) := Real.sin t - t * Real.cos t
  have hD (t : ℝ) : HasDerivAt f (t * Real.sin t) t := by
    refine ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv ?_
    simp only [id_eq,one_mul,mul_neg,sub_add_cancel_left,neg_neg]
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hDiff : Differentiable ℝ f := fun t => (hD t).differentiableAt
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope f hx hC.continuousOn hDiff.differentiableOn
  have hP := mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hx'))
  have h0 : f 0 = 0 := by simp [f]
  rw [(hD t).deriv,h0,sub_zero,sub_zero] at h
  have hPos : 0 < f x / x := h ▸ hP
  rw [lt_div_iff₀ hx,zero_mul] at hPos
  exact sub_pos.mp hPos

private theorem circlePower_elasticity_lt {p L d : ℝ} (hp : 0 < p) (hL : 0 < L) (hd : d ∈ Ioo 0 L) :
    p * (Real.pi / L) ^ (p + 1) * d * circleTorque p L d < p * circlePower p L d := by
  let k := Real.pi / L
  let t := k * d
  have hk : 0 < k := div_pos Real.pi_pos hL
  have hK : k * L = Real.pi := div_mul_cancel₀ _ hL.ne'
  have ht : 0 < t := mul_pos hk hd.1
  have ht' : t < Real.pi := hK ▸ mul_lt_mul_of_pos_left hd.2 hk
  have hs := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have h := (div_lt_one hs).mpr (mul_cos_lt_sin ht ht')
  have hPos : 0 < p * (k ^ p / Real.sin t ^ p) := mul_pos hp
    (div_pos (Real.rpow_pos_of_pos hk _) (Real.rpow_pos_of_pos hs _))
  have hArg : Real.pi * d / L = t := by dsimp only [t,k]; ring
  have hL' : p * k ^ (p + 1) * d * circleTorque p L d =
      (p * (k ^ p / Real.sin t ^ p)) * (t * Real.cos t / Real.sin t) := by
    simp only [circleTorque,angularKernel,hArg]
    rw [Real.rpow_add hk,Real.rpow_add hs,Real.rpow_one,Real.rpow_one]
    field_simp [hs.ne',(Real.rpow_pos_of_pos hs p).ne']
    dsimp only [t]
    ring
  rw [hL',circlePower,hArg]
  change _ < p * (k ^ p / Real.sin t ^ p)
  exact mul_lt_of_lt_one_right hPos h

namespace Configuration

theorem adjacent_mass_ratios_lt {n : ℕ} {p : ℝ} (_hn : 2 ≤ n) (hp : 0 < p)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    {i j : Fin n} (hne : i ≠ j)
    (hAdj : ∀ l, l ≠ i → l ≠ j → C.source.forwardDistance i j < C.source.forwardDistance i l) :
    C.source.mass i / C.source.mass j < p + 1 ∧ C.source.mass j / C.source.mass i < p + 1 := by
  classical
  let S := C.source
  let L := S.period
  let d := S.forwardDistance i j
  let c := p * (Real.pi / L) ^ (p + 1) * d
  let e := (Finset.univ.erase i).erase j
  let U (a : Fin n) := ∑ l ∈ e, S.mass l * circlePower p L (S.forwardDistance a l)
  let V (a : Fin n) := ∑ l ∈ e, S.mass l * circleTorque p L (S.forwardDistance a l)
  have hL := S.period_pos
  have hd : d ∈ Ioo 0 L := ⟨S.forwardDistance_pos i j,S.forwardDistance_lt_period hne⟩
  have he₁ : j ∈ (Finset.univ : Finset (Fin n)).erase i := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have he₂ : i ∈ (Finset.univ : Finset (Fin n)).erase j := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  have hSplit (l : Fin n) (hl : l ∈ e) :
      S.forwardDistance i l = S.forwardDistance j l + d := by
    have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hlj := (Finset.mem_erase.mp hl).1
    exact S.forwardDistance_adjacent_split hne hli.symm (hAdj l hli hlj)
  have hRowI (f : Fin n → ℝ) :
      (∑ l ∈ Finset.univ.erase i, f l) = (∑ l ∈ e, f l) + f j :=
    (Finset.sum_erase_add _ _ he₁).symm
  have hRowJ (f : Fin n → ℝ) :
      (∑ l ∈ Finset.univ.erase j, f l) = (∑ l ∈ e, f l) + f i := by
    unfold e
    rw [Finset.erase_right_comm]
    exact (Finset.sum_erase_add _ _ he₂).symm
  have hI := F.chart_forward_radial_eq C i
  have hJ := F.chart_forward_radial_eq C j
  have hVI := F.chart_forward_torque_eq_zero C i
  have hVJ := F.chart_forward_torque_eq_zero C j
  rw [hRowI] at hI hVI
  rw [hRowJ,S.forwardDistance_flip hne] at hJ hVJ
  rw [(circlePower_flip (p := p) (x := d) hL).1] at hJ
  rw [(circlePower_flip (p := p) (x := d) hL).2] at hVJ
  change U i + S.mass j * circlePower p L d = _ at hI
  change U j + S.mass i * circlePower p L d = _ at hJ
  change V i + S.mass j * circleTorque p L d = 0 at hVI
  change V j + S.mass i * -circleTorque p L d = 0 at hVJ
  have hDelta : U j - U i = (S.mass j - S.mass i) * circlePower p L d := by
    linear_combination hJ - hI
  have hTangents (a b : Fin n) (s : ℝ)
      (ha : ∀ l ∈ e, S.forwardDistance a l ∈ Ioo 0 L)
      (hb : ∀ l ∈ e, S.forwardDistance b l ∈ Ioo 0 L)
      (hN : ∀ l ∈ e, S.forwardDistance a l ≠ S.forwardDistance b l)
      (hDiff : ∀ l ∈ e, S.forwardDistance b l - S.forwardDistance a l = s) :
      (-p * (Real.pi / L) ^ (p + 1) * s) * V a ≤ U b - U a := by
    have hTerm (l : Fin n) (hl : l ∈ e) (hN : S.forwardDistance a l ≠ S.forwardDistance b l)
        (ha : S.forwardDistance a l ∈ Ioo 0 L) (hb : S.forwardDistance b l ∈ Ioo 0 L) :
        (-p * (Real.pi / L) ^ (p + 1) * s) *
            (S.mass l * circleTorque p L (S.forwardDistance a l)) <
          S.mass l * circlePower p L (S.forwardDistance b l) -
            S.mass l * circlePower p L (S.forwardDistance a l) := by
      have h := circlePower_strict_tangent hp hL ha hb hN
      rw [hDiff l hl] at h
      have h' := mul_lt_mul_of_pos_left h (S.mass_pos l)
      nlinarith only [h']
    have h := Finset.sum_le_sum (fun l hl => (hTerm l hl (hN l hl) (ha l hl) (hb l hl)).le)
    simpa only [V,U,Finset.mul_sum,Finset.sum_sub_distrib] using h
  have hiArc (l : Fin n) (hl : l ∈ e) : S.forwardDistance i l ∈ Ioo 0 L :=
    ⟨S.forwardDistance_pos _ _,S.forwardDistance_lt_period (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm⟩
  have hjArc (l : Fin n) (hl : l ∈ e) : S.forwardDistance j l ∈ Ioo 0 L :=
    ⟨S.forwardDistance_pos _ _,S.forwardDistance_lt_period (Finset.mem_erase.mp hl).1.symm⟩
  have hD (l : Fin n) (hl : l ∈ e) : S.forwardDistance i l ≠ S.forwardDistance j l := by
    have hpos : 0 < d := hd.1
    linarith only [hSplit l hl,hpos]
  have hLow := hTangents i j (-d) hiArc hjArc hD (fun l hl => by linarith only [hSplit l hl])
  have hHigh := hTangents j i d hjArc hiArc (fun l hl => (hD l hl).symm)
    (fun l hl => by linarith only [hSplit l hl])
  have hCost : 0 < circlePower p L d := by
    unfold circlePower
    have hs := periodic_angle_sin_pos hL hd.1 hd.2
    exact div_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos hL) _) (Real.rpow_pos_of_pos hs _)
  have hEl := circlePower_elasticity_lt hp hL hd
  change c * circleTorque p L d < p * circlePower p L d at hEl
  have hCoeffI : c * V i = -S.mass j * (c * circleTorque p L d) := by
    linear_combination c * hVI
  have hCoeffJ : -c * V j = -S.mass i * (c * circleTorque p L d) := by
    linear_combination -c * hVJ
  have hA : c * V i ≤ U j - U i := by dsimp only [c]; nlinarith only [hLow]
  have hB : -c * V j ≤ U i - U j := by dsimp only [c]; nlinarith only [hHigh]
  rw [hCoeffI,hDelta] at hA
  rw [hCoeffJ,show U i - U j = -(U j - U i) by ring,hDelta] at hB
  have hi := S.mass_pos i
  have hj := S.mass_pos j
  have hM₁ := mul_lt_mul_of_pos_left hEl hi
  have hM₂ := mul_lt_mul_of_pos_left hEl hj
  constructor
  · apply (div_lt_iff₀ hj).mpr
    apply (mul_lt_mul_iff_right₀ hCost).mp
    nlinarith only [hA,hM₂]
  · apply (div_lt_iff₀ hi).mpr
    apply (mul_lt_mul_iff_right₀ hCost).mp
    nlinarith only [hB,hM₁]

end Configuration
end ACS12

end AdjacentRatios

section PressureRayPacking

namespace ACS12.Pressure

open Set CenteredCircle.AllN

theorem mass_add_bose {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    m + pressureBose m s = m / periodicDen m s := by
  unfold pressureBose
  field_simp [(periodicDen_pos hm hs).ne']
  unfold periodicDen
  ring_nf

private theorem mass_add_bose_mono {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    a + pressureBose a s ≤ b + pressureBose b s := by
  have hb := ha.trans_le hab
  rw [mass_add_bose ha hs,mass_add_bose hb hs]
  have h := strictMonoOn_expHeadFactor.monotoneOn (show s * a ∈ Ioi 0 from mul_pos hs ha)
    (show s * b ∈ Ioi 0 from mul_pos hs hb) (mul_le_mul_of_nonneg_left hab hs.le)
  apply (mul_le_mul_iff_right₀ hs).mp
  simpa only [expHeadFactor,periodicDen,← mul_div_assoc,neg_mul] using h

private theorem pressureBose_anti {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    pressureBose b s ≤ pressureBose a s := by
  have hb := ha.trans_le hab
  rw [pressureBose_eq ha hs,pressureBose_eq hb hs]
  have h := strictAntiOn_expTailFactor.antitoneOn (show s * a ∈ Ioi 0 from mul_pos hs ha)
    (show s * b ∈ Ioi 0 from mul_pos hs hb) (mul_le_mul_of_nonneg_left hab hs.le)
  apply (mul_le_mul_iff_right₀ hs).mp
  simpa only [scaledExpTail,expTailFactor,← mul_div_assoc] using h

private theorem exp_mul_mass_add_bose {s a b g : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hag : a ≤ g) (hbg : b ≤ g) :
    Real.exp (-s * g) * (b + pressureBose b s) ≤ pressureBose a s := by
  have hE (m : ℝ) (hm : 0 < m) :
      Real.exp (-s * m) * (m + pressureBose m s) = pressureBose m s := by
    rw [mass_add_bose hm hs]
    unfold pressureBose
    ring
  rcases le_total b a with h | h
  · calc
      _ ≤ Real.exp (-s * a) * (b + pressureBose b s) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hag (neg_nonpos.mpr hs.le)))
          (add_nonneg hb.le (pressureBose_pos hb hs).le)
      _ ≤ Real.exp (-s * a) * (a + pressureBose a s) :=
        mul_le_mul_of_nonneg_left (mass_add_bose_mono hs hb h) (Real.exp_pos _).le
      _ = _ := hE a ha
  · calc
      _ ≤ Real.exp (-s * b) * (b + pressureBose b s) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hbg (neg_nonpos.mpr hs.le)))
          (add_nonneg hb.le (pressureBose_pos hb hs).le)
      _ = pressureBose b s := hE b hb
      _ ≤ _ := pressureBose_anti hs ha h

theorem exists_cyclic_nearest {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (i : Fin n) :
    ∃ j, j ≠ i ∧ ∀ k, k ≠ i → d i j ≤ d i k := by
  have hOther : ∃ j : Fin n, j ≠ i := by
    by_contra! h
    have h₀ : (⟨0,by omega⟩ : Fin n) = i := h _
    have h₁ : (⟨1,by omega⟩ : Fin n) = i := h _
    exact Nat.zero_ne_one (congrArg Fin.val (h₀.trans h₁.symm))
  obtain ⟨j,hj⟩ := hOther
  have hW : (Finset.univ.erase i).Nonempty := ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
  obtain ⟨k,hk,hMin⟩ := (Finset.univ.erase i).exists_min_image (d i) hW
  exact ⟨k,(Finset.mem_erase.mp hk).1,fun j hj => hMin j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)⟩

private theorem weighted_ray_le_bose {n : ℕ} (hn : 2 ≤ n) {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (d : Fin n → Fin n → ℝ)
    (hSelf : ∀ i, d i i = L)
    (hCap : ∀ i j, i ≠ j → m i ≤ d i j ∧ m j ≤ d i j)
    (hSplit : ∀ i j, j ≠ i → (∀ k, k ≠ i → d i j ≤ d i k) →
      ∀ k, k ≠ j → d i k = d j k + d i j) (i : Fin n) :
    rayWeight L m (d i) s ≤ pressureBose (m i) s := by
  let R (j : Fin n) := rayWeight L m (d j) s / pressureBose (m j) s
  have hW : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i,Finset.mem_univ _⟩
  obtain ⟨k,_,hMax⟩ := Finset.univ.exists_max_image R hW
  have hR (j : Fin n) : rayWeight L m (d j) s ≤ R k * pressureBose (m j) s :=
    (div_le_iff₀ (pressureBose_pos (hm j) hs)).mp (hMax j (Finset.mem_univ _))
  by_contra! h
  have hMk : 1 < R k := ((one_lt_div (pressureBose_pos (hm i) hs)).mpr h).trans_le
    (hMax i (Finset.mem_univ _))
  obtain ⟨j,hj,hNear⟩ := exists_cyclic_nearest hn d k
  have hT := rayWeight_shift hL hs m (d j) (d k) j (hSelf j) rfl (hSplit k j hj hNear)
  obtain ⟨h₁,h₂⟩ := hCap k j hj.symm
  have hC := exp_mul_mass_add_bose hs (hm k) (hm j) h₁ h₂
  have hE : rayWeight L m (d k) s = R k * pressureBose (m k) s := by
    unfold R
    rw [div_mul_cancel₀ _ (pressureBose_pos (hm k) hs).ne']
  have hLt : rayWeight L m (d k) s < R k * pressureBose (m k) s := by
    rw [hT]
    calc
      _ ≤ Real.exp (-s * d k j) * (R k * pressureBose (m j) s + m j) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hR j) _) (Real.exp_pos _).le
      _ < Real.exp (-s * d k j) * (R k * (m j + pressureBose (m j) s)) := by
        apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
        nlinarith only [mul_lt_mul_of_pos_right hMk (hm j)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hC (zero_le_one.trans hMk.le)
        linarith only [h]
  exact hLt.ne hE

theorem cyclic_forward_split {n : ℕ} (S : AnchoredCircleSource (Fin n)) (i j : Fin n) (hj : j ≠ i)
    (hNear : ∀ k, k ≠ i → S.forwardDistance i j ≤ S.forwardDistance i k)
    (k : Fin n) (hk : k ≠ j) :
    S.forwardDistance i k = S.forwardDistance j k + S.forwardDistance i j := by
  by_cases hk' : k = i
  · subst k
    rw [S.forwardDistance_self,S.forwardDistance_flip hj.symm]
    ring
  · exact S.forwardDistance_adjacent_split hj.symm (Ne.symm hk')
      (lt_of_le_of_ne (hNear k hk') ((S.forwardDistance_injective i).ne hk.symm))

theorem cyclic_backward_split {n : ℕ} (S : AnchoredCircleSource (Fin n)) (i j : Fin n) (hj : j ≠ i)
    (hNear : ∀ k, k ≠ i → S.forwardDistance j i ≤ S.forwardDistance k i)
    (k : Fin n) (hk : k ≠ j) :
    S.forwardDistance k i = S.forwardDistance k j + S.forwardDistance j i := by
  by_cases hk' : k = i
  · subst k
    rw [S.forwardDistance_self,S.forwardDistance_flip hj]
    ring
  · have hJ := S.forwardDistance_flip hj.symm
    have hK := S.forwardDistance_flip (Ne.symm hk')
    have hLt := lt_of_le_of_ne (hNear k hk') ((S.backwardDistance_injective i).ne hk.symm)
    have h := S.forwardDistance_adjacent_split (Ne.symm hk') hj.symm (by linarith only [hLt,hJ,hK])
    linarith only [h,hJ,hK]

theorem weighted_rays_le_bose {n : ℕ} (hn : 2 ≤ n) (S : AnchoredCircleSource (Fin n))
    (hCap : S.HasCircularMassCaps) (i : Fin n) {s : ℝ} (hs : 0 < s) :
    leftRay S i s ≤ pressureBose (S.mass i) s ∧ rightRay S i s ≤ pressureBose (S.mass i) s := by
  exact ⟨weighted_ray_le_bose hn S.period_pos hs S.mass S.mass_pos
      (fun i j => S.forwardDistance j i) S.forwardDistance_self
      (fun i j h => (S.forwardDistance_caps hCap h.symm).symm) (cyclic_backward_split S) i,
    weighted_ray_le_bose hn S.period_pos hs S.mass S.mass_pos S.forwardDistance
      S.forwardDistance_self (fun _ _ => S.forwardDistance_caps hCap) (cyclic_forward_split S) i⟩

end ACS12.Pressure

end PressureRayPacking

section HighMaximumRadial

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure

private theorem high_boseRadial_integral {p L Q : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hQ : 0 < Q) :
    let f (s : ℝ) := GammaMeasure.imageDensity p L s * pressureBose Q s
    IntegrableOn f (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, f s) = Q * imageTail (imagePotential p L) Q Q := by
  let w := GammaMeasure.imageDensity p L
  let f (s : ℝ) := w s * pressureBose Q s
  have hM : Measurable f := (continuous_imageDensity hp hL).measurable.mul
    (by unfold pressureBose periodicDen; fun_prop)
  have hI : IntegrableOn f (Ioi 0) := by
    apply ((stressKernel_integrable_all hp hL hQ hQ).const_mul (Q ^ 2)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hw := imageDensity_pos hp hL hs₀
    have hD := periodicDen_pos hQ hs₀
    have hDen : periodicDen Q s ≤ s * Q := by
      unfold periodicDen
      linarith only [Real.add_one_le_exp (-s * Q)]
    rw [Real.norm_of_nonneg (show 0 ≤ f s from mul_nonneg hw.le (pressureBose_pos hQ hs₀).le)]
    have h := mul_le_mul_of_nonneg_left hDen (show 0 ≤ Q * w s * Real.exp (-s * Q) by positivity)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    convert h using 1 <;> dsimp only [f,pressureBose,w] <;> field_simp [hD.ne']
  let g (s : ℝ) := w s * (Real.exp (-s * Q) / periodicDen Q s)
  have hF (s : ℝ) : f s = Q * g s := by dsimp only [f,g,pressureBose]; ring
  have hg : IntegrableOn g (Ioi 0) := (hI.const_mul Q⁻¹).congr
    (Eventually.of_forall fun s => by
      change Q⁻¹ * f s = g s
      rw [hF,← mul_assoc,inv_mul_cancel₀ hQ.ne',one_mul])
  have hSum := hasSum_laplace_samples w (continuous_imageDensity hp hL).measurable
    (fun s hs => (imageDensity_pos hp hL hs).le) hQ hg
  have hG : imageTail (imagePotential p L) Q Q = ∫ s : ℝ in Ioi 0, g s := hSum.tsum_eq
  exact ⟨hI,by
    change (∫ s : ℝ in Ioi 0, f s) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hF s),integral_const_mul,hG]⟩

theorem high_original_maximum_radial_bound {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 2 ≤ p)
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (i : Fin n) (hMax : ∀ j, C.source.mass j ≤ C.source.mass i) :
    let S := C.source
    let Q := S.mass i
    let L := S.period
    F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2) + Q * imageSelf p L ≤
      2 * (Q * imagePotential p L Q) * powerTail 2 1 := by
  let S := C.source
  let Q := S.mass i
  let L := S.period
  let k := imagePotential p L
  let A := leftRay S i
  let B := rightRay S i
  let w := GammaMeasure.imageDensity p L
  let h (s : ℝ) := w s * pressureBose Q s
  have hp₀ := (by linarith only [hp] : 0 < p)
  have hL : 0 < L := S.period_pos
  have hQ : 0 < Q := S.mass_pos i
  obtain ⟨hAi,hA⟩ := ray_radial_integral hp₀ hL S.mass _ (fun j => S.forwardDistance_pos j i)
  obtain ⟨hBi,hB⟩ := ray_radial_integral hp₀ hL S.mass _ (S.forwardDistance_pos i)
  obtain ⟨hI,hE⟩ := high_boseRadial_integral hp₀ hL hQ
  change IntegrableOn h (Ioi 0) at hI
  change (∫ s : ℝ in Ioi 0, h s) = _ at hE
  have hXA : (∫ s : ℝ in Ioi 0, w s * A s) ≤ ∫ s : ℝ in Ioi 0, h s := by
    apply setIntegral_mono_on hAi hI measurableSet_Ioi
    intro s hs
    exact mul_le_mul_of_nonneg_left (maximum_rays_le hn S C.circular_caps i hMax hs).1
      (imageDensity_pos hp₀ hL hs).le
  have hXB : (∫ s : ℝ in Ioi 0, w s * B s) ≤ ∫ s : ℝ in Ioi 0, h s := by
    apply setIntegral_mono_on hBi hI measurableSet_Ioi
    intro s hs
    exact mul_le_mul_of_nonneg_left (maximum_rays_le hn S C.circular_caps i hMax hs).2
      (imageDensity_pos hp₀ hL hs).le
  have hRad := F.chart_radial_images C hp₀ i
  change S.forwardExterior k i + S.backwardExterior k i = _ at hRad
  change (∫ s : ℝ in Ioi 0, w s * A s) = S.backwardExterior k i at hA
  change (∫ s : ℝ in Ioi 0, w s * B s) = S.forwardExterior k i at hB
  have hBound : imageTail k Q Q ≤ k Q * powerTail 2 1 := by
    unfold imageTail powerTail
    rw [← tsum_mul_left]
    have hK : Summable (fun j : ℕ => k (Q + (j : ℝ) * Q)) := by
      have hS := hasSum_laplace_samples (t := Q) w (continuous_imageDensity hp₀ hL).measurable
        (fun s hs => (imageDensity_pos hp₀ hL hs).le) hQ
      have hI' : IntegrableOn (fun s => w s * (Real.exp (-s * Q) / (1 - Real.exp (-s * Q)))) (Ioi 0) :=
        (hI.const_mul Q⁻¹).congr (Eventually.of_forall fun s => by
          dsimp only [h,pressureBose,periodicDen]
          field_simp [hQ.ne'])
      exact (hS hI').summable
    apply hK.tsum_le_tsum _ ((powerTail_summable (by norm_num : (1 : ℝ) < 2) 1).mul_left (k Q))
    intro j
    have hT : Q ≤ Q + (j : ℝ) * Q := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hQ.le)
    have h := high_imagePotential_scaled_upper hp hL hQ hT
    have hDiv : Q / (Q + (j : ℝ) * Q) = ((1 : ℝ) + j)⁻¹ := by
      have hE : Q + (j : ℝ) * Q = Q * (1 + j) := by ring
      rw [hE,div_mul_eq_div_div,div_self hQ.ne',one_div]
    rw [hDiv,inv_pow] at h
    rw [← Real.rpow_natCast,← Real.rpow_neg (by positivity)] at h
    simpa only [k,Nat.cast_one,Nat.cast_ofNat,mul_comm] using h
  rw [hA,hE] at hXA
  rw [hB,hE] at hXB
  change _ ≤ 2 * (Q * k Q) * powerTail 2 1
  nlinarith only [hXA,hXB,hRad,mul_le_mul_of_nonneg_left hBound hQ.le]

end ACS12.Pressure

end HighMaximumRadial

section HighPressureRange

namespace ACS12.Pressure

open Set CenteredCircle.AllN
open GammaMeasure

theorem high_massPotential_le_unit {p L Q : ℝ} (hp : 2 ≤ p) (hL : 0 < L) (hQ : 1 ≤ Q) :
    Q * imagePotential p L Q ≤ imagePotential p L 1 := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hQ₀ := zero_lt_one.trans_le hQ
  have hK := imagePotential_pos hp₀ hL zero_lt_one
  have h := mul_le_mul_of_nonneg_left (high_imagePotential_scaled_upper hp hL zero_lt_one hQ) hQ₀.le
  have hE : Q * ((1 / Q) ^ 2 * imagePotential p L 1) = imagePotential p L 1 / Q := by field_simp [hQ₀.ne']
  rw [hE] at h
  exact h.trans (div_le_self hK.le hQ)

theorem high_inverseMinimum_square {p L a Q t x c : ℝ} (hp : 2 ≤ p) (hL : 0 < L)
    (ha : 0 < a) (hQ : 0 < Q) (ht : 0 < t) (hSmall : 2 * a < Q)
    (hC : Q * imagePotential p L Q < c)
    (hT : imagePotential p L t = c / (2 * a))
    (hX : c = x * (Q * imagePotential p L Q)) :
    (a / t) ^ 2 ≤ (a / Q) * x / 2 := by
  let k := imagePotential p L
  have hp₀ : 0 < p := by linarith only [hp]
  have hK := imagePotential_pos hp₀ hL hQ
  change k t = c / (2 * a) at hT
  change Q * k Q < c at hC
  change c = x * (Q * k Q) at hX
  change 0 < k Q at hK
  have hQT : k Q < k t := by
    rw [hT]
    apply (lt_div_iff₀ (mul_pos (by norm_num) ha)).mpr
    simpa only [mul_comm] using (mul_lt_mul_of_pos_right hSmall hK).trans hC
  have htQ : t ≤ Q := by
    by_contra! h
    exact (high_imagePotential_strictAnti hp hL hQ ht h).not_ge hQT.le
  have hS := high_imagePotential_scaled_upper hp hL ht htQ
  change k Q ≤ (t / Q) ^ 2 * k t at hS
  rw [hT,hX] at hS
  have hTermBound : 2 * a ≤ (t / Q) ^ 2 * (x * Q) := by
    apply (mul_le_mul_iff_right₀ hK).mp
    have h := (le_div_iff₀ (show 0 < 2 * a by positivity)).mp
      (show k Q ≤ ((t / Q) ^ 2 * (x * (Q * k Q))) / (2 * a) by
        simpa only [mul_div_assoc] using hS)
    nlinarith only [h]
  have hXQ : 2 * a * Q ≤ t ^ 2 * x := by
    have h := mul_le_mul_of_nonneg_right hTermBound hQ.le
    have hE : (t / Q) ^ 2 * (x * Q) * Q = t ^ 2 * x := by field_simp [hQ.ne']
    rwa [hE] at h
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos ht 2)).mpr
  have h := mul_le_mul_of_nonneg_left hXQ (show 0 ≤ a / (2 * Q) by positivity)
  convert h using 1 <;> field_simp [hQ.ne']

end ACS12.Pressure

end HighPressureRange

section PressureTestedImage

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure (imageDensity_pos continuous_imageDensity imageTailIntegrand imageTailIntegrand_integrable
  imageSlopeTail_integrable imagePotential imageSlope hasSum_laplace_samples imagePotential_samples_summable)

noncomputable def testedImage (p L : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, GammaMeasure.imageDensity p L s * T s * Real.exp (-s * t)

theorem testedImage_samples {p L a t : ℝ} (hp : 0 < p) (hL : 0 < L) (_ha : 0 ≤ a) (ht : 0 < t)
    {T : ℝ → ℝ} (hM : Measurable T) (hT : ∀ s > 0, 0 ≤ T s ∧ T s ≤ a * s + 1) :
    let f (s : ℝ) := GammaMeasure.imageDensity p L s * T s * (Real.exp (-s * t) / periodicDen L s)
    IntegrableOn f (Ioi 0) ∧ HasSum (fun j : ℕ => testedImage p L T (t + (j : ℝ) * L))
      (∫ s : ℝ in Ioi 0, f s) := by
  let w := GammaMeasure.imageDensity p L
  let f (s : ℝ) := w s * T s * (Real.exp (-s * t) / periodicDen L s)
  have hg : Measurable (fun s => w s * T s) := (continuous_imageDensity hp hL).measurable.mul hM
  have hI : IntegrableOn f (Ioi 0) := by
    have hDom := ((imageSlopeTail_integrable hp hL ht).const_mul a).add (imageTailIntegrand_integrable hp hL ht)
    have hMf : Measurable f := by
      unfold f periodicDen
      exact hg.mul (by fun_prop)
    apply hDom.mono' hMf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨hP,hB⟩ := hT s hs
    have hw := (imageDensity_pos hp hL hs).le
    have hD := (div_pos (Real.exp_pos (-s * t)) (periodicDen_pos hL hs)).le
    have hF : 0 ≤ f s := mul_nonneg (mul_nonneg hw hP) hD
    rw [Real.norm_of_nonneg hF]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hw) hD
    dsimp only [f,w,periodicDen,imageTailIntegrand] at h ⊢
    simp only [Pi.add_apply,imageTailIntegrand]
    linarith only [h]
  exact ⟨hI,hasSum_laplace_samples _ hg (fun s hs => mul_nonneg (imageDensity_pos hp hL hs).le (hT s hs).1) hL hI⟩

theorem testedRay_integral {n : ℕ} {p L a : ℝ} (hp : 0 < p) (hL : 0 < L) (ha : 0 ≤ a)
    (m d : Fin n → ℝ) (hd : ∀ j, 0 < d j) (I : Finset (Fin n))
    {T : ℝ → ℝ} (hM : Measurable T) (hT : ∀ s > 0, 0 ≤ T s ∧ T s ≤ a * s + 1) :
    let f (s : ℝ) := GammaMeasure.imageDensity p L s * T s *
      (∑ j ∈ I, m j * (Real.exp (-s * d j) / periodicDen L s))
    IntegrableOn f (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, f s) =
      ∑ j ∈ I, m j * imageTail (testedImage p L T) L (d j) := by
  let v (j : Fin n) (s : ℝ) := GammaMeasure.imageDensity p L s * T s * (Real.exp (-s * d j) / periodicDen L s)
  have hV (j : Fin n) := testedImage_samples hp hL ha (hd j) hM hT
  have hE (s : ℝ) : GammaMeasure.imageDensity p L s * T s *
      (∑ j ∈ I, m j * (Real.exp (-s * d j) / periodicDen L s)) = ∑ j ∈ I, m j * v j s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by dsimp only [v]; ring)
  have hVI (j : Fin n) : IntegrableOn (fun s => m j * v j s) (Ioi 0) := (hV j).1.const_mul _
  refine ⟨(integrable_finsetSum I (fun j _ => hVI j)).congr (Eventually.of_forall fun s => (hE s).symm),?_⟩
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hE s),integral_finsetSum _ (fun j _ => hVI j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  exact congrArg (m j * ·) (hV j).2.tsum_eq.symm

end ACS12.Pressure

end PressureTestedImage

section FloorTransfer

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaMeasure
open GammaDeficit (lineDensity)

private theorem floorMinimumTest_integrable {d : ℝ → ℝ} {a r g Z : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hg : r ≤ g)
    (hd : ∀ s > 0, 0 ≤ d s) (hM : Measurable d)
    (hI : IntegrableOn d (Ioi 0)) (hS : IntegrableOn (fun s => d s * s) (Ioi 0)) :
    IntegrableOn (fun s => d s * (minimumAtomTest a r g s - Z)) (Ioi 0) := by
  have hF : Measurable (minimumAtomTest a r g) := by
    unfold minimumAtomTest oppositeRayBose pressureBose periodicDen
    fun_prop
  apply ((hS.const_mul a).add (hI.const_mul (1 + |Z|))).mono'
    (hM.mul (hF.sub_const Z)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  obtain ⟨hF₀,hF₁⟩ := minimumAtomTest_bounds ha hr hg hs
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (hd s hs)]
  have hAbs : |minimumAtomTest a r g s - Z| ≤ a * s + 1 + |Z| := by
    have h := abs_add_le (minimumAtomTest a r g s) (-Z)
    rw [abs_neg,abs_of_nonneg hF₀,← sub_eq_add_neg] at h
    exact h.trans (add_le_add_left hF₁ _)
  have h := mul_le_mul_of_nonneg_left hAbs (hd s hs)
  simp only [Pi.add_apply]
  linarith only [h]

theorem floorMinimumAtom_actual_le {p h L a r g t t₀ Z : ℝ}
    (hp₀ : 0 < p) (hh : 0 < h) (hL : 0 < L) (ha : 0 ≤ a) (hr : 0 < r) (hg : r ≤ g)
    (hOrder : AntitoneOn (fun s => imageDensity p L s / lineDensity h s) (Ioi 0))
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hZ : 1 ≤ Z)
    (hRef : (∫ s : ℝ in Ioi 0, lineDensity h s * Real.exp (-s * t₀) * (minimumAtomTest a r g s - Z)) ≤ 0) :
    (∫ s : ℝ in Ioi 0, imageDensity p L s * Real.exp (-s * t) * minimumAtomTest a r g s) ≤
      Z * imagePotential p L t := by
  let b (s : ℝ) := imageDensity p L s * Real.exp (-s * t)
  let c (s : ℝ) := lineDensity h s * Real.exp (-s * t₀)
  let W (s : ℝ) := c s * s
  let Q (s : ℝ) := (minimumAtomTest a r g s - Z) / s
  let R (s : ℝ) := (imageDensity p L s / lineDensity h s) * Real.exp (-s * (t - t₀))
  have ht' := ht₀.trans_le ht
  have hMb : Measurable b := (continuous_imageDensity hp₀ hL).measurable.mul (by fun_prop)
  have hMc : Measurable c := by unfold c lineDensity; fun_prop
  have hPb (s : ℝ) (hs : 0 < s) : 0 < b s := mul_pos (imageDensity_pos hp₀ hL hs) (Real.exp_pos _)
  have hPc (s : ℝ) (hs : 0 < s) : 0 < c s := mul_pos (lineDensity_pos hh hs) (Real.exp_pos _)
  have hbI : IntegrableOn b (Ioi 0) := imagePotential_integrable hp₀ hL ht'
  have hcI : IntegrableOn c (Ioi 0) := by
    simpa only [c,mul_one] using GammaDeficit.lineDensity_exp_integrable hh ht₀
  have hBI : IntegrableOn (fun s => b s * s) (Ioi 0) := by
    simpa only [b,mul_right_comm] using imageSlope_integrable hp₀ hL ht'
  have hWI : IntegrableOn W (Ioi 0) := by simpa only [W,c,pow_one,mul_right_comm] using (lineDensity_moment hh ht₀ 1).1
  have hTb := floorMinimumTest_integrable (Z := Z) ha hr hg (fun s hs => (hPb s hs).le) hMb hbI hBI
  have hTc := floorMinimumTest_integrable (Z := Z) ha hr hg (fun s hs => (hPc s hs).le) hMc hcI hWI
  have hWR (s : ℝ) (hs : 0 < s) : W s * R s = b s * s := by
    have hExp : Real.exp (-s * t₀) * Real.exp (-s * (t - t₀)) = Real.exp (-s * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hρ : lineDensity h s * (imageDensity p L s / lineDensity h s) = imageDensity p L s := by
      field_simp [(lineDensity_pos hh hs).ne']
    calc
      _ = (lineDensity h s * (imageDensity p L s / lineDensity h s)) * s *
        (Real.exp (-s * t₀) * Real.exp (-s * (t - t₀))) := by unfold W R c; ring
      _ = _ := by rw [hρ,hExp]; unfold b; ring
  have hWQ (s : ℝ) (hs : 0 < s) : W s * Q s = c s * (minimumAtomTest a r g s - Z) := by
    unfold W Q
    field_simp [hs.ne']
  have hProd (s : ℝ) (hs : 0 < s) : W s * Q s * R s = b s * (minimumAtomTest a r g s - Z) := by
    rw [mul_right_comm,hWR s hs]
    unfold Q
    field_simp [hs.ne']
  have hQ : IntegrableOn (fun s => W s * Q s) (Ioi 0) := hTc.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hWQ s hs).symm)
  have hR : IntegrableOn (fun s => W s * R s) (Ioi 0) := hBI.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hWR s hs).symm)
  have hP : IntegrableOn (fun s => W s * Q s * R s) (Ioi 0) := hTb.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hProd s hs).symm)
  have hRatio : AntitoneOn R (Ioi 0) := by
    intro x hx y hy hxy
    have hE := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hxy)] :
      -y * (t - t₀) ≤ -x * (t - t₀))
    exact mul_le_mul (hOrder hx hy hxy) hE
      (Real.exp_pos _).le (div_pos (imageDensity_pos hp₀ hL hx) (lineDensity_pos hh hx)).le
  have hRef' : (∫ s : ℝ in Ioi 0, W s * Q s) ≤ 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hWQ s (mem_Ioi.mp hs))]
    exact hRef
  have h := integral_antitone_product_nonpos hWI hQ hR hP
    (fun s hs => mul_pos (hPc s hs) hs)
    (fun s hs => mul_nonneg (div_pos (imageDensity_pos hp₀ hL hs) (lineDensity_pos hh hs)).le (Real.exp_pos _).le)
    (minimumAtomTest_div_mono hr hg hZ) hRatio hRef'
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hProd s (mem_Ioi.mp hs))] at h
  have hI : IntegrableOn (fun s => b s * minimumAtomTest a r g s) (Ioi 0) :=
    (hTb.add (hbI.const_mul Z)).congr (Eventually.of_forall fun s => by simp only [Pi.add_apply]; ring)
  have hE : (∫ s : ℝ in Ioi 0, b s * (minimumAtomTest a r g s - Z)) =
      (∫ s : ℝ in Ioi 0, b s * minimumAtomTest a r g s) - Z * imagePotential p L t := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => b s * minimumAtomTest a r g s - Z * b s)
      (fun s _ => by ring),integral_sub hI (hbI.const_mul Z),integral_const_mul]
    rfl
  rwa [hE,sub_nonpos] at h

end ACS12.Pressure

end FloorTransfer

section FloorMinimum

namespace ACS12.Pressure

open Set MeasureTheory CenteredCircle.AllN
open GammaMeasure

private theorem floor_testedSelf_le {p h L a t : ℝ} (hp : 1 ≤ p)
    (hShape : (p ≤ 2 ∧ h = 2) ∨ (2 ≤ p ∧ h = p))
    (hL : 0 < L) (ha : 0 < a) (ht : 0 < t) (hat : h * a ≤ t) :
    testedImage p L (minimumAtomTest a a a) t ≤ 2 * imagePotential p L t := by
  have hp₀ := zero_lt_one.trans_le hp
  let W (s : ℝ) := imageDensity p L s * Real.exp (-s * t)
  have hK : IntegrableOn W (Ioi 0) := imagePotential_integrable hp₀ hL ht
  have hU : IntegrableOn (fun s => W s * s) (Ioi 0) := by
    simpa only [W,mul_right_comm] using imageSlope_integrable hp₀ hL ht
  have hM : Measurable (minimumAtomTest a a a) := by
    unfold minimumAtomTest oppositeRayBose pressureBose periodicDen
    fun_prop
  have hMajor : ∀ s ∈ Ioi (0 : ℝ),
      W s * minimumAtomTest a a a s ≤ W s + a * (W s * s) := by
    intro s hs
    have hs' : 0 < s := hs
    have hW : 0 ≤ W s := mul_nonneg (imageDensity_pos hp₀ hL hs').le (Real.exp_pos _).le
    calc
      _ ≤ W s * (a * s + 1) :=
        mul_le_mul_of_nonneg_left (minimumAtomTest_bounds ha.le ha le_rfl hs').2 hW
      _ = _ := by ring
  have hI : IntegrableOn (fun s => W s * minimumAtomTest a a a s) (Ioi 0) := by
    apply (hK.add (hU.const_mul a)).mono'
      (((continuous_imageDensity hp₀ hL).measurable.mul (by fun_prop :
        Measurable fun s : ℝ => Real.exp (-s * t))).mul hM).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [Pi.mul_apply, Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (imageDensity_pos hp₀ hL hs').le (Real.exp_pos _).le)
      (minimumAtomTest_bounds ha.le ha le_rfl hs').1)]
    exact hMajor s hs
  have hBound := setIntegral_mono_on hI (hK.add (hU.const_mul a)) measurableSet_Ioi hMajor
  simp only [Pi.add_apply] at hBound
  rw [integral_add hK (hU.const_mul a), integral_const_mul] at hBound
  have h1 : (∫ s : ℝ in Ioi 0, W s * s) = imageSlope p L t := by
    unfold W imageSlope
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by ring
  rw [h1] at hBound
  have hEl : t * imageSlope p L t ≤ h * imagePotential p L t := by
    rcases hShape with ⟨hp₂, rfl⟩ | ⟨hp₂, rfl⟩
    · exact imageSlope_mul_le_double hp₀ hp₂ hL ht
    · simpa only [sourceLaplaceMoment, Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one,
        imagePotential, imageSlope] using (sourceLaplaceMoment_bounds hp₂ hL ht 0).2
  have hA : a * imageSlope p L t ≤ imagePotential p L t := by
    apply (mul_le_mul_iff_left₀ ht).mp
    have hAH := mul_le_mul_of_nonneg_right hat (imagePotential_pos hp₀ hL ht).le
    nlinarith only [mul_le_mul_of_nonneg_left hEl ha.le,hAH]
  have hEq : testedImage p L (minimumAtomTest a a a) t =
      ∫ s : ℝ in Ioi 0, W s * minimumAtomTest a a a s := by
    unfold testedImage W
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by ring
  rw [hEq]
  change _ ≤ imagePotential p L t + a * imageSlope p L t at hBound
  linarith only [hBound,hA]
theorem floor_minimumRay_pressure_le {n : ℕ} {p h L t C : ℝ}
    (hp : 1 ≤ p) (hShape : (p ≤ 2 ∧ h = 2) ∨ (2 ≤ p ∧ h = p))
    (hL : 0 < L) (ht : 0 < t)
    (m d e : Fin n → ℝ) (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    {i j : Fin n} (hj : j ≠ i) (hdL : d i = L) (hMin : ∀ k, m i ≤ m k)
    (hPeriod : h * m i ≤ L) (hGap : m j ≤ e j)
    (hR : nonselfRayRow L m d i (imagePotential p L) ≤ C / 2)
    (hScale : imagePotential p L t = C / (2 * m i))
    (hT : nonselfRayRow L m d i (imageSlope p L) = nonselfRayRow L m e i (imageSlope p L))
    (hRay : ∀ s > 0, rayWeight L m e s ≤ pressureBose (m i) s ∧
      rayWeight L m e s ≤ oppositeRayBose (m j) (e j) s) :
    t * (m j / m i) ^ (1 / (h + 1)) ≤ e j ∧
    (∫ s : ℝ in Ioi 0, pressureWeight p L s * ((rayWeight L m e s + m i) * rayWeight L m d s)) ≤
      C / 2 * max 1 (highMinimumNeighborBound h (m i) (m j) (e j) t) + m i * imageSelf p L := by
  let a := m i
  let r := m j
  let g := e j
  let Z := max 1 (highMinimumNeighborBound h a r g t)
  let T := minimumAtomTest a r g
  let Ts := minimumAtomTest a a a
  let K := imagePotential p L
  let w := GammaMeasure.imageDensity p L
  let X := rayWeight L m d
  let Y := rayWeight L m e
  let I := Finset.univ.erase i
  let J : Finset (Fin n) := {i}
  let Xn (s : ℝ) := ∑ k ∈ I, m k * (Real.exp (-s * d k) / periodicDen L s)
  let Xs (s : ℝ) := ∑ k ∈ J, m k * (Real.exp (-s * d k) / periodicDen L s)
  have hp₀ := (by linarith only [hp] : 0 < p)
  have ha : 0 < a := hm i
  have hr : 0 < r := hm j
  have hC : 0 ≤ C := by
    have hK := GammaMeasure.imagePotential_pos hp₀ hL ht
    rw [hScale] at hK
    exact ((div_pos_iff_of_pos_right (by positivity : 0 < 2 * m i)).mp hK).le
  have hZ : 1 ≤ Z := le_max_left _ _
  have hR' : nonselfRayRow L m d i K ≤ m i * imagePotential p L t := by
    rw [hScale]
    convert hR using 1
    field_simp [(hm i).ne']
  have hh : 0 < h := by rcases hShape with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> linarith
  have hOrder : AntitoneOn (fun s => imageDensity p L s / GammaDeficit.lineDensity h s) (Ioi 0) := by
    rcases hShape with ⟨hp₂, rfl⟩ | ⟨hp₂, rfl⟩
    · have hρ (s : ℝ) : GammaDeficit.lineDensity 2 s = s := by
        unfold GammaDeficit.lineDensity
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
          show Real.Gamma (2 : ℝ) = 1 by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
              Real.Gamma_one, one_mul], div_one]
      simpa only [hρ] using imageDensity_div_antitone hp₀ hp₂ hL
    · exact imageDensity_div_lineDensity_antitone hp₂ hL
  have hPair : (∀ l, l ≠ i → t ≤ d l) ∧ t * (m j / m i) ^ (1 / (h + 1)) ≤ e j := by
    rcases hShape with ⟨hp₂, rfl⟩ | ⟨hp₂, rfl⟩
    · norm_num
      exact minimumTorque_gap_lower hp hp₂ hL ht m d e hm hd he hj hMin hR' hT
    · exact high_minimumTorque_gap_lower hp₂ hL ht m d e hm hd he hj hMin hR' hT
  obtain ⟨hD, hU⟩ := hPair
  refine ⟨hU, ?_⟩
  have hRef := high_minimumAtom_reference_le hh ha.le hr hGap ht
  have hMT : Measurable T := by unfold T minimumAtomTest oppositeRayBose pressureBose periodicDen; fun_prop
  have hMS : Measurable Ts := by unfold Ts minimumAtomTest oppositeRayBose pressureBose periodicDen; fun_prop
  have hTB (s : ℝ) (hs : 0 < s) : 0 ≤ T s ∧ T s ≤ a * s + 1 :=
    minimumAtomTest_bounds ha.le hr hGap hs
  have hSB (s : ℝ) (hs : 0 < s) : 0 ≤ Ts s ∧ Ts s ≤ a * s + 1 :=
    minimumAtomTest_bounds ha.le ha le_rfl hs
  obtain ⟨hIN,hNE⟩ := testedRay_integral hp₀ hL ha.le m d hd I hMT hTB
  obtain ⟨hIS,hSE⟩ := testedRay_integral hp₀ hL ha.le m d hd J hMS hSB
  change IntegrableOn (fun s => w s * T s * Xn s) (Ioi 0) at hIN
  change IntegrableOn (fun s => w s * Ts s * Xs s) (Ioi 0) at hIS
  change (∫ s : ℝ in Ioi 0, w s * T s * Xn s) = _ at hNE
  change (∫ s : ℝ in Ioi 0, w s * Ts s * Xs s) = _ at hSE
  have hN : (∫ s : ℝ in Ioi 0, w s * T s * Xn s) ≤ Z * nonselfRayRow L m d i K := by
    rw [hNE,nonselfRayRow,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [mul_left_comm Z]
    apply mul_le_mul_of_nonneg_left _ (hm k).le
    have hdk : t ≤ d k := hD k (Finset.mem_erase.mp hk).1
    unfold imageTail
    rw [← tsum_mul_left]
    apply (testedImage_samples hp₀ hL ha.le (hd k) hMT hTB).2.summable.tsum_le_tsum
      _ ((imagePotential_samples_summable hp₀ hL (hd k)).mul_left Z)
    intro l
    have hx := hdk.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg l) hL.le))
    have h := floorMinimumAtom_actual_le hp₀ hh hL ha.le hr hGap hOrder ht hx hZ hRef
    simpa only [testedImage,mul_right_comm] using h
  have hS : (∫ s : ℝ in Ioi 0, w s * Ts s * Xs s) ≤ a * imageSelf p L := by
    rw [hSE,Finset.sum_singleton,hdL,imageSelf_eq_tail]
    have hSelf : imageTail (testedImage p L Ts) L L ≤ 2 * imageTail K L L := by
      unfold imageTail
      rw [← tsum_mul_left]
      apply (testedImage_samples hp₀ hL ha.le hL hMS hSB).2.summable.tsum_le_tsum
        _ ((imagePotential_samples_summable hp₀ hL hL).mul_left 2)
      intro l
      have hx : L ≤ L + (l : ℝ) * L := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg l) hL.le)
      exact floor_testedSelf_le hp hShape hL ha (hL.trans_le hx) (hPeriod.trans hx)
    have h := mul_le_mul_of_nonneg_left hSelf ha.le
    linarith only [h]
  have hF (s : ℝ) : X s = Xn s + Xs s := by
    unfold X rayWeight Xn Xs I J
    rw [Finset.sum_singleton]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hP (s : ℝ) (hs : 0 < s) :
      pressureWeight p L s * ((Y s + a) * X s) ≤ w s * T s * Xn s + w s * Ts s * Xs s := by
    obtain ⟨hY,hY'⟩ := hRay s hs
    have hPos (k : Fin n) : 0 ≤ m k * (Real.exp (-s * d k) / periodicDen L s) :=
      mul_nonneg (hm k).le (div_nonneg (Real.exp_pos _).le (periodicDen_pos hL hs).le)
    have hXn : 0 ≤ Xn s := Finset.sum_nonneg fun k _ => hPos k
    have hXs : 0 ≤ Xs s := Finset.sum_nonneg fun k _ => hPos k
    have hS : oppositeRayBose a a s = pressureBose a s := by
      simp only [oppositeRayBose,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul]
    have h1 : s * (Y s + a) ≤ T s := by
      unfold T minimumAtomTest
      exact mul_le_mul_of_nonneg_left (by linarith only [hY']) hs.le
    have h2 : s * (Y s + a) ≤ Ts s := by
      unfold Ts minimumAtomTest
      rw [hS]
      exact mul_le_mul_of_nonneg_left (by linarith only [hY]) hs.le
    have hW := (imageDensity_pos hp₀ hL hs).le
    have hn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hXn) hW
    have hs' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hXs) hW
    rw [hF]
    dsimp only [pressureWeight,w] at hn hs' ⊢
    linarith only [hn,hs']
  have hAI := ray_integrable hp₀ hL m d hd
  have hAB := rays_product_integrable_all hp₀ hL m e d he hd
  have hPressure : IntegrableOn (fun s => pressureWeight p L s * ((Y s + a) * X s)) (Ioi 0) :=
    (hAB.add (hAI.const_mul a)).congr (Filter.Eventually.of_forall fun s => by
      simp only [Pi.add_apply,X,Y]
      ring)
  have hI : IntegrableOn (fun s => w s * T s * Xn s + w s * Ts s * Xs s) (Ioi 0) := hIN.add hIS
  have h := setIntegral_mono_on hPressure hI measurableSet_Ioi (fun s hs => hP s hs)
  rw [integral_add hIN hIS] at h
  have hRZ := mul_le_mul_of_nonneg_left hR (zero_le_one.trans hZ)
  have hP' := h.trans (add_le_add hN hS)
  linarith only [hP',hRZ]

end ACS12.Pressure

end FloorMinimum

section FloorPhysicalMinimum

namespace ACS12.Pressure

open Set MeasureTheory CenteredCircle.AllN
open GammaMeasure
private theorem floor_opposite_ray_bound {r g s Y : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : Y ≤ pressureBose r s) :
    Real.exp (-s * g) * (Y + r) ≤ oppositeRayBose r g s := by
  have hE : Real.exp (-s * g) * (pressureBose r s + r) = oppositeRayBose r g s := by
    rw [add_comm (pressureBose r s),mass_add_bose hr hs]
    unfold oppositeRayBose pressureBose
    have hExp : Real.exp (-(g - r) * s) * Real.exp (-s * r) = Real.exp (-s * g) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = r * Real.exp (-s * g) / periodicDen r s := by ring
      _ = _ := by rw [← hExp]; ring
  exact (mul_le_mul_of_nonneg_left (add_le_add_left h r) (Real.exp_pos _).le).trans_eq hE

theorem floor_original_minimum_pressure_le {n : ℕ} {p h t : ℝ} (hn : 3 ≤ n) (hp : 1 ≤ p)
    (hShape : (p ≤ 2 ∧ h = 2) ∨ (2 ≤ p ∧ h = p))
    (F : Configuration n p) (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi))
    (i : Fin n) (hMin : ∀ j, C.source.mass i ≤ C.source.mass j)
    (hPeriod : h * C.source.mass i ≤ C.source.period) (ht : 0 < t)
    (hT : imagePotential p C.source.period t =
      (F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2)) / (2 * C.source.mass i)) :
    let S := C.source
    let c := F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2)
    ∃ r g : ℝ, S.mass i ≤ r ∧ r / S.mass i ≤ p + 1 ∧ r ≤ g ∧
      t * (r / S.mass i) ^ (1 / (h + 1)) ≤ g ∧
      pressureAt p S i ≤ c / 2 * max 1 (highMinimumNeighborBound h (S.mass i) r g t)
        + S.mass i * imageSelf p S.period := by
  let S := C.source
  let L := S.period
  let c := F.chartRadialScale C * (2 * F.coefficient * F.radius ^ 2)
  let d := S.forwardDistance i
  let e (j : Fin n) := S.forwardDistance j i
  let k := imagePotential p L
  let U := imageSlope p L
  let a := S.mass i
  have hn₂ : 2 ≤ n := by omega
  have hp₀ : 0 < p := by linarith only [hp]
  have hL := S.period_pos
  have ha := S.mass_pos i
  have hd := S.forwardDistance_pos i
  have he (j : Fin n) : 0 < e j := S.forwardDistance_pos j i
  obtain ⟨hR,hU⟩ := original_nonself_rows hp₀ F C i
  change nonselfRayRow L S.mass d i k + nonselfRayRow L S.mass e i k = c at hR
  change nonselfRayRow L S.mass d i U = nonselfRayRow L S.mass e i U at hU
  obtain ⟨j,hj,hjMin⟩ := exists_cyclic_nearest hn₂ S.forwardDistance i
  obtain ⟨l,hl,hlMin⟩ := exists_cyclic_nearest hn₂ (fun i j => S.forwardDistance j i) i
  have hRatF := (F.adjacent_mass_ratios_lt (by omega) hp₀ C hj.symm (fun k hki hkj =>
    lt_of_le_of_ne (hjMin k hki) ((S.forwardDistance_injective i).ne hkj.symm))).2
  have hRatB := (F.adjacent_mass_ratios_lt (by omega) hp₀ C hl (fun k hkl hki => by
    have hSplit := cyclic_backward_split S i l hl hlMin k hkl
    have hLk := S.forwardDistance_lt_period hki
    have hFlip := S.forwardDistance_flip hkl
    linarith only [hSplit,hLk,hFlip])).1
  have hCapsF (s : ℝ) (hs : 0 < s) :
      rightRay S i s ≤ pressureBose a s ∧ rightRay S i s ≤ oppositeRayBose (S.mass j) (d j) s := by
    have hSh := rayWeight_shift hL hs S.mass (S.forwardDistance j) d j (S.forwardDistance_self j) rfl
      (cyclic_forward_split S i j hj hjMin)
    exact ⟨(weighted_rays_le_bose hn₂ S C.circular_caps i hs).2,by
      change rayWeight L S.mass d s ≤ _
      rw [hSh]
      exact floor_opposite_ray_bound (S.mass_pos j) hs (weighted_rays_le_bose hn₂ S C.circular_caps j hs).2⟩
  have hCapsB (s : ℝ) (hs : 0 < s) :
      leftRay S i s ≤ pressureBose a s ∧ leftRay S i s ≤ oppositeRayBose (S.mass l) (e l) s := by
    have hSh := rayWeight_shift hL hs S.mass (fun k => S.forwardDistance k l) e l
      (S.forwardDistance_self l) rfl (cyclic_backward_split S i l hl hlMin)
    exact ⟨(weighted_rays_le_bose hn₂ S C.circular_caps i hs).1,by
      change rayWeight L S.mass e s ≤ _
      rw [hSh]
      exact floor_opposite_ray_bound (S.mass_pos l) hs (weighted_rays_le_bose hn₂ S C.circular_caps l hs).1⟩
  rcases le_or_gt (nonselfRayRow L S.mass d i k) (c / 2) with h | h
  · have hGap := (S.forwardDistance_caps C.circular_caps hl).1
    obtain ⟨hSeparationBound, hBound⟩ := floor_minimumRay_pressure_le hp hShape hL ht S.mass d e S.mass_pos hd he hl
      (S.forwardDistance_self i) hMin hPeriod hGap h hT hU hCapsB
    exact ⟨S.mass l, e l, hMin l, hRatB.le, hGap, hSeparationBound, hBound⟩
  · have hGap := (S.forwardDistance_caps C.circular_caps hj.symm).2
    obtain ⟨hSeparationBound, hBound⟩ := floor_minimumRay_pressure_le hp hShape hL ht S.mass e d S.mass_pos he hd hj
      (S.forwardDistance_self i) hMin hPeriod hGap (by linarith only [hR,h]) hT hU.symm hCapsF
    refine ⟨S.mass j, d j, hMin j, hRatF.le, hGap, hSeparationBound, ?_⟩
    change pressureAt p C.source i ≤ _
    rw [pressureThroughSite_all hp₀ F C i]
    unfold pressureBefore
    convert hBound using 1
    congr 1
    funext s
    dsimp only [leftRay,rightRay,S,d,e,L]
    ring

end ACS12.Pressure

end FloorPhysicalMinimum
