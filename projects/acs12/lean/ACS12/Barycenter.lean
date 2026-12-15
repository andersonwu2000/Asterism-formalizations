import ACS12.Flow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum

/-! The barycenter inequality and comparison across a cut. -/

section QuarticCurrentBarycenter

namespace ACS12.HighCurrent

open Finset

private theorem barycenter_support {x b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    (x + b ^ 2) ^ 2 / b + (3 * b ^ 4 + 2 * x * b ^ 2 - x ^ 2) / (2 * b ^ 3) *
      (z ^ 2 - b ^ 2) ≤ (x + z ^ 2) ^ 2 / z := by
  have hDen : 0 < 2 * z * b ^ 3 := by positivity
  apply (mul_le_mul_iff_left₀ hDen).mp
  have hEq :
      ((x + z ^ 2) ^ 2 / z -
        ((x + b ^ 2) ^ 2 / b + (3 * b ^ 4 + 2 * x * b ^ 2 - x ^ 2) / (2 * b ^ 3) *
         (z ^ 2 - b ^ 2))) * (2 * z * b ^ 3) =
      (z - b) ^ 2 * (z * (b ^ 2 - x) ^ 2 + 2 * b ^ 3 * z ^ 2 + 2 * b * x ^ 2) := by
    field_simp [hb.ne', hz.ne']
    ring
  have h₀ : 0 ≤ (z - b) ^ 2 * (z * (b ^ 2 - x) ^ 2 + 2 * b ^ 3 * z ^ 2 + 2 * b * x ^ 2) := by
    positivity
  rw [← hEq, sub_mul, sub_nonneg] at h₀
  exact h₀

/-- Jensen's inequality in the quartic measure weighted by the squared current mark.
The tangent formula treats zero marks by multiplication by their zero weight. -/
theorem quarticCurrent_barycenter {ι : Type*} (s : Finset ι)
    (ν z : ι → ℝ) {x H J : ℝ}
    (hx : 0 ≤ x) (hH : 0 < H)
    (hν : ∀ j ∈ s, 0 ≤ ν j) (hz : ∀ j ∈ s, 0 ≤ z j)
    (hMoment : (∑ j ∈ s, ν j * ((x + z j ^ 2) ^ 2 - x ^ 2)) = H)
    (hJ : (∑ j ∈ s, ν j * (x + z j ^ 2) ^ 2 * z j) ≤ J) :
    ∃ β : ℝ, x < β ∧
      (∑ j ∈ s, ν j * z j ^ 2) * (β + x) = H ∧
      (∑ j ∈ s, ν j * z j ^ 2) ≤ β * (∑ j ∈ s, ν j * z j ^ 2 / (x + z j ^ 2)) ∧
      (∑ j ∈ s, ν j * z j ^ 2) * β ^ 2 / Real.sqrt (β - x) ≤ J := by
  let σ (j : ι) := ν j * z j ^ 2
  let D := ∑ j ∈ s, σ j
  have hσ (j : ι) (hj : j ∈ s) : 0 ≤ σ j := mul_nonneg (hν j hj) (sq_nonneg _)
  have hD : 0 < D := by
    by_contra! hBad
    have hZero : D = 0 := le_antisymm hBad (sum_nonneg hσ)
    have h := (sum_eq_zero_iff_of_nonneg hσ).mp hZero
    have hTerm (j : ι) (hj : j ∈ s) :
        ν j * ((x + z j ^ 2) ^ 2 - x ^ 2) = 0 := by
      rw [show ν j * ((x + z j ^ 2) ^ 2 - x ^ 2) = σ j * (2 * x + z j ^ 2) by
        dsimp [σ]; ring, h j hj, zero_mul]
    rw [sum_congr rfl hTerm, sum_const_zero] at hMoment
    exact hH.ne' hMoment.symm
  let A := ∑ j ∈ s, σ j * z j ^ 2
  have hA : 0 < A := by
    by_contra! hBad
    have hZero : A = 0 := le_antisymm hBad (sum_nonneg fun j hj => mul_nonneg (hσ j hj) (sq_nonneg _))
    have h := (sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hσ j hj) (sq_nonneg _))).mp hZero
    have hTerm (j : ι) (hj : j ∈ s) : σ j = 0 := by
      rcases mul_eq_zero.mp (h j hj) with hZ | hZ
      · exact hZ
      · dsimp [σ]
        simp [hZ]
    have h := sum_congr rfl hTerm
    rw [sum_const_zero] at h
    exact hD.ne' h
  let β := x + A / D
  let b := Real.sqrt (β - x)
  have hβ : x < β := by
    dsimp [β]
    linarith only [div_pos hA hD]
  have hβ₀ : 0 < β := hx.trans_lt hβ
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
  have hb₂ : b ^ 2 = A / D := by
    dsimp only [b, β]
    rw [show x + A / D - x = A / D by ring, Real.sq_sqrt (div_pos hA hD).le]
  have hBalance : D * b ^ 2 = A := by rw [hb₂, mul_div_cancel₀ _ hD.ne']
  have hIdentity : D * (β + x) = H := by
    rw [← hMoment]
    calc
      _ = (2 * x) * D + A := by dsimp only [β]; field_simp [hD.ne']; ring
      _ = _ := by
        dsimp only [D, A]
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        dsimp only [σ]
        ring
  have hCentered : (∑ j ∈ s, σ j * (z j ^ 2 - b ^ 2)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    change A - D * b ^ 2 = 0
    rw [hBalance, sub_self]
  have hPoint (j : ι) (hj : j ∈ s) :
      σ j * ((x + b ^ 2) ^ 2 / b + (3 * b ^ 4 + 2 * x * b ^ 2 - x ^ 2) / (2 * b ^ 3) *
        (z j ^ 2 - b ^ 2)) ≤ ν j * (x + z j ^ 2) ^ 2 * z j := by
    rcases (hz j hj).eq_or_lt with hZero | hPos
    · simp [σ, ← hZero]
    · have h := mul_le_mul_of_nonneg_left (barycenter_support (x := x) hb hPos) (hσ j hj)
      convert h using 1
      dsimp only [σ]
      field_simp [hPos.ne']
  have hLower := sum_le_sum hPoint
  have hLeft :
      (∑ j ∈ s, σ j * ((x + b ^ 2) ^ 2 / b + (3 * b ^ 4 + 2 * x * b ^ 2 - x ^ 2) / (2 * b ^ 3) *
        (z j ^ 2 - b ^ 2))) = D * β ^ 2 / b := by
    rw [show β = x + b ^ 2 by rw [hb₂]]
    simp only [mul_add, show ∀ j : ι, σ j * ((3 * b ^ 4 + 2 * x * b ^ 2 - x ^ 2) /
      (2 * b ^ 3) * (z j ^ 2 - b ^ 2)) =
        (σ j * (z j ^ 2 - b ^ 2)) * ((3 * b ^ 4 + 2 * x * b ^ 2 - x ^ 2) / (2 * b ^ 3))
      from fun j => by ring, sum_add_distrib, ← sum_mul, hCentered, zero_mul, add_zero]
    unfold D
    ring
  rw [hLeft] at hLower
  refine ⟨β, hβ, hIdentity, ?_, hLower.trans hJ⟩
  have hInvPoint (j : ι) (hj : j ∈ s) :
      σ j * (2 * β - (x + z j ^ 2)) ≤ β ^ 2 * (σ j / (x + z j ^ 2)) := by
    rcases (hz j hj).eq_or_lt with hZero | hPos
    · simp [σ, ← hZero]
    · have hy : 0 < x + z j ^ 2 := add_pos_of_nonneg_of_pos hx (sq_pos_of_pos hPos)
      apply (mul_le_mul_iff_left₀ hy).mp
      rw [mul_assoc (β ^ 2), div_mul_cancel₀ _ hy.ne']
      nlinarith only [mul_nonneg (hσ j hj) (sq_nonneg (β - (x + z j ^ 2)))]
  have hInv := sum_le_sum hInvPoint
  have hInvLeft : (∑ j ∈ s, σ j * (2 * β - (x + z j ^ 2))) = β * D := by
    calc
      _ = (∑ j ∈ s, σ j * β) - ∑ j ∈ s, σ j * (z j ^ 2 - b ^ 2) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        rw [show β = x + b ^ 2 by rw [hb₂]]
        ring
      _ = _ := by rw [hCentered, sub_zero, ← sum_mul, mul_comm]
  rw [hInvLeft, ← mul_sum, pow_two, mul_assoc] at hInv
  exact (mul_le_mul_iff_right₀ hβ₀).mp hInv

end ACS12.HighCurrent

end QuarticCurrentBarycenter

section QuarticPhysicalBarycenter

namespace ACS12.Configuration

open Finset HighCurrent Pressure
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : Configuration n p)

/-- At a normalized unit-mass root the weighted mean controls the entire incident
current. The inverse moment comes from the original center-of-mass equation. -/
theorem radialUnitSource_quartic_barycenter (hn : 2 ≤ n) (hp : 4 ≤ p) (o : Fin n)
    (hH : let G := F.radialUnitSource hn o
      0 < 1 - (1 / (2 * G.radius) ^ 2) ^ 2 * G.currentReweightedTotal (G.currentOrder.symm o)) :
    let G := F.radialUnitSource hn o
    let r := G.currentOrder.symm o
    let x := 1 / (2 * G.radius) ^ 2
    let H := 1 - x ^ 2 * G.currentReweightedTotal r
    let D := ∑ j ∈ univ.erase r, G.currentReweightedMass r j * G.currentZeta r j ^ 2
    ∃ β : ℝ, x < β ∧ D * (β + x) = H ∧
      D ≤ β * ((massTotal G.mass - 2) / 2) ∧
      D * β ^ 2 / Real.sqrt (β - x) ≤ 2 * G.commonCurrent := by
  let G := F.radialUnitSource hn o
  let r := G.currentOrder.symm o
  let S := (univ : Finset (Fin n)).erase r
  let x := 1 / (2 * G.radius) ^ 2
  let ν := G.currentReweightedMass r
  let z := G.currentZeta r
  let y (j : Fin n) := x + z j ^ 2
  let H := 1 - x ^ 2 * G.currentReweightedTotal r
  have hx : 0 < x := one_div_pos.mpr (sq_pos_of_pos (mul_pos zero_lt_two G.radius_pos))
  have hp₀ : 0 < p := by linarith only [hp]
  have hRoot : G.currentMasses r = 1 := by
    simp only [currentMasses, Function.comp_apply, r, Equiv.apply_symm_apply]
    exact F.radialUnitSource_root hn o
  have hLevel : 2 * G.coefficient * G.radius ^ 2 = 1 := by
    rw [← G.radial_row o]
    exact F.radialUnitSource_radial hn hp₀ o o
  have hν (j : Fin n) (hj : j ∈ S) : 0 ≤ ν j :=
    reweightedMass_nonneg (G.mass_pos _).le (G.currentChord_pos (mem_erase.mp hj).1).le
  have hz (j : Fin n) (hj : j ∈ S) : 0 ≤ z j := G.currentZeta_nonneg (mem_erase.mp hj).1.symm
  have hy (j : Fin n) (hj : j ∈ S) : y j = 1 / G.currentChord r j ^ 2 :=
    G.currentZeta_chord_identity (mem_erase.mp hj).1.symm
  have hTerm (j : Fin n) (hj : j ∈ S) : ν j * (y j) ^ 2 = ν j / G.currentChord r j ^ 4 := by
    rw [hy j hj]
    ring
  have hMoment : (∑ j ∈ S, ν j * (y j ^ 2 - x ^ 2)) = H := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [sum_congr rfl hTerm, G.currentReweighted_radial, hLevel]
    unfold H currentReweightedTotal
    ring
  have hJ : (∑ j ∈ S, ν j * y j ^ 2 * z j) ≤ 2 * G.commonCurrent := by
    have h := G.currentReweighted_incident r
    rw [hRoot, one_mul] at h
    rw [sum_congr rfl (fun j hj => by rw [hTerm j hj])]
    exact h
  obtain ⟨β, hβ, hMomentβ, hHarm, hJβ⟩ :=
    quarticCurrent_barycenter S ν z hx.le hH hν hz hMoment hJ
  have hCap : (∑ j ∈ S, ν j * z j ^ 2 / y j) ≤ (massTotal G.mass - 2) / 2 := by
    have hPoint (j : Fin n) (hj : j ∈ S) :
        ν j * z j ^ 2 / y j ≤ G.currentMasses j * (1 - G.diameterChordSq o (G.currentOrder j)) := by
      have hjo : G.currentOrder j ≠ o := by
        intro hEq
        apply (mem_erase.mp hj).1
        apply G.currentOrder.injective
        simpa only [r, Equiv.apply_symm_apply] using hEq
      have hd := G.currentChord_pos (mem_erase.mp hj).1
      have hRootChord : 1 ≤ G.currentChord r j := by
        simpa only [currentChord, r, Equiv.apply_symm_apply] using
          F.radialUnitSource_root_chord hn hp₀ o (G.currentOrder j) hjo
      have hBound : ν j ≤ G.currentMasses j := reweightedMass_le hp (G.mass_pos _).le hRootChord
      have hScale : x * G.currentChord r j ^ 2 = G.diameterChordSq o (G.currentOrder j) := by
        simp only [x, currentChord, r, Equiv.apply_symm_apply, diameterChordSq, div_pow]
        ring
      have hQ : z j ^ 2 / y j = 1 - G.diameterChordSq o (G.currentOrder j) := by
        have hY : z j ^ 2 = y j - x := by dsimp [y]; ring
        rw [hY, hy j hj, ← hScale]
        field_simp [hd.ne']
      rw [mul_div_assoc, hQ]
      exact mul_le_mul_of_nonneg_right hBound (sub_nonneg.mpr (G.diameterChordSq_le_one _ _))
    apply (sum_le_sum hPoint).trans
    have hTotal : (∑ j ∈ S, G.currentMasses j) = massTotal G.mass - 1 := by
      unfold S
      rw [sum_erase_eq_sub (mem_univ r), hRoot]
      exact congrArg (· - 1) (Equiv.sum_comp G.currentOrder G.mass)
    have hCenter : (∑ j ∈ S, G.currentMasses j * G.diameterChordSq o (G.currentOrder j)) =
        massTotal G.mass / 2 := by
      let g (j : Fin n) := G.mass j * G.diameterChordSq o j
      have hSum : (∑ j ∈ S, g (G.currentOrder j)) = ∑ j ∈ univ.erase o, g j := by
        unfold S
        rw [sum_erase_eq_sub (mem_univ r), sum_erase_eq_sub (mem_univ o)]
        dsimp only [r]
        rw [Equiv.apply_symm_apply]
        exact congrArg (· - g o) (Equiv.sum_comp G.currentOrder g)
      rw [show (∑ j ∈ S, G.currentMasses j * G.diameterChordSq o (G.currentOrder j)) =
        ∑ j ∈ S, g (G.currentOrder j) from rfl, hSum]
      have h := G.diameterChordSq_centered_sum o o
      rw [F.radialUnitSource_root hn o, div_one] at h
      simpa only [g, div_one] using h
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hTotal, hCenter]
    linarith
  exact ⟨β, hβ, hMomentβ, hHarm.trans (mul_le_mul_of_nonneg_left hCap (hx.trans hβ).le), hJβ⟩

end ACS12.Configuration

end QuarticPhysicalBarycenter

section QuarticCountScalar

namespace ACS12.HighCurrent

open Set

noncomputable section

def quarticCountConstant : ℝ := Real.sqrt (7 / 4) * (7 / 10 : ℝ) ^ (5 / 4 : ℝ)

private theorem quarticCountConstant_fourth :
    quarticCountConstant ^ 4 = (7 / 4 : ℝ) ^ 2 * (7 / 10 : ℝ) ^ 5 := by
  have hSqrt : Real.sqrt (7 / 4 : ℝ) ^ 4 = (7 / 4 : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
  unfold quarticCountConstant
  rw [mul_pow, hSqrt, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 7 / 10)]
  norm_num

private theorem quarticCountConstant_nonneg : 0 ≤ quarticCountConstant := by
  unfold quarticCountConstant
  positivity

theorem quarticCountConstant_lower : (11 / 13 : ℝ) < quarticCountConstant := by
  apply (pow_lt_pow_iff_left₀ (by norm_num) quarticCountConstant_nonneg
    (by decide : (4 : ℕ) ≠ 0)).mp
  norm_num [quarticCountConstant_fourth]

theorem quarticCountConstant_upper : quarticCountConstant < 17 / 20 := by
  apply (pow_lt_pow_iff_left₀ quarticCountConstant_nonneg (by norm_num)
    (by decide : (4 : ℕ) ≠ 0)).mp
  norm_num [quarticCountConstant_fourth]

private theorem quarter_fourth {b : ℝ} (hb : 0 ≤ b) : (b ^ (1 / 4 : ℝ)) ^ 4 = b := by
  rw [← Real.rpow_mul_natCast hb, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]

private theorem lt_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 < b) :
    a < b ^ (1 / 4 : ℝ) := by
  apply (pow_lt_pow_iff_left₀ ha (Real.rpow_nonneg hb _) (by decide : (4 : ℕ) ≠ 0)).mp
  rwa [quarter_fourth hb]

theorem quarticCount_twoThirds_quarter_lower : (9 / 10 : ℝ) < (2 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
  exact lt_quarter (by norm_num) (by norm_num) (by norm_num)

end

end ACS12.HighCurrent

end QuarticCountScalar

section QuarticCountTransfer

namespace ACS12.HighCurrent
open Set

private theorem count_power_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hy₁ : y ≤ 1) (hxy : x < y) :
    y^(5/4:ℝ)-x^(5/4:ℝ) ≤ (5/4)*(y-x) := by
  have h := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 5/4)).slope_le_of_hasDerivAt
    hx hy.le hxy (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hxy)] at h
  have hpow : y^((5/4:ℝ)-1) ≤ 1 := Real.rpow_le_one hy.le hy₁ (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hxy.le)
  nlinarith

theorem quarticCount_lower_loss {r z k q : ℝ}
    (hr : r ∈ Icc 0 1) (hEta : (2:ℝ)^r*z^2 ≤ 3/14)
    (hk : k ∈ Icc 0 (64/169)) (hq : 0<q) (hqU : q≤3/4)
    (hCorr : (q/(3/4))^r*k ≤ (2:ℝ)^r*z^2) :
    quarticCountConstant*(1-(2:ℝ)^r*z^2)^(5/4:ℝ) -
      quarticCountConstant*(1-k)^(5/4:ℝ) ≤
      (17/20)*(5/4)*((64/169)/(3/4))*(3/4-q) := by
  let K := (2:ℝ)^r*z^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK₁ : K < 1 := hEta.trans_lt (by norm_num)
  have ht : q/(3/4:ℝ) ≤ 1 := (div_le_one (by norm_num)).mpr hqU
  have ht₀ : 0 ≤ q/(3/4:ℝ) := by positivity
  have hl := (mul_le_mul_of_nonneg_right
    (Real.self_le_rpow_of_le_one ht₀ ht hr.2) hk.1).trans hCorr
  have hmul := mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr ht)
  have hgap : k-K ≤ ((64/169)/(3/4))*(3/4-q) := by dsimp [K]; nlinarith
  have hd : 0 ≤ 3/4-q := sub_nonneg.mpr hqU
  have hR : 0 ≤ ((64/169)/(3/4:ℝ))*(3/4-q) := by positivity
  have hc : 0 < quarticCountConstant := lt_trans (by norm_num) quarticCountConstant_lower
  by_cases h : K < k
  · have hp := count_power_difference (by linarith [hk.2] : 0 ≤ 1-k)
      (sub_pos.mpr hK₁) (by linarith : 1-K ≤ 1) (by linarith : 1-k < 1-K)
    have hb : (1-K)^(5/4:ℝ)-(1-k)^(5/4:ℝ) ≤ (5/4)*(((64/169)/(3/4))*(3/4-q)) := by linarith
    have hm := mul_le_mul_of_nonneg_left hb hc.le
    have hu := mul_le_mul_of_nonneg_right quarticCountConstant_upper.le
      (show 0 ≤ (5/4:ℝ)*(((64/169)/(3/4))*(3/4-q)) by positivity)
    dsimp [K] at hm
    nlinarith
  · have hp := Real.rpow_le_rpow (sub_nonneg.mpr hK₁.le)
      (show 1-K ≤ 1-k by linarith) (by norm_num : (0:ℝ) ≤ 5/4)
    have hm := mul_le_mul_of_nonneg_left hp hc.le
    dsimp [K] at hm
    have hu : 0 ≤ (17/20:ℝ)*(5/4)*((64/169)/(3/4))*(3/4-q) := by positivity
    linarith

end ACS12.HighCurrent

end QuarticCountTransfer

section QuarticCrossBound

namespace ACS12.HighCurrent
open Set

noncomputable def quarticCrossBound (p θ : ℝ) : ℝ :=
  if θ < Real.pi / 4 then (2*Real.cos θ)^(-p) *
    (3*(1-Real.sin (2*θ)^p)/(2*p)+θ*(Real.cos (2*θ)/Real.sin (2*θ))) else 0

/-- The tangent inequality for arctan leaves a sum of nonnegative terms. -/
private theorem quartic_cross_rational {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1) :
    (1+w)^2/16 * (3/8*(1-16*w^2/(1+w)^4) + (1-w)/2) ≤ 1/16 := by
  have hid : 128*(1+w)^2 * (1/16 -
      (1+w)^2/16 * (3/8*(1-16*w^2/(1+w)^4) + (1-w)/2)) =
      4*w^5 + 9*w^4 + 4*w^2*(1-w) + 10*w^2 + (4*w-1)^2 := by
    have : 0 < 1+w := by positivity
    field_simp
    ring
  have hpos : 0 ≤ 1-w := sub_nonneg.mpr hw₁
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 128*(1+w)^2 by positivity)
  rw [hid]
  positivity

private theorem quartic_power_quotient {b p : ℝ} (hb : 0 ≤ b) (hp : 4 ≤ p) :
    (1-b^p)/p ≤ (1-b^4)/4 := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ b^(4:ℕ)-1 by nlinarith [sq_nonneg (b^2)]) (show 1 ≤ p/4 by linarith)
  rw [add_sub_cancel] at h
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [show (4:ℝ)*(p/4)=p by ring] at h
  norm_num only [Real.rpow_ofNat] at h
  apply (div_le_iff₀ (show 0 < p by linarith)).mpr
  nlinarith

theorem quartic_cross_four_bound {θ : ℝ} (hθ : 0 < θ) (hθU : θ < Real.pi/4) :
    quarticCrossBound 4 θ ≤ 1/16 := by
  have ht : θ < Real.pi/2 := by linarith [Real.pi_pos]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht⟩
  let v := Real.tan θ
  let w := v^2
  have hv : 0 < v := by dsimp [v]; rw [Real.tan_eq_sin_div_cos]; positivity
  have hw : 0 ≤ w := sq_nonneg v
  have hat : Real.arctan v = θ := Real.arctan_tan (by linarith [Real.pi_pos]) ht
  have hss : Real.sin θ^2 = w/(1+w) := by rw [← hat]; exact Real.sin_sq_arctan v
  have hcc : Real.cos θ^2 = 1/(1+w) := by rw [← hat]; exact Real.cos_sq_arctan v
  have h2c : 0 ≤ Real.cos (2*θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hw1 : w ≤ 1 := by
    have hh := Real.cos_two_mul θ
    rw [hcc] at hh
    rw [← mul_div_assoc, mul_one] at hh
    have := (le_div_iff₀ (show 0 < 1+w by positivity)).mp
      (show 1 ≤ 2/(1+w) by linarith [hh])
    linarith
  have ha : θ / v ≤ 1 := (div_le_one hv).mpr (Real.lt_tan hθ ht).le
  have hcot : Real.cos (2*θ)/Real.sin (2*θ) = (1-w)/(2*v) := by
    dsimp [w,v]
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul']
    field_simp
  have hθcot : θ*(Real.cos (2*θ)/Real.sin (2*θ)) ≤ (1-w)/2 := by
    rw [hcot]
    have hh := mul_le_mul_of_nonneg_left ha
      (div_nonneg (sub_nonneg.mpr hw1) (by norm_num : (0:ℝ) ≤ 2))
    convert hh using 1 <;> ring
  have hs4 : Real.sin (2*θ)^4 = 16*w^2/(1+w)^4 := by
    rw [Real.sin_two_mul]
    calc
      (2*Real.sin θ*Real.cos θ)^4 = 16*(Real.sin θ^2)^2*(Real.cos θ^2)^2 := by ring
      _ = _ := by rw [hss,hcc]; field_simp
  have hc4 : (2*Real.cos θ)^(- (4:ℝ)) = (1+w)^2/16 := by
    rw [Real.rpow_neg (by positivity : 0 ≤ 2*Real.cos θ), Real.rpow_ofNat]
    have hh : (2*Real.cos θ)^4 = 16*(Real.cos θ^2)^2 := by ring
    rw [hh,hcc]
    field_simp
  have hh := mul_le_mul_of_nonneg_left hθcot (show 0 ≤ (1+w)^2/16 by positivity)
  have hr := quartic_cross_rational hw hw1
  rw [quarticCrossBound, if_pos hθU, hc4, Real.rpow_ofNat, hs4]
  norm_num only [show (2:ℝ)*4=8 by norm_num]
  nlinarith [hh,hr]

theorem quarticCrossBound_le {p θ : ℝ} (hp : 4 ≤ p) (hθ : 0 < θ)
    : quarticCrossBound p θ ≤ 1/16 := by
  by_cases hlt : θ < Real.pi/4
  swap
  · rw [quarticCrossBound, if_neg hlt]
    norm_num
  have hp0 : 0 < p := by linarith
  have ht : θ < Real.pi/2 := by linarith [Real.pi_pos]
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht⟩
  have hs2 : 0 < Real.sin (2*θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2 : 0 ≤ Real.cos (2*θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hbase : 1 ≤ 2*Real.cos θ := by nlinarith [Real.cos_two_mul θ]
  have hfac : (2*Real.cos θ)^(-p) ≤ (2*Real.cos θ)^(-(4:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hq := quartic_power_quotient hs2.le hp
  have hcost : 3*(1-Real.sin (2*θ)^p)/(2*p) ≤ 3*(1-Real.sin (2*θ)^4)/8 := by
    convert mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 3/2) using 1 <;> ring
  have hbp : 0 ≤ 3*(1-Real.sin (2*θ)^p)/(2*p)+θ*(Real.cos (2*θ)/Real.sin (2*θ)) := by
    have hb := Real.rpow_le_one hs2.le (Real.sin_le_one _) hp0.le
    have hb' : 0 ≤ 1-Real.sin (2*θ)^p := sub_nonneg.mpr hb
    positivity
  have hcost' : 3*(1-Real.sin (2*θ)^p)/(2*p)+θ*(Real.cos (2*θ)/Real.sin (2*θ)) ≤
      3*(1-Real.sin (2*θ)^4)/8+θ*(Real.cos (2*θ)/Real.sin (2*θ)) := by linarith
  have hm := mul_le_mul hfac hcost' hbp
    (Real.rpow_pos_of_pos (by positivity : 0 < 2*Real.cos θ) (-(4:ℝ))).le
  have hh : quarticCrossBound p θ ≤ quarticCrossBound 4 θ := by
    simpa only [quarticCrossBound,if_pos hlt,show (2:ℝ)*4=8 by norm_num,Real.rpow_ofNat] using hm
  exact hh.trans (quartic_cross_four_bound hθ hlt)

end ACS12.HighCurrent

end QuarticCrossBound
