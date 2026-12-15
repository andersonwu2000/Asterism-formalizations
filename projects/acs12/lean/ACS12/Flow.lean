import ACS12.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! A flow on the shorter arcs of the circle. -/

section HighUnitNormalization

namespace ACS12
set_option backward.isDefEq.respectTransparency false

theorem forceTerm_rescale {α s r m : ℝ} (hr : 0 < r) {d : ℂ} (hd : 0 < ‖d‖) :
    forceTerm α (s * m) (r • d) = (s * r / r ^ (α + 2)) • forceTerm α m d := by
  unfold forceTerm
  rw [norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le hd.le,smul_smul,smul_smul]
  congr 1
  field_simp [(Real.rpow_pos_of_pos hr (α + 2)).ne',(Real.rpow_pos_of_pos hd (α + 2)).ne']

namespace Configuration

variable {n : ℕ} {α : ℝ}

noncomputable def rescale (F : Configuration n α) (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    Configuration n α where
  mass i := s * F.mass i
  position i := r • (F.position i - F.center)
  center := 0
  radius := r * F.radius
  coefficient := s * F.coefficient / r ^ (α + 2)
  mass_pos i := mul_pos hs (F.mass_pos i)
  radius_pos := mul_pos hr F.radius_pos
  distinct := by
    intro i j h
    have hCancel := congrArg (fun z : ℂ => r⁻¹ • z) h
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at hCancel
    exact F.distinct (sub_left_inj.mp hCancel)
  on_circle i := by
    simp only [sub_zero,norm_smul,Real.norm_of_nonneg hr.le,F.on_circle]
  centered := by
    simp only [sub_zero]
    have hTerm (i : Fin n) : (s * F.mass i) • (r • (F.position i - F.center)) =
        (s * r) • (F.mass i • (F.position i - F.center)) := by
      simp only [smul_smul]
      congr 1
      ring
    simp_rw [hTerm]
    rw [← Finset.smul_sum,F.centered,smul_zero]
  central i := by
    simp only [sub_zero,← smul_sub,sub_sub_sub_cancel_right]
    have hTerm (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        forceTerm α (s * F.mass j) (r • (F.position j - F.position i)) =
          (s * r / r ^ (α + 2)) • forceTerm α (F.mass j) (F.position j - F.position i) :=
      forceTerm_rescale hr (F.chord_pos (Finset.mem_erase.mp hj).1)
    rw [Finset.sum_congr rfl hTerm,← Finset.smul_sum,F.central,smul_smul,smul_smul]
    congr 1
    ring

noncomputable def radialUnitScale (F : Configuration n α) (o : Fin n) : ℝ :=
  (2 * F.coefficient * F.radius ^ 2 / F.mass o) ^ (1 / α)

noncomputable def radialUnitSource (F : Configuration n α) (hn : 2 ≤ n) (o : Fin n) :
    Configuration n α :=
  F.rescale (F.mass o)⁻¹ (F.radialUnitScale o) (inv_pos.mpr (F.mass_pos o))
    (Real.rpow_pos_of_pos (div_pos
      (mul_pos (mul_pos (by norm_num) (F.coefficient_pos hn)) (sq_pos_of_pos F.radius_pos))
      (F.mass_pos o)) _)

theorem radialUnitScale_pow (F : Configuration n α) (hn : 2 ≤ n) (hα : 0 < α) (o : Fin n) :
    F.radialUnitScale o ^ α = 2 * F.coefficient * F.radius ^ 2 / F.mass o := by
  have hBase : 0 < 2 * F.coefficient * F.radius ^ 2 / F.mass o := div_pos
    (mul_pos (mul_pos (by norm_num) (F.coefficient_pos hn)) (sq_pos_of_pos F.radius_pos)) (F.mass_pos o)
  unfold radialUnitScale
  rw [← Real.rpow_mul hBase.le,one_div_mul_cancel hα.ne',Real.rpow_one]

theorem radialUnitSource_mass (F : Configuration n α) (hn : 2 ≤ n) (o i : Fin n) :
    (F.radialUnitSource hn o).mass i = F.mass i / F.mass o := by
  unfold radialUnitSource rescale
  ring

theorem radialUnitSource_root (F : Configuration n α) (hn : 2 ≤ n) (o : Fin n) :
    (F.radialUnitSource hn o).mass o = 1 := by
  rw [radialUnitSource_mass,div_self (F.mass_pos o).ne']

theorem radialUnitSource_maximum (F : Configuration n α) (hn : 2 ≤ n) (o : Fin n)
    (hMax : ∀ i, F.mass i ≤ F.mass o) (i : Fin n) :
    (F.radialUnitSource hn o).mass i ≤ 1 := by
  rw [radialUnitSource_mass]
  exact (div_le_one (F.mass_pos o)).mpr (hMax i)

theorem radialUnitSource_radial (F : Configuration n α) (hn : 2 ≤ n) (hα : 0 < α) (o i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, (F.radialUnitSource hn o).mass j /
      ‖(F.radialUnitSource hn o).position j - (F.radialUnitSource hn o).position i‖ ^ α) = 1 := by
  let r := F.radialUnitScale o
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos
    (mul_pos (mul_pos (by norm_num) (F.coefficient_pos hn)) (sq_pos_of_pos F.radius_pos)) (F.mass_pos o)) _
  rw [(F.radialUnitSource hn o).radial_row]
  change 2 * ((F.mass o)⁻¹ * F.coefficient / r ^ (α + 2)) * (r * F.radius) ^ 2 = 1
  rw [Real.rpow_add hr,Real.rpow_two,F.radialUnitScale_pow hn hα o]
  field_simp [(F.mass_pos o).ne',hr.ne',(F.coefficient_pos hn).ne',F.radius_pos.ne']

theorem radialUnitSource_upper_chord (F : Configuration n α) (hn : 2 ≤ n) (hα : 0 < α)
    (o i j : Fin n) (hji : j ≠ i) :
    (F.radialUnitSource hn o).mass j ≤
      ‖(F.radialUnitSource hn o).position j - (F.radialUnitSource hn o).position i‖ ^ α := by
  let G := F.radialUnitSource hn o
  have hPos := Real.rpow_pos_of_pos (G.chord_pos hji) α
  have hTerm : G.mass j / ‖G.position j - G.position i‖ ^ α ≤ 1 := by
    have h := Finset.single_le_sum
      (f := fun k => G.mass k / ‖G.position k - G.position i‖ ^ α)
      (fun k hk => div_nonneg (G.mass_pos k).le
        (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
    rw [F.radialUnitSource_radial hn hα o i] at h
    exact h
  exact (div_le_one hPos).mp hTerm

end Configuration
end ACS12

end HighUnitNormalization

section SourceMassMoment

namespace ACS12.Configuration

open Finset
open scoped BigOperators

variable {n : ℕ} {p : ℝ} (F : Configuration n p)

noncomputable def diameterChordSq (i j : Fin n) : ℝ :=
  (‖F.position j - F.position i‖ / (2 * F.radius)) ^ 2

theorem diameterChordSq_pos {i j : Fin n} (h : j ≠ i) :
    0 < F.diameterChordSq i j :=
  sq_pos_of_pos (div_pos (F.chord_pos h) (mul_pos zero_lt_two F.radius_pos))

theorem diameterChordSq_le_one (i j : Fin n) : F.diameterChordSq i j ≤ 1 := by
  have hD := mul_pos zero_lt_two F.radius_pos
  have h := norm_sub_le (F.position j - F.center) (F.position i - F.center)
  rw [sub_sub_sub_cancel_right,F.on_circle,F.on_circle] at h
  have hN := div_nonneg (norm_nonneg (F.position j - F.position i)) hD.le
  have hB := (div_le_one hD).mpr (show ‖F.position j - F.position i‖ ≤ 2 * F.radius by linarith only [h])
  exact (pow_le_pow_left₀ hN hB 2).trans_eq (one_pow _)

theorem centered_chord_square (i : Fin n) :
    ∑ j ∈ univ.erase i, F.mass j * ‖F.position j - F.position i‖ ^ 2 =
      2 * F.radius ^ 2 * Pressure.massTotal F.mass := by
  have hVector : (∑ j, F.mass j • (F.position j - F.position i)) =
      -(Pressure.massTotal F.mass) • (F.position i - F.center) := by
    calc
      _ = ∑ j, F.mass j • ((F.position j - F.center) - (F.position i - F.center)) := by
        apply sum_congr rfl
        intro j _
        rw [sub_sub_sub_cancel_right]
      _ = ∑ j, (F.mass j • (F.position j - F.center) - F.mass j • (F.position i - F.center)) := by
        apply sum_congr rfl
        intro j _
        exact smul_sub _ _ _
      _ = _ := by
        have hS : (Pressure.massTotal F.mass) • (F.position i - F.center) =
            ∑ j, F.mass j • (F.position i - F.center) := Finset.sum_smul
        rw [sum_sub_distrib,F.centered,zero_sub,← hS]
        exact (neg_smul _ _).symm
  have h := congrArg (fun z : ℂ => (z * star (F.position i - F.center)).re) hVector
  have hTerm (j : Fin n) : F.mass j * ((F.position j - F.position i) *
      star (F.position i - F.center)).re = -(F.mass j * ‖F.position j - F.position i‖ ^ 2) / 2 := by
    rw [F.radial_chord]
    ring
  simp only [Complex.star_def] at hTerm
  simp only [sum_mul,Complex.re_sum,smul_mul_assoc,Complex.smul_re,smul_eq_mul,
    Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,F.on_circle] at h
  simp_rw [hTerm] at h
  rw [← sum_div,sum_neg_distrib] at h
  rw [← sum_erase_add _ _ (mem_univ i),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] at h
  linarith only [h]

theorem diameterChordSq_centered_sum (o i : Fin n) :
    ∑ j ∈ univ.erase i, (F.mass j / F.mass o) * F.diameterChordSq i j =
      (Pressure.massTotal F.mass / F.mass o) / 2 := by
  have hR := F.radius_pos
  have hO := F.mass_pos o
  unfold diameterChordSq
  have he (j : Fin n) : F.mass j / F.mass o *
      (‖F.position j - F.position i‖ / (2 * F.radius)) ^ 2 =
      (F.mass j * ‖F.position j - F.position i‖ ^ 2) / (F.mass o * (2 * F.radius) ^ 2) := by ring
  simp_rw [he,← sum_div]
  rw [F.centered_chord_square]
  field_simp [hO.ne',hR.ne']

theorem diameterChordSq_radial_sum (o i : Fin n) :
    ∑ j ∈ univ.erase i, (F.mass j / F.mass o) * F.diameterChordSq i j ^ (-(p / 2)) =
      (2 * F.radius) ^ p / F.mass o * (2 * F.coefficient * F.radius ^ 2) := by
  have hD := mul_pos zero_lt_two F.radius_pos
  have hO := F.mass_pos o
  have he (j : Fin n) (hj : j ∈ univ.erase i) :
      (F.mass j / F.mass o) * F.diameterChordSq i j ^ (-(p / 2)) =
      ((2 * F.radius) ^ p / F.mass o) * (F.mass j / ‖F.position j - F.position i‖ ^ p) := by
    have hd := F.chord_pos (mem_erase.mp hj).1
    have hQ := div_pos hd hD
    unfold diameterChordSq
    rw [← Real.rpow_natCast,← Real.rpow_mul hQ.le,
      show ((2 : ℕ) : ℝ) * (-(p / 2)) = -p by push_cast; ring,Real.rpow_neg hQ.le,Real.div_rpow hd.le hD.le]
    field_simp [hO.ne',(Real.rpow_pos_of_pos hD p).ne',(Real.rpow_pos_of_pos hd p).ne']
  rw [sum_congr rfl he,← mul_sum,F.radial_row]

end ACS12.Configuration

end SourceMassMoment

section HighUnitGeometry

namespace ACS12.Configuration

open Finset Pressure

variable {n : ℕ} {α : ℝ} (F : Configuration n α)

theorem radialUnitSource_root_chord (hn : 2 ≤ n) (hα : 0 < α) (o j : Fin n) (hjo : j ≠ o) :
    1 ≤ ‖(F.radialUnitSource hn o).position j - (F.radialUnitSource hn o).position o‖ := by
  let G := F.radialUnitSource hn o
  have h := F.radialUnitSource_upper_chord hn hα o j o hjo.symm
  rw [F.radialUnitSource_root hn o,norm_sub_rev] at h
  change 1 ≤ ‖G.position j - G.position o‖ ^ α at h
  by_contra! hBad
  have hPow : ‖G.position j - G.position o‖ ^ α < 1 :=
    Real.rpow_lt_one (G.chord_pos hjo).le hBad hα
  exact (not_lt_of_ge h) hPow

theorem radialUnitSource_totalMass_ge_two (hn : 2 ≤ n) (o : Fin n) :
    2 ≤ massTotal (F.radialUnitSource hn o).mass := by
  let G := F.radialUnitSource hn o
  have hRoot : G.mass o = 1 := F.radialUnitSource_root hn o
  have hMoment := G.diameterChordSq_centered_sum o o
  rw [hRoot,div_one] at hMoment
  simp only [div_one] at hMoment
  have hBound : (∑ j ∈ univ.erase o, G.mass j * G.diameterChordSq o j) ≤ ∑ j ∈ univ.erase o, G.mass j :=
    sum_le_sum (fun j _ => mul_le_of_le_one_right (G.mass_pos j).le (G.diameterChordSq_le_one o j))
  rw [hMoment,sum_erase_eq_sub (mem_univ o),hRoot] at hBound
  change massTotal G.mass / 2 ≤ massTotal G.mass - 1 at hBound
  linarith only [hBound]

theorem radialUnitSource_diameter_ge_one (hn : 2 ≤ n) (hα : 0 < α) (o : Fin n) :
    1 ≤ 2 * (F.radialUnitSource hn o).radius := by
  let G := F.radialUnitSource hn o
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hjo⟩ := exists_ne o
  have hLow := F.radialUnitSource_root_chord hn hα o j hjo
  have hUpper := norm_sub_le (G.position j - G.center) (G.position o - G.center)
  rw [sub_sub_sub_cancel_right,G.on_circle,G.on_circle] at hUpper
  change 1 ≤ 2 * G.radius
  linarith only [hLow,hUpper]

end ACS12.Configuration

end HighUnitGeometry

section HighCurrentFlow

namespace ACS12.HighCurrent

open Finset

noncomputable def cutIndicator (a b t : ℝ) : ℝ :=
  (if a ≤ t then 1 else 0) - (if b ≤ t then 1 else 0) + (if b < a then 1 else 0)

noncomputable def cutFlux {ι : Type*} [Fintype ι] (x : ι → ℝ) (J : ι → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, J i j * cutIndicator (x i) (x j) t

noncomputable def nodeDivergence {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j, J i j) - ∑ j, J j i

noncomputable def wrapFlux {ι : Type*} [Fintype ι] (x : ι → ℝ) (J : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, J i j * (if x j < x i then 1 else 0)

theorem cutIndicator_bounds (a b t : ℝ) : 0 ≤ cutIndicator a b t ∧ cutIndicator a b t ≤ 1 := by
  unfold cutIndicator
  split_ifs <;> constructor <;> norm_num at * <;> linarith

theorem cutIndicator_start {a b : ℝ} (hab : a ≠ b) : cutIndicator a b a = 1 := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp only [cutIndicator,le_refl,if_true,h.not_ge,if_false,
      not_lt.mpr h.le,sub_zero,add_zero]
  · simp only [cutIndicator,le_refl,if_true,h.le,h,sub_self,zero_add]

theorem cutFlux_decomposition {ι : Type*} [Fintype ι] (x : ι → ℝ) (J : ι → ι → ℝ) (t : ℝ) :
    cutFlux x J t =
      (∑ i, (if x i ≤ t then 1 else 0) * nodeDivergence J i) + wrapFlux x J := by
  have hOut : (∑ i, ∑ j, J i j * (if x i ≤ t then 1 else 0)) =
      ∑ i, (if x i ≤ t then 1 else 0) * (∑ j, J i j) := by
    apply sum_congr rfl
    intro i _
    rw [← sum_mul]
    ring
  have hIn : (∑ i, ∑ j, J i j * (if x j ≤ t then 1 else 0)) =
      ∑ i, (if x i ≤ t then 1 else 0) * (∑ j, J j i) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul]
    ring
  unfold cutFlux
  simp_rw [cutIndicator,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [hOut,hIn]
  simp only [nodeDivergence,mul_sub,sum_sub_distrib,wrapFlux]

theorem cutFlux_constant {ι : Type*} [Fintype ι] (x : ι → ℝ) (J : ι → ι → ℝ)
    (hD : ∀ i, nodeDivergence J i = 0) (t : ℝ) :
    cutFlux x J t = wrapFlux x J := by
  rw [cutFlux_decomposition]
  simp only [hD,mul_zero,sum_const_zero,zero_add]

theorem outgoing_le_cutFlux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (J : ι → ι → ℝ) (hX : Function.Injective x)
    (hJ : ∀ i j, 0 ≤ J i j) (hDiagonal : ∀ i, J i i = 0) (o : ι) :
    (∑ j, J o j) ≤ cutFlux x J (x o) := by
  have hRow : (∑ j, J o j * cutIndicator (x o) (x j) (x o)) = ∑ j, J o j := by
    apply sum_congr rfl
    intro j _
    by_cases hjo : j = o
    · subst j
      rw [hDiagonal,zero_mul]
    · rw [cutIndicator_start (fun h => hjo (hX h).symm),mul_one]
  unfold cutFlux
  rw [← hRow]
  exact single_le_sum (f := fun i => ∑ j, J i j * cutIndicator (x i) (x j) (x o))
    (fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hJ i j) (cutIndicator_bounds (x i) (x j) (x o)).1) (mem_univ o)

theorem total_incident_le_two_flux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (J : ι → ι → ℝ) (hX : Function.Injective x)
    (hJ : ∀ i j, 0 ≤ J i j) (hDiagonal : ∀ i, J i i = 0)
    (hD : ∀ i, nodeDivergence J i = 0) (o : ι) :
    (∑ j, J o j) + (∑ j, J j o) ≤ 2 * wrapFlux x J := by
  have hOut := outgoing_le_cutFlux x J hX hJ hDiagonal o
  rw [cutFlux_constant x J hD] at hOut
  have hBalance := hD o
  unfold nodeDivergence at hBalance
  linarith only [hOut,hBalance]

end ACS12.HighCurrent

end HighCurrentFlow

section HighShorterCurrent

namespace ACS12.HighCurrent

open Finset

noncomputable def shorterCurrent {n : ℕ} (p D : ℝ) (a m : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if halfArc a i j < Real.pi / 2 then
    m i * m j * angularKernel p (halfArc a i j) / D ^ (p + 1) else 0

theorem halfArc_flip {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    halfArc a j i = Real.pi - halfArc a i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [halfArc,if_neg (not_lt.mpr h.le),if_pos h]
    ring
  · simp only [halfArc,if_pos h,if_neg (not_lt.mpr h.le)]
    ring

theorem angularKernel_flip (p t : ℝ) : angularKernel p (Real.pi - t) = -angularKernel p t := by
  simp only [angularKernel,Real.cos_pi_sub,Real.sin_pi_sub,neg_div]

theorem shorterCurrent_diagonal {n : ℕ} (p D : ℝ) (a m : Fin n → ℝ) (i : Fin n) :
    shorterCurrent p D a m i i = 0 := by simp only [shorterCurrent,if_true]

theorem shorterCurrent_difference {n : ℕ} (p D : ℝ) (a m : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    shorterCurrent p D a m i j - shorterCurrent p D a m j i =
      (m i / D ^ (p + 1)) * (m j * angularKernel p (halfArc a i j)) := by
  simp only [shorterCurrent,if_neg hij,if_neg hij.symm,halfArc_flip a hij,angularKernel_flip]
  rcases lt_trichotomy (halfArc a i j) (Real.pi / 2) with h | h | h
  · rw [if_pos h,if_neg (by linarith only [h])]
    ring
  · rw [h]
    norm_num [angularKernel,Real.cos_pi_div_two]
  · rw [if_neg h.not_gt,if_pos (by linarith only [h])]
    ring

theorem shorterCurrent_nonneg {n : ℕ} (p : ℝ) {D : ℝ} (hD : 0 < D)
    (a m : Fin n → ℝ) (ha : StrictMono a) (ha₀ : ∀ i, 0 ≤ a i)
    (haπ : ∀ i, a i < 2 * Real.pi) (hm : ∀ i, 0 ≤ m i) (i j : Fin n) :
    0 ≤ shorterCurrent p D a m i j := by
  unfold shorterCurrent
  split_ifs with hij ht
  · exact le_rfl
  · have hArc := halfArc_mem ha ha₀ haπ (Ne.symm hij)
    have hSin := Real.sin_pos_of_pos_of_lt_pi hArc.1 hArc.2
    have hCos := Real.cos_pos_of_mem_Ioo
      (show halfArc a i j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
        constructor <;> linarith only [hArc.1,ht,Real.pi_pos])
    exact div_nonneg
      (mul_nonneg (mul_nonneg (hm i) (hm j))
        (div_nonneg hCos.le (Real.rpow_pos_of_pos hSin _).le))
      (Real.rpow_pos_of_pos hD _).le
  · exact le_rfl

theorem shorterCurrent_divergence {n : ℕ} (p D : ℝ) (a m : Fin n → ℝ) (i : Fin n) :
    nodeDivergence (shorterCurrent p D a m) i =
      (m i / D ^ (p + 1)) *
        (∑ j ∈ univ.erase i, m j * angularKernel p (halfArc a i j)) := by
  have hErase : (∑ j, (shorterCurrent p D a m i j - shorterCurrent p D a m j i)) =
      ∑ j ∈ univ.erase i, (shorterCurrent p D a m i j - shorterCurrent p D a m j i) := by
    rw [sum_erase_eq_sub (mem_univ i),sub_self,sub_zero]
  unfold nodeDivergence
  rw [← sum_sub_distrib,hErase,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  exact shorterCurrent_difference p D a m (mem_erase.mp hj).1.symm

end ACS12.HighCurrent

end HighShorterCurrent

section HighPhysicalCurrent

namespace ACS12.Configuration

open Finset HighCurrent CenteredCircle.AllN

variable {n : ℕ} {α : ℝ} (F : ACS12.Configuration n α)

noncomputable def currentOrder : Equiv.Perm (Fin n) := Tuple.sort F.phase
noncomputable def currentAngles : Fin n → ℝ := F.phase ∘ F.currentOrder
noncomputable def currentMasses : Fin n → ℝ := F.mass ∘ F.currentOrder
noncomputable def currentEdges : Fin n → Fin n → ℝ :=
  shorterCurrent α (2 * F.radius) F.currentAngles F.currentMasses
noncomputable def currentAt (t : ℝ) : ℝ := cutFlux F.currentAngles F.currentEdges t
noncomputable def commonCurrent : ℝ := wrapFlux F.currentAngles F.currentEdges

theorem currentAngles_strictMono : StrictMono F.currentAngles := by
  exact (Tuple.monotone_sort F.phase).strictMono_of_injective
    (F.phase_injective.comp F.currentOrder.injective)

theorem currentAngles_nonneg (i : Fin n) : 0 ≤ F.currentAngles i := (positiveAngle_range _).1
theorem currentAngles_lt_two_pi (i : Fin n) : F.currentAngles i < 2 * Real.pi := (positiveAngle_range _).2

theorem currentEdges_nonneg (i j : Fin n) : 0 ≤ F.currentEdges i j :=
  shorterCurrent_nonneg α (mul_pos (by norm_num) F.radius_pos) F.currentAngles F.currentMasses
    F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi
    (fun k => (F.mass_pos (F.currentOrder k)).le) i j

theorem currentEdges_diagonal (i : Fin n) : F.currentEdges i i = 0 :=
  shorterCurrent_diagonal α (2 * F.radius) F.currentAngles F.currentMasses i

theorem currentEdges_divergence_zero (i : Fin n) : nodeDivergence F.currentEdges i = 0 := by
  have hRow := F.weighted_angular_row F.currentAngles F.currentOrder F.currentAngles_strictMono
    F.currentAngles_nonneg F.currentAngles_lt_two_pi (fun k => F.phase_eq (F.currentOrder k)) i
  change (∑ j ∈ univ.erase i, F.currentMasses j * angularKernel α (halfArc F.currentAngles i j)) = 0 at hRow
  unfold currentEdges
  rw [shorterCurrent_divergence,hRow,mul_zero]

theorem currentAt_constant (t : ℝ) : F.currentAt t = F.commonCurrent :=
  cutFlux_constant F.currentAngles F.currentEdges F.currentEdges_divergence_zero t

theorem current_total_incident_le (o : Fin n) :
    (∑ j, F.currentEdges o j) + (∑ j, F.currentEdges j o) ≤ 2 * F.commonCurrent :=
  total_incident_le_two_flux F.currentAngles F.currentEdges F.currentAngles_strictMono.injective
    F.currentEdges_nonneg F.currentEdges_diagonal F.currentEdges_divergence_zero o

theorem currentEdge_chord {i j : Fin n} (hij : i ≠ j)
    (hShort : halfArc F.currentAngles i j < Real.pi / 2) :
    F.currentEdges i j =
      F.currentMasses i * F.currentMasses j * Real.cos (halfArc F.currentAngles i j) /
        ‖F.position (F.currentOrder j) - F.position (F.currentOrder i)‖ ^ (α + 1) := by
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hij.symm
  have hSin := Real.sin_pos_of_pos_of_lt_pi hArc.1 hArc.2
  have hD : 0 < 2 * F.radius := mul_pos (by norm_num) F.radius_pos
  have hChord := F.chord_eq_halfArc F.currentAngles F.currentOrder
    (fun k => F.phase_eq (F.currentOrder k)) hArc
  unfold currentEdges
  rw [shorterCurrent,if_neg hij,if_pos hShort,hChord,Real.mul_rpow hD.le hSin.le]
  unfold angularKernel
  ring

end ACS12.Configuration

end HighPhysicalCurrent

section HighCurrentIncident

namespace ACS12.HighCurrent

theorem shorterCurrent_mul_reverse_zero {n : ℕ} (p D : ℝ) (a m : Fin n → ℝ) (i j : Fin n) :
    shorterCurrent p D a m i j * shorterCurrent p D a m j i = 0 := by
  by_cases hij : i = j
  · subst j
    rw [shorterCurrent_diagonal,zero_mul]
  · unfold shorterCurrent
    simp only [if_neg hij,if_neg (Ne.symm hij),halfArc_flip a hij]
    by_cases hShort : halfArc a i j < Real.pi / 2
    · rw [if_pos hShort,if_neg (by linarith only [hShort]),mul_zero]
    · rw [if_neg hShort,zero_mul]

theorem shorterCurrent_pair_abs {n : ℕ} (p : ℝ) {D : ℝ} (hD : 0 < D)
    (a m : Fin n → ℝ) (ha : StrictMono a) (ha₀ : ∀ i, 0 ≤ a i)
    (haπ : ∀ i, a i < 2 * Real.pi) (hm : ∀ i, 0 ≤ m i)
    {i j : Fin n} (hij : i ≠ j) :
    shorterCurrent p D a m i j + shorterCurrent p D a m j i =
      |(m i / D ^ (p + 1)) * (m j * angularKernel p (halfArc a i j))| := by
  have hFirst := shorterCurrent_nonneg p hD a m ha ha₀ haπ hm i j
  have hSecond := shorterCurrent_nonneg p hD a m ha ha₀ haπ hm j i
  have hProd := shorterCurrent_mul_reverse_zero p D a m i j
  have hAbs : shorterCurrent p D a m i j + shorterCurrent p D a m j i =
      |shorterCurrent p D a m i j - shorterCurrent p D a m j i| := by
    rcases mul_eq_zero.mp hProd with h | h
    · rw [h,zero_add,zero_sub,abs_neg,abs_of_nonneg hSecond]
    · rw [h,add_zero,sub_zero,abs_of_nonneg hFirst]
  rw [shorterCurrent_difference p D a m hij] at hAbs
  exact hAbs

end ACS12.HighCurrent

namespace ACS12.Configuration

open Finset HighCurrent

variable {n : ℕ} {α : ℝ} (F : ACS12.Configuration n α)

noncomputable def currentZeta (i j : Fin n) : ℝ :=
  |Real.cos (halfArc F.currentAngles i j)| /
    ((2 * F.radius) * Real.sin (halfArc F.currentAngles i j))

theorem currentZeta_nonneg {i j : Fin n} (hij : i ≠ j) : 0 ≤ F.currentZeta i j := by
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hij.symm
  unfold currentZeta
  exact div_nonneg (abs_nonneg _) (mul_pos (mul_pos (by norm_num) F.radius_pos)
    (Real.sin_pos_of_pos_of_lt_pi hArc.1 hArc.2)).le

theorem current_pair_identity {i j : Fin n} (hij : i ≠ j) :
    F.currentEdges i j + F.currentEdges j i =
      (F.currentMasses i * F.currentMasses j /
        ‖F.position (F.currentOrder j) - F.position (F.currentOrder i)‖ ^ α) * F.currentZeta i j := by
  have hD : 0 < 2 * F.radius := mul_pos (by norm_num) F.radius_pos
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hij.symm
  have hSin := Real.sin_pos_of_pos_of_lt_pi hArc.1 hArc.2
  have hi : 0 < F.currentMasses i := F.mass_pos (F.currentOrder i)
  have hj : 0 < F.currentMasses j := F.mass_pos (F.currentOrder j)
  have hChord := F.chord_eq_halfArc F.currentAngles F.currentOrder
    (fun k => F.phase_eq (F.currentOrder k)) hArc
  have hBase : 0 < (2 * F.radius) * Real.sin (halfArc F.currentAngles i j) := mul_pos hD hSin
  have hPower :
      (2 * F.radius) ^ (α + 1) * Real.sin (halfArc F.currentAngles i j) ^ (α + 1) =
        ((2 * F.radius) * Real.sin (halfArc F.currentAngles i j)) ^ α *
          ((2 * F.radius) * Real.sin (halfArc F.currentAngles i j)) := by
    rw [← Real.mul_rpow hD.le hSin.le,Real.rpow_add hBase,Real.rpow_one]
  unfold currentEdges
  rw [shorterCurrent_pair_abs α hD F.currentAngles F.currentMasses
    F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi
    (fun k => (F.mass_pos (F.currentOrder k)).le) hij,
    abs_mul,abs_div,abs_mul,abs_of_pos hi,abs_of_pos (Real.rpow_pos_of_pos hD _),abs_of_pos hj]
  have hK : |angularKernel α (halfArc F.currentAngles i j)| =
      |Real.cos (halfArc F.currentAngles i j)| /
        Real.sin (halfArc F.currentAngles i j) ^ (α + 1) := by
    unfold angularKernel
    rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos hSin _)]
  rw [hK,hChord]
  unfold currentZeta
  calc
    _ = (F.currentMasses i * F.currentMasses j * |Real.cos (halfArc F.currentAngles i j)|) /
        ((2 * F.radius) ^ (α + 1) * Real.sin (halfArc F.currentAngles i j) ^ (α + 1)) := by
      field_simp [(Real.rpow_pos_of_pos hD (α + 1)).ne',(Real.rpow_pos_of_pos hSin (α + 1)).ne']
    _ = _ := by
      rw [hPower]
      field_simp [hBase.ne',(Real.rpow_pos_of_pos hBase α).ne']

theorem currentZeta_chord_identity {i j : Fin n} (hij : i ≠ j) :
    1 / (2 * F.radius) ^ 2 + F.currentZeta i j ^ 2 =
      1 / ‖F.position (F.currentOrder j) - F.position (F.currentOrder i)‖ ^ 2 := by
  have hD : 0 < 2 * F.radius := mul_pos (by norm_num) F.radius_pos
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hij.symm
  have hSin := Real.sin_pos_of_pos_of_lt_pi hArc.1 hArc.2
  rw [F.chord_eq_halfArc F.currentAngles F.currentOrder (fun k => F.phase_eq (F.currentOrder k)) hArc]
  unfold currentZeta
  rw [div_pow,sq_abs]
  field_simp [hD.ne',F.radius_pos.ne',hSin.ne']
  linear_combination Real.sin_sq_add_cos_sq (halfArc F.currentAngles i j)

theorem current_incident_radial_bound (o : Fin n) :
    (∑ j ∈ univ.erase o,
      (F.currentMasses o * F.currentMasses j /
        ‖F.position (F.currentOrder j) - F.position (F.currentOrder o)‖ ^ α) * F.currentZeta o j) ≤
      2 * F.commonCurrent := by
  have h := F.current_total_incident_le o
  have hSum : (∑ j, F.currentEdges o j) + (∑ j, F.currentEdges j o) =
      ∑ j ∈ univ.erase o, (F.currentEdges o j + F.currentEdges j o) := by
    rw [sum_erase_eq_sub (mem_univ o),sum_add_distrib,F.currentEdges_diagonal,add_zero,sub_zero]
  rw [hSum] at h
  exact (sum_congr rfl (fun j hj => F.current_pair_identity (mem_erase.mp hj).1.symm)).symm ▸ h

end ACS12.Configuration

end HighCurrentIncident

section HighCurrentReweight

namespace ACS12.HighCurrent

open Finset

noncomputable def reweightedMass (p m d : ℝ) : ℝ := m * d ^ (4 - p)

theorem reweighted_row_identity {p m d : ℝ} (hd : 0 < d) :
    reweightedMass p m d * d ^ (-4 : ℝ) = m * d ^ (-p) := by
  unfold reweightedMass
  rw [mul_assoc,← Real.rpow_add hd,show 4 - p + -4 = -p by ring]

theorem reweightedMass_le {p m d : ℝ} (hp : 4 ≤ p) (hm : 0 ≤ m) (hd : 1 ≤ d) :
    reweightedMass p m d ≤ m := by
  unfold reweightedMass
  apply mul_le_of_le_one_right hm
  exact Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith only [hp])

theorem reweightedMass_nonneg {p m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) :
    0 ≤ reweightedMass p m d := mul_nonneg hm (Real.rpow_nonneg hd _)

theorem reweighted_total_mass_bound {ι : Type*} (s : Finset ι) (m d : ι → ℝ)
    (hm : ∀ i ∈ s, 0 < m i) (hd : ∀ i ∈ s, 0 < d i)
    (hU : 0 < ∑ i ∈ s, m i) {p : ℝ} (hp : 4 ≤ p) :
    (∑ i ∈ s, reweightedMass p (m i) (d i)) ≤
      (∑ i ∈ s, m i) ^ (4 / p) * (∑ i ∈ s, m i * (d i) ^ (-p)) ^ (1 - 4 / p) := by
  let U := ∑ i ∈ s, m i
  let C := ∑ i ∈ s, m i * (d i) ^ (-p)
  let β := 1 - 4 / p
  let w (i : ι) := m i / U
  let X (i : ι) := (d i) ^ (-p)
  have hp₀ : 0 < p := by linarith only [hp]
  have hβ : 0 ≤ β := by
    unfold β
    have h := (div_le_one hp₀).mpr hp
    linarith only [h]
  have hβ₁ : β ≤ 1 := by
    unfold β
    have h := div_pos (by norm_num : (0 : ℝ) < 4) hp₀
    linarith only [h]
  have hw (i : ι) (hi : i ∈ s) : 0 ≤ w i := div_nonneg (hm i hi).le hU.le
  have hw₁ : ∑ i ∈ s, w i = 1 := by
    unfold w
    rw [← sum_div,div_self hU.ne']
  have hX (i : ι) (hi : i ∈ s) : 0 ≤ X i := (Real.rpow_pos_of_pos (hd i hi) _).le
  have hJ := (Real.concaveOn_rpow hβ hβ₁).le_map_sum hw hw₁ hX
  simp only [smul_eq_mul] at hJ
  have hPower (i : ι) (hi : i ∈ s) : X i ^ β = (d i) ^ (4 - p) := by
    unfold X β
    rw [← Real.rpow_mul (hd i hi).le]
    congr 1
    field_simp [hp₀.ne']
    ring
  have hLeft : (∑ i ∈ s, w i * X i ^ β) =
      (∑ i ∈ s, reweightedMass p (m i) (d i)) / U := by
    unfold w reweightedMass
    simp_rw [sum_div]
    apply sum_congr rfl
    intro i hi
    rw [hPower i hi]
    ring
  have hRight : (∑ i ∈ s, w i * X i) = C / U := by
    unfold w C X
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [hLeft,hRight] at hJ
  have hC : 0 ≤ C := sum_nonneg fun i hi => mul_nonneg (hm i hi).le (hX i hi)
  have hNormalize : (C / U) ^ β * U = U ^ (4 / p) * C ^ β := by
    rw [Real.div_rpow hC hU.le]
    have hPowers : U ^ (4 / p) * U ^ β = U := by
      rw [← Real.rpow_add hU,show 4 / p + β = 1 by unfold β; ring,Real.rpow_one]
    calc
      _ = (C ^ β / U ^ β) * (U ^ (4 / p) * U ^ β) := by rw [hPowers]
      _ = U ^ (4 / p) * ((C ^ β / U ^ β) * U ^ β) := by ring
      _ = U ^ (4 / p) * C ^ β := by
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hU β).ne']
  have h := (div_le_iff₀ hU).mp hJ
  rw [hNormalize] at h
  exact h

end ACS12.HighCurrent

end HighCurrentReweight

section HighCutNodeDecomposition

namespace ACS12.HighCurrent

open Finset

theorem cutIndicator_end (a b : ℝ) : cutIndicator a b b = 0 := by
  unfold cutIndicator
  by_cases h : a ≤ b
  · simp only [h,le_refl,if_true,not_lt.mpr h,if_false]
    ring
  · simp only [h,le_refl,if_true,lt_of_not_ge h,if_false]
    ring

theorem cutFlux_node_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (J : ι → ι → ℝ) (hx : Function.Injective x) (hDiag : ∀ i, J i i = 0) (o : ι) :
    cutFlux x J (x o) = (∑ j, J o j) +
      ∑ i ∈ univ.erase o, ∑ j ∈ univ.erase o, J i j * cutIndicator (x i) (x j) (x o) := by
  have hRoot : (∑ j, J o j * cutIndicator (x o) (x j) (x o)) = ∑ j, J o j := by
    apply sum_congr rfl
    intro j _
    by_cases hjo : j = o
    · subst j
      rw [hDiag,zero_mul]
    · rw [cutIndicator_start (fun h => hjo (hx h).symm),mul_one]
  have hOther (i : ι) : (∑ j, J i j * cutIndicator (x i) (x j) (x o)) =
      ∑ j ∈ univ.erase o, J i j * cutIndicator (x i) (x j) (x o) := by
    rw [sum_erase_eq_sub (mem_univ o),cutIndicator_end,mul_zero,sub_zero]
  unfold cutFlux
  rw [← sum_erase_add univ (fun i => ∑ j, J i j * cutIndicator (x i) (x j) (x o)) (mem_univ o),hRoot]
  rw [sum_congr rfl (fun i _ => hOther i)]
  ring

end ACS12.HighCurrent

end HighCutNodeDecomposition

section HighPhysicalReweight

namespace ACS12.HighCurrent

theorem reweighted_row_div_identity {p m d : ℝ} (hd : 0 < d) :
    reweightedMass p m d / d ^ (4 : ℕ) = m / d ^ p := by
  have h := reweighted_row_identity (p := p) (m := m) hd
  rw [Real.rpow_neg hd.le,Real.rpow_ofNat,Real.rpow_neg hd.le] at h
  simpa only [div_eq_mul_inv] using h

end ACS12.HighCurrent

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {α : ℝ} (F : ACS12.Configuration n α)

noncomputable def currentChord (o j : Fin n) : ℝ :=
  ‖F.position (F.currentOrder j) - F.position (F.currentOrder o)‖

noncomputable def currentReweightedMass (o j : Fin n) : ℝ :=
  reweightedMass α (F.currentMasses j) (F.currentChord o j)

noncomputable def currentReweightedTotal (o : Fin n) : ℝ :=
  ∑ j ∈ univ.erase o, F.currentReweightedMass o j

theorem currentChord_pos {o j : Fin n} (hjo : j ≠ o) : 0 < F.currentChord o j :=
  F.chord_pos (F.currentOrder.injective.ne hjo)

theorem currentReweighted_row_identity {o j : Fin n} (hjo : j ≠ o) :
    F.currentReweightedMass o j / F.currentChord o j ^ (4 : ℕ) =
      F.currentMasses j / F.currentChord o j ^ α :=
  reweighted_row_div_identity (F.currentChord_pos hjo)

theorem currentReweighted_radial (o : Fin n) :
    (∑ j ∈ univ.erase o, F.currentReweightedMass o j / F.currentChord o j ^ (4 : ℕ)) =
      2 * F.coefficient * F.radius ^ 2 := by
  have hSum : (∑ j ∈ univ.erase o, F.currentMasses j / F.currentChord o j ^ α) =
      ∑ j ∈ univ.erase (F.currentOrder o),
        F.mass j / ‖F.position j - F.position (F.currentOrder o)‖ ^ α := by
    unfold currentMasses currentChord
    rw [sum_erase_eq_sub (mem_univ o),sum_erase_eq_sub (mem_univ (F.currentOrder o))]
    exact congrArg (fun v : ℝ => v -
      F.mass (F.currentOrder o) / ‖F.position (F.currentOrder o) - F.position (F.currentOrder o)‖ ^ α)
      (Equiv.sum_comp F.currentOrder (fun j => F.mass j / ‖F.position j - F.position (F.currentOrder o)‖ ^ α))
  rw [sum_congr rfl (fun j hj => F.currentReweighted_row_identity (mem_erase.mp hj).1),hSum,F.radial_row]

theorem currentReweighted_incident (o : Fin n) :
    F.currentMasses o *
      (∑ j ∈ univ.erase o, (F.currentReweightedMass o j / F.currentChord o j ^ (4 : ℕ)) * F.currentZeta o j) ≤
      2 * F.commonCurrent := by
  have hEq : F.currentMasses o *
      (∑ j ∈ univ.erase o, (F.currentReweightedMass o j / F.currentChord o j ^ (4 : ℕ)) * F.currentZeta o j) =
      ∑ j ∈ univ.erase o,
        (F.currentMasses o * F.currentMasses j / F.currentChord o j ^ α) * F.currentZeta o j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [F.currentReweighted_row_identity (mem_erase.mp hj).1]
    ring
  rw [hEq]
  exact F.current_incident_radial_bound o

end ACS12.Configuration

end HighPhysicalReweight

section HighPhysicalReweightedMoment

namespace ACS12.Configuration

open Finset HighCurrent Pressure
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

theorem radialUnitSource_reweightedTotal_holder (hn : 2 ≤ n) (hp : 4 ≤ p) (o : Fin n) :
    let G := F.radialUnitSource hn o
    G.currentReweightedTotal (G.currentOrder.symm o) ≤ (massTotal G.mass - 1) ^ (4 / p) := by
  let G := F.radialUnitSource hn o
  let r := G.currentOrder.symm o
  have hp₀ : 0 < p := by linarith only [hp]
  have hRoot : G.currentMasses r = 1 := by
    simp only [currentMasses,Function.comp_apply,r,Equiv.apply_symm_apply]
    exact F.radialUnitSource_root hn o
  have hU : (∑ j ∈ univ.erase r, G.currentMasses j) = massTotal G.mass - 1 := by
    rw [sum_erase_eq_sub (mem_univ r),hRoot]
    exact congrArg (fun v : ℝ => v - 1) (Equiv.sum_comp G.currentOrder G.mass)
  have hM := F.radialUnitSource_totalMass_ge_two hn o
  have hU₀ : 0 < ∑ j ∈ univ.erase r, G.currentMasses j := by
    rw [hU]
    linarith only [hM]
  have hLevel : 2 * G.coefficient * G.radius ^ (2 : ℕ) = 1 := by
    rw [← G.radial_row o]
    exact F.radialUnitSource_radial hn hp₀ o o
  have hC : (∑ j ∈ univ.erase r, G.currentMasses j * G.currentChord r j ^ (-p)) = 1 := by
    calc
      _ = ∑ j ∈ univ.erase r, G.currentReweightedMass r j / G.currentChord r j ^ (4 : ℕ) := by
        apply sum_congr rfl
        intro j hj
        rw [G.currentReweighted_row_identity (mem_erase.mp hj).1,Real.rpow_neg (G.currentChord_pos (mem_erase.mp hj).1).le]
        ring
      _ = 1 := by rw [G.currentReweighted_radial,hLevel]
  have h := reweighted_total_mass_bound (univ.erase r) G.currentMasses (G.currentChord r)
    (fun j _ => G.mass_pos (G.currentOrder j)) (fun j hj => G.currentChord_pos (mem_erase.mp hj).1) hU₀ hp
  rw [hU,hC,Real.one_rpow,mul_one] at h
  exact h

end ACS12.Configuration

end HighPhysicalReweightedMoment
