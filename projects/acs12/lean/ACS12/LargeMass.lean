import ACS12.Rank
import ACS12.Flow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The stronger lower mass bound from exponent four onwards. -/

section HighUnitPacking

namespace ACS12

open Finset Set CenteredCircle.AllN
set_option backward.isDefEq.respectTransparency false

theorem unitRay_chord_le (x y : ℝ) : ‖unitRay x - unitRay y‖ ≤ |x - y| := by
  have hId : (unitRay (x - y) - 1) * unitRay y = unitRay x - unitRay y := by
    rw [sub_mul,one_mul,← unitRay_add,sub_add_cancel]
  have hE := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  have hExp : Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) = unitRay (x - y) := by
    unfold unitRay
    rw [mul_comm]
  rw [hExp,Real.norm_eq_abs] at hE
  rw [← hId,norm_mul,norm_unitRay,mul_one]
  exact hE

namespace Configuration

variable {n : ℕ} {α : ℝ} (F : Configuration n α)

theorem radialUnitSource_mass_le_chord (hn : 2 ≤ n) (hα : 1 ≤ α) (o : Fin n)
    (hMax : ∀ i, F.mass i ≤ F.mass o) (i j : Fin n) (hji : j ≠ i) :
    (F.radialUnitSource hn o).mass j ≤
      ‖(F.radialUnitSource hn o).position j - (F.radialUnitSource hn o).position i‖ := by
  let G := F.radialUnitSource hn o
  have hα₀ : 0 < α := zero_lt_one.trans_le hα
  have hUpper := F.radialUnitSource_upper_chord hn hα₀ o i j hji
  have hMax₁ := F.radialUnitSource_maximum hn o hMax j
  by_cases hd : ‖G.position j - G.position i‖ ≤ 1
  · have hPow : ‖G.position j - G.position i‖ ^ α ≤ ‖G.position j - G.position i‖ := by
      have h := Real.rpow_le_rpow_of_exponent_ge (G.chord_pos hji) hd hα
      simpa only [Real.rpow_one] using h
    exact hUpper.trans hPow
  · exact hMax₁.trans (le_of_not_ge hd)

end Configuration

namespace Configuration

end Configuration

end ACS12

end HighUnitPacking

section FiveAngle

namespace ACS12

theorem sqrt_five_lower : (38 / 17 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem five_sin_sq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
  have hTrig := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at hTrig
  have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith only [hTrig,hSq]

end ACS12

end FiveAngle

section HighCurrentArc

namespace ACS12.HighCurrent

set_option backward.isDefEq.respectTransparency false

open Set

noncomputable def circleCurrentZeta (D s : ℝ) : ℝ :=
  Real.cos (s / D) / (D * Real.sin (s / D))

theorem circleCurrentZeta_deriv {D s : ℝ} (hD : 0 < D)
    (hs : 0 < s) (hsπ : s ≤ Real.pi * D / 2) :
    HasDerivAt (circleCurrentZeta D) (-(1 / D ^ 2 + circleCurrentZeta D s ^ 2)) s := by
  have hA : 0 < s / D := div_pos hs hD
  have hB : s / D ≤ Real.pi / 2 := (div_le_iff₀ hD).mpr (by linarith only [hsπ])
  have hSin := Real.sin_pos_of_pos_of_lt_pi hA (lt_of_le_of_lt hB (by linarith only [Real.pi_pos]))
  have hArg : HasDerivAt (fun u : ℝ => u / D) (1 / D) s :=
    (hasDerivAt_id s).div_const D
  have hCosD := (Real.hasDerivAt_cos (s / D)).comp s hArg
  have hSinD := ((Real.hasDerivAt_sin (s / D)).comp s hArg).const_mul D
  simp only [Function.comp_apply] at hCosD hSinD
  have hDeriv := hCosD.div hSinD (mul_pos hD hSin).ne'
  unfold circleCurrentZeta
  refine hDeriv.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp [hD.ne',hSin.ne']
  nlinarith only [Real.sin_sq_add_cos_sq (s / D)]

theorem circleCurrentZeta_nonneg {D s : ℝ} (hD : 0 < D)
    (hs : 0 < s) (hsπ : s ≤ Real.pi * D / 2) : 0 ≤ circleCurrentZeta D s := by
  have hA : 0 < s / D := div_pos hs hD
  have hB : s / D ≤ Real.pi / 2 := (div_le_iff₀ hD).mpr (by linarith only [hsπ])
  have hSin := Real.sin_pos_of_pos_of_lt_pi hA (lt_of_le_of_lt hB (by linarith only [Real.pi_pos]))
  have hCos := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hA,Real.pi_pos],hB⟩
  exact div_nonneg hCos (mul_pos hD hSin).le

theorem circleCurrentZeta_end {D : ℝ} (hD : 0 < D) :
    circleCurrentZeta D (Real.pi * D / 2) = 0 := by
  have hArg : (Real.pi * D / 2) / D = Real.pi / 2 := by field_simp
  simp only [circleCurrentZeta,hArg,Real.cos_pi_div_two,zero_div]

theorem circleCurrentZeta_continuousOn {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    ContinuousOn (circleCurrentZeta D) (Icc a (Real.pi * D / 2)) :=
  fun _s hs => (circleCurrentZeta_deriv hD (ha.trans_le hs.1) hs.2).continuousAt.continuousWithinAt

theorem circleCurrentZeta_antitone {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    AntitoneOn (circleCurrentZeta D) (Icc a (Real.pi * D / 2)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (circleCurrentZeta_continuousOn hD ha)
  · intro s hs
    have h := interior_subset hs
    exact (circleCurrentZeta_deriv hD (ha.trans_le h.1) h.2).hasDerivWithinAt
  · intro s _
    exact neg_nonpos.mpr (add_nonneg (by positivity) (sq_nonneg _))

end ACS12.HighCurrent

end HighCurrentArc

section HighPhysicalArc

namespace ACS12.Configuration

open HighCurrent Set CenteredCircle.AllN
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {α : ℝ} (F : ACS12.Configuration n α)

noncomputable def currentForwardArc (o j : Fin n) : ℝ :=
  (2 * F.radius) * halfArc F.currentAngles o j

noncomputable def currentBackwardArc (o j : Fin n) : ℝ :=
  (2 * F.radius) * (Real.pi - halfArc F.currentAngles o j)

theorem currentArc_position (o j : Fin n) :
    F.position (F.currentOrder j) = F.center +
      ((F.radius : ℂ) * unitRay (F.currentAngles o)) *
        unitRay (2 * halfArc F.currentAngles o j) := by
  rw [F.phase_eq]
  change F.center + (F.radius : ℂ) * unitRay (F.currentAngles j) = _
  rw [halfArc_phase,mul_assoc,← unitRay_add]
  congr 2
  ring_nf

theorem currentForwardArc_pair_chord (o j k : Fin n) :
    ‖F.position (F.currentOrder j) - F.position (F.currentOrder k)‖ ≤
      |F.currentForwardArc o j - F.currentForwardArc o k| := by
  rw [F.currentArc_position o j,F.currentArc_position o k,add_sub_add_left_eq_sub,
    ← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg F.radius_pos.le,
    norm_unitRay,mul_one]
  have h := mul_le_mul_of_nonneg_left
    (unitRay_chord_le (2 * halfArc F.currentAngles o j) (2 * halfArc F.currentAngles o k)) F.radius_pos.le
  have hAbs : |F.currentForwardArc o j - F.currentForwardArc o k| =
      F.radius * |2 * halfArc F.currentAngles o j - 2 * halfArc F.currentAngles o k| := by
    unfold currentForwardArc
    rw [show (2 * F.radius) * halfArc F.currentAngles o j -
      (2 * F.radius) * halfArc F.currentAngles o k =
      F.radius * (2 * halfArc F.currentAngles o j - 2 * halfArc F.currentAngles o k) by ring,
      abs_mul,abs_of_pos F.radius_pos]
  rwa [hAbs]

theorem currentBackwardArc_pair_chord (o j k : Fin n) :
    ‖F.position (F.currentOrder j) - F.position (F.currentOrder k)‖ ≤
      |F.currentBackwardArc o j - F.currentBackwardArc o k| := by
  have h := F.currentForwardArc_pair_chord o j k
  have hAbs : |F.currentBackwardArc o j - F.currentBackwardArc o k| =
      |F.currentForwardArc o j - F.currentForwardArc o k| := by
    unfold currentBackwardArc currentForwardArc
    rw [show (2 * F.radius) * (Real.pi - halfArc F.currentAngles o j) -
      (2 * F.radius) * (Real.pi - halfArc F.currentAngles o k) =
      -((2 * F.radius) * halfArc F.currentAngles o j -
        (2 * F.radius) * halfArc F.currentAngles o k) by ring,abs_neg]
  rwa [hAbs]

theorem currentForwardArc_root_chord {o j : Fin n} (hjo : j ≠ o) :
    ‖F.position (F.currentOrder j) - F.position (F.currentOrder o)‖ ≤ F.currentForwardArc o j := by
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hjo
  rw [F.chord_eq_halfArc F.currentAngles F.currentOrder (fun k => F.phase_eq (F.currentOrder k)) hArc]
  exact mul_le_mul_of_nonneg_left (Real.sin_le hArc.1.le) (mul_nonneg (by norm_num) F.radius_pos.le)

theorem currentBackwardArc_root_chord {o j : Fin n} (hjo : j ≠ o) :
    ‖F.position (F.currentOrder j) - F.position (F.currentOrder o)‖ ≤ F.currentBackwardArc o j := by
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hjo
  rw [F.chord_eq_halfArc F.currentAngles F.currentOrder (fun k => F.phase_eq (F.currentOrder k)) hArc]
  have hSin := Real.sin_le (sub_pos.mpr hArc.2).le
  rw [Real.sin_pi_sub] at hSin
  exact mul_le_mul_of_nonneg_left hSin (mul_nonneg (by norm_num) F.radius_pos.le)

end ACS12.Configuration

end HighPhysicalArc

section HighPhysicalHumpArc

namespace ACS12.Configuration

open HighCurrent Set
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {α : ℝ} (F : ACS12.Configuration n α)

theorem currentZeta_forward {o j : Fin n} (hjo : j ≠ o)
    (hSide : halfArc F.currentAngles o j ≤ Real.pi / 2) :
    F.currentZeta o j = circleCurrentZeta (2 * F.radius) (F.currentForwardArc o j) := by
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hjo
  have hCos := Real.cos_nonneg_of_mem_Icc
    (show halfArc F.currentAngles o j ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by
      constructor <;> linarith only [hArc.1,hSide,Real.pi_pos])
  have hD : 0 < 2 * F.radius := mul_pos (by norm_num) F.radius_pos
  have hArg : F.currentForwardArc o j / (2 * F.radius) = halfArc F.currentAngles o j := by
    unfold currentForwardArc
    exact mul_div_cancel_left₀ _ hD.ne'
  simp only [currentZeta,circleCurrentZeta,hArg,abs_of_nonneg hCos]

theorem currentZeta_backward {o j : Fin n} (hjo : j ≠ o)
    (hSide : Real.pi / 2 ≤ halfArc F.currentAngles o j) :
    F.currentZeta o j = circleCurrentZeta (2 * F.radius) (F.currentBackwardArc o j) := by
  have hArc := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hjo
  have hCos := Real.cos_nonpos_of_pi_div_two_le_of_le hSide (by linarith only [hArc.2,Real.pi_pos])
  have hD : 0 < 2 * F.radius := mul_pos (by norm_num) F.radius_pos
  have hArg : F.currentBackwardArc o j / (2 * F.radius) = Real.pi - halfArc F.currentAngles o j := by
    unfold currentBackwardArc
    exact mul_div_cancel_left₀ _ hD.ne'
  simp only [currentZeta,circleCurrentZeta,hArg,Real.cos_pi_sub,Real.sin_pi_sub,abs_of_nonpos hCos]

theorem currentForwardArc_half_bounds {o j : Fin n} (hjo : j ≠ o)
    (hChord : 1 ≤ ‖F.position (F.currentOrder j) - F.position (F.currentOrder o)‖)
    (hSide : halfArc F.currentAngles o j ≤ Real.pi / 2) :
    F.currentForwardArc o j ∈ Icc 1 (Real.pi * (2 * F.radius) / 2) := by
  constructor
  · exact hChord.trans (F.currentForwardArc_root_chord hjo)
  · unfold currentForwardArc
    have h := mul_le_mul_of_nonneg_left hSide
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) F.radius_pos.le)
    linarith only [h]

theorem currentBackwardArc_half_bounds {o j : Fin n} (hjo : j ≠ o)
    (hChord : 1 ≤ ‖F.position (F.currentOrder j) - F.position (F.currentOrder o)‖)
    (hSide : Real.pi / 2 ≤ halfArc F.currentAngles o j) :
    F.currentBackwardArc o j ∈ Icc 1 (Real.pi * (2 * F.radius) / 2) := by
  constructor
  · exact hChord.trans (F.currentBackwardArc_root_chord hjo)
  · unfold currentBackwardArc
    have h := mul_le_mul_of_nonneg_left (show Real.pi - halfArc F.currentAngles o j ≤ Real.pi / 2 by linarith only [hSide])
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) F.radius_pos.le)
    linarith only [h]

end ACS12.Configuration

end HighPhysicalHumpArc

section QuarticStartRadius

namespace ACS12.Configuration

open Finset

private theorem quarticStart_two_four_ranks {n : ℕ} [NeZero n] {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 0 < p) {q : ℝ} (hq : 0 < q) (hMin : ∀ j, q ≤ F.mass j)
    (hLevel : 2 * F.coefficient * F.radius ^ 2 = 1) :
    (2 * q) / (2 * F.radius * Real.sin (Real.pi / n)) ^ p +
      (2 * q) / (2 * F.radius) ^ p ≤ 1 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁ : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hp₁ : 0 < p + 1 := by linarith
  have hR : 0 < 2 * F.radius := mul_pos zero_lt_two F.radius_pos
  let D := 2 * F.radius * Real.sin (Real.pi / (n : ℝ))
  have hD : 0 < D := by
    unfold D
    apply mul_pos hR
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hN).mpr (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hN₁)]))
  have hFirst : ((1 : Fin n) : ℕ) = 1 :=
    (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hLast : ((-1 : Fin n) : ℕ) = n - 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp
  have hFirst0 : (1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  have hLast0 : (-1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  have hDistinct : (1 : Fin n) ≠ -1 := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hFirstReal : ((1 : Fin n) : ℝ) = 1 := by exact_mod_cast hFirst
  have hLastReal : ((-1 : Fin n) : ℝ) = (n : ℝ) - 1 := by
    change (((-1 : Fin n) : ℕ) : ℝ) = (n : ℝ) - 1
    rw [hLast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let A (k : Fin n) := Rank.meanRoot p F.mass ^ (p + 1) /
    (2 * F.radius * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ p
  have hAFirst : A 1 = Rank.meanRoot p F.mass ^ (p + 1) / D ^ p := by
    simp only [A, D, hFirstReal, mul_one]
  have hALast : A (-1) = Rank.meanRoot p F.mass ^ (p + 1) / D ^ p := by
    unfold A D
    rw [hLastReal, show Real.pi * ((n : ℝ) - 1) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) by
      field_simp [hN.ne'], Real.sin_pi_sub]
  have hRoot : q ^ (1 / (p + 1)) ≤ Rank.meanRoot p F.mass := by
    unfold Rank.meanRoot
    apply (le_div_iff₀ hN).mpr
    calc
      q ^ (1 / (p + 1)) * (n : ℝ) = ∑ _ : Fin n, q ^ (1 / (p + 1)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => Real.rpow_le_rpow hq.le (hMin i) (by positivity)
  have hWeight : q ≤ Rank.meanRoot p F.mass ^ (p + 1) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hRoot hp₁.le
    rwa [← Real.rpow_mul hq.le, one_div_mul_cancel hp₁.ne', Real.rpow_one] at h
  have hNonneg (k : Fin n) : 0 ≤ A k := by
    have ht0 : 0 ≤ Real.pi * (k : ℝ) / (n : ℝ) := by positivity
    have htπ : Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi := by
      apply (div_le_iff₀ hN).mpr
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k.isLt.le) Real.pi_pos.le
    exact div_nonneg
      (Real.rpow_nonneg ((Real.rpow_nonneg hq.le _).trans hRoot) _)
      (Real.rpow_nonneg (mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ)) _)
  have hSub : ({1, -1} : Finset (Fin n)) ⊆ univ.erase 0 := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mem_erase.mpr ⟨hFirst0, mem_univ _⟩
    · exact mem_erase.mpr ⟨hLast0, mem_univ _⟩
  let S := (univ : Finset (Fin n)).erase 0
  let T : Finset (Fin n) := {1, -1}
  let R := 2 * F.radius
  have hT : T ⊆ S := hSub
  have hSplit : (∑ k ∈ S \ T, A k) + (∑ k ∈ T, A k) = ∑ k ∈ S, A k :=
    sum_sdiff hT
  have hRow := Rank.referenceRow_le hp.le F
  rw [hLevel] at hRow
  change (∑ k ∈ S, A k) ≤ 1 at hRow
  have hPair : (2 * q) / D ^ p ≤ ∑ k ∈ T, A k := by
    dsimp only [T]
    rw [sum_pair hDistinct, hAFirst, hALast, two_mul, add_div]
    gcongr
  have hCard : 2 ≤ (S \ T).card := by
    rw [card_sdiff, inter_eq_left.mpr hT]
    have h₁ : S.card = n - 1 := by simp [S]
    have h₂ : T.card = 2 := by simp [T, hDistinct]
    omega
  have hTerm (k : Fin n) (hk : k ∈ S \ T) : q / R ^ p ≤ A k := by
    have hk₀ : k ≠ 0 := (mem_erase.mp ((mem_sdiff.mp hk).1)).1
    have ht0 : 0 < Real.pi * (k : ℝ) / (n : ℝ) := by
      have hk' : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk₀ (Fin.ext h))
      positivity
    have htπ : Real.pi * (k : ℝ) / (n : ℝ) < Real.pi := by
      apply (div_lt_iff₀ hN).mpr
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr k.isLt) Real.pi_pos
    have hs₀ := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    have hDen := Real.rpow_le_rpow (mul_nonneg hR.le hs₀.le)
      (mul_le_of_le_one_right hR.le (Real.sin_le_one _)) hp.le
    exact (div_le_div_of_nonneg_left hq.le (Real.rpow_pos_of_pos (mul_pos hR hs₀) _) hDen).trans
      (div_le_div_of_nonneg_right hWeight (Real.rpow_nonneg (mul_nonneg hR.le hs₀.le) _))
  have hTail : (2 * q) / R ^ p ≤ ∑ k ∈ S \ T, A k := by
    have h := sum_le_sum (fun k hk => hTerm k hk)
    rw [sum_const, nsmul_eq_mul] at h
    have h₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ ((S \ T).card : ℝ) by exact_mod_cast hCard)
      (div_nonneg hq.le (Real.rpow_nonneg hR.le p))
    rw [← mul_div_assoc] at h₂
    exact h₂.trans h
  linarith only [hSplit, hRow, hPair, hTail]

private theorem quarticStart_eta_from_ranks {p R q v : ℝ} (hp : 4 ≤ p) (hR : 0 < R)
    (hq : 0 < q) (hv : 0 < v) (hv₄ : v ^ 4 ≤ 3 / 25)
    (hRow : (2 * q) / (R * v) ^ p + (2 * q) / R ^ p ≤ 1) :
    (4 * q) ^ (4 / p) / R ^ 4 ≤ 3 / 14 := by
  let a := p / 4
  let E := (4 * q) ^ (4 / p) / R ^ 4
  have ha₁ : 1 ≤ a := by dsimp only [a]; linarith
  have ha : 0 < a := by linarith
  have hp₀ : 0 < p := by linarith
  have hqR : 0 < 4 * q := mul_pos (by norm_num) hq
  have hRpow := Real.rpow_pos_of_pos hR p
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hEb : E ^ a = (4 * q) / R ^ p := by
    unfold E a
    rw [Real.div_rpow (Real.rpow_nonneg hqR.le _) (pow_nonneg hR.le _),
      ← Real.rpow_mul hqR.le, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    rw [show (4 / p) * (p / 4) = 1 by field_simp [hp₀.ne'], Real.rpow_one]
    congr 1
    push_cast
    ring_nf
  have hInv : (25 / 3 : ℝ) ≤ (v ^ 4)⁻¹ := by
    rw [← one_div (v ^ 4), le_div_iff₀ (pow_pos hv 4)]
    nlinarith only [hv₄]
  have hPow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 25 / 3) hInv ha.le
  have hV : ((v ^ 4)⁻¹) ^ a = (v ^ p)⁻¹ := by
    rw [Real.inv_rpow (pow_nonneg hv.le _), ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    congr 2
    dsimp only [a]
    push_cast
    ring
  rw [hV] at hPow
  have hMean : (14 / 3 : ℝ) ^ a ≤ (((25 / 3 : ℝ) ^ a) + 1) / 2 := by
    have h := (convexOn_rpow ha₁).2
      (show (25 / 3 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at h
    rw [show (1 / 2 : ℝ) * (25 / 3) + 1 / 2 * 1 = 14 / 3 by norm_num] at h
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left (hMean.trans (by linarith only [hPow] :
    (((25 / 3 : ℝ) ^ a) + 1) / 2 ≤ ((v ^ p)⁻¹ + 1) / 2))
    (Real.rpow_nonneg hE a)
  have hExact : E ^ a * (((v ^ p)⁻¹ + 1) / 2) =
      (2 * q) / (R * v) ^ p + (2 * q) / R ^ p := by
    rw [hEb, Real.mul_rpow hR.le hv.le]
    field_simp [hRpow.ne', (Real.rpow_pos_of_pos hv p).ne']
    ring
  rw [hExact, ← Real.mul_rpow hE (by norm_num : (0 : ℝ) ≤ 14 / 3)] at h
  have hOne := h.trans hRow
  by_contra! hBad
  have hlt : 1 < E * (14 / 3) := by
    change 3 / 14 < E at hBad
    linarith only [hBad]
  have hStrict := Real.rpow_lt_rpow zero_le_one hlt ha
  rw [Real.one_rpow] at hStrict
  exact hStrict.not_ge hOne

theorem quarticStart_eta_square {n : ℕ} [NeZero n] {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 4 ≤ p) {q : ℝ} (hq : 0 < q) (hMin : ∀ j, q ≤ F.mass j)
    (hLevel : 2 * F.coefficient * F.radius ^ 2 = 1) :
    (4 * q) ^ (4 / p) / (2 * F.radius) ^ 4 ≤ 3 / 14 := by
  let v := Real.sin (Real.pi / n)
  have hN : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN₀ : 0 < (n : ℝ) := by linarith
  have hv : 0 < v := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hN₀).mpr (by
      nlinarith only [mul_pos Real.pi_pos (show 0 < (n : ℝ) - 1 by linarith)]))
  have ht5 : Real.pi / (n : ℝ) ≤ Real.pi / 5 := by gcongr
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi / (n : ℝ) by
      linarith only [Real.pi_pos, show 0 ≤ Real.pi / (n : ℝ) by positivity])
    (show Real.pi / 5 ≤ Real.pi / 2 by linarith [Real.pi_pos]) ht5
  have hVsq := pow_le_pow_left₀ hv.le hs 2
  rw [five_sin_sq] at hVsq
  have hVpow := pow_le_pow_left₀ (sq_nonneg v) hVsq 2
  have hv₄ : v ^ 4 ≤ 3 / 25 := by
    nlinarith only [hVpow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sqrt_five_lower]
  exact quarticStart_eta_from_ranks hp (mul_pos zero_lt_two F.radius_pos) hq hv hv₄
    (quarticStart_two_four_ranks F hn (by linarith) hq hMin hLevel)

end ACS12.Configuration

end QuarticStartRadius
