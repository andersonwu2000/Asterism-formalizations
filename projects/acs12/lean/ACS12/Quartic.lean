import ACS12.Dispersion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Quartic comparisons on arcs and their incident tangents. -/

section PressurePathMass

namespace ACS12.Pressure

noncomputable def pathMassDistance (m : ℕ → ℝ) (k : ℕ) : ℝ :=
  m 0 + m k + 2 * ∑ j ∈ Finset.range (k - 1), m (j + 1)

end ACS12.Pressure

end PressurePathMass

section PressureMidpointPaths

namespace ACS12.Pressure

open CenteredCircle.AllN
open NativeCells (massCells center)

def forwardPathLength {n : ℕ} (i j : Fin n) : ℕ :=
  if i < j then j.val - i.val else n + j.val - i.val

theorem forwardPathLength_bounds {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    0 < forwardPathLength i j ∧ forwardPathLength i j < n := by
  have hij : i.val ≠ j.val := fun h' => h (Fin.ext h'.symm)
  unfold forwardPathLength
  split_ifs with h' <;> simp only [Fin.lt_def] at h' <;> omega

noncomputable def periodicPathMass {n : ℕ} [NeZero n] (m : Fin n → ℝ) (k : ℕ) : ℝ :=
  m ⟨k % n,Nat.mod_lt k (NeZero.pos n)⟩

private theorem periodicPathMass_add_period {n : ℕ} [NeZero n] (m : Fin n → ℝ) (k : ℕ) :
    periodicPathMass m (n + k) = periodicPathMass m k := by
  unfold periodicPathMass
  congr 1
  apply Fin.ext
  simp only [Nat.add_mod_left]

theorem periodicPathMass_in_range {n : ℕ} [NeZero n] (m : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    periodicPathMass m k = m ⟨k,hk⟩ := by
  unfold periodicPathMass
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hk)

private noncomputable def periodicMassEdges {n : ℕ} [NeZero n] (m : Fin n → ℝ) (j : ℕ) : ℝ :=
  (2 * Real.pi / massTotal m) * ∑ k ∈ Finset.range j, periodicPathMass m k

private theorem periodicMassEdges_eq {n : ℕ} [NeZero n] (m : Fin n → ℝ) {j : ℕ} (hj : j ≤ n) :
    periodicMassEdges m j = massCells (massWeight m) j := by
  unfold periodicMassEdges massCells
  rw [div_mul_eq_mul_div,mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < n := (Finset.mem_range.mp hk).trans_le hj
  change periodicPathMass m k / massTotal m =
    if h : k < n then massWeight m ⟨k,h⟩ else 0
  rw [dif_pos hk',periodicPathMass_in_range m hk']
  rfl

private theorem periodicMassEdges_add_period {n : ℕ} [NeZero n] {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (j : ℕ) :
    periodicMassEdges m (n + j) = 2 * Real.pi + periodicMassEdges m j := by
  unfold periodicMassEdges
  rw [Finset.sum_range_add]
  simp only [periodicPathMass_add_period,mul_add]
  congr 1
  change periodicMassEdges m n = 2 * Real.pi
  rw [periodicMassEdges_eq m le_rfl,NativeCells.massCells_end (massWeight_sum_one (NeZero.pos n) hm)]

private theorem periodicMassCenter_eq {n : ℕ} [NeZero n] (m : Fin n → ℝ) (i : Fin n) :
    center (periodicMassEdges m) i.val = center (massCells (massWeight m)) i.val := by
  unfold center
  rw [periodicMassEdges_eq m i.isLt.le,periodicMassEdges_eq m i.isLt]

private theorem periodicMassCenter_add_period {n : ℕ} [NeZero n] {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (j : ℕ) :
    center (periodicMassEdges m) (n + j) = 2 * Real.pi + center (periodicMassEdges m) j := by
  unfold center
  rw [show n + j + 1 = n + (j + 1) by omega,periodicMassEdges_add_period hm j,periodicMassEdges_add_period hm (j + 1)]
  ring

private theorem periodicMassCenter_diff {n : ℕ} [NeZero n] (m : Fin n → ℝ) (i : ℕ)
    {k : ℕ} (hk : 0 < k) :
    center (periodicMassEdges m) (i + k) - center (periodicMassEdges m) i =
      (Real.pi / massTotal m) * pathMassDistance (fun j => periodicPathMass m (i + j)) k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold center periodicMassEdges pathMassDistance
  simp only [Nat.succ_sub_one,Nat.add_zero]
  rw [Finset.sum_range_succ (n := i + (d + 1)),Finset.sum_range_add,Finset.sum_range_succ',
    Finset.sum_range_succ (n := i)]
  simp only [Nat.succ_eq_add_one]
  ring_nf

theorem midpoint_forwardPath_eq {n : ℕ} [NeZero n] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {i j : Fin n} (h : j ≠ i) :
    let θ (k : Fin n) := center (massCells (massWeight m)) k.val
    let k := forwardPathLength i j
    (massTotal m / Real.pi) * (2 * halfArc θ i j) =
      pathMassDistance (fun l => periodicPathMass m (i.val + l)) k := by
  dsimp only
  let θ (k : Fin n) := center (massCells (massWeight m)) k.val
  let k := forwardPathLength i j
  have hM := massTotal_pos (NeZero.pos n) hm
  have hk := (forwardPathLength_bounds h).1
  have hC := periodicMassCenter_diff m i.val hk
  have hArc : 2 * halfArc θ i j =
      center (periodicMassEdges m) (i.val + k) - center (periodicMassEdges m) i.val := by
    unfold halfArc
    rw [periodicMassCenter_eq m i]
    by_cases hlt : i < j
    · have hK : i.val + k = j.val := by unfold k forwardPathLength; rw [if_pos hlt]; omega
      rw [hK,periodicMassCenter_eq m j,if_neg (not_lt_of_gt hlt)]
      unfold θ
      ring
    · have hlt' : j < i := lt_of_le_of_ne (le_of_not_gt hlt) h
      have hK : i.val + k = n + j.val := by
        unfold k forwardPathLength
        rw [if_neg hlt]
        have hI := i.isLt
        omega
      rw [hK,periodicMassCenter_add_period hm,periodicMassCenter_eq m j,if_pos hlt']
      unfold θ
      ring
  change (massTotal m / Real.pi) * (2 * halfArc θ i j) =
    pathMassDistance (fun l => periodicPathMass m (i.val + l)) k
  rw [hArc,hC]
  field_simp [Real.pi_ne_zero,hM.ne']
  rfl

theorem forwardPathMass_last {n : ℕ} [NeZero n] (m : Fin n → ℝ) {i j : Fin n} :
    periodicPathMass m (i.val + forwardPathLength i j) = m j := by
  unfold forwardPathLength
  by_cases hlt : i < j
  · rw [if_pos hlt,show i.val + (j.val - i.val) = j.val by omega,periodicPathMass_in_range m j.isLt]
  · rw [if_neg hlt,show i.val + (n + j.val - i.val) = n + j.val by have h := i.isLt; omega,
      periodicPathMass_add_period,periodicPathMass_in_range m j.isLt]

end ACS12.Pressure

end PressureMidpointPaths

section QuarticTrial

namespace ACS12.NativeCells

open Finset Set
open CenteredCircle.AllN (positiveAngle_range)
open Pressure (massTotal massTotal_pos massWeight massWeight_sum_one)

noncomputable def quarticGauge (p w : ℝ) : ℝ :=
  Real.sqrt (w / analyticRow 4 w⁻¹) * Real.sin (Real.pi * w) ^ ((p - 4) / 2)

noncomputable def quarticCellAngle {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  center (massCells w) i

noncomputable def quarticZ {n : ℕ} (p : ℝ) (w : Fin n → ℝ) : ℝ :=
  angularEnergy p (fun i => quarticGauge p (w i)) (quarticCellAngle w)

noncomputable def quarticUpper {n : ℕ} (p : ℝ) (m : Fin n → ℝ) : ℝ :=
  quarticZ p (massWeight m) / massTotal m *
    Real.exp (2 * ∑ i, massWeight m i *
      Real.log (m i / quarticGauge p (massWeight m i)))

theorem quarticGauge_pos {p w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    0 < quarticGauge p w := by
  have hS := analyticRow_pos (by norm_num : (0 : ℝ) < 4) ((one_lt_inv₀ hw).mpr hw₁)
  have hSin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw)
    (by nlinarith only [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hw₁)])
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hw hS)) (Real.rpow_pos_of_pos hSin _)

theorem quarticGauge_log {p w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    2 * Real.log (quarticGauge p w) =
      Real.log w - Real.log (analyticRow 4 w⁻¹) + (p - 4) * Real.log (Real.sin (Real.pi * w)) := by
  have hS := analyticRow_pos (by norm_num : (0 : ℝ) < 4) ((one_lt_inv₀ hw).mpr hw₁)
  have hSin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw)
    (by nlinarith only [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hw₁)])
  have hQ := div_pos hw hS
  rw [quarticGauge, Real.log_mul (Real.sqrt_pos.mpr hQ).ne' (Real.rpow_pos_of_pos hSin _).ne',
    Real.log_sqrt hQ.le, Real.log_div hw.ne' hS.ne', Real.log_rpow hSin]
  ring

theorem quartic_anchor {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hw₁ : ∀ i, w i < 1) (hW : (∑ i, w i) = 1) :
    quarticZ 4 w ≤ 1 := by
  have h := cellEnergy_le hw hw₁ hW (by norm_num : (0 : ℝ) < 4) (fun i => quarticGauge 4 (w i))
  change quarticZ 4 w ≤ _ at h
  have hTerm (i : Fin n) : quarticGauge 4 (w i) ^ 2 * analyticRow 4 (w i)⁻¹ = w i := by
    have hS := analyticRow_pos (by norm_num : (0 : ℝ) < 4) ((one_lt_inv₀ (hw i)).mpr (hw₁ i))
    simp only [quarticGauge, sub_self, zero_div, Real.rpow_zero, mul_one,
      Real.sq_sqrt (div_nonneg (hw i).le hS.le), div_mul_cancel₀ _ hS.ne']
  rwa [sum_congr rfl (fun i _ => hTerm i), hW] at h

private theorem angularEnergy_scale {n : ℕ} (p c : ℝ) (m a : Fin n → ℝ) :
    angularEnergy p (fun i => c * m i) a = c ^ 2 * angularEnergy p m a := by
  unfold angularEnergy
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The original torque and radial rows constrain the unconstrained quartic gauge
by balancing with one common scalar. -/
theorem commonRow_le_quarticUpper {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 0 < p)
    (hw₁ : ∀ i, massWeight (F.mass ∘ Tuple.sort F.phase) i < 1) :
    (2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2) ≤
      quarticUpper p (F.mass ∘ Tuple.sort F.phase) := by
  let σ := Tuple.sort F.phase
  let a := F.phase ∘ σ
  let m := F.mass ∘ σ
  let w := massWeight m
  let b := quarticCellAngle w
  let v (i : Fin n) := quarticGauge p (w i)
  let ell := ∑ i, w i * Real.log (m i / v i)
  let c := Real.exp ell
  have hm (i : Fin n) : 0 < m i := F.mass_pos _
  have hM := massTotal_pos (by omega) hm
  have hw (i : Fin n) : 0 < w i := div_pos (hm i) hM
  have hW := massWeight_sum_one (by omega) hm
  have hv (i : Fin n) : 0 < v i := quarticGauge_pos (hw i) (hw₁ i)
  have hc : 0 < c := Real.exp_pos _
  have ha : StrictMono a := (Tuple.monotone_sort F.phase).strictMono_of_injective
    (F.phase_injective.comp σ.injective)
  have ha₀ (i : Fin n) : 0 ≤ a i := (positiveAngle_range _).1
  have haU (i : Fin n) : a i < 2 * Real.pi := (positiveAngle_range _).2
  have he := massCells_strictMonoOn hw
  have hb (i : Fin n) : b i ∈ Ioo 0 (2 * Real.pi) :=
    center_mem he (massCells_zero w) (massCells_end hW) i
  have hBalanced : (∑ i, F.mass (σ i) * Real.log ((c * v i) / F.mass (σ i))) = 0 := by
    have hTerm (i : Fin n) :
        m i * Real.log ((c * v i) / m i) =
          massTotal m * (w i * ell - w i * Real.log (m i / v i)) := by
      rw [mul_div_assoc, Real.log_mul hc.ne' (div_pos (hv i) (hm i)).ne', Real.log_div (hv i).ne' (hm i).ne',
        Real.log_div (hm i).ne' (hv i).ne']
      change m i * (Real.log (Real.exp ell) + (Real.log (v i) - Real.log (m i))) = _
      rw [Real.log_exp]
      dsimp only [w, massWeight]
      field_simp [hM.ne']
      ring
    change (∑ i, m i * Real.log ((c * v i) / m i)) = _
    rw [sum_congr rfl (fun i _ => hTerm i), ← mul_sum, sum_sub_distrib, ← sum_mul, hW,
      one_mul, show (∑ i, w i * Real.log (m i / v i)) = ell from rfl, sub_self, mul_zero]
  have hTrial := F.joint_trial_energy_le hp a b (fun i => c * v i) σ ha ha₀ haU
    (fun i => F.phase_eq (σ i)) (center_strictMono he) (fun i => (hb i).1.le) (fun i => (hb i).2)
    (fun i => mul_pos hc (hv i)) hBalanced
  have hInitial :
      angularEnergy p m a = massTotal m * ((2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2)) := by
    unfold angularEnergy
    have hRow (i : Fin n) : (∑ j, m i * m j * angularCost p (halfArc a i j)) =
        m i * ((2 * F.radius) ^ p * (2 * F.coefficient * F.radius ^ 2)) := by
      simp only [mul_assoc, ← mul_sum]
      change m i * (∑ j, F.mass (σ j) * angularCost p (halfArc a i j)) = _
      rw [F.weighted_radial_row hp a σ ha ha₀ haU (fun i => F.phase_eq (σ i)) i]
      ring
    simp only [hRow, ← sum_mul]
    rfl
  rw [hInitial, angularEnergy_scale] at hTrial
  have hExp : c ^ 2 = Real.exp (2 * ell) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hZ : quarticZ p w = angularEnergy p v b := rfl
  change _ ≤ quarticZ p w / massTotal m * Real.exp (2 * ell)
  rw [← hExp, div_mul_eq_mul_div, mul_comm (quarticZ p w)]
  exact (le_div_iff₀ hM).mpr (by simpa only [mul_comm _ (massTotal m), hZ] using hTrial)

end ACS12.NativeCells

end QuarticTrial

section QuarticRankGap

namespace ACS12.NativeCells

noncomputable def quarticActualGap {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  Real.log (Real.sin (halfArc (quarticCellAngle w) i j) /
    Real.sqrt (Real.sin (Real.pi * w i) * Real.sin (Real.pi * w j)))

end ACS12.NativeCells

end QuarticRankGap

section QuarticRankMoments

namespace ACS12.NativeCells

open Finset Set

noncomputable section

def quarticFarRanks (n : ℕ) [NeZero n] : Finset (Fin n) :=
  ((univ.erase (0 : Fin n)).erase 1).erase (-1)

def quarticRegularGap {n : ℕ} (i : Fin n) : ℝ :=
  Real.log (Real.sin (Real.pi * (i : ℝ) / (n : ℝ)) / Real.sin (Real.pi / (n : ℝ)))

private theorem first_rank_nat {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((1 : Fin n) : ℕ) = 1 :=
  (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))

private theorem last_rank_nat {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((-1 : Fin n) : ℕ) = n - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp

theorem rank_sine_pos {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    0 < Real.sin (Real.pi * (i : ℝ) / (n : ℝ)) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hi0 : 0 < (i : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))
  have hiN : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.isLt
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hN).mpr (mul_lt_mul_of_pos_left hiN Real.pi_pos))

theorem nearest_sine_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (Real.pi / (n : ℝ)) := by
  have hN : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ (zero_lt_one.trans hN)).mpr (by nlinarith [Real.pi_pos]))

theorem exp_neg_regular_gap {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i : Fin n} (hi : i ≠ 0) :
    Real.exp (-quarticRegularGap i) =
      Real.sin (Real.pi / (n : ℝ)) / Real.sin (Real.pi * (i : ℝ) / (n : ℝ)) := by
  rw [quarticRegularGap, Real.exp_neg,
    Real.exp_log (div_pos (rank_sine_pos hi) (nearest_sine_pos hn)), inv_div]

theorem nearest_sines {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Real.sin (Real.pi * ((1 : Fin n) : ℝ) / (n : ℝ)) = Real.sin (Real.pi / (n : ℝ)) ∧
    Real.sin (Real.pi * ((-1 : Fin n) : ℝ) / (n : ℝ)) = Real.sin (Real.pi / (n : ℝ)) := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((1 : Fin n) : ℝ) = 1 := by exact_mod_cast first_rank_nat hn
  have hM : ((-1 : Fin n) : ℝ) = (n : ℝ) - 1 := by
    change (((-1 : Fin n) : ℕ) : ℝ) = (n : ℝ) - 1
    rw [last_rank_nat hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · rw [h1, mul_one]
  · rw [hM, show Real.pi * ((n : ℝ) - 1) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) by
      field_simp [hN], Real.sin_pi_sub]

/-- A far rank has at least a quarter unit of logarithmic separation from a
nearest rank. -/
theorem quarticRegularGap_lower {n : ℕ} [NeZero n] (hn : 5 ≤ n) {i : Fin n}
    (hi : i ∈ quarticFarRanks n) : (1 / 4 : ℝ) ≤ quarticRegularGap i := by
  have hN : 2 ≤ n := by omega
  have hiM := (mem_erase.mp hi).1
  have hi1 := (mem_erase.mp (mem_erase.mp hi).2).1
  have hi0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).1
  have hiLo : 2 ≤ i.val := by
    have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext (h.trans (Fin.val_zero n).symm))
    have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext (h.trans (first_rank_nat hN).symm))
    omega
  have hiHi : i.val ≤ n - 2 := by
    have hM : i.val ≠ n - 1 := fun h => hiM (Fin.ext (h.trans (last_rank_nat hN).symm))
    have h := i.isLt
    omega
  have hN0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hiLo' : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiLo
  have hiHi' : (i : ℝ) ≤ (n : ℝ) - 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub hN]
    exact_mod_cast hiHi
  let t := Real.pi / (n : ℝ)
  let a := Real.pi * (i : ℝ) / (n : ℝ)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht5 : t ≤ Real.pi / 5 := by dsimp [t]; gcongr
  have htPi : 2 * t ≤ Real.pi := by linarith [Real.pi_pos]
  have ha_eq : a = t * (i : ℝ) := by dsimp [a, t]; ring
  have haL : 2 * t ≤ a := by rw [ha_eq, mul_comm 2]; gcongr
  have haU : a ≤ Real.pi - 2 * t := by
    calc
      a ≤ t * ((n : ℝ) - 2) := by rw [ha_eq]; gcongr
      _ = Real.pi - 2 * t := by
        dsimp [t]
        field_simp [hN0.ne']
  have hsin : Real.sin (2 * t) ≤ Real.sin a := by
    have hh := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
      (show 2 * t ∈ Icc 0 Real.pi from ⟨by positivity, htPi⟩)
      (show Real.pi - 2 * t ∈ Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
      (show a ∈ Icc (2 * t) (Real.pi - 2 * t) from ⟨haL, haU⟩)
    simpa only [Real.sin_pi_sub, min_self] using hh
  have hCos : 3 / 4 ≤ Real.cos t := by
    have hs : (2 : ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h := Real.cos_le_cos_of_nonneg_of_le_pi ht0.le
      (show Real.pi / 5 ≤ Real.pi by linarith [Real.pi_pos]) ht5
    rw [Real.cos_pi_div_five] at h
    linarith
  have htSin : 0 < Real.sin t := nearest_sine_pos hN
  have hquot : (3 / 2 : ℝ) ≤ Real.sin a / Real.sin t := by
    apply (le_div_iff₀ htSin).mpr
    have hMul := mul_le_mul_of_nonneg_left hCos (show 0 ≤ 2 * Real.sin t by positivity)
    rw [Real.sin_two_mul] at hsin
    linarith only [hMul, hsin]
  have hlog : (1 / 4 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 3 / 2) (by norm_num)
    norm_num at h
    linarith
  exact hlog.trans (Real.log_le_log (by norm_num) hquot)

end

end ACS12.NativeCells

end QuarticRankMoments

section QuarticRankGeometry

namespace ACS12.NativeCells

open Finset Set
open Pressure (forwardPathLength periodicPathMass)

noncomputable def quarticArcLog (y : ℝ) : ℝ := Real.log (Real.sin (Real.pi*y))

theorem quarticArcSin_pos {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : 0 < Real.sin (Real.pi*y) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1) (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2 Real.pi_pos)

theorem quarticArcLog_complement (y : ℝ) : quarticArcLog (1-y) = quarticArcLog y := by
  unfold quarticArcLog
  rw [show Real.pi*(1-y)=Real.pi-Real.pi*y by ring,Real.sin_pi_sub]

theorem quarticArcLog_concave : ConcaveOn ℝ (Ioo (0:ℝ) 1) quarticArcLog := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hm := (convex_Ioo (0:ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show Real.pi*x ∈ Icc 0 Real.pi from ⟨(mul_pos Real.pi_pos hx.1).le,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2.le Real.pi_pos.le⟩)
    (show Real.pi*y ∈ Icc 0 Real.pi from ⟨(mul_pos Real.pi_pos hy.1).le,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2.le Real.pi_pos.le⟩) ha hb hab
  simp only [smul_eq_mul] at h
  rw [show a*(Real.pi*x)+b*(Real.pi*y)=Real.pi*(a*x+b*y) by ring] at h
  have hL := strictConcaveOn_log_Ioi.concaveOn.2 (quarticArcSin_pos hx) (quarticArcSin_pos hy) ha hb hab
  simp only [smul_eq_mul] at hL
  have hA : 0 < a*Real.sin (Real.pi*x)+b*Real.sin (Real.pi*y) := by
    rcases ha.eq_or_lt with h0 | ha'
    · have hb' : 0 < b := by linarith only [hab,h0]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (quarticArcSin_pos hx).le) (mul_pos hb' (quarticArcSin_pos hy))
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (quarticArcSin_pos hx)) (mul_nonneg hb (quarticArcSin_pos hy).le)
  unfold quarticArcLog
  exact hL.trans (Real.log_le_log hA h)

noncomputable def quarticIntervening {n : ℕ} [NeZero n] (w : Fin n → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  ∑ l ∈ range (k-1), periodicPathMass w (i.val+(l+1))

private theorem periodicPathMass_add_fin {n : ℕ} [NeZero n] (w : Fin n → ℝ) (i : Fin n) (l : ℕ) :
    periodicPathMass w (i.val+l) = w (i + ⟨l%n,Nat.mod_lt l (NeZero.pos n)⟩) := by
  unfold periodicPathMass
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  exact (Nat.add_mod_mod _ _ _).symm

theorem quarticForwardPathLength_rank {n : ℕ} [NeZero n] (i r : Fin n) (hr : r ≠ 0) :
    forwardPathLength i (i+r) = r.val := by
  have hi := i.isLt
  have hr_lt := r.isLt
  have hr0 : 0 < r.val := Nat.pos_of_ne_zero (fun e => hr (Fin.ext (e.trans (Fin.val_zero n).symm)))
  unfold forwardPathLength
  by_cases h : n ≤ i.val+r.val
  · have hVal : (i+r).val = i.val+r.val-n := by
      rw [Fin.val_add,Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
    have hiR : ¬ i < i+r := by change ¬ i.val < (i+r).val; omega
    rw [if_neg hiR,hVal]
    omega
  · have hVal : (i+r).val = i.val+r.val := by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    have hiR : i < i+r := by change i.val < (i+r).val; omega
    rw [if_pos hiR,hVal]
    omega

theorem quarticMidpoint_forward {n : ℕ} [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hW : ∑ i,w i=1) {i j : Fin n} (hij : j ≠ i) :
    halfArc (quarticCellAngle w) i j =
      Real.pi*((w i+w j)/2+quarticIntervening w i (forwardPathLength i j)) := by
  have hM : Pressure.massTotal w=1 := hW
  have hWeights : Pressure.massWeight w=w := funext fun i => by simp [Pressure.massWeight,hM]
  have h := Pressure.midpoint_forwardPath_eq hw hij
  dsimp only at h
  rw [hM,hWeights] at h
  unfold Pressure.pathMassDistance at h
  simp only [Nat.add_zero, Pressure.periodicPathMass_in_range w i.isLt, Pressure.forwardPathMass_last] at h
  change (1/Real.pi)*(2*halfArc (quarticCellAngle w) i j) =
    w i+w j+2*quarticIntervening w i (forwardPathLength i j) at h
  field_simp [Real.pi_ne_zero] at h
  linear_combination h/2

private theorem quarticIntervening_nonneg {n : ℕ} [NeZero n] {w : Fin n→ℝ} (hw : ∀ i, 0 < w i)
    (i : Fin n) (k : ℕ) : 0 ≤ quarticIntervening w i k :=
  sum_nonneg fun _ _ => (hw _).le

theorem quarticIntervening_pos {n : ℕ} [NeZero n] {w : Fin n→ℝ} (hw : ∀ i, 0 < w i)
    (i : Fin n) {k : ℕ} (hk : 2 ≤ k) : 0 < quarticIntervening w i k :=
  sum_pos (fun _ _ => hw _) ⟨0,mem_range.mpr (by omega)⟩

theorem quarticIntervening_sum {n : ℕ} [NeZero n] {w : Fin n→ℝ} (hW : ∑ i,w i=1) (k : ℕ) :
    (∑ i, quarticIntervening w i k) = ((k-1 : ℕ):ℝ) := by
  unfold quarticIntervening
  rw [sum_comm]
  have h (l : ℕ) : (∑ i : Fin n,periodicPathMass w (i.val+(l+1))) = 1 := by
    simp_rw [periodicPathMass_add_fin]
    let j : Fin n := ⟨(l+1)%n,Nat.mod_lt (l+1) (NeZero.pos n)⟩
    exact (Equiv.sum_comp (Equiv.addRight j) w).trans hW
  simp [h]

theorem quarticIntervening_log_lower {n : ℕ} [NeZero n] {w : Fin n→ℝ} (hw : ∀ i, 0 < w i)
    (k : ℕ) (hk : 2 ≤ k) :
    (∑ i, Real.log (quarticIntervening w i k / (((k-1:ℕ):ℝ)/(n:ℝ)))) ≥
      (∑ i,Real.log ((n:ℝ)*w i)) := by
  let S := range (k-1)
  let N := (n:ℝ)
  let m := ((k-1:ℕ):ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (by omega)
  have hN : 0 < N := Nat.cast_pos.mpr (NeZero.pos n)
  let v (i : Fin n) (l : ℕ) := N*periodicPathMass w (i.val+(l+1))
  have hPoint (i : Fin n) : (1/m)*(∑ l ∈ S,Real.log (v i l)) ≤
      Real.log (quarticIntervening w i k/(m/N)) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := S) (w := fun _ => 1/m) (p := v i)
      (fun _ _ => (one_div_pos.mpr hm).le)
      (by simp [S, nsmul_eq_mul, m, hm.ne'])
      (fun l _ => mul_pos hN (hw _))
    simp only [smul_eq_mul,← mul_sum] at h
    have hE : (1/m)*(∑ l ∈ S,v i l) = quarticIntervening w i k/(m/N) := by
      unfold v S quarticIntervening
      rw [← mul_sum]
      field_simp [hm.ne',hN.ne']
    rwa [hE] at h
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hPoint i)
  rw [← mul_sum,sum_comm] at h
  have hShift (l : ℕ) : (∑ i : Fin n,Real.log (v i l)) = ∑ i,Real.log (N*w i) := by
    unfold v
    simp_rw [periodicPathMass_add_fin]
    let j : Fin n := ⟨(l+1)%n,Nat.mod_lt (l+1) (NeZero.pos n)⟩
    exact Equiv.sum_comp (Equiv.addRight j) (fun i => Real.log (N*w i))
  rw [sum_congr rfl (fun l _ => hShift l),sum_const,nsmul_eq_mul] at h
  rw [show ((S.card:ℕ):ℝ)=m by simp [S,m]] at h
  change (1/m)*(m*(∑ i,Real.log (N*w i))) ≤ _ at h
  rw [← mul_assoc,one_div,inv_mul_cancel₀ hm.ne',one_mul] at h
  exact h

theorem quarticRankFar_sizes {n : ℕ} [NeZero n] (hn : 5 ≤ n) {r : Fin n}
    (hr : r ∈ quarticFarRanks n) : 2 ≤ r.val ∧ 2 ≤ (-r).val ∧ r.val + (-r).val = n := by
  have hN : ((1:Fin n):ℕ)=1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hM : ((-1:Fin n):ℕ)=n-1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp
  have hrM := (mem_erase.mp hr).1
  have hr1 := (mem_erase.mp (mem_erase.mp hr).2).1
  have hr0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hr).2).2).1
  have hR1 : r.val ≠ 1 := fun h => hr1 (Fin.ext (h.trans hN.symm))
  have hR0 : r.val ≠ 0 := fun h => hr0 (Fin.ext (h.trans (Fin.val_zero n).symm))
  have hRM : r.val ≠ n-1 := fun h => hrM (Fin.ext (h.trans hM.symm))
  have hr' := r.isLt
  have hrNeg : (-r).val = n-r.val := by
    rw [Fin.val_neg,if_neg hr0]
  omega

theorem quarticMidpoint_comparison {n : ℕ} [NeZero n] {w : Fin n→ℝ} (hw : ∀ i, 0 < w i)
    (hcap : ∀ i, w i ≤ 1/4) (hW : ∑ i,w i=1) {i j : Fin n} (hij : j ≠ i) :
    let T := (w i+w j)/2
    let I := quarticIntervening w i (forwardPathLength i j)
    let J := quarticIntervening w j (forwardPathLength j i)
    0 < T ∧ 0 ≤ I ∧ 0 ≤ J ∧ 2*T+I+J=1 ∧
      quarticArcLog (T+I)-quarticArcLog T ≤ quarticActualGap w i j := by
  let T := (w i+w j)/2
  let I := quarticIntervening w i (forwardPathLength i j)
  let J := quarticIntervening w j (forwardPathLength j i)
  have hT : 0 < T := by unfold T; positivity [hw i,hw j]
  have hI := quarticIntervening_nonneg hw i (forwardPathLength i j)
  have hJ := quarticIntervening_nonneg hw j (forwardPathLength j i)
  have hF := quarticMidpoint_forward hw hW hij
  have hB := quarticMidpoint_forward hw hW hij.symm
  have hRev := halfArc_reverse (quarticCellAngle w) hij.symm
  have hSum : 2*T+I+J=1 := by
    change halfArc (quarticCellAngle w) i j = Real.pi*(T+I) at hF
    change halfArc (quarticCellAngle w) j i = Real.pi*((w j+w i)/2+J) at hB
    rw [hF,hB] at hRev
    have hE : (w j+w i)/2=T := by unfold T; ring
    rw [hE] at hRev
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination hRev
  have hwi : w i ∈ Ioo (0:ℝ) 1 := ⟨hw i,(hcap i).trans_lt (by norm_num)⟩
  have hwj : w j ∈ Ioo (0:ℝ) 1 := ⟨hw j,(hcap j).trans_lt (by norm_num)⟩
  have hX : T+I ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith only [hT,hI,hJ,hSum]
  have hP := mul_pos (quarticArcSin_pos hwi) (quarticArcSin_pos hwj)
  have hConc := quarticArcLog_concave.2 hwi hwj (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul,show (1/2:ℝ)*w i+(1/2)*w j=T by unfold T; ring] at hConc
  refine ⟨hT,hI,hJ,hSum,?_⟩
  unfold quarticActualGap
  rw [hF, Real.log_div (quarticArcSin_pos hX).ne' (Real.sqrt_pos.mpr hP).ne',
    Real.log_sqrt hP.le,Real.log_mul (quarticArcSin_pos hwi).ne' (quarticArcSin_pos hwj).ne']
  change quarticArcLog (T+I)-quarticArcLog T ≤ quarticArcLog (T+I) - (quarticArcLog (w i)+quarticArcLog (w j))/2
  linarith only [hConc]

theorem quarticActualGap_nonneg {n : ℕ} [NeZero n] {w : Fin n→ℝ} (hw : ∀ i, 0 < w i)
    (hcap : ∀ i,w i≤1/4) (hW : ∑ i,w i=1) {i j : Fin n} (hij : j≠i) : 0 ≤ quarticActualGap w i j := by
  let T := (w i+w j)/2
  let I := quarticIntervening w i (forwardPathLength i j)
  let J := quarticIntervening w j (forwardPathLength j i)
  obtain ⟨hT,hI,hJ,hS,hGap⟩ := quarticMidpoint_comparison hw hcap hW hij
  change 0 < T at hT
  change 0 ≤ I at hI
  change 0 ≤ J at hJ
  change 2*T+I+J=1 at hS
  change quarticArcLog (T+I)-quarticArcLog T ≤ _ at hGap
  have hU : T ∈ Ioo (0:ℝ) 1 := ⟨hT,by linarith only [hS,hI,hJ,hT]⟩
  have hV : 1-T ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hU.2],by linarith only [hT]⟩
  have hP := quarticArcLog_concave.min_le_of_mem_Icc hU hV
    (show T+I ∈ Icc T (1-T) from ⟨by linarith only [hI],by linarith only [hS,hJ]⟩)
  rw [quarticArcLog_complement,min_self] at hP
  exact (sub_nonneg.mpr hP).trans hGap

end ACS12.NativeCells

end QuarticRankGeometry

section QuarticArcComparison

namespace ACS12.NativeCells

open Set Filter MeasureTheory Finset
open CenteredCircle.AllN (integral_strict_of_ae_lt)
open scoped Topology

private noncomputable def arcLogSlope (y : ℝ) :=
  Real.pi*Real.cos (Real.pi*y)/Real.sin (Real.pi*y)

private theorem arcLog_deriv {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt quarticArcLog (arcLogSlope y) y := by
  have h := (((hasDerivAt_id y).const_mul Real.pi).sin).log (quarticArcSin_pos hy).ne'
  refine h.congr_deriv ?_
  simp only [arcLogSlope,id_eq,mul_one,mul_comm]

private theorem arcLogSlope_deriv {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt arcLogSlope (-Real.pi^2/Real.sin (Real.pi*y)^2) y := by
  have hPi := (hasDerivAt_id y).const_mul Real.pi
  have h := (hPi.cos.const_mul Real.pi).div hPi.sin (quarticArcSin_pos hy).ne'
  refine h.congr_deriv ?_
  simp only [id_eq,mul_one]
  have hE : Real.pi*(-Real.sin (Real.pi*y)*Real.pi)*Real.sin (Real.pi*y) -
      Real.pi*Real.cos (Real.pi*y)*(Real.cos (Real.pi*y)*Real.pi) = -Real.pi^2 := by
    linear_combination -(Real.pi^2)*Real.sin_sq_add_cos_sq (Real.pi*y)
  rw [hE]

private noncomputable def arcBlend (T I J : ℝ) (z : ℝ × ℝ) : ℝ := T+I*z.1+J*z.2

private noncomputable def arcKernel (T I J : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.pi^2/Real.sin (Real.pi*arcBlend T I J z)^2

private abbrev arcSide : Set ℝ := Icc (0:ℝ) 1

private noncomputable abbrev arcInterval : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

private noncomputable abbrev arcSquare : Measure (ℝ × ℝ) := arcInterval.prod arcInterval

private theorem arcBlend_mem {T I J : ℝ} (hT : 0 < T) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hS : 2*T+I+J=1) {z : ℝ × ℝ} (hz : z ∈ arcSide ×ˢ arcSide) :
    arcBlend T I J z ∈ Ioo (0:ℝ) 1 := by
  have hLo := mul_nonneg hI hz.1.1
  have hHi := mul_le_of_le_one_right hI hz.1.2
  have hLo' := mul_nonneg hJ hz.2.1
  have hHi' := mul_le_of_le_one_right hJ hz.2.2
  change 0 < T+I*z.1+J*z.2 ∧ T+I*z.1+J*z.2 < 1
  constructor <;> linarith only [hT,hS,hLo,hHi,hLo',hHi']

private theorem arcSquare_ae : ∀ᵐ z ∂arcSquare, z ∈ arcSide ×ˢ arcSide := by
  have h : ∀ᵐ z : ℝ × ℝ ∂arcSquare, z.1 ∈ Set.Ioc (0:ℝ) 1 ∧ z.2 ∈ Set.Ioc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
  filter_upwards [h] with z hz
  exact ⟨⟨hz.1.1.le,hz.1.2⟩,⟨hz.2.1.le,hz.2.2⟩⟩

private theorem arcSquare_integrable {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (arcSide ×ˢ arcSide)) :
    Integrable f arcSquare := by
  rw [arcSquare,Measure.prod_restrict]
  apply (hf.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
    (isCompact_Icc.prod isCompact_Icc)).mono_set
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private theorem arcKernel_continuousOn {T I J : ℝ} (hT : 0 < T) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hS : 2*T+I+J=1) : ContinuousOn (arcKernel T I J) (arcSide ×ˢ arcSide) := by
  unfold arcKernel arcBlend
  have hc : ContinuousOn (fun z : ℝ × ℝ => Real.sin (Real.pi * (T + I * z.1 + J * z.2)) ^ 2)
      (arcSide ×ˢ arcSide) := by fun_prop
  refine continuousOn_const.div hc ?_
  intro z hz
  have hs : Real.sin (Real.pi * (T + I * z.1 + J * z.2)) ≠ 0 :=
    (quarticArcSin_pos (arcBlend_mem hT hI hJ hS hz)).ne'
  exact pow_ne_zero 2 hs

private theorem arcKernel_integral_pos {T I J : ℝ} (hT : 0 < T) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hS : 2*T+I+J=1) : 0 < ∫ z, arcKernel T I J z ∂arcSquare := by
  have hμ : arcSquare Set.univ = 1 := by
    rw [← Set.univ_prod_univ,Measure.prod_prod]
    simp [arcInterval,Measure.restrict_apply,Real.volume_Ioc]
  letI : NeZero arcSquare := ⟨fun h => by simp [h] at hμ⟩
  have h := integral_strict_of_ae_lt arcSquare (integrable_zero _ _ _)
    (arcSquare_integrable (arcKernel_continuousOn hT hI hJ hS)) (by
      filter_upwards [arcSquare_ae] with z hz
      have hSin := quarticArcSin_pos (arcBlend_mem hT hI hJ hS hz)
      exact div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hSin))
  simpa only [Pi.zero_apply, integral_zero] using h

private theorem arcKernel_integral_identity {T I J : ℝ} (hT : 0 < T) (hI : 0 < I) (hJ : 0 < J)
    (hS : 2*T+I+J=1) :
    I*J*(∫ z, arcKernel T I J z ∂arcSquare) = 2*(quarticArcLog (T+I)-quarticArcLog T) := by
  let K := arcKernel T I J
  have hK := arcKernel_continuousOn hT hI.le hJ.le hS
  have hMem : ∀ z ∈ arcSide ×ˢ arcSide, arcBlend T I J z ∈ Ioo (0:ℝ) 1 :=
    fun z hz => arcBlend_mem hT hI.le hJ.le hS hz
  have hInner (x : ℝ) (hx : x ∈ arcSide) :
      J*(∫ y, K (x,y) ∂arcInterval) = arcLogSlope (T+I*x)-arcLogSlope (T+I*x+J) := by
    let F (y : ℝ) := -arcLogSlope (arcBlend T I J (x,y))
    have hD (y : ℝ) (hy : y ∈ uIcc (0:ℝ) 1) : HasDerivAt F (J*K (x,y)) y := by
      rw [Set.uIcc_of_le zero_le_one] at hy
      have hArg := ((hasDerivAt_id y).const_mul J).const_add (T+I*x)
      have h := ((arcLogSlope_deriv (hMem (x,y) ⟨hx,hy⟩)).neg.comp y hArg)
      refine h.congr_deriv ?_
      simp only [K,arcKernel,arcBlend,mul_one,neg_div,neg_neg]
      ring
    have hI' : IntervalIntegrable (fun y => J*K (x,y)) volume 0 1 :=
      ((hK.comp (by fun_prop : ContinuousOn (fun y : ℝ => (x,y)) arcSide)
        (fun y hy => ⟨hx,hy⟩)).const_mul J).intervalIntegrable_of_Icc zero_le_one
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI'
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one] at h
    simpa [F,arcBlend,sub_eq_add_neg,add_comm] using h
  let S (x : ℝ) := arcLogSlope (T+I*x)-arcLogSlope (T+I*x+J)
  have hInt : (∫ z, K z ∂arcSquare) = ∫ x, S x / J ∂arcInterval := by
    rw [integral_prod _ (arcSquare_integrable hK)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have h := hInner x ⟨hx.1.le,hx.2⟩
    apply (eq_div_iff hJ.ne').mpr
    simpa only [mul_comm, S] using h
  let F (x : ℝ) := quarticArcLog (T+I*x) - quarticArcLog (T+I*x+J)
  have hD (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F (I*S x) x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h0 : T+I*x ∈ Ioo (0:ℝ) 1 := by simpa [arcBlend] using hMem (x,0) ⟨hx,by norm_num [arcSide]⟩
    have h1 : T+I*x+J ∈ Ioo (0:ℝ) 1 := by simpa [arcBlend] using hMem (x,1) ⟨hx,by norm_num [arcSide]⟩
    have hA := ((hasDerivAt_id x).const_mul I).const_add T
    have h0' := (arcLog_deriv h0).comp x hA
    have h1' := HasDerivAt.comp (h := fun x : ℝ => T + I * x + J) x (arcLog_deriv h1) (hA.add_const J)
    refine (h0'.sub h1').congr_deriv ?_
    simp only [S,mul_one]
    ring
  have hC (x : ℝ) (hx : x ∈ arcSide) : ContinuousWithinAt (fun z => I*S z) arcSide x := by
    have h0 : T+I*x ∈ Ioo (0:ℝ) 1 := by simpa [arcBlend] using hMem (x,0) ⟨hx,by norm_num [arcSide]⟩
    have h1 : T+I*x+J ∈ Ioo (0:ℝ) 1 := by simpa [arcBlend] using hMem (x,1) ⟨hx,by norm_num [arcSide]⟩
    have hA := ((hasDerivAt_id x).const_mul I).const_add T
    have h0' := HasDerivAt.comp (h := fun x : ℝ => T + I * x) x (arcLogSlope_deriv h0) hA
    have h1' := HasDerivAt.comp (h := fun x : ℝ => T + I * x + J) x (arcLogSlope_deriv h1) (hA.add_const J)
    have hD := ((h0'.sub h1').const_mul I).continuousAt.continuousWithinAt (s := arcSide)
    exact hD
  have hSInt : IntervalIntegrable (fun x => I*S x) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hC
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hSInt
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one] at h
  rw [hInt,integral_div,show I*J*((∫ x, S x ∂arcInterval)/J) = I*(∫ x,S x ∂arcInterval) by
    field_simp [hJ.ne'], h]
  have hEq1 : T+I+J=1-T := by linarith only [hS]
  have hEq2 : T+J=1-(T+I) := by linarith only [hS]
  simp only [F,mul_zero,mul_one,add_zero,hEq1,hEq2,quarticArcLog_complement]
  ring

private theorem arcLogBlend_continuousOn {T I J : ℝ} (hT : 0<T) (hI : 0≤I) (hJ : 0≤J) (hS : 2*T+I+J=1) :
    ContinuousOn (fun z => quarticArcLog (arcBlend T I J z)) (arcSide ×ˢ arcSide) := by
  unfold quarticArcLog arcBlend
  apply ContinuousOn.log (by fun_prop)
  intro z hz
  exact (quarticArcSin_pos (arcBlend_mem hT hI hJ hS hz)).ne'

private theorem arcKernel_log_ratio {T I J T₀ I₀ J₀ : ℝ}
    (hT : 0 < T) (hI : 0 < I) (hJ : 0 < J) (hS : 2*T+I+J=1)
    (hT₀ : 0 < T₀) (hI₀ : 0 < I₀) (hJ₀ : 0 < J₀) (hS₀ : 2*T₀+I₀+J₀=1)
    {g g₀ : ℝ} (hg : quarticArcLog (T+I)-quarticArcLog T ≤ g)
    (hg₀ : g₀ = quarticArcLog (T₀+I₀)-quarticArcLog T₀) :
    let A := arcKernel T₀ I₀ J₀
    let D := ∫ z, A z ∂arcSquare
    let F (z : ℝ × ℝ) := A z*(quarticArcLog (arcBlend T₀ I₀ J₀ z)-quarticArcLog (arcBlend T I J z))
    0 < g ∧ 0 < g₀ ∧
      Real.log (I/I₀)+Real.log (J/J₀)+(2/D)*(∫ z, F z ∂arcSquare) ≤ Real.log (g/g₀) := by
  let A := arcKernel T₀ I₀ J₀
  let B := arcKernel T I J
  let D := ∫ z, A z ∂arcSquare
  let E := ∫ z, B z ∂arcSquare
  let F (z : ℝ × ℝ) := A z*(quarticArcLog (arcBlend T₀ I₀ J₀ z)-quarticArcLog (arcBlend T I J z))
  have hD : 0 < D := arcKernel_integral_pos hT₀ hI₀.le hJ₀.le hS₀
  have hE : 0 < E := arcKernel_integral_pos hT hI.le hJ.le hS
  have hEA : 0 < E/D := div_pos hE hD
  have hA := arcKernel_continuousOn hT₀ hI₀.le hJ₀.le hS₀
  have hB := arcKernel_continuousOn hT hI.le hJ.le hS
  have hAint : Integrable A arcSquare := arcSquare_integrable hA
  have hBint : Integrable B arcSquare := arcSquare_integrable hB
  have hFint : Integrable F arcSquare := arcSquare_integrable
    (hA.mul ((arcLogBlend_continuousOn hT₀ hI₀.le hJ₀.le hS₀).sub (arcLogBlend_continuousOn hT hI.le hJ.le hS)))
  have hJensen : (2/D)*(∫ z, F z ∂arcSquare) ≤ Real.log (E/D) := by
    have hBound (z : ℝ × ℝ) (hz : z ∈ arcSide ×ˢ arcSide) :
        2*F z ≤ (D/E)*B z + (Real.log (E/D)-1)*A z := by
      have hs₀ := quarticArcSin_pos (arcBlend_mem hT₀ hI₀.le hJ₀.le hS₀ hz)
      have hs := quarticArcSin_pos (arcBlend_mem hT hI.le hJ.le hS hz)
      have hA₀ : 0 < A z := div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hs₀)
      have hB₀ : 0 < B z := div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hs)
      have hRatio : Real.log (B z/A z) =
          2*(quarticArcLog (arcBlend T₀ I₀ J₀ z)-quarticArcLog (arcBlend T I J z)) := by
        rw [Real.log_div hB₀.ne' hA₀.ne']
        unfold A B arcKernel quarticArcLog
        rw [Real.log_div (pow_ne_zero _ Real.pi_ne_zero) (pow_ne_zero _ hs.ne'),
          Real.log_div (pow_ne_zero _ Real.pi_ne_zero) (pow_ne_zero _ hs₀.ne')]
        simp only [Real.log_pow, Nat.cast_ofNat]
        ring
      have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hB₀ hA₀) hEA)
      rw [Real.log_div (div_pos hB₀ hA₀).ne' hEA.ne', hRatio] at h
      have h' := mul_le_mul_of_nonneg_right h hA₀.le
      have hEq : (B z/A z/(E/D)-1)*A z = (D/E)*B z-A z := by
        field_simp [hA₀.ne',hE.ne',hD.ne']
      rw [hEq] at h'
      unfold F
      linarith only [h']
    have h := integral_mono_ae (hFint.const_mul 2) ((hBint.const_mul (D/E)).add
      (hAint.const_mul (Real.log (E/D)-1))) (by
        filter_upwards [arcSquare_ae] with z hz using hBound z hz)
    change (∫ z, 2*F z ∂arcSquare) ≤ ∫ z, (D/E)*B z+(Real.log (E/D)-1)*A z ∂arcSquare at h
    rw [integral_const_mul,integral_add (hBint.const_mul _) (hAint.const_mul _),integral_const_mul,integral_const_mul] at h
    change 2*(∫ z, F z ∂arcSquare) ≤ (D/E)*E+(Real.log (E/D)-1)*D at h
    rw [div_mul_cancel₀ _ hE.ne'] at h
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hD).mpr (by linarith only [h])
  have hBactual := arcKernel_integral_identity hT hI hJ hS
  change I*J*E = _ at hBactual
  have hBreg := arcKernel_integral_identity hT₀ hI₀ hJ₀ hS₀
  change I₀*J₀*D = _ at hBreg
  rw [← hg₀] at hBreg
  have hgPos : 0 < g := by linarith only [hg,hBactual,mul_pos (mul_pos hI hJ) hE]
  have hg₀Pos : 0 < g₀ := by linarith only [hBreg,mul_pos (mul_pos hI₀ hJ₀) hD]
  refine ⟨hgPos,hg₀Pos,?_⟩
  have hComp : (I/I₀)*(J/J₀)*(E/D) ≤ g/g₀ := by
    have hId : (I/I₀)*(J/J₀)*(E/D) = (I*J*E)/(I₀*J₀*D) := by ring
    rw [hId,hBreg]
    have h := div_le_div_of_nonneg_right (show I*J*E ≤ 2*g by linarith only [hBactual,hg])
      (show 0 ≤ 2*g₀ by positivity)
    exact h.trans_eq (by field_simp [hg₀Pos.ne'])
  have hC := Real.log_le_log (mul_pos (mul_pos (div_pos hI hI₀) (div_pos hJ hJ₀)) hEA) hComp
  rw [Real.log_mul (mul_pos (div_pos hI hI₀) (div_pos hJ hJ₀)).ne' hEA.ne',
    Real.log_mul (div_pos hI hI₀).ne' (div_pos hJ hJ₀).ne'] at hC
  linarith only [hC,hJensen]

/-- The fixed regular kernel has a nonnegative total logarithmic displacement
because the cyclic mean of every affine input is its regular input. -/
theorem quarticInterveningArc_log_comparison {n : ℕ} [NeZero n] {T I J g : Fin n → ℝ}
    {T₀ I₀ J₀ g₀ : ℝ} (hT : ∀ i, 0 < T i) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hS : ∀ i, 2*T i+I i+J i=1)
    (hT₀ : 0 < T₀) (hI₀ : 0 < I₀) (hJ₀ : 0 < J₀) (hS₀ : 2*T₀+I₀+J₀=1)
    (hMeanT : (∑ i,T i)=(n:ℝ)*T₀) (hMeanI : (∑ i,I i)=(n:ℝ)*I₀)
    (hMeanJ : (∑ i,J i)=(n:ℝ)*J₀)
    (hg : ∀ i, quarticArcLog (T i+I i)-quarticArcLog (T i) ≤ g i)
    (hg₀ : g₀=quarticArcLog (T₀+I₀)-quarticArcLog T₀) :
    (∀ i, 0 < g i) ∧
      (∑ i, Real.log (I i/I₀))+(∑ i, Real.log (J i/J₀)) ≤ ∑ i, Real.log (g i/g₀) := by
  let A := arcKernel T₀ I₀ J₀
  let D := ∫ z, A z ∂arcSquare
  let F (i : Fin n) (z : ℝ × ℝ) := A z*(quarticArcLog (arcBlend T₀ I₀ J₀ z)-
    quarticArcLog (arcBlend (T i) (I i) (J i) z))
  have hD : 0 < D := arcKernel_integral_pos hT₀ hI₀.le hJ₀.le hS₀
  have hA := arcKernel_continuousOn hT₀ hI₀.le hJ₀.le hS₀
  have hFInt (i : Fin n) : Integrable (F i) arcSquare := arcSquare_integrable
    (hA.mul ((arcLogBlend_continuousOn hT₀ hI₀.le hJ₀.le hS₀).sub (arcLogBlend_continuousOn (hT i) (hI i).le (hJ i).le (hS i))))
  have hEach (i : Fin n) := arcKernel_log_ratio (hT i) (hI i) (hJ i) (hS i) hT₀ hI₀ hJ₀ hS₀ (hg i) hg₀
  refine ⟨fun i => (hEach i).1,?_⟩
  have hSum (z : ℝ × ℝ) : (∑ i : Fin n,arcBlend (T i) (I i) (J i) z) = (n:ℝ)*arcBlend T₀ I₀ J₀ z := by
    unfold arcBlend
    simp only [sum_add_distrib,← sum_mul,hMeanT,hMeanI,hMeanJ]
    ring
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hDisplacement (z : ℝ × ℝ) (hz : z ∈ arcSide ×ˢ arcSide) : 0 ≤ ∑ i,F i z := by
    let p (i : Fin n) := arcBlend (T i) (I i) (J i) z
    have h := quarticArcLog_concave.le_map_sum (t := (univ : Finset (Fin n)))
      (w := fun _ => 1/(n:ℝ)) (p := p)
      (fun _ _ => (one_div_pos.mpr hN).le)
      (by simp [nsmul_eq_mul])
      (fun i _ => arcBlend_mem (hT i) (hI i).le (hJ i).le (hS i) hz)
    simp only [smul_eq_mul,one_div_mul_eq_div,← sum_div,p] at h
    rw [hSum z,mul_div_cancel_left₀ _ hN.ne'] at h
    have hL := (div_le_iff₀ hN).mp h
    unfold F
    rw [← mul_sum,sum_sub_distrib,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (by simpa [mul_comm] using hL))
  have hJensen : 0 ≤ ∑ i, ∫ z, F i z ∂arcSquare := by
    rw [← integral_finsetSum _ (fun i _ => hFInt i)]
    apply integral_nonneg_of_ae
    filter_upwards [arcSquare_ae] with z hz using hDisplacement z hz
  have hComparisonBound := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => (hEach i).2.2)
  change (∑ i, (Real.log (I i/I₀)+Real.log (J i/J₀)+(2/D)*(∫ z, F i z ∂arcSquare))) ≤ _ at hComparisonBound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hComparisonBound
  have hNonneg : 0 ≤ (2/D)*(∑ i, ∫ z, F i z ∂arcSquare) :=
    mul_nonneg (div_nonneg (by norm_num) hD.le) hJensen
  linarith only [hComparisonBound,hNonneg]

end ACS12.NativeCells

end QuarticArcComparison

section QuarticRootComparison

namespace ACS12.NativeCells

open Finset Set
open Pressure (massTotal massTotal_pos massWeight massWeight_sum_one)

noncomputable def quarticRegularRatio (p N : ℝ) : ℝ :=
  analyticRow p N / analyticRow 4 N * (Real.sin (Real.pi / N)) ^ (p - 4)

noncomputable def quarticBase {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  Real.log (analyticRow 4 n) + (∑ i, Real.log (w i)) / n -
    ∑ i, w i * (Real.log (w i) + Real.log (analyticRow 4 (w i)⁻¹))

noncomputable def quarticSineDeficit {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  (∑ i, w i * Real.log (Real.sin (Real.pi * w i))) -
    Real.log (Real.sin (Real.pi / n))

private theorem regular_sin_pos {N : ℝ} (hN : 1 < N) : 0 < Real.sin (Real.pi / N) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (zero_lt_one.trans hN))
    ((div_lt_iff₀ (zero_lt_one.trans hN)).mpr (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hN)]))

theorem quarticRegularRatio_pos {p N : ℝ} (hp : 0 < p) (hN : 1 < N) :
    0 < quarticRegularRatio p N :=
  mul_pos (div_pos (analyticRow_pos hp hN) (analyticRow_pos (by norm_num) hN))
    (Real.rpow_pos_of_pos (regular_sin_pos hN) _)

theorem quarticRegularRatio_four {N : ℝ} (hN : 1 < N) : quarticRegularRatio 4 N = 1 := by
  have hR := analyticRow_pos (by norm_num : (0 : ℝ) < 4) hN
  simp [quarticRegularRatio, hR.ne']

/-- The finite geometric mean for the exact power in the original root,
before any estimates on the mass word. -/
private theorem log_rootRow_lower {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    0 < rootRow p m ∧
      Real.log (analyticRow p n) + (∑ i, Real.log (m i)) / n ≤ Real.log (rootRow p m) := by
  have hN₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  have hP : 0 < p + 1 := by positivity
  have hRow := analyticRow_pos hp hN
  let X (i : Fin n) := m i ^ (1 / (p + 1))
  have hX (i : Fin n) : 0 < X i := Real.rpow_pos_of_pos (hm i) _
  have hSum : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN₀.ne']
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (univ : Finset (Fin n))) (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := X)
    (fun _ _ => (inv_pos.mpr hN₀).le) hSum (fun i _ => hX i)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hMean : 0 < Rank.meanRoot p m := by
    unfold Rank.meanRoot
    exact div_pos (sum_pos (fun i _ => hX i) ⟨⟨0, by omega⟩, mem_univ _⟩) hN₀
  have h := mul_le_mul_of_nonneg_left hJ hP.le
  have hL : (∑ x, Real.log (X x)) = (1 / (p + 1)) * ∑ x, Real.log (m x) := by
    simp only [X, Real.log_rpow (hm _), mul_sum]
  rw [hL, show (n : ℝ)⁻¹ * (∑ x, X x) = Rank.meanRoot p m by
    unfold Rank.meanRoot; rw [div_eq_inv_mul]] at h
  have hRoot : 0 < rootRow p m := mul_pos hRow (Real.rpow_pos_of_pos hMean _)
  refine ⟨hRoot, ?_⟩
  have hNorm : (p + 1) * ((n : ℝ)⁻¹ * ((1 / (p + 1)) * ∑ x, Real.log (m x))) =
      (∑ x, Real.log (m x)) / n := by
    field_simp [hN₀.ne', hP.ne']
  rw [hNorm] at h
  rw [rootRow, Real.log_mul hRow.ne' (Real.rpow_pos_of_pos hMean _).ne', Real.log_rpow hMean]
  exact add_le_add_right h _

private theorem log_quarticUpper {n : ℕ} (hn : 0 < n) {p : ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (hw₁ : ∀ i, massWeight m i < 1)
    (hZ : 0 < quarticZ p (massWeight m)) :
    Real.log (quarticUpper p m) = Real.log (quarticZ p (massWeight m)) + Real.log (massTotal m) +
      (∑ i, massWeight m i * (Real.log (massWeight m i) +
        Real.log (analyticRow 4 (massWeight m i)⁻¹))) -
      (p - 4) * (∑ i, massWeight m i * Real.log (Real.sin (Real.pi * massWeight m i))) := by
  let M := massTotal m
  let w := massWeight m
  have hM : 0 < M := massTotal_pos hn hm
  have hw (i : Fin n) : 0 < w i := div_pos (hm i) hM
  have hW : ∑ i, w i = 1 := massWeight_sum_one hn hm
  have hMass (i : Fin n) : Real.log (m i) = Real.log M + Real.log (w i) := by
    rw [← Real.log_mul hM.ne' (hw i).ne']
    congr 1
    change m i = M * (m i / M)
    field_simp [hM.ne']
  have hE (i : Fin n) :
      2 * (w i * Real.log (m i / quarticGauge p (w i))) =
        w i * (2 * Real.log M) + w i * (Real.log (w i) + Real.log (analyticRow 4 (w i)⁻¹)) -
        (p - 4) * (w i * Real.log (Real.sin (Real.pi * w i))) := by
    rw [Real.log_div (hm i).ne' (quarticGauge_pos (hw i) (hw₁ i)).ne', hMass i]
    have h := congrArg (w i * ·) (quarticGauge_log (p := p) (hw i) (hw₁ i))
    linear_combination -h
  change Real.log (quarticZ p w / M * Real.exp (2 * ∑ i, w i * Real.log (m i / quarticGauge p (w i)))) = _
  rw [Real.log_mul (div_pos hZ hM).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hZ.ne' hM.ne',
    mul_sum, sum_congr rfl (fun i _ => hE i), sum_sub_distrib, sum_add_distrib, ← sum_mul,
    ← mul_sum, hW, one_mul]
  ring

theorem quartic_log_rootComparison {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hw₁ : ∀ i, massWeight m i < 1)
    (hZ : 0 < quarticZ p (massWeight m)) :
    quarticBase (massWeight m) + (p - 4) * quarticSineDeficit (massWeight m) -
      Real.log (quarticZ p (massWeight m) / quarticRegularRatio p n) ≤
      Real.log (rootRow p m / quarticUpper p m) := by
  let M := massTotal m
  let w := massWeight m
  have hM : 0 < M := massTotal_pos (by omega) hm
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  have hReg := quarticRegularRatio_pos hp hN
  have hR := log_rootRow_lower hn hp hm
  have hU : 0 < quarticUpper p m := mul_pos (div_pos hZ hM) (Real.exp_pos _)
  have hLogR : Real.log (quarticRegularRatio p n) =
      Real.log (analyticRow p n) - Real.log (analyticRow 4 n) +
        (p - 4) * Real.log (Real.sin (Real.pi / n)) := by
    have hA := analyticRow_pos hp hN
    have h₄ := analyticRow_pos (by norm_num : 0 < (4 : ℝ)) hN
    have hS := regular_sin_pos hN
    rw [quarticRegularRatio, Real.log_mul (div_pos hA h₄).ne' (Real.rpow_pos_of_pos hS _).ne',
      Real.log_div hA.ne' h₄.ne', Real.log_rpow hS]
  have hLogMass : (∑ i, Real.log (m i)) / n = Real.log M + (∑ i, Real.log (w i)) / n := by
    have hTerm (i : Fin n) : Real.log (m i) = Real.log M + Real.log (w i) := by
      have hi : 0 < w i := div_pos (hm i) hM
      rw [← Real.log_mul hM.ne' hi.ne']
      congr 1
      change m i = M * (m i / M)
      field_simp [hM.ne']
    simp only [hTerm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn₀.ne']
  rw [hLogMass] at hR
  rw [Real.log_div hR.1.ne' hU.ne', log_quarticUpper (by omega) hm hw₁ hZ,
    Real.log_div hZ.ne' hReg.ne', hLogR]
  change quarticBase w + (p - 4) * quarticSineDeficit w - _ ≤ _
  unfold quarticBase quarticSineDeficit
  linarith only [hR.2]

end ACS12.NativeCells

end QuarticRootComparison

section QuarticBaseTangent

namespace ACS12.NativeCells

open Finset hiding Icc
open Set

noncomputable section

def quarticPolyLog (y : ℝ) : ℝ :=
  Real.log (1 - y ^ 2) + Real.log (1 + 11 * y ^ 2)

private def quarticPolyFirst (y : ℝ) : ℝ :=
  quarticPolyLog y - 2 * y ^ 2 / (1 - y ^ 2) + 22 * y ^ 2 / (1 + 11 * y ^ 2)

private def quarticPolySecond (y : ℝ) : ℝ :=
  22 * y * (3 + 11 * y ^ 2) / (1 + 11 * y ^ 2) ^ 2 -
    2 * y * (3 - y ^ 2) / (1 - y ^ 2) ^ 2

private theorem cap_square_bound {y : ℝ} (hy : y ∈ Icc 0 (1 / 4)) :
    y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
  pow_le_pow_left₀ hy.1 hy.2 2

private theorem cap_factors_pos {y : ℝ} (hy : y ∈ Icc 0 (1 / 4)) :
    0 < 1 - y ^ 2 ∧ 0 < 1 + 11 * y ^ 2 := by
  exact ⟨by nlinarith only [cap_square_bound hy], by positivity⟩

theorem quarticPolyLog_deriv {y : ℝ} (hy : y ∈ Icc 0 (1 / 4)) :
    HasDerivAt quarticPolyLog
      (-2 * y / (1 - y ^ 2) + 22 * y / (1 + 11 * y ^ 2)) y := by
  obtain ⟨h₁, h₂⟩ := cap_factors_pos hy
  have hsq := hasDerivAt_pow 2 y
  unfold quarticPolyLog
  convert (hsq.const_sub 1 |>.log h₁.ne').add
    ((hsq.const_mul 11).const_add 1 |>.log h₂.ne') using 1
  norm_num
  ring

private theorem quarticPoly_deriv {y : ℝ} (hy : y ∈ Icc 0 (1 / 4)) :
    HasDerivAt (fun y => y * quarticPolyLog y) (quarticPolyFirst y) y := by
  unfold quarticPolyFirst
  refine ((hasDerivAt_id y).mul (quarticPolyLog_deriv hy)).congr_deriv ?_
  simp only [id_eq, one_mul, div_eq_mul_inv]
  ring

private theorem quarticPolyFirst_deriv {y : ℝ} (hy : y ∈ Icc 0 (1 / 4)) :
    HasDerivAt quarticPolyFirst (quarticPolySecond y) y := by
  obtain ⟨h₁, h₂⟩ := cap_factors_pos hy
  have hsq := hasDerivAt_pow 2 y
  have hm := (hsq.const_mul 2).div (hsq.const_sub 1) h₁.ne'
  have hp := (hsq.const_mul 22).div ((hsq.const_mul 11).const_add 1) h₂.ne'
  unfold quarticPolyFirst quarticPolySecond
  convert (((quarticPolyLog_deriv hy).sub hm).add hp) using 1
  norm_num
  field_simp [h₁.ne', h₂.ne']
  ring

private theorem quarticPolySecond_le {y : ℝ} (hy : y ∈ Icc 0 (1 / 4)) :
    quarticPolySecond y ≤ 63 / 10 := by
  obtain ⟨h₁, h₂⟩ := cap_factors_pos hy
  have hminus : 6 * y ≤ 2 * y * (3 - y ^ 2) / (1 - y ^ 2) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos h₁)).mpr
    have h := mul_nonneg (show 0 ≤ 2 * y ^ 3 by have := hy.1; positivity)
      (show 0 ≤ 5 - 3 * y ^ 2 by nlinarith only [cap_square_bound hy])
    nlinarith only [h]
  have hsplit :
      22 * y * (3 + 11 * y ^ 2) / (1 + 11 * y ^ 2) ^ 2 - 6 * y =
        y * (60 + 110 * y ^ 2 - 726 * y ^ 4) / (1 + 11 * y ^ 2) ^ 2 := by
    field_simp
    ring
  have hden : 0 < 1 + 25 * y ^ 2 := by positivity
  have hratio :
      y * (60 + 110 * y ^ 2 - 726 * y ^ 4) / (1 + 11 * y ^ 2) ^ 2 ≤
        63 * y / (1 + 25 * y ^ 2) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos h₂) hden).mpr
    have h : 0 ≤ 3 - 224 * y ^ 2 + 5599 * y ^ 4 + 18150 * y ^ 6 := by
      nlinarith only [sq_nonneg (3 - 112 * y ^ 2), sq_nonneg (y ^ 2), sq_nonneg (y ^ 3)]
    linarith only [mul_nonneg hy.1 h]
  have hcap : 63 * y / (1 + 25 * y ^ 2) ≤ 63 / 10 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [sq_nonneg (5 * y - 1)]
  unfold quarticPolySecond
  linarith only [hminus, hsplit, hratio, hcap]

private def quarticPolyAdjusted (x y : ℝ) : ℝ :=
  y * quarticPolyLog y - (63 / 20) * (y - x) ^ 2

private theorem quarticPolyAdjusted_concave (x : ℝ) :
    ConcaveOn ℝ (Icc 0 (1 / 4)) (quarticPolyAdjusted x) := by
  let D (y : ℝ) := quarticPolyFirst y - (63 / 10) * (y - x)
  let DD (y : ℝ) := quarticPolySecond y - 63 / 10
  have hd (y : ℝ) (hy : y ∈ Icc 0 (1 / 4)) :
      HasDerivAt (quarticPolyAdjusted x) (D y) y := by
    unfold quarticPolyAdjusted D
    refine ((quarticPoly_deriv hy).sub
      ((((hasDerivAt_id y).sub_const x).pow 2).const_mul (63 / 20))).congr_deriv ?_
    norm_num
    ring
  have hdd (y : ℝ) (hy : y ∈ Icc 0 (1 / 4)) : HasDerivAt D (DD y) y := by
    unfold D DD
    refine ((quarticPolyFirst_deriv hy).sub
      (((hasDerivAt_id y).sub_const x).const_mul (63 / 10))).congr_deriv ?_
    simp
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (f' := D) (f'' := DD)
  · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
  · exact fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt
  · exact fun y hy => (hdd y (interior_subset hy)).hasDerivWithinAt
  · exact fun y hy => sub_nonpos.mpr (quarticPolySecond_le (interior_subset hy))

theorem quartic_log_row_inverse {y : ℝ} (hy : 0 < y) (hy4 : y ≤ 1 / 4) :
    Real.log (analyticRow 4 y⁻¹) =
      quarticPolyLog y - Real.log 45 - 4 * Real.log y := by
  obtain ⟨h₁, h₂⟩ := cap_factors_pos ⟨hy.le, hy4⟩
  have hY : 1 < y⁻¹ := (one_lt_inv₀ hy).mpr (by linarith)
  have hPower : (y⁻¹ ^ 4 + 10 * y⁻¹ ^ 2 - 11) / 45 =
      (1 - y ^ 2) * (1 + 11 * y ^ 2) / (45 * y ^ 4) := by
    field_simp [hy.ne']
    ring
  rw [analyticRow_four_eq hY, hPower,
    Real.log_div (mul_pos h₁ h₂).ne' (by positivity : 45 * y ^ 4 ≠ 0),
    Real.log_mul h₁.ne' h₂.ne', Real.log_mul (by norm_num : (45 : ℝ) ≠ 0) (pow_ne_zero 4 hy.ne'),
    Real.log_pow]
  unfold quarticPolyLog
  ring

/-- A tangent in the mass variable bounds the quartic comparison from below
in terms of entropy, reverse entropy and variance. -/
theorem quarticBase_lower {n : ℕ} (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ 1 / 4) (hW : ∑ i, w i = 1) :
    ((∑ i, let u := (n : ℝ) * w i
      3 * (u * Real.log u - u + 1) - (u - 1 - Real.log u) -
        (63 / 20) * (u - 1) ^ 2 / (n : ℝ)) / (n : ℝ)) ≤ quarticBase w := by
  let x : ℝ := (n : ℝ)⁻¹
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := inv_pos.mpr hN
  have hx4 : x ≤ 1 / 4 := by
    unfold x
    rw [inv_eq_one_div, div_le_iff₀ hN]
    linarith
  have hX : ∑ _ : Fin n, x = 1 := by
    simp only [x, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have hMean : (∑ i, x * w i) = x := by rw [← mul_sum, hW, mul_one]
  have hJ := (quarticPolyAdjusted_concave x).le_map_sum
    (t := (univ : Finset (Fin n))) (w := fun _ => x) (p := w)
    (fun _ _ => hx.le) hX (fun i _ => ⟨(hw i).le, hcap i⟩)
  simp only [smul_eq_mul, hMean] at hJ
  rw [← mul_sum, show quarticPolyAdjusted x x = x * quarticPolyLog x by
    simp [quarticPolyAdjusted]] at hJ
  have hCorr := (mul_le_mul_iff_of_pos_left hx).mp hJ
  have hRegLog : Real.log (analyticRow 4 (n : ℝ)) =
      quarticPolyLog x - Real.log 45 + 4 * Real.log (n : ℝ) := by
    have h := quartic_log_row_inverse hx hx4
    simp only [x, inv_inv, Real.log_inv] at h ⊢
    linarith only [h]
  let f (i : Fin n) : ℝ :=
    let u := (n : ℝ) * w i
    3 * (u * Real.log u - u + 1) - (u - 1 - Real.log u) -
      (63 / 20) * (u - 1) ^ 2 / (n : ℝ)
  let d (i : Fin n) : ℝ := w i * (Real.log (w i) + Real.log (analyticRow 4 (w i)⁻¹))
  have hf (i : Fin n) :
      f i / (n : ℝ) + d i =
        x * Real.log (w i) + (3 * w i * Real.log (n : ℝ) + x * Real.log (n : ℝ)) -
          w i * Real.log 45 - 4 * (w i - x) + quarticPolyAdjusted x (w i) := by
    simp only [f, d, x, quarticPolyAdjusted, quartic_log_row_inverse (hw i) (hcap i),
      Real.log_mul hN.ne' (hw i).ne']
    field_simp [hN.ne']
    ring
  have hSum : (∑ i, f i) / (n : ℝ) + ∑ i, d i =
      (∑ i, Real.log (w i)) / (n : ℝ) + 4 * Real.log (n : ℝ) - Real.log 45 +
        ∑ i, quarticPolyAdjusted x (w i) := by
    have hLogX : (∑ _ : Fin n, x * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      rw [← sum_mul, hX, one_mul]
    have hCentered : (∑ i, (w i - x)) = 0 := by
      rw [sum_sub_distrib, hW, hX, sub_self]
    rw [sum_div, ← sum_add_distrib, sum_congr rfl (fun i _ => hf i)]
    simp only [sum_add_distrib, sum_sub_distrib, hLogX]
    simp only [← mul_sum, ← sum_mul, hW, hCentered, one_mul, mul_zero, sub_zero]
    dsimp only [x]
    rw [div_eq_inv_mul]
    ring
  change (∑ i, f i) / (n : ℝ) ≤ quarticBase w
  unfold quarticBase
  rw [hRegLog]
  change (∑ i, f i) / (n : ℝ) ≤
    quarticPolyLog x - Real.log 45 + 4 * Real.log (n : ℝ) +
      (∑ i, Real.log (w i)) / (n : ℝ) - ∑ i, d i
  linarith only [hCorr, hSum]

end

end ACS12.NativeCells

end QuarticBaseTangent
