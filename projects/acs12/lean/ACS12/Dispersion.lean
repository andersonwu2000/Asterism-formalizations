import ACS12.Rank
import Mathlib

/-! Scalar bounds for the weighted comparison up to exponent two. -/

section PureNativeOneValue

namespace ACS12.GammaMeasure

open Set

theorem pureZ_one_eq : pureZ 1 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  have hE : (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) = fun n : ℕ => (n : ℝ) ^ (-2 : ℝ) := by
    funext n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, one_div]
  rw [hE] at h
  have hS := (Real.summable_nat_rpow (p := (-2 : ℝ))).mpr (by norm_num)
  have hT := hS.tsum_eq_zero_add
  simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), zero_add] at hT
  have hPow : pureZ 1 = (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    simp only [pureZ, powerTail, one_mul, Nat.cast_one, Nat.cast_add, add_comm]
    norm_num
  rw [hPow, ← hT, h]

end ACS12.GammaMeasure

end PureNativeOneValue

section EvenExponentRows

namespace ACS12.NativeCells

open MeasureTheory Set
open GammaMeasure (gammaArgument gammaDensity powerTail)
open CenteredCircle.AllN

private theorem scaledBoseMoment {r : ℕ} (hr : 0 < r) {d : ℝ} (hd : 0 < d) :
    (∫ s : ℝ in Ioi 0, s ^ r / (Real.exp (d * s) - 1)) =
      (r.factorial : ℝ) * powerTail ((r : ℝ) + 1) 1 / d ^ (r + 1) := by
  let f (x : ℝ) := x ^ r * (Real.exp (-x) / (1 - Real.exp (-x)))
  have hEq (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      s ^ r / (Real.exp (d * s) - 1) = (d ^ r)⁻¹ * f (d * s) := by
    have hD := mul_pos hd (show 0 < s from hs)
    have hDen := (expHead_den_pos hD).ne'
    have hDen' := (expTail_den_pos hD).ne'
    dsimp only [f]
    rw [mul_pow,Real.exp_neg]
    field_simp [hd.ne',hDen',Real.exp_ne_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_const_mul,
    integral_comp_mul_left_Ioi f 0 hd,mul_zero,smul_eq_mul]
  have hE : (∫ s : ℝ in Ioi 0, f s) = (r.factorial : ℝ) * powerTail ((r : ℝ) + 1) 1 := by
    simpa only [f,Nat.cast_one,mul_one] using GammaMeasure.boseMoment_nat_integral hr (by decide : 0 < (1 : ℕ))
  rw [hE,pow_succ]
  field_simp [hd.ne']

private theorem scaledBoseMoment_integrable {r : ℕ} (hr : 0 < r) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun s => s ^ r / (Real.exp (d * s) - 1)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [scaledBoseMoment hr hd]
  have hq : 1 < (r : ℝ) + 1 := by exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hr)
  exact (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (GammaMeasure.powerTail_pos hq (by decide))) (pow_pos hd _)).ne'

private theorem powerTail_two_eq : powerTail 2 1 = Real.pi ^ 2 / 6 := by
  simpa only [GammaMeasure.pureZ,one_mul,show (1 : ℝ) + 1 = 2 by norm_num] using GammaMeasure.pureZ_one_eq

theorem powerTail_four_eq : powerTail 4 1 = Real.pi ^ 4 / 90 := by
  have h := hasSum_zeta_four.tsum_eq
  have hE : (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) = fun n : ℕ => (n : ℝ) ^ (-4 : ℝ) := by
    funext n
    rw [Real.rpow_neg (Nat.cast_nonneg n),Real.rpow_ofNat,one_div]
  rw [hE] at h
  have hS := (Real.summable_nat_rpow (p := (-4 : ℝ))).mpr (by norm_num)
  have hT := hS.tsum_eq_zero_add
  simp only [Nat.cast_zero,Real.zero_rpow (by norm_num : (-4 : ℝ) ≠ 0),zero_add] at hT
  have hP : powerTail 4 1 = (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
    simp only [powerTail,Nat.cast_one,Nat.cast_add,add_comm]
  rw [hP,← hT,h]

private theorem density_two_sinh {s : ℝ} (hs : 0 < s) :
    gammaDensity 2 s * Real.sinh (Real.pi * s) = 2 * s := by
  have h := GammaMeasure.imageDensity_two (L := 2 * Real.pi) (by positivity) hs
  rw [GammaMeasure.imageDensity_eq_spectral 2 (by positivity : 0 < 2 * Real.pi)] at h
  have hArg : 2 * Real.pi * s / (2 * Real.pi) = s := by field_simp [Real.pi_ne_zero]
  have hArg' : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  rw [hArg,hArg'] at h
  have hEq : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [hEq] at h
  linarith only [h]

private theorem density_four_eq (s : ℝ) :
    gammaDensity 4 s = (2 / 3) * (1 + s ^ 2) * gammaDensity 2 s := by
  have hC : gammaArgument 2 s = gammaArgument 1 s + 1 := by
    unfold gammaArgument
    push_cast
    ring
  have hN : gammaArgument 1 s ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
  have hNorm : ‖gammaArgument 1 s‖ ^ 2 = 1 + s ^ 2 := by
    have h := GammaMeasure.norm_gammaArgument_add 1 s 0
    norm_num at h
    exact h
  have hG : ‖Complex.Gamma (gammaArgument 2 s)‖ ^ 2 =
      (1 + s ^ 2) * ‖Complex.Gamma (gammaArgument 1 s)‖ ^ 2 := by
    rw [hC,Complex.Gamma_add_one _ hN,norm_mul,mul_pow,hNorm]
  have hArg₂ : ((2 / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I = gammaArgument 1 s := by norm_num [gammaArgument]
  have hArg₄ : ((4 / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I = gammaArgument 2 s := by norm_num [gammaArgument]
  unfold gammaDensity
  rw [hArg₂,hArg₄,hG]
  norm_num [Real.rpow_ofNat]
  ring

theorem boseRow_two_eq {N : ℝ} (hN : 0 < N) : boseRow 2 N = N ^ 2 / 3 := by
  let d := 2 * Real.pi / N
  have hd : 0 < d := by dsimp only [d]; positivity
  have hG := scaledBoseMoment (r := 1) (by decide) hd
  unfold boseRow
  have hE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      2 * gammaDensity 2 s * (2 * Real.sinh (Real.pi * s) / (Real.exp (2 * Real.pi * s / N) - 1)) =
        8 * (s ^ (1 : ℕ) / (Real.exp (d * s) - 1)) := by
    have hArg : 2 * Real.pi * s / N = d * s := by dsimp only [d]; ring
    rw [hArg,pow_one]
    have h := density_two_sinh (show 0 < s from hs)
    linear_combination (4 / (Real.exp (d * s) - 1)) * h
  rw [setIntegral_congr_fun measurableSet_Ioi hE,integral_const_mul,hG]
  norm_num [powerTail_two_eq]
  dsimp only [d]
  field_simp [hN.ne',Real.pi_ne_zero]
  ring

theorem boseRow_four_eq {N : ℝ} (hN : 0 < N) : boseRow 4 N = (N ^ 4 + 10 * N ^ 2) / 45 := by
  let d := 2 * Real.pi / N
  have hd : 0 < d := by dsimp only [d]; positivity
  have hI₁ := scaledBoseMoment_integrable (r := 1) (by decide) hd
  have hI₃ := scaledBoseMoment_integrable (r := 3) (by decide) hd
  have hG₁ := scaledBoseMoment (r := 1) (by decide) hd
  have hG₃ := scaledBoseMoment (r := 3) (by decide) hd
  unfold boseRow
  have hE (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      2 * gammaDensity 4 s * (2 * Real.sinh (Real.pi * s) / (Real.exp (2 * Real.pi * s / N) - 1)) =
        (16 / 3) * (s ^ (1 : ℕ) / (Real.exp (d * s) - 1) + s ^ (3 : ℕ) / (Real.exp (d * s) - 1)) := by
    have hArg : 2 * Real.pi * s / N = d * s := by dsimp only [d]; ring
    rw [hArg,pow_one,density_four_eq]
    have h := density_two_sinh (show 0 < s from hs)
    linear_combination ((8 / 3) * (1 + s ^ 2) / (Real.exp (d * s) - 1)) * h
  rw [setIntegral_congr_fun measurableSet_Ioi hE,integral_const_mul,integral_add hI₁ hI₃,hG₁,hG₃]
  norm_num [powerTail_two_eq,powerTail_four_eq]
  dsimp only [d]
  field_simp [hN.ne',Real.pi_ne_zero]
  ring

theorem analyticRow_two_eq {N : ℝ} (hN : 1 < N) : analyticRow 2 N = (N ^ 2 - 1) / 3 := by
  rw [← boseRow_sub_self (by norm_num : (0 : ℝ) < 2) hN,boseRow_two_eq (zero_lt_one.trans hN),boseRow_two_eq zero_lt_one]
  ring

theorem analyticRow_four_eq {N : ℝ} (hN : 1 < N) : analyticRow 4 N = (N ^ 4 + 10 * N ^ 2 - 11) / 45 := by
  rw [← boseRow_sub_self (by norm_num : (0 : ℝ) < 4) hN,boseRow_four_eq (zero_lt_one.trans hN),boseRow_four_eq zero_lt_one]
  ring

end ACS12.NativeCells

end EvenExponentRows

section NativeNormalization

namespace ACS12.NativeCells

open Set
open Pressure (massTotal massTotal_pos massWeight massWeight_sum_one)

noncomputable def meanMass {n : ℕ} (m : Fin n → ℝ) : ℝ := massTotal m / (n : ℝ)

noncomputable def relativeMass {n : ℕ} (m : Fin n → ℝ) (i : Fin n) : ℝ := m i / meanMass m

noncomputable def nativeDeficit {n : ℕ} (p : ℝ) (m : Fin n → ℝ) : ℝ :=
  -∑ i, massWeight m i * Real.log (relativeMass m i *
    (analyticRow p ((n : ℝ) / relativeMass m i) / analyticRow p (n : ℝ)))

private theorem meanMass_pos {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    0 < meanMass m := div_pos (massTotal_pos hn hm) (Nat.cast_pos.mpr hn)

theorem relativeMass_sum {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    (∑ i, relativeMass m i) = (n : ℝ) := by
  have hM := massTotal_pos hn hm
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold relativeMass meanMass
  rw [← Finset.sum_div, ← massTotal]
  field_simp [hM.ne',hN.ne']

theorem trialCount_eq {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (i : Fin n) :
    (massWeight m i)⁻¹ = (n : ℝ) / relativeMass m i := by
  have hM := massTotal_pos hn hm
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold relativeMass meanMass massWeight
  field_simp [(hm i).ne',hM.ne',hN.ne']

theorem logRowMean_normalized {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    logRowMean p m = meanMass m * analyticRow p (n : ℝ) * Real.exp (-nativeDeficit p m) := by
  have hM := meanMass_pos (by omega) hm
  have hN : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  have hA := analyticRow_pos hp hN
  let c := meanMass m * analyticRow p (n : ℝ)
  have hc : 0 < c := mul_pos hM hA
  let X (i : Fin n) := relativeMass m i *
    (analyticRow p ((n : ℝ) / relativeMass m i) / analyticRow p (n : ℝ))
  have hT (i : Fin n) : 1 < (massWeight m i)⁻¹ := by
    unfold massWeight
    rw [inv_div]
    apply (lt_div_iff₀ (hm i)).mpr
    have hi : (Finset.univ.erase i : Finset (Fin n)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    have h := Finset.sum_pos (s := Finset.univ.erase i) (fun j _ => hm j) hi
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),sub_pos] at h
    simpa only [massTotal,one_mul] using h
  have hX (i : Fin n) : 0 < X i := by
    unfold X relativeMass
    have h := analyticRow_pos hp ((trialCount_eq (by omega) hm i).symm ▸
      (hT i) : 1 < (n : ℝ) / relativeMass m i)
    exact mul_pos (div_pos (hm i) hM) (div_pos h hA)
  have hEq (i : Fin n) : m i * analyticRow p (massWeight m i)⁻¹ = c * X i := by
    rw [trialCount_eq (by omega) hm]
    unfold c X relativeMass
    field_simp [hM.ne',hA.ne']
  have hE : (∑ i, massWeight m i * Real.log (m i * analyticRow p (massWeight m i)⁻¹)) =
      Real.log c - nativeDeficit p m := by
    simp_rw [hEq,Real.log_mul hc.ne' (hX _).ne',mul_add]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,massWeight_sum_one (by omega) hm,one_mul]
    unfold nativeDeficit
    ring
  rw [logRowMean,hE,sub_eq_add_neg,Real.exp_add,Real.exp_log hc]

end ACS12.NativeCells

end NativeNormalization

section PressureRowShape

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaDeficit (signedDensity)
open GammaMeasure (signedDensity_pos)
open NativeCells (analyticRow_pos analyticRow_two_eq)

theorem pressureLogCountRow_pos {p v : ℝ} (hp : 0 < p) (hv : 0 < v) :
    0 < pressureLogCountRow p v := by
  unfold pressureLogCountRow
  exact mul_pos (Real.exp_pos _) (analyticRow_pos hp (Real.one_lt_exp_iff.mpr hv))

private theorem pressureLogCountRow_two {v : ℝ} (hv : 0 < v) :
    pressureLogCountRow 2 v = (1 - Real.exp (-2 * v)) / 3 := by
  unfold pressureLogCountRow
  rw [analyticRow_two_eq (Real.one_lt_exp_iff.mpr hv)]
  have h : Real.exp (-2 * v) * Real.exp v ^ 2 = 1 := by
    rw [pow_two,← Real.exp_add,← Real.exp_add,show -2 * v + (v + v) = 0 by ring,Real.exp_zero]
  linear_combination h / 3

theorem pressureLogCountRow_shape {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) :
    StrictConcaveOn ℝ (Ioi 0) (pressureLogCountRow p) ∧
      StrictMonoOn (pressureLogCountRow p) (Ioi 0) := by
  rcases hp₂.eq_or_lt with rfl | hp₂'
  · constructor
    · refine ⟨convex_Ioi _,?_⟩
      intro x hx y hy hxy a b ha hb hab
      have hXY := (convex_Ioi (0 : ℝ)) hx hy ha.le hb.le hab
      have h₁ : 0 < x := hx
      have h₂ : 0 < y := hy
      have h₃ : 0 < a * x + b * y := hXY
      simp only [smul_eq_mul,pressureLogCountRow_two h₁,pressureLogCountRow_two h₂,pressureLogCountRow_two h₃]
      have hne : -2 * x ≠ -2 * y := fun h => hxy (by linarith only [h])
      have h := strictConvexOn_exp.2 (mem_univ (-2 * x)) (mem_univ (-2 * y)) hne ha hb hab
      simp only [smul_eq_mul] at h
      rw [show a * (-2 * x) + b * (-2 * y) = -2 * (a * x + b * y) by ring] at h
      linarith only [h,hab]
    · intro x hx y hy h
      rw [pressureLogCountRow_two hx,pressureLogCountRow_two hy]
      have hE := Real.exp_lt_exp.mpr (show -2 * y < -2 * x by linarith only [h])
      linarith only [hE]
  · let e := signedDensity p 1
    let G (v s : ℝ) := e s * calibratedBose p s v
    let C := 2 / Real.pi ^ p
    have hC : 0 < C := div_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _)
    have hI (v : ℝ) (hv : 0 < v) : IntegrableOn (G v) (Ioi 0) := (actualRow_calibrated hp hp₂' hv).1
    have hE (v : ℝ) (hv : 0 < v) : pressureLogCountRow p v = C *
        (GammaMeasure.powerTail p 1 - ∫ s : ℝ in Ioi 0, G v s) := (actualRow_calibrated hp hp₂' hv).2
    constructor
    · refine ⟨convex_Ioi _,?_⟩
      intro x hx y hy hxy a b ha hb hab
      have hXY : 0 < a * x + b * y := (convex_Ioi (0 : ℝ)) hx hy ha.le hb.le hab
      have hA : IntegrableOn (fun s => a * G x s + b * G y s) (Ioi 0) :=
        ((hI x hx).const_mul a).add ((hI y hy).const_mul b)
      have hB (s : ℝ) (hs : 0 < s) : G (a * x + b * y) s < a * G x s + b * G y s := by
        have h := (calibratedBose_strictConvex (p := p) hp.le hs).2
          (mem_univ x) (mem_univ y) hxy ha hb hab
        simp only [smul_eq_mul] at h
        have hP := mul_lt_mul_of_pos_left h (signedDensity_pos hp.le hp₂' zero_lt_one hs)
        dsimp only [G]
        linarith only [hP]
      let μ := volume.restrict (Ioi (0 : ℝ))
      letI : NeZero μ := ⟨positiveHalfLine_ne_zero⟩
      have h := integral_strict_of_ae_lt μ (hI _ hXY) hA (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact hB s hs)
      rw [integral_add ((hI x hx).const_mul a) ((hI y hy).const_mul b),integral_const_mul,integral_const_mul] at h
      simp only [smul_eq_mul,hE x hx,hE y hy,hE _ hXY]
      have hP := mul_lt_mul_of_pos_left h hC
      nlinarith only [hP,congrArg (fun z : ℝ => z * C * GammaMeasure.powerTail p 1) hab]
    · intro x hx y hy hxy
      rw [hE x hx,hE y hy]
      let μ := volume.restrict (Ioi (0 : ℝ))
      letI : NeZero μ := ⟨positiveHalfLine_ne_zero⟩
      have h := integral_strict_of_ae_lt μ (hI y hy) (hI x hx) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact mul_lt_mul_of_pos_left (calibratedBose_strictAnti hp.le hs hxy)
          (signedDensity_pos hp.le hp₂' zero_lt_one hs))
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left h _) hC

theorem pressureLogCount_log_strictConcave {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) :
    StrictConcaveOn ℝ (Ioi 0) (fun v => Real.log (pressureLogCountRow p v)) := by
  obtain ⟨hC,hM⟩ := pressureLogCountRow_shape hp hp₂
  have hp₀ := zero_lt_one.trans hp
  let F := pressureLogCountRow p
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hFx := pressureLogCountRow_pos hp₀ hx
  have hFy := pressureLogCountRow_pos hp₀ hy
  have hDiff : F x ≠ F y := hM.injOn.ne hx hy hxy
  have hA := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr hFx) (mem_Ioi.mpr hFy) hDiff ha hb hab
  have hB := hC.concaveOn.2 hx hy ha.le hb.le hab
  have hP : 0 < a * F x + b * F y := add_pos (mul_pos ha hFx) (mul_pos hb hFy)
  simp only [smul_eq_mul] at hA hB ⊢
  exact hA.trans_le (Real.log_le_log hP hB)

end ACS12.Pressure

end PressureRowShape

section Curvature

namespace ACS12.Analytic
open Set

theorem located_slope {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (d x) x) :
    ∃ x ∈ Ioo a b, d x = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f d hab (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))

/-- A minimum at the left endpoint, with at most one later loss of convexity. -/
theorem positive_to_right {f d e : ℝ → ℝ} {a b x : ℝ}
    (hax : a < x) (hxb : x ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt d (e t) t)
    (ha : f a = 0) (hda : d a = 0) (hb : 0 < f b)
    (hs : ∀ u v, a < u → u < v → v < b → e u ≤ 0 → e v ≤ 0) :
    0 < f x := by
  by_contra! hx
  have hlt : x < b := hxb.lt_of_ne (by intro h; rw [h] at hx; exact hb.not_ge hx)
  obtain ⟨r,hr,hr'⟩ := located_slope hax (fun t ht => hf t ⟨ht.1,ht.2.trans hxb⟩)
  obtain ⟨s,hs',hs''⟩ := located_slope hlt (fun t ht => hf t ⟨hax.le.trans ht.1,ht.2⟩)
  have hr0 : d r ≤ 0 := by
    rw [hr',ha,sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr hax.le)
  have hs0 : 0 < d s := by
    rw [hs'']; exact div_pos (sub_pos.mpr (lt_of_le_of_lt hx hb)) (sub_pos.mpr hlt)
  obtain ⟨u,hu,hu'⟩ := located_slope hr.1
    (fun t ht => hd t ⟨ht.1,(ht.2.trans hr.2.le).trans hxb⟩)
  obtain ⟨v,hv,hv'⟩ := located_slope (hr.2.trans hs'.1)
    (fun t ht => hd t ⟨hr.1.le.trans ht.1,ht.2.trans hs'.2.le⟩)
  have hu0 : e u ≤ 0 := by
    rw [hu',hda,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hr0 (sub_nonneg.mpr hr.1.le)
  have hv0 := hs u v hu.1 (hu.2.trans hv.1) (hv.2.trans hs'.2) hu0
  rw [hv'] at hv0
  exact (div_pos (sub_pos.mpr (lt_of_le_of_lt hr0 hs0)) (sub_pos.mpr (hr.2.trans hs'.1))).not_ge hv0

theorem positive_to_left {f d e : ℝ → ℝ} {a b x : ℝ}
    (hax : a ≤ x) (hxb : x < b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt d (e t) t)
    (hb : f b = 0) (hdb : d b = 0) (ha : 0 < f a)
    (hs : ∀ u v, a < u → u < v → v < b → e v ≤ 0 → e u ≤ 0) :
    0 < f x := by
  have h := positive_to_right (a := -b) (b := -a) (x := -x)
    (f := fun t => f (-t)) (d := fun t => -d (-t)) (e := fun t => e (-t))
    (neg_lt_neg hxb) (neg_le_neg hax)
  simp only [neg_neg, neg_eq_zero] at h
  apply h _ _ hb hdb ha
  · intro u v hu huv hv he
    exact hs (-v) (-u) (by linarith) (neg_lt_neg huv) (by linarith) he
  · intro t ht
    have hx : -t ∈ Icc a b := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    simpa [Function.comp_def] using (hf (-t) hx).comp t (hasDerivAt_id' t).neg
  · intro t ht
    have hx : -t ∈ Icc a b := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    simpa [Function.comp_def, Pi.neg_def] using ((hd (-t) hx).comp t (hasDerivAt_id' t).neg).neg

end ACS12.Analytic

end Curvature

section RankRow

namespace ACS12.Analytic
open ACS12.Pressure ACS12.NativeCells

theorem moment_one {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    centeredMoment m 1 = massGeometricMean m * (n:ℝ) / massTotal m := by
  rw [centeredMoment_mass_power hn hm,Real.rpow_one]
  simp only [sub_self,Real.rpow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  ring

theorem log_mass_row {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    logRowMean p m / analyticRow p (n:ℝ) ≤ massGeometricMean m / (centeredMoment m 1)^p := by
  let M := massTotal m
  let g := massGeometricMean m
  let t := centeredMoment m 1
  let w := massWeight m
  let v (i : Fin n) := Real.log (M / m i)
  let f (x : ℝ) := Real.log (pressureLogCountRow p x)
  have hn₀ : 0 < n := by omega
  have hn₁ : (1:ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  have hn₂ := zero_lt_one.trans hn₁
  have hp₀ := zero_lt_one.trans hp
  have hM : 0 < M := massTotal_pos hn₀ hm
  have hg : 0 < g := Real.exp_pos _
  have ht : 1 ≤ t := centeredMoment_ge_one hn₀ hm _
  have ht₀ := zero_lt_one.trans_le ht
  have hv (i : Fin n) : 0 < v i := Real.log_pos ((one_lt_div (hm i)).mpr (massTotal_gt_mass hn hm i))
  have hw : (∑ i, w i) = 1 := massWeight_sum_one hn₀ hm
  have hv' : (∑ i, w i * v i) = Real.log M - Real.log g := by
    simp only [v, Real.log_div hM.ne' (hm _).ne',mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hw,one_mul,g,massGeometricMean,Real.log_exp,w]
  have hlog : Real.log t = Real.log g + Real.log n - Real.log M := by
    unfold t
    rw [moment_one hn₀ hm,Real.log_div (mul_pos hg hn₂).ne' hM.ne',Real.log_mul hg.ne' hn₂.ne']
  have hvc : 0 < Real.log M - Real.log g :=
    sub_pos.mpr (Real.log_lt_log hg (massGeometricMean_lt_total hn hm))
  have hvn : Real.log M - Real.log g ≤ Real.log n := by linarith only [hlog,Real.log_nonneg ht]
  have hj : (∑ i, w i * f (v i)) ≤ f (Real.log n) := by
    have hh := (pressureLogCount_log_strictConcave hp hp₂).concaveOn.le_map_sum
      (p:=v) (w:=w) (fun i _ => (div_pos (hm i) hM).le) hw (fun i _ => hv i)
    simp only [smul_eq_mul,hv'] at hh
    exact hh.trans (Real.log_le_log (pressureLogCountRow_pos hp₀ hvc)
      ((pressureLogCountRow_shape hp hp₂).2.monotoneOn hvc (Real.log_pos hn₁) hvn))
  have hrow (i : Fin n) : Real.log (m i * analyticRow p (w i)⁻¹) =
      Real.log (m i) + p * v i + f (v i) := by
    have hx : Real.exp (v i) = (w i)⁻¹ := by
      unfold v
      rw [show (w i)⁻¹ = M / m i from inv_div _ _,Real.exp_log (div_pos hM (hm i))]
    have hS := analyticRow_pos hp₀ (Real.one_lt_exp_iff.mpr (hv i))
    unfold f
    rw [← hx,Real.log_mul (hm i).ne' hS.ne',pressureLogCountRow,
      Real.log_mul (Real.exp_ne_zero _) hS.ne',Real.log_exp]
    ring
  have hU : Real.log (logRowMean p m) =
      Real.log g + p * (Real.log M - Real.log g) + (∑ i, w i * f (v i)) := by
    rw [logRowMean,Real.log_exp]
    change (∑ i, w i * Real.log (m i * analyticRow p (w i)⁻¹)) = _
    simp only [hrow,mul_add,Finset.sum_add_distrib,mul_left_comm (w _) p,← Finset.mul_sum,hv']
    rw [show Real.log g = (∑ i, w i * Real.log (m i)) from Real.log_exp _]
  have hS := analyticRow_pos hp₀ hn₁
  have hFn : f (Real.log n) = -p * Real.log n + Real.log (analyticRow p (n:ℝ)) := by
    unfold f
    rw [pressureLogCountRow,Real.exp_log hn₂,Real.log_mul (Real.exp_ne_zero _) hS.ne',Real.log_exp]
  apply (Real.log_le_log_iff (div_pos (logRowMean_pos _ _) hS)
    (div_pos hg (Real.rpow_pos_of_pos ht₀ p))).mp
  rw [Real.log_div (logRowMean_pos _ _).ne' hS.ne',Real.log_div hg.ne'
    (Real.rpow_pos_of_pos ht₀ p).ne',Real.log_rpow ht₀,hU,hlog]
  linarith only [hj,hFn]

end ACS12.Analytic

end RankRow

section RankEta

namespace ACS12.Analytic
open Real Set

noncomputable def eta (x : ℝ) := Real.exp x - 1 - x

theorem eta_nonneg (x : ℝ) : 0 ≤ eta x := by
  unfold eta
  linarith only [Real.add_one_le_exp x]

theorem eta_dilate {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (x : ℝ) :
    eta (a*x) ≤ eta (b*x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b*x-a*x)) (Real.exp_pos (a*x)).le
  rw [← Real.exp_add, show a*x + (b*x - a*x) = b*x by ring] at h
  have hi : 0 ≤ (Real.exp (a*x)-1)*(b*x-a*x) := by
    rcases le_total 0 x with h0|h0
    · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ha h0)))
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hb h0))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha h0)))
        (sub_nonpos.mpr (mul_le_mul_of_nonpos_right hb h0))
  unfold eta
  linarith only [h,hi]

private theorem eta_endpoint :
    eta (4/5 * Real.log 16) < 11/4 * eta (31/55 * Real.log 16) := by
  have hL : Real.log 16 = 4*Real.log 2 := by
    convert Real.log_pow (2:ℝ) 4 using 1
    norm_num
  have e1 : 19/4 < Real.exp (31/55 * Real.log 16) := by
    have hquarter : 19/4 < Real.exp (9/16 * Real.log 16) := by
      apply lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le
      rw [← Real.exp_nat_mul, hL, show (↑(4:ℕ):ℝ) * (9/16 * (4 * Real.log 2)) =
        (↑(9:ℕ):ℝ) * Real.log 2 by norm_num; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      norm_num
    exact hquarter.trans_le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.log_nonneg (by norm_num))))
  have e2 : Real.exp (4/5 * Real.log 16) < 46/5 := by
    apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
    rw [← Real.exp_nat_mul, show (↑(5:ℕ):ℝ) * (4/5*Real.log 16) =
      (↑(4:ℕ):ℝ)*Real.log 16 by norm_num;ring, Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<16)]
    norm_num
  have hlog : Real.log 16 < 14/5 := by
    rw [hL]
    linarith only [ACS12.log_two_upper]
  unfold eta
  linarith only [e1, e2, hlog]

private theorem eta_first {x : ℝ} (hx : x ≤ Real.log 16) (hx0 : x ≠ 0) :
    eta (4/5 * x) < 11/4 * eta (31/55 * x) := by
  let c : ℝ := 31/55
  let b : ℝ := 4/5
  let f (t:ℝ) := 11/4 * eta (c*t) - eta (b*t)
  let d (t:ℝ) := 11/4 * (Real.exp (c*t)*c - c) - (Real.exp (b*t)*b - b)
  let e (t:ℝ) := 11/4 * (Real.exp (c*t)*c*c) - Real.exp (b*t)*b*b
  have hf (t:ℝ) : HasDerivAt f (d t) t := by
    have h (a:ℝ) := (hasDerivAt_id' t).const_mul a
    have g (a:ℝ) : HasDerivAt (fun t => eta (a*t)) (Real.exp (a*t)*a-a) t := by
      simpa [eta, mul_one, Pi.sub_def] using (((h a).exp.sub_const 1).sub (h a))
    exact ((g c).const_mul (11/4)).sub (g b)
  have hd (t:ℝ) : HasDerivAt d (e t) t := by
    have g (a:ℝ) : HasDerivAt (fun t => Real.exp (a*t)*a-a) (Real.exp (a*t)*a*a) t := by
      simpa using ((((hasDerivAt_id' t).const_mul a).exp.mul_const a).sub_const a)
    exact ((g c).const_mul (11/4)).sub (g b)
  have hz : f 0 = 0 := by simp [f,eta]
  have hd0 : d 0 = 0 := by simp [d]
  have he (t:ℝ) :
      e t = Real.exp (c*t) * (11/4*c^2-Real.exp ((b-c)*t)*b^2) := by
    unfold e
    rw [show (b-c)*t=b*t-c*t by ring, Real.exp_sub]
    field_simp
  apply sub_pos.mp
  change 0 < f x
  rcases lt_or_gt_of_ne hx0 with h|h
  · by_contra! hbad
    obtain ⟨r,hr,hr'⟩ := located_slope (d:=d) h (fun t _ => hf t)
    have hr0 : 0 ≤ d r := by
      rw [hr',hz]
      exact div_nonneg (sub_nonneg.mpr hbad) (sub_nonneg.mpr h.le)
    obtain ⟨s,hs,hs'⟩ := located_slope (d:=e) hr.2 (fun t _ => hd t)
    have hs0 : e s ≤ 0 := by
      rw [hs',hd0];exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr0) (sub_nonneg.mpr hr.2.le)
    rw [he] at hs0
    have hs1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num [b,c] : 0 ≤ b-c) hs.2.le)
    have hpos : 0 < 11/4*c^2-Real.exp ((b-c)*s)*b^2 := by
      unfold c b at hs1 ⊢
      linarith only [hs1]
    exact (mul_pos (Real.exp_pos _) hpos).not_ge hs0
  · refine positive_to_right (d:=d) (e:=e) h hx (fun t _ => hf t)
      (fun t _ => hd t) hz hd0 (sub_pos.mpr eta_endpoint) ?_
    intro u v _ huv _ hu
    rw [he] at hu ⊢
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    apply le_trans _ (nonpos_of_mul_nonpos_right hu (Real.exp_pos _))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv.le (by norm_num [b,c]))) (sq_nonneg _)) _

theorem eta_rank_strict {P x : ℝ} (hP : 11/4 ≤ P) (hx : x ≤ Real.log 16) (hx0 : x ≠ 0) :
    eta (4/5*x) < P * eta ((1-6/(5*P))*x) := by
  have hc : 31/55 ≤ 1-6/(5*P) := by
    have hp : 0 < P := by linarith only [hP]
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  exact (eta_first hx hx0).trans_le <| mul_le_mul hP
    (eta_dilate (by norm_num) hc x) (eta_nonneg _) (by linarith)

end ACS12.Analytic

end RankEta

section RankLow

namespace ACS12.Analytic
open ACS12.Pressure ACS12.NativeCells

theorem mean_pow_centered {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (b : ℝ) :
    avgPow m b = (massGeometricMean m)^b * centeredMoment m (1-b) / centeredMoment m 1 := by
  have hg : 0 < massGeometricMean m := Real.exp_pos _
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [centeredMoment_mass_power hn hm (1-b),moment_one hn hm,sub_sub_cancel,
    Real.rpow_sub hg,Real.rpow_one,avgPow]
  field_simp [(massTotal_pos hn hm).ne',(Real.rpow_pos_of_pos hg b).ne']

theorem centered_eta {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (c : ℝ) :
    (∑ i, massWeight m i * eta (c*centeredLogMass m i)) = centeredMoment m c - 1 := by
  simp only [eta,mul_sub,mul_one,Finset.sum_sub_distrib,massWeight_sum_one hn hm,
    mul_left_comm (massWeight m _) c,← Finset.mul_sum,centeredLogMass_mean_zero hn hm,
    mul_zero,sub_zero,centeredMoment]

theorem strict_power_rank {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) (hc : ∀ i j, m i ≤ 16 * m j)
    (hne : ∃ i j, m i ≠ m j) {P : ℝ} (hP : 11/4 ≤ P) :
    centeredMoment m (1-1/5) < centeredMoment m (1-6/(5*P)) ^ P := by
  let s := 1-6/(5*P)
  let w := massWeight m
  let X := centeredLogMass m
  have hM := massTotal_pos hn hm
  have hg : 0 < massGeometricMean m := Real.exp_pos _
  have hw (i : Fin n) : 0 < w i := div_pos (hm i) hM
  have cap (i : Fin n) : X i ≤ Real.log 16 := by
    have hm₁ : (∑ j, w j * Real.log (m j)) ≤ Real.log (16*m i) := by
      calc
        _ ≤ ∑ j, w j * Real.log (16*m i) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hm j) (hc j i)) (hw j).le
        _ = _ := by rw [← Finset.sum_mul,show (∑ j, w j) = 1 from massWeight_sum_one hn hm,one_mul]
    exact Real.log_le_log (div_pos hg (hm i)) ((div_le_iff₀ (hm i)).mpr
      ((Real.exp_le_exp.mpr hm₁).trans_eq (Real.exp_log (mul_pos (by norm_num) (hm i)))))
  have hwit : ∃ i, X i ≠ 0 := by
    by_contra! h
    have heq (i : Fin n) : massGeometricMean m = m i := by
      have hi := congrArg Real.exp (h i)
      unfold X centeredLogMass at hi
      rw [Real.exp_log (div_pos hg (hm i)),Real.exp_zero] at hi
      exact (div_eq_one_iff_eq (hm i).ne').mp hi
    obtain ⟨i,j,hij⟩ := hne
    exact hij ((heq i).symm.trans (heq j))
  have hη : centeredMoment m (4/5) - 1 < P * (centeredMoment m s - 1) := by
    rw [← centered_eta hn hm,← centered_eta hn hm,Finset.mul_sum]
    have hlt (i : Fin n) (hi : X i ≠ 0) : w i * eta (4/5*X i) < P * (w i * eta (s*X i)) := by
      rw [mul_left_comm P]
      exact mul_lt_mul_of_pos_left (eta_rank_strict hP (cap i) hi) (hw i)
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : X i = 0
      · simp [show centeredLogMass m i = 0 from hi,eta]
      · exact (hlt i hi).le
    · obtain ⟨i,hi⟩ := hwit
      exact ⟨i,Finset.mem_univ _,hlt i hi⟩
  have hh := one_add_mul_self_le_rpow_one_add
    (by linarith only [centeredMoment_ge_one hn hm s] : -1 ≤ centeredMoment m s - 1)
    (by linarith : 1 ≤ P)
  rw [add_sub_cancel] at hh
  rw [show (1:ℝ)-1/5=4/5 by norm_num]
  exact (show centeredMoment m (4/5) < 1+P*(centeredMoment m s-1) by linarith only [hη]).trans_le hh

theorem weighted_low {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 7/4 ≤ p) (hp₂ : p ≤ 2)
    (F : Configuration n p) (hc : ∀ i j, F.mass i ≤ 16 * F.mass j) :
    IsEqualMassRegular F := by
  let m := sortedPressureMass F
  let g := massGeometricMean m
  let t := centeredMoment m 1
  let s := 6/(5*(p+1))
  let r := (1/5:ℝ)
  have hp₀ : 0 < p := by linarith
  have hn₀ : 0 < n := by omega
  have hm (i : Fin n) : 0 < m i := F.mass_pos _
  have hg : 0 < g := Real.exp_pos _
  have ht : 0 < t := zero_lt_one.trans_le (centeredMoment_ge_one hn₀ hm _)
  have hU : originalPressureRow F / analyticRow p (n:ℝ) ≤ g / t ^ p := by
    have hu : originalPressureRow F ≤ logRowMean p m :=
      (commonRow_le_logRowMean hn hp₀ F).trans_eq (logRowMean_permute p F.mass (Tuple.sort F.phase)).symm
    exact (div_le_div_of_nonneg_right hu (analyticRow_pos hp₀
      (Nat.one_lt_cast.mpr (by omega))).le).trans (log_mass_row hn (by linarith) hp₂ hm)
  have hL : avgPow m s ^ (p+1) ≤ avgPow m r * (g / t ^ p) :=
    (weighted_rank hn hp F (fun i j => by linarith only [hc i j, F.mass_pos j])).trans
      (mul_le_mul_of_nonneg_left hU (avgPow_pos hn₀ hm r).le)
  by_cases hne : ∃ i j, m i ≠ m j
  · have hK := strict_power_rank hn₀ hm (fun i j => hc _ _) hne
      (P:=p+1) (by linarith)
    have hs : s*(p+1) = r+1 := by unfold s r; field_simp; ring
    have htop : 0 < centeredMoment m (1-s) := zero_lt_one.trans_le (centeredMoment_ge_one hn₀ hm _)
    rw [mean_pow_centered hn₀ hm s,mean_pow_centered hn₀ hm r,
      Real.div_rpow (mul_pos (Real.rpow_pos_of_pos hg s) htop).le ht.le,
      Real.mul_rpow (Real.rpow_pos_of_pos hg s).le htop.le,← Real.rpow_mul hg.le,hs,
      Real.rpow_add hg,Real.rpow_one,Real.rpow_add ht,Real.rpow_one] at hL
    change g ^ r * g * centeredMoment m (1-s) ^ (p+1) / (t ^ p * t) ≤
      g ^ r * centeredMoment m (1-r) / t * (g / t ^ p) at hL
    field_simp [(Real.rpow_pos_of_pos ht p).ne',(Real.rpow_pos_of_pos hg r).ne'] at hL
    exact (hK.not_ge hL).elim
  push Not at hne
  let i₀ : Fin n := ⟨0,hn₀⟩
  apply F.equal_mass_regular hn hp₀.le (hm i₀)
  intro i
  simpa only [m,sortedPressureMass,Function.comp_apply,Equiv.apply_symm_apply] using
    hne ((Tuple.sort F.phase).symm i) i₀

end ACS12.Analytic

end RankLow

section RankHigh

namespace ACS12.Analytic
open ACS12.Pressure ACS12.NativeCells

theorem avgPow_jensen {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) : avgPow m a ≤ (avgPow m b) ^ (a / b) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb' := ha.trans_le hb
  let w : Fin n → ℝ := fun _ => 1/(n:ℝ)
  have hw : (∑ i, w i) = 1 := by
    simp only [w, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun i => m i ^ a)
    (fun _ _ => (div_pos zero_lt_one hn').le) hw (fun i _ => Real.rpow_nonneg (hm i).le _)
    ((one_le_div ha).mpr hb)
  have hx (i : Fin n) : (m i ^ a) ^ (b/a) = m i ^ b := by
    rw [← Real.rpow_mul (hm i).le,mul_div_cancel₀ _ ha.ne']
  simp only [w,hx,one_div,inv_mul_eq_div,← Finset.sum_div] at hj
  have h : avgPow m a ^ (b/a) ≤ avgPow m b := hj
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (avgPow_pos hn hm a).le _) h (div_pos ha hb').le
  rwa [← Real.rpow_mul (avgPow_pos hn hm a).le,show b/a*(a/b)=1 by field_simp,Real.rpow_one] at h'

theorem weighted_high {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 2 ≤ p) (hp₄ : p ≤ 4)
    (F : Configuration n p) (hc : ∀ i j, F.mass i ≤ 20 * F.mass j) :
    let m := sortedPressureMass F
    let L := 5*(p+1)/6
    L * Real.log (avgPow (relativeMass m) (1/L)) + nativeDeficit p m ≤ 0 := by
  let m := sortedPressureMass F
  let L := 5*(p+1)/6
  let s := 1/L
  let r := (1/5:ℝ)
  let S := analyticRow p (n:ℝ)
  have hn₀ : 0 < n := by omega
  have hn₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hp₀ : 0 < p := by linarith
  have hL : 0 < L := by unfold L; positivity
  have hs : 0 < s := div_pos zero_lt_one hL
  have hr : r ≤ s := by
    unfold s
    rw [le_div_iff₀ hL]
    unfold r L
    linarith
  have he : L + r/s = p+1 := by
    unfold s r
    rw [one_div L,div_inv_eq_mul]
    unfold L
    ring
  have hSL : s * L = 1 := by unfold s; field_simp
  have hm (i : Fin n) : 0 < m i := F.mass_pos _
  have hS : 0 < S := analyticRow_pos hp₀ (Nat.one_lt_cast.mpr (by omega))
  have hM : 0 < meanMass m := div_pos (massTotal_pos hn₀ hm) hn₁
  have hu (i : Fin n) : 0 < relativeMass m i := div_pos (hm i) hM
  have hA := avgPow_pos hn₀ hm s
  have hB := avgPow_pos hn₀ hu s
  have hU : originalPressureRow F / S ≤ meanMass m * Real.exp (-nativeDeficit p m) := by
    have hw : originalPressureRow F ≤ logRowMean p m :=
      (commonRow_le_logRowMean hn hp₀ F).trans_eq (logRowMean_permute p F.mass (Tuple.sort F.phase)).symm
    rw [logRowMean_normalized hn hp₀ hm] at hw
    exact (div_le_iff₀ hS).mpr (hw.trans_eq (by unfold S;ring))
  have hR : avgPow m s ^ (p+1) ≤ avgPow m r * (originalPressureRow F / S) := by
    rw [show s = 6/(5*(p+1)) by unfold s L; field_simp]
    exact weighted_rank hn (by linarith) F hc
  have hT : avgPow m s ^ L ≤ originalPressureRow F / S := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hA (r/s))).mp
    rw [← Real.rpow_add hA,he,mul_comm (originalPressureRow F / S)]
    exact hR.trans (mul_le_mul_of_nonneg_right
      (avgPow_jensen hn₀ hm (by norm_num [r]) hr) (div_pos (originalPressureRow_pos hn F) hS).le)
  have hscale : avgPow m s = meanMass m ^ s * avgPow (relativeMass m) s := by
    have hx (i : Fin n) : m i ^ s = meanMass m ^ s * relativeMass m i ^ s := by
      rw [← Real.mul_rpow hM.le (hu i).le,relativeMass,mul_div_cancel₀ _ hM.ne']
    simp only [avgPow,hx,← Finset.mul_sum,mul_div_assoc]
  have hB' := hT.trans hU
  rw [hscale,Real.mul_rpow (Real.rpow_nonneg hM.le s) hB.le,← Real.rpow_mul hM.le,
    hSL,Real.rpow_one] at hB'
  have he' := Real.log_le_log (Real.rpow_pos_of_pos hB L) ((mul_le_mul_iff_right₀ hM).mp hB')
  rw [Real.log_rpow hB,Real.log_exp] at he'
  change L * Real.log (avgPow (relativeMass m) s) + nativeDeficit p m ≤ 0
  linarith only [he']

end ACS12.Analytic

end RankHigh
