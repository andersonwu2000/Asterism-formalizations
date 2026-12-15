import ACS12.Sampling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-! Circular and line densities, their moments, and their order. -/

section ExponentialSampling

namespace CenteredCircle.AllN

open Set
open scoped BigOperators

noncomputable def expHeadFactor (s : ℝ) : ℝ := s / (1 - Real.exp (-s))
noncomputable def expTailFactor (s : ℝ) : ℝ := s / (Real.exp s - 1)

theorem expHead_den_pos {s : ℝ} (hs : 0 < s) : 0 < 1 - Real.exp (-s) := by
  have he : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

theorem expTail_den_pos {s : ℝ} (hs : 0 < s) : 0 < Real.exp s - 1 := by
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  linarith

theorem hasDerivAt_expHeadFactor {s : ℝ} (hs : 0 < s) :
    HasDerivAt expHeadFactor
      ((1 - Real.exp (-s) - s * Real.exp (-s)) / (1 - Real.exp (-s)) ^ 2) s := by
  have hd := (hasDerivAt_id s).div
    ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).neg.exp))
    (ne_of_gt (expHead_den_pos hs))
  refine hd.congr_deriv ?_; simp

theorem hasDerivAt_expTailFactor {s : ℝ} (hs : 0 < s) :
    HasDerivAt expTailFactor
      ((Real.exp s - 1 - s * Real.exp s) / (Real.exp s - 1) ^ 2) s := by
  have hd := (hasDerivAt_id s).div
    ((Real.hasDerivAt_exp s).sub_const 1) (ne_of_gt (expTail_den_pos hs))
  refine hd.congr_deriv ?_; simp

theorem expHead_numerator_pos {s : ℝ} (hs : 0 < s) :
    0 < 1 - Real.exp (-s) - s * Real.exp (-s) := by
  have hx := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (ne_of_gt hs))
    (Real.exp_pos (-s))
  have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  rw [he] at hx
  nlinarith

theorem expTail_numerator_neg {s : ℝ} (hs : 0 < s) :
    Real.exp s - 1 - s * Real.exp s < 0 := by
  have hx := mul_lt_mul_of_pos_right
    (Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hs))) (Real.exp_pos s)
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  rw [he] at hx
  nlinarith

theorem strictMonoOn_expHeadFactor : StrictMonoOn expHeadFactor (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro s hs
    exact (hasDerivAt_expHeadFactor hs).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : 0 < s := by simpa using hs
    rw [(hasDerivAt_expHeadFactor hs').deriv]
    exact div_pos (expHead_numerator_pos hs') (sq_pos_of_pos (expHead_den_pos hs'))

theorem strictAntiOn_expTailFactor : StrictAntiOn expTailFactor (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro s hs
    exact (hasDerivAt_expTailFactor hs).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : 0 < s := by simpa using hs
    rw [(hasDerivAt_expTailFactor hs').deriv]
    exact div_neg_of_neg_of_pos (expTail_numerator_neg hs')
      (sq_pos_of_pos (expTail_den_pos hs'))

theorem exponential_samples_hasSum (u t s : ℝ) (hu : 0 < u) (hs : 0 < s) :
    HasSum (fun j : ℕ => Real.exp (-u * (t + j * s)))
      (Real.exp (-u * t) * (1 - Real.exp (-u * s))⁻¹) := by
  have he : Real.exp (-u * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-u * s)).le he).mul_left
    (Real.exp (-u * t))
  convert hg using 1
  ext j
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem samplingHead_exponential (u t s : ℝ) (hu : 0 < u) (hs : 0 < s) :
    samplingHead (fun x => Real.exp (-u * x)) t s =
      (Real.exp (-u * t) / u) * expHeadFactor (u * s) := by
  rw [samplingHead, (exponential_samples_hasSum u t s hu hs).tsum_eq]
  unfold expHeadFactor
  have hn : u ≠ 0 := ne_of_gt hu
  rw [show -(u * s) = -u * s by ring]
  field_simp

theorem samplingTail_exponential (u t s : ℝ) (hu : 0 < u) (hs : 0 < s) :
    samplingTail (fun x => Real.exp (-u * x)) t s =
      (Real.exp (-u * t) / u) * expTailFactor (u * s) := by
  rw [samplingTail_eq_shift, samplingHead_exponential u (t + s) s hu hs]
  unfold expHeadFactor expTailFactor
  have hn : u ≠ 0 := ne_of_gt hu
  have hd : Real.exp (u * s) - 1 ≠ 0 := ne_of_gt (expTail_den_pos (mul_pos hu hs))
  have he : Real.exp (u * s) ≠ 0 := Real.exp_ne_zero _
  rw [show -u * (t + s) = -u * t + -(u * s) by ring, Real.exp_add, Real.exp_neg]
  field_simp

theorem strictMonoOn_samplingHead_exponential (u t : ℝ) (hu : 0 < u) :
    StrictMonoOn (samplingHead (fun x => Real.exp (-u * x)) t) (Ioi 0) := by
  intro s hs h hh hsh
  rw [samplingHead_exponential u t s hu hs, samplingHead_exponential u t h hu hh]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_expHeadFactor (mul_pos hu hs) (mul_pos hu hh)
      (mul_lt_mul_of_pos_left hsh hu)) (div_pos (Real.exp_pos _) hu)

theorem strictAntiOn_samplingTail_exponential (u t : ℝ) (hu : 0 < u) :
    StrictAntiOn (samplingTail (fun x => Real.exp (-u * x)) t) (Ioi 0) := by
  intro s hs h hh hsh
  rw [samplingTail_exponential u t s hu hs, samplingTail_exponential u t h hu hh]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_expTailFactor (mul_pos hu hs) (mul_pos hu hh)
      (mul_lt_mul_of_pos_left hsh hu)) (div_pos (Real.exp_pos _) hu)

end CenteredCircle.AllN

end ExponentialSampling

section LaplaceSampling

namespace CenteredCircle.AllN

open MeasureTheory Filter Set
open scoped BigOperators

noncomputable def laplaceKernel (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ u, Real.exp (-u * t) ∂μ

theorem integral_strict_of_ae_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [NeZero μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ᵐ a ∂μ, f a < g a) :
    (∫ a, f a ∂μ) < ∫ a, g a ∂μ := by
  have hle : f ≤ᵐ[μ] g := hfg.mono (fun _ h => h.le)
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) ?_
  intro heq
  have hae := (integral_eq_iff_of_ae_le hf hg hle).mp heq
  obtain ⟨a, hlt, hequal⟩ := (hfg.and hae).exists
  exact hlt.ne hequal

variable (μ : Measure ℝ)

theorem samplingHead_laplace (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) μ)
    (hsum : Summable (fun j : ℕ => laplaceKernel μ (t + j * s))) :
    samplingHead (laplaceKernel μ) t s =
      ∫ u, samplingHead (fun x => Real.exp (-u * x)) t s ∂μ := by
  have hInt : ∀ j : ℕ, Integrable (fun u => Real.exp (-u * (t + j * s))) μ := by
    intro j
    apply hint
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hNorm : Summable (fun j : ℕ => ∫ u, ‖Real.exp (-u * (t + j * s))‖ ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), laplaceKernel] using hsum
  have hswap := integral_tsum_of_summable_integral_norm hInt hNorm
  unfold samplingHead laplaceKernel
  rw [hswap, integral_const_mul]

theorem samplingTail_laplace (t s : ℝ) (ht : 0 ≤ t) (hs : 0 < s)
    (hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) μ)
    (hsum : Summable (fun j : ℕ => laplaceKernel μ (t + s + j * s))) :
    samplingTail (laplaceKernel μ) t s =
      ∫ u, samplingTail (fun x => Real.exp (-u * x)) t s ∂μ := by
  simp_rw [samplingTail_eq_shift]
  exact samplingHead_laplace μ (t + s) s (by linarith) hs hint hsum

variable [NeZero μ]

theorem laplaceKernel_pos (t : ℝ)
    (hint : Integrable (fun u => Real.exp (-u * t)) μ) :
    0 < laplaceKernel μ t := integral_exp_pos hint

theorem samplingHead_laplace_pos (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) μ)
    (hsum : Summable (fun j : ℕ => laplaceKernel μ (t + j * s))) :
    0 < samplingHead (laplaceKernel μ) t s := by
  have hnonneg : ∀ j : ℕ, 0 ≤ laplaceKernel μ (t + j * s) := by
    intro j
    apply (laplaceKernel_pos μ _ (hint _ ?_)).le
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hlead := hsum.le_tsum 0 (fun j _ => hnonneg j)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hlead
  exact mul_pos hs ((laplaceKernel_pos μ t (hint t ht)).trans_le hlead)

theorem integrable_samplingHead_exponential (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) μ)
    (hsum : Summable (fun j : ℕ => laplaceKernel μ (t + j * s))) :
    Integrable (fun u => samplingHead (fun x => Real.exp (-u * x)) t s) μ := by
  apply Integrable.of_integral_ne_zero
  rw [← samplingHead_laplace μ t s ht hs hint hsum]
  exact ne_of_gt (samplingHead_laplace_pos μ t s ht hs hint hsum)

theorem integrable_samplingTail_exponential (t s : ℝ) (ht : 0 ≤ t) (hs : 0 < s)
    (hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) μ)
    (hsum : Summable (fun j : ℕ => laplaceKernel μ (t + s + j * s))) :
    Integrable (fun u => samplingTail (fun x => Real.exp (-u * x)) t s) μ := by
  simp_rw [samplingTail_eq_shift]
  exact integrable_samplingHead_exponential μ (t + s) s (by linarith) hs hint hsum

theorem strictMonoOn_samplingHead_laplace (t : ℝ) (ht : 0 < t)
    (hpositive : ∀ᵐ u ∂μ, 0 < u)
    (hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) μ)
    (hsum : ∀ s, 0 < s → Summable (fun j : ℕ => laplaceKernel μ (t + j * s))) :
    StrictMonoOn (samplingHead (laplaceKernel μ) t) (Ioi 0) := by
  intro s hs h hh hsh
  rw [samplingHead_laplace μ t s ht hs hint (hsum s hs),
      samplingHead_laplace μ t h ht hh hint (hsum h hh)]
  apply integral_strict_of_ae_lt μ
    (integrable_samplingHead_exponential μ t s ht hs hint (hsum s hs))
    (integrable_samplingHead_exponential μ t h ht hh hint (hsum h hh))
  exact hpositive.mono (fun u hu => strictMonoOn_samplingHead_exponential u t hu hs hh hsh)

theorem strictAntiOn_samplingTail_laplace (t : ℝ) (ht : 0 ≤ t)
    (hpositive : ∀ᵐ u ∂μ, 0 < u)
    (hint : ∀ x, 0 < x → Integrable (fun u => Real.exp (-u * x)) μ)
    (hsum : ∀ x s, 0 < x → 0 < s →
      Summable (fun j : ℕ => laplaceKernel μ (x + j * s))) :
    StrictAntiOn (samplingTail (laplaceKernel μ) t) (Ioi 0) := by
  intro s hs h hh hsh
  have hts : 0 < t + s := add_pos_of_nonneg_of_pos ht hs
  have hth : 0 < t + h := add_pos_of_nonneg_of_pos ht hh
  rw [samplingTail_laplace μ t s ht hs hint (hsum _ _ hts hs),
      samplingTail_laplace μ t h ht hh hint (hsum _ _ hth hh)]
  apply integral_strict_of_ae_lt μ
    (integrable_samplingTail_exponential μ t h ht hh hint (hsum _ _ hth hh))
    (integrable_samplingTail_exponential μ t s ht hs hint (hsum _ _ hts hs))
  exact hpositive.mono (fun u hu => strictAntiOn_samplingTail_exponential u t hu hs hh hsh)

end CenteredCircle.AllN

end LaplaceSampling

section PowerDecay

namespace CenteredCircle.AllN

open MeasureTheory Filter Set
open scoped BigOperators

theorem integral_power_exponential (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ u : ℝ in Ioi 0, u ^ k * Real.exp (-u * t)) =
      (k.factorial : ℝ) / t ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hk ht
  calc
    (∫ u : ℝ in Ioi 0, u ^ k * Real.exp (-u * t)) =
        ∫ u : ℝ in Ioi 0, u ^ (((k : ℝ) + 1) - 1) * Real.exp (-(t * u)) := by
      simp only [add_sub_cancel_right, Real.rpow_natCast]
      congr 1
      funext u
      congr 1
      congr 1
      ring
    _ = (k.factorial : ℝ) / t ^ (k + 1) := by
      simp_rw [key, Real.Gamma_nat_eq_factorial, div_eq_mul_inv,
        one_mul, mul_comm, Real.inv_rpow ht.le, ← Real.rpow_natCast]
      norm_cast

theorem integrable_power_exponential (k : ℕ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u * t)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_power_exponential k t ht]
  positivity

theorem summable_of_power_decay (K : ℝ → ℝ) (C t s : ℝ) (p : ℕ) (hp : 1 < p)
    (hC : 0 ≤ C) (ht : 0 < t) (hs : 0 < s)
    (hK0 : ∀ x, 0 < x → 0 ≤ K x)
    (hK : ∀ x, 0 < x → K x ≤ C / x ^ p) :
    Summable (fun j : ℕ => K (t + j * s)) := by
  let d := min t s
  have hd : 0 < d := lt_min ht hs
  have hdt : d ≤ t := min_le_left _ _
  have hds : d ≤ s := min_le_right _ _
  have hps : Summable (fun j : ℕ => 1 / (j : ℝ) ^ p) :=
    Real.summable_one_div_nat_pow.mpr hp
  have hp' : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ p) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hps
  have hmajor := hp'.mul_left (C / d ^ p)
  apply Summable.of_nonneg_of_le
    (fun j => hK0 _ (by have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith)) _ hmajor
  intro j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hx : 0 < t + j * s := by nlinarith
  have hbase : d * ((j : ℝ) + 1) ≤ t + j * s := by nlinarith
  have hpow : (d * ((j : ℝ) + 1)) ^ p ≤ (t + j * s) ^ p := by
    gcongr
  calc
    K (t + j * s) ≤ C / (t + j * s) ^ p := hK _ hx
    _ ≤ C / (d * ((j : ℝ) + 1)) ^ p :=
      div_le_div_of_nonneg_left hC (by positivity) hpow
    _ = C / d ^ p * (1 / ((j : ℝ) + 1) ^ p) := by
      simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring

theorem summable_of_cubic_decay (K : ℝ → ℝ) (C t s : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t) (hs : 0 < s)
    (hK0 : ∀ x, 0 < x → 0 ≤ K x)
    (hK : ∀ x, 0 < x → K x ≤ C / x ^ 3) :
    Summable (fun j : ℕ => K (t + j * s)) :=
  summable_of_power_decay K C t s 3 (by norm_num) hC ht hs hK0 hK

end CenteredCircle.AllN

end PowerDecay

section CircleDensities

namespace CenteredCircle.AllN

open Set

noncomputable def polyA (u : ℝ) : ℝ := 1 - (1 + u) * Real.exp (-u)
noncomputable def polyB (u : ℝ) : ℝ := u - 1 + Real.exp (-u)

theorem hasDerivAt_polyA (u : ℝ) : HasDerivAt polyA (u * Real.exp (-u)) u := by
  have hd := (hasDerivAt_const u (1 : ℝ)).sub
    (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul
      ((hasDerivAt_id u).neg.exp))
  refine hd.congr_deriv ?_; simp only [Pi.add_apply, Pi.neg_apply, id_eq]; ring

theorem hasDerivAt_polyB (u : ℝ) : HasDerivAt polyB (1 - Real.exp (-u)) u := by
  have hd := ((hasDerivAt_id u).sub_const 1).add ((hasDerivAt_id u).neg.exp)
  refine hd.congr_deriv ?_; simp only [Pi.add_apply, Pi.neg_apply, id_eq]; ring

theorem polyA_pos {u : ℝ} (hu : 0 < u) : 0 < polyA u := by
  have hp := expHead_numerator_pos hu
  dsimp [polyA]
  nlinarith

theorem polyB_pos {u : ℝ} (hu : 0 < u) : 0 < polyB u := by
  have hp := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hu))
  dsimp [polyB]
  linarith

theorem hasDerivAt_polyB_sub_polyA (u : ℝ) :
    HasDerivAt (fun x => polyB x - polyA x) (polyA u) u := by
  have hd := (hasDerivAt_polyB u).sub (hasDerivAt_polyA u)
  refine hd.congr_deriv ?_; simp only [polyA]; ring

theorem polyA_lt_polyB {u : ℝ} (hu : 0 < u) : polyA u < polyB u := by
  have hm : StrictMonoOn (fun x => polyB x - polyA x) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x _
      exact (hasDerivAt_polyB_sub_polyA x).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa using hx
      rw [(hasDerivAt_polyB_sub_polyA x).deriv]
      exact polyA_pos hx'
  have hz : polyB 0 - polyA 0 = 0 := by norm_num [polyA, polyB]
  have h := hm (by simp) hu.le hu
  change polyB 0 - polyA 0 < polyB u - polyA u at h
  rw [hz] at h
  linarith

theorem hasDerivAt_quadratic_sub_polyB (u : ℝ) :
    HasDerivAt (fun x => x ^ 2 / 2 - polyB x) (polyB u) u := by
  have hd := (((hasDerivAt_id u).pow 2).div_const 2).sub (hasDerivAt_polyB u)
  refine hd.congr_deriv ?_; norm_num [polyB] <;> ring

theorem polyB_lt_quadratic {u : ℝ} (hu : 0 < u) : polyB u < u ^ 2 / 2 := by
  have hm : StrictMonoOn (fun x => x ^ 2 / 2 - polyB x) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x _
      exact (hasDerivAt_quadratic_sub_polyB x).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa using hx
      rw [(hasDerivAt_quadratic_sub_polyB x).deriv]
      exact polyB_pos hx'
  have h := hm (by simp) hu.le hu
  norm_num [polyB] at h
  dsimp [polyB]
  linarith

inductive CircleKernelKind
  | a | b
  deriving DecidableEq

noncomputable def densityPolynomial (kind : CircleKernelKind) (u : ℝ) : ℝ :=
  match kind with
  | .a => polyA u
  | .b => polyB u

theorem densityPolynomial_pos (kind : CircleKernelKind) {u : ℝ} (hu : 0 < u) :
    0 < densityPolynomial kind u := by
  cases kind with
  | a => exact polyA_pos hu
  | b => exact polyB_pos hu

theorem densityPolynomial_lt_quadratic (kind : CircleKernelKind) {u : ℝ} (hu : 0 < u) :
    densityPolynomial kind u < u ^ 2 / 2 := by
  cases kind with
  | a => exact (polyA_lt_polyB hu).trans (polyB_lt_quadratic hu)
  | b => exact polyB_lt_quadratic hu

theorem continuous_densityPolynomial (kind : CircleKernelKind) :
    Continuous (densityPolynomial kind) := by
  cases kind with
  | a => exact continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_polyA u).continuousAt)
  | b => exact continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_polyB u).continuousAt)

end CenteredCircle.AllN

end CircleDensities

section KernelAlgebra

namespace CenteredCircle.AllN

open MeasureTheory Filter Set

theorem integrable_weighted_exponential_of_abs_bound (g : ℝ → ℝ) (C t : ℝ) (k : ℕ)
    (hg : Measurable g) (hbound : ∀ u, 0 < u → |g u| ≤ C * u ^ k)
    (ht : 0 < t) : IntegrableOn (fun u => g u * Real.exp (-u * t)) (Ioi 0) := by
  have hexp : Measurable (fun u : ℝ => Real.exp (-u * t)) := by fun_prop
  apply ((integrable_power_exponential k t ht).const_mul C).mono'
    (hg.mul hexp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |g u| * Real.exp (-u * t) ≤ (C * u ^ k) * Real.exp (-u * t) :=
      mul_le_mul_of_nonneg_right (hbound u hu) (Real.exp_pos _).le
    _ = C * (u ^ k * Real.exp (-u * t)) := by ring

theorem positiveHalfLine_ne_zero : (volume.restrict (Ioi (0 : ℝ))) ≠ 0 := by
  intro hz
  have hm := congrArg (fun ν : Measure ℝ => ν univ) hz
  simp at hm

end CenteredCircle.AllN

end KernelAlgebra

section KernelCalculus

namespace CenteredCircle.AllN

open MeasureTheory Filter Set
open scoped Topology

theorem hasDerivAt_weighted_laplace (g : ℝ → ℝ) (C : ℝ) (k : ℕ)
    (hg : Measurable g) (hC : 0 ≤ C)
    (hbound : ∀ u, 0 < u → |g u| ≤ C * u ^ k)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => ∫ u : ℝ in Ioi 0, g u * Real.exp (-u * x))
      (-(∫ u : ℝ in Ioi 0, (u * g u) * Real.exp (-u * t))) t := by
  have hhalf : 0 < t / 2 := by positivity
  have hn : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable
      (fun u : ℝ => g u * Real.exp (-u * x)) (volume.restrict (Ioi 0)) := by
    apply Eventually.of_forall
    intro x
    have he : Measurable (fun u : ℝ => Real.exp (-u * x)) := by fun_prop
    exact (hg.mul he).aestronglyMeasurable
  have hm' : AEStronglyMeasurable
      (fun u : ℝ => -(u * g u) * Real.exp (-u * t)) (volume.restrict (Ioi 0)) := by
    have he : Measurable (fun u : ℝ => Real.exp (-u * t)) := by fun_prop
    exact ((measurable_id.mul hg).neg.mul he).aestronglyMeasurable
  have hb : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), ∀ x ∈ Ioi (t / 2),
      ‖-(u * g u) * Real.exp (-u * x)‖ ≤
        C * (u ^ (k + 1) * Real.exp (-u * (t / 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    change 0 < u at hu
    change t / 2 < x at hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
      abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-u * x) ≤ Real.exp (-u * (t / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      u * |g u| * Real.exp (-u * x) ≤
          u * (C * u ^ k) * Real.exp (-u * (t / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbound u hu) hu.le) he
          (Real.exp_pos _).le (by positivity)
      _ = C * (u ^ (k + 1) * Real.exp (-u * (t / 2))) := by
        rw [pow_succ]
        ring
  have hd : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), ∀ x ∈ Ioi (t / 2),
      HasDerivAt (fun x => g u * Real.exp (-u * x))
        (-(u * g u) * Real.exp (-u * x)) x := by
    apply Eventually.of_forall
    intro u x _
    have h := (((hasDerivAt_id x).const_mul (-u)).exp).const_mul (g u)
    refine h.congr_deriv ?_; simp only [id_eq]; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) hn hm
    (integrable_weighted_exponential_of_abs_bound g C t k hg hbound ht) hm' hb
    ((integrable_power_exponential (k + 1) (t / 2) hhalf).const_mul C) hd
  simpa only [neg_mul, integral_neg] using h.2

end CenteredCircle.AllN

end KernelCalculus

section PolynomialMoments

namespace CenteredCircle.AllN

open MeasureTheory Set

theorem densityPolynomial_moment_integrable (kind : CircleKernelKind)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => (u ^ m * densityPolynomial kind u) * Real.exp (-u * t))
      (Ioi 0) := by
  have hg : Measurable (fun u : ℝ => u ^ m * densityPolynomial kind u) :=
    (measurable_id.pow_const m).mul (continuous_densityPolynomial kind).measurable
  apply integrable_weighted_exponential_of_abs_bound _ (1 / 2) t (m + 2) hg _ ht
  intro u hu
  rw [abs_of_pos (mul_pos (pow_pos hu m) (densityPolynomial_pos kind hu))]
  calc
    u ^ m * densityPolynomial kind u ≤ u ^ m * (u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (densityPolynomial_lt_quadratic kind hu).le (pow_pos hu m).le
    _ = (1 / 2 : ℝ) * u ^ (m + 2) := by rw [pow_add]; ring

theorem densityPolynomial_moment_pos (kind : CircleKernelKind)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < ∫ u : ℝ in Ioi 0, (u ^ m * densityPolynomial kind u) * Real.exp (-u * t) := by
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  have h := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ)))
    (integrable_zero ℝ ℝ _) (densityPolynomial_moment_integrable kind m ht) ?_
  · simpa only [Pi.zero_apply, integral_zero] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_pos (mul_pos (pow_pos hu m) (densityPolynomial_pos kind hu)) (Real.exp_pos _)

theorem integral_polyA_moment (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ u : ℝ in Ioi 0, (u ^ m * polyA u) * Real.exp (-u * t)) =
      (m.factorial : ℝ) / t ^ (m + 1) - (m.factorial : ℝ) / (t + 1) ^ (m + 1) -
        ((m + 1).factorial : ℝ) / (t + 1) ^ (m + 2) := by
  have ht1 : 0 < t + 1 := by linarith
  have h0 := integrable_power_exponential m t ht
  have h1 := integrable_power_exponential m (t + 1) ht1
  have h2 := integrable_power_exponential (m + 1) (t + 1) ht1
  have h01 : IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u * t) -
      u ^ m * Real.exp (-u * (t + 1))) (Ioi 0) := h0.sub h1
  have he : (∫ u : ℝ in Ioi 0, (u ^ m * polyA u) * Real.exp (-u * t)) =
      ∫ u : ℝ in Ioi 0, u ^ m * Real.exp (-u * t) -
        u ^ m * Real.exp (-u * (t + 1)) - u ^ (m + 1) * Real.exp (-u * (t + 1)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have hexp : Real.exp (-u * (t + 1)) = Real.exp (-u) * Real.exp (-u * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only
    rw [hexp, polyA, pow_succ]
    ring
  rw [he, integral_sub h01 h2, integral_sub h0 h1,
    integral_power_exponential m t ht, integral_power_exponential m (t + 1) ht1,
    integral_power_exponential (m + 1) (t + 1) ht1]

theorem integral_polyB_moment (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ u : ℝ in Ioi 0, (u ^ m * polyB u) * Real.exp (-u * t)) =
      ((m + 1).factorial : ℝ) / t ^ (m + 2) - (m.factorial : ℝ) / t ^ (m + 1) +
        (m.factorial : ℝ) / (t + 1) ^ (m + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  have h0 := integrable_power_exponential (m + 1) t ht
  have h1 := integrable_power_exponential m t ht
  have h2 := integrable_power_exponential m (t + 1) ht1
  have h01 : IntegrableOn (fun u : ℝ => u ^ (m + 1) * Real.exp (-u * t) -
      u ^ m * Real.exp (-u * t)) (Ioi 0) := h0.sub h1
  have he : (∫ u : ℝ in Ioi 0, (u ^ m * polyB u) * Real.exp (-u * t)) =
      ∫ u : ℝ in Ioi 0, u ^ (m + 1) * Real.exp (-u * t) -
        u ^ m * Real.exp (-u * t) + u ^ m * Real.exp (-u * (t + 1)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have hexp : Real.exp (-u * (t + 1)) = Real.exp (-u) * Real.exp (-u * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only
    rw [hexp, polyB, pow_succ]
    ring
  rw [he, integral_add h01 h2, integral_sub h0 h1,
    integral_power_exponential (m + 1) t ht, integral_power_exponential m t ht,
    integral_power_exponential m (t + 1) ht1]

end CenteredCircle.AllN

end PolynomialMoments

section KernelRatio

namespace CenteredCircle.AllN

open MeasureTheory Set Filter

noncomputable def ratioFloor (t : ℝ) : ℝ := t * (3 * t + 1) / ((t + 1) * (3 * t + 2))

theorem polynomial_first_moment_ratio {t : ℝ} (ht : 0 < t) :
    (∫ u : ℝ in Ioi 0, (u * polyA u) * Real.exp (-u * t)) =
      ratioFloor t * (∫ u : ℝ in Ioi 0, (u * polyB u) * Real.exp (-u * t)) := by
  have ha := integral_polyA_moment 1 ht
  have hb := integral_polyB_moment 1 ht
  norm_num only [pow_one, Nat.factorial, Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd,
    Nat.cast_mul, mul_one] at ha hb
  rw [ha, hb]
  dsimp [ratioFloor]
  have ht1 : t + 1 ≠ 0 := ne_of_gt (by linarith : 0 < t + 1)
  have ht2 : 3 * t + 2 ≠ 0 := ne_of_gt (by linarith : 0 < 3 * t + 2)
  field_simp
  ring

theorem ratioFloor_bounds {t : ℝ} (ht : 0 < t) : 0 < ratioFloor t ∧ ratioFloor t < 1 := by
  have h1 : 0 < t + 1 := by linarith
  have h2 : 0 < 3 * t + 2 := by linarith
  constructor
  · dsimp [ratioFloor]
    positivity
  · rw [ratioFloor, div_lt_one (mul_pos h1 h2)]
    nlinarith

theorem hasDerivAt_ratioFloor {t : ℝ} (ht : 0 < t) :
    HasDerivAt ratioFloor
      ((12 * t ^ 2 + 12 * t + 2) / ((t + 1) * (3 * t + 2)) ^ 2) t := by
  have hden : (t + 1) * (3 * t + 2) ≠ 0 := by positivity
  have hd := ((hasDerivAt_id t).mul
    (((hasDerivAt_id t).const_mul 3).add_const 1)).div
      (((hasDerivAt_id t).add_const 1).mul
        (((hasDerivAt_id t).const_mul 3).add_const 2)) hden
  refine hd.congr_deriv ?_; simp only [Pi.mul_apply, id_eq]; ring

theorem strictMonoOn_ratioFloor : StrictMonoOn ratioFloor (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro t ht
    exact (hasDerivAt_ratioFloor ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : 0 < t := by simpa using ht
    rw [(hasDerivAt_ratioFloor ht').deriv]
    positivity

end CenteredCircle.AllN

end KernelRatio

section ScalarPointwise

namespace CenteredCircle.AllN

noncomputable def leftMixPolynomial (u : ℝ) : ℝ := polyA u - polyB u / 4
noncomputable def rightMixPolynomial (u : ℝ) : ℝ := polyB u - polyA u / 4
noncomputable def scaledExpTail (u b : ℝ) : ℝ := b / (Real.exp (u * b) - 1)

theorem rightMixPolynomial_pos {u : ℝ} (hu : 0 < u) : 0 < rightMixPolynomial u := by
  have hp := polyA_pos hu
  have hlt := polyA_lt_polyB hu
  dsimp [rightMixPolynomial]
  linarith

theorem scaledExpTail_eq_factor {u : ℝ} (hu : 0 < u) (b : ℝ) :
    scaledExpTail u b = expTailFactor (u * b) / u := by
  unfold scaledExpTail expTailFactor
  field_simp

theorem scaledExpTail_one_le {u b : ℝ} (hu : 0 < u) (hb : 0 < b) (hb1 : b ≤ 1) :
    scaledExpTail u 1 ≤ scaledExpTail u b := by
  rw [scaledExpTail_eq_factor hu, scaledExpTail_eq_factor hu]
  exact div_le_div_of_nonneg_right
    (strictAntiOn_expTailFactor.antitoneOn (mul_pos hu hb) (by simpa using hu)
      (mul_le_mul_of_nonneg_left hb1 hu.le)) hu.le

theorem polynomial_total_sample {u : ℝ} (hu : 0 < u) :
    (leftMixPolynomial u + rightMixPolynomial u) * scaledExpTail u 1 =
      (3 / 4 : ℝ) * u * Real.exp (-u) := by
  have hden : Real.exp u - 1 ≠ 0 := ne_of_gt (expTail_den_pos hu)
  dsimp [leftMixPolynomial, rightMixPolynomial, polyA, polyB, scaledExpTail]
  rw [mul_one, Real.exp_neg]
  field_simp
  ring

noncomputable def lineResidualDensity (u b : ℝ) : ℝ :=
  leftMixPolynomial u * scaledExpTail u 1 + rightMixPolynomial u * scaledExpTail u b -
    (1 - b / 4) * u * Real.exp (-u) - (5 / 4) * (1 - b) * Real.exp (-u)

end CenteredCircle.AllN

end ScalarPointwise
