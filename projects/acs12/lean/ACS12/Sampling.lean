import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! One-sided sampling of positive measures and their deficits. -/

section Quadrature

namespace CenteredCircle.AllN

open scoped BigOperators

noncomputable def samplingHead (φ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s * ∑' j : ℕ, φ (t + j * s)

noncomputable def samplingTail (φ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s * ∑' j : ℕ, φ (t + (j + 1 : ℕ) * s)

theorem samplingHead_split (φ : ℝ → ℝ) (t s : ℝ)
    (hsum : Summable (fun j : ℕ => φ (t + j * s))) :
    samplingHead φ t s = s * φ t + samplingTail φ t s := by
  unfold samplingHead samplingTail
  rw [hsum.tsum_eq_zero_add, mul_add]
  simp

theorem samplingTail_eq_shift (φ : ℝ → ℝ) (t s : ℝ) :
    samplingTail φ t s = samplingHead φ (t + s) s := by
  unfold samplingTail samplingHead
  congr 1
  apply tsum_congr
  intro j
  congr 1
  push_cast
  ring

theorem samplingHead_nonneg (φ : ℝ → ℝ) (t s : ℝ) (hs : 0 ≤ s)
    (hφ : ∀ j : ℕ, 0 ≤ φ (t + j * s)) : 0 ≤ samplingHead φ t s :=
  mul_nonneg hs (tsum_nonneg hφ)

theorem sampling_one_step (φ : ℝ → ℝ) (t s h : ℝ)
    (hs : 0 < s) (hh : 0 < h)
    (hsum_s : Summable (fun j : ℕ => φ (t + j * s)))
    (hsum_h : Summable (fun j : ℕ => φ (t + j * h)))
    (hhead : MonotoneOn (samplingHead φ t) (Set.Ioi 0))
    (htail : AntitoneOn (samplingTail φ t) (Set.Ioi 0)) :
    min s h * φ t + samplingHead φ (t + h) h ≤ samplingHead φ t s := by
  rcases le_total s h with hsh | hhs
  · rw [min_eq_left hsh, ← samplingTail_eq_shift]
    have hle := htail hs hh hsh
    rw [samplingHead_split φ t s hsum_s]
    linarith
  · rw [min_eq_right hhs, ← samplingTail_eq_shift,
      ← samplingHead_split φ t h hsum_h]
    exact hhead hh hs hhs

theorem sampling_one_step_eq_iff (φ : ℝ → ℝ) (t s h : ℝ)
    (hs : 0 < s) (hh : 0 < h)
    (hsum_s : Summable (fun j : ℕ => φ (t + j * s)))
    (hsum_h : Summable (fun j : ℕ => φ (t + j * h)))
    (hhead : StrictMonoOn (samplingHead φ t) (Set.Ioi 0))
    (htail : StrictAntiOn (samplingTail φ t) (Set.Ioi 0)) :
    min s h * φ t + samplingHead φ (t + h) h = samplingHead φ t s ↔ s = h := by
  constructor
  · intro heq
    rcases lt_trichotomy s h with hsh | hequal | hhs
    · rw [min_eq_left hsh.le, ← samplingTail_eq_shift,
        samplingHead_split φ t s hsum_s] at heq
      have hlt := htail hs hh hsh
      linarith
    · exact hequal
    · rw [min_eq_right hhs.le, ← samplingTail_eq_shift,
        ← samplingHead_split φ t h hsum_h] at heq
      have hlt := hhead hh hs hhs
      linarith
  · intro heq
    subst h
    rw [min_self, ← samplingTail_eq_shift, ← samplingHead_split φ t s hsum_s]

end CenteredCircle.AllN

end Quadrature

section FiniteDefects

namespace CenteredCircle.AllN

open Filter
open scoped BigOperators Topology

theorem prefix_balance (B : ℝ) (mass capital : ℕ → ℝ) (n : ℕ) :
    B - ∑ i ∈ Finset.range n, mass i =
      (B - capital 0) +
        (∑ i ∈ Finset.range n, (capital i - mass i - capital (i + 1))) +
        capital n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith

theorem prefix_mass_le (mass capital : ℕ → ℝ)
    (hcapital : ∀ n, 0 ≤ capital n)
    (hstep : ∀ n, mass n + capital (n + 1) ≤ capital n) (n : ℕ) :
    (∑ i ∈ Finset.range n, mass i) ≤ capital 0 := by
  have hd : 0 ≤ ∑ i ∈ Finset.range n, (capital i - mass i - capital (i + 1)) :=
    Finset.sum_nonneg (fun i _ => by linarith [hstep i])
  have hp := prefix_balance (capital 0) mass capital n
  linarith [hcapital n]

/-- Equality in the total bound kills the boundary defect and every local defect.
The remainder is only required to be nonnegative; its convergence is not assumed. -/
theorem zero_defects_of_hasSum (B : ℝ) (mass capital : ℕ → ℝ)
    (hcapital : ∀ n, 0 ≤ capital n)
    (hstep : ∀ n, mass n + capital (n + 1) ≤ capital n)
    (hboundary : capital 0 ≤ B) (hsum : HasSum mass B) :
    B = capital 0 ∧ ∀ i, capital i - mass i - capital (i + 1) = 0 := by
  have hb : B ≤ capital 0 :=
    le_of_tendsto' hsum.tendsto_sum_nat (prefix_mass_le mass capital hcapital hstep)
  have hB : B = capital 0 := le_antisymm hb hboundary
  refine ⟨hB, fun i => ?_⟩
  have hres : Tendsto (fun n => B - ∑ j ∈ Finset.range n, mass j) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
    simpa using hc.sub hsum.tendsto_sum_nat
  have hupper : capital i - mass i - capital (i + 1) ≤ 0 := by
    apply ge_of_tendsto hres
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hd := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.range n) =>
        (show 0 ≤ capital j - mass j - capital (j + 1) by linarith [hstep j])) hi
    have hp := prefix_balance B mass capital n
    linarith [hcapital n]
  exact le_antisymm hupper (by linarith [hstep i])

/-- The transition and the mass deficits vanish separately. -/
theorem transition_and_mass_zero {v next q allowance kernel : ℝ}
    (hkernel : 0 < kernel) (hmass : q ≤ allowance)
    (htransition : allowance * kernel + next ≤ v)
    (htotal : v - q * kernel - next = 0) :
    v - allowance * kernel - next = 0 ∧ q = allowance := by
  have hScaledInequality : q * kernel ≤ allowance * kernel :=
    mul_le_mul_of_nonneg_right hmass hkernel.le
  have heq : q * kernel = allowance * kernel := by linarith
  have hq : q = allowance := (mul_right_cancel₀ (ne_of_gt hkernel)) heq
  constructor
  · rw [← hq]
    exact htotal
  · exact hq

end CenteredCircle.AllN

end FiniteDefects

section HalfSourceRigidity

namespace CenteredCircle.AllN

open scoped BigOperators

theorem half_source_rigid (K : ℝ → ℝ) (t s q : ℕ → ℝ)
    (hK : ∀ x, 0 < x → 0 < K x)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hstart : 1 ≤ s 0) (hstart_eq : t 0 = s 0)
    (hnext : ∀ i, t (i + 1) = t i + s (i + 1))
    (hmass : ∀ i, q i ≤ min (s i) (s (i + 1)))
    (hsummable : ∀ x step, 0 < x → 0 < step →
      Summable (fun j : ℕ => K (x + j * step)))
    (hhead : ∀ x, 0 < x → StrictMonoOn (samplingHead K x) (Set.Ioi 0))
    (htail : ∀ x, 0 ≤ x → StrictAntiOn (samplingTail K x) (Set.Ioi 0))
    (hsum : HasSum (fun i => q i * K (t i)) (samplingTail K 0 1)) :
    ∀ i, s i = 1 ∧ t i = (i : ℝ) + 1 ∧ q i = 1 := by
  let capital : ℕ → ℝ := fun i => samplingHead K (t i) (s i)
  have hcapital : ∀ i, 0 ≤ capital i := by
    intro i
    apply samplingHead_nonneg K (t i) (s i) (hs i).le
    intro j
    apply (hK _ ?_).le
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [hs i, ht i]
  have htransition : ∀ i,
      min (s i) (s (i + 1)) * K (t i) + capital (i + 1) ≤ capital i := by
    intro i
    dsimp [capital]
    rw [hnext i]
    exact sampling_one_step K (t i) (s i) (s (i + 1)) (hs i) (hs (i + 1))
      (hsummable _ _ (ht i) (hs i)) (hsummable _ _ (ht i) (hs (i + 1)))
      (hhead _ (ht i)).monotoneOn (htail _ (ht i).le).antitoneOn
  have hstep : ∀ i, q i * K (t i) + capital (i + 1) ≤ capital i := by
    intro i
    have hm := mul_le_mul_of_nonneg_right (hmass i) (hK _ (ht i)).le
    linarith [htransition i]
  have hfirst : capital 0 = samplingTail K 0 (s 0) := by
    rw [samplingTail_eq_shift]
    simp [capital, hstart_eq]
  have hboundary : capital 0 ≤ samplingTail K 0 1 := by
    rw [hfirst]
    exact (htail 0 (by norm_num)).antitoneOn (by norm_num) (hs 0) hstart
  have hzero := zero_defects_of_hasSum (samplingTail K 0 1)
    (fun i => q i * K (t i)) capital hcapital hstep hboundary hsum
  have hs0 : s 0 = 1 := by
    by_contra hne
    have hlt : 1 < s 0 := lt_of_le_of_ne hstart (Ne.symm hne)
    have hstrict := htail 0 (by norm_num) (by norm_num) (hs 0) hlt
    rw [← hfirst] at hstrict
    linarith [hzero.1]
  have hsplit : ∀ i,
      (capital i - min (s i) (s (i + 1)) * K (t i) - capital (i + 1) = 0) ∧
      q i = min (s i) (s (i + 1)) := by
    intro i
    exact transition_and_mass_zero (hK _ (ht i)) (hmass i) (htransition i) (hzero.2 i)
  have hsame : ∀ i, s i = s (i + 1) := by
    intro i
    apply (sampling_one_step_eq_iff K (t i) (s i) (s (i + 1)) (hs i) (hs (i + 1))
      (hsummable _ _ (ht i) (hs i)) (hsummable _ _ (ht i) (hs (i + 1)))
      (hhead _ (ht i)) (htail _ (ht i).le)).mp
    have hz := (hsplit i).1
    dsimp [capital] at hz
    rw [hnext i] at hz
    linarith
  have hsall : ∀ i, s i = 1 := by
    intro i
    induction i with
    | zero => exact hs0
    | succ i ih => exact (hsame i).symm.trans ih
  have htall : ∀ i, t i = (i : ℝ) + 1 := by
    intro i
    induction i with
    | zero => simpa [hstart_eq] using hs0
    | succ i ih => rw [hnext, ih, hsall]; push_cast; ring
  intro i
  refine ⟨hsall i, htall i, ?_⟩
  simpa only [hsall, min_self] using (hsplit i).2

end CenteredCircle.AllN

end HalfSourceRigidity

section ConvexFiniteSampling

namespace CenteredCircle.AllN

open Set Filter
open scoped BigOperators Topology

theorem convex_secant_lower {φ : ℝ → ℝ} {d x s : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ) (hx : d ≤ x) (hs : 0 < s)
    (hd : DifferentiableAt ℝ φ (x + s)) :
    φ (x + s) - φ x ≤ s * deriv φ (x + s) := by
  have h := hc.slope_le_deriv hx (show d ≤ x + s by linarith) (by linarith) hd
  simp only [slope_def_field, add_sub_cancel_left] at h
  simpa only [mul_comm] using (div_le_iff₀ hs).mp h

theorem convex_secant_upper {φ : ℝ → ℝ} {d x s : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ) (hx : d ≤ x) (hs : 0 < s)
    (hd : DifferentiableAt ℝ φ x) :
    s * deriv φ x ≤ φ (x + s) - φ x := by
  have h := hc.deriv_le_slope hx (show d ≤ x + s by linarith) (by linarith) hd
  simp only [slope_def_field, add_sub_cancel_left] at h
  simpa only [mul_comm] using (le_div_iff₀ hs).mp h

theorem finite_head_slope_bound (v z : ℕ → ℝ) (s : ℝ)
    (hstep : ∀ j, v (j + 1) - v j ≤ s * z (j + 1)) (N : ℕ) :
    ((N : ℝ) + 1) * v N ≤ ∑ j ∈ Finset.range (N + 1), (v j + (j : ℝ) * s * z j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := mul_le_mul_of_nonneg_left (hstep N) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    push_cast
    nlinarith

theorem finite_tail_slope_bound (v z : ℕ → ℝ) (s : ℝ)
    (hstep : ∀ j, s * z (j + 1) ≤ v (j + 2) - v (j + 1)) (N : ℕ) :
    (∑ j ∈ Finset.range N, (v (j + 1) + ((j : ℝ) + 1) * s * z (j + 1))) ≤
      (N : ℝ) * v (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := mul_le_mul_of_nonneg_left (hstep N) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    push_cast
    nlinarith

noncomputable def finiteSamplingHead (φ : ℝ → ℝ) (t : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  s * ∑ j ∈ Finset.range (N + 1), φ (t + j * s)

noncomputable def finiteSamplingTail (φ : ℝ → ℝ) (t : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  s * ∑ j ∈ Finset.range N, φ (t + ((j : ℝ) + 1) * s)

theorem hasDerivAt_finiteSamplingHead (φ : ℝ → ℝ) (t : ℝ) (N : ℕ) (s : ℝ)
    (hd : ∀ j ∈ Finset.range (N + 1), DifferentiableAt ℝ φ (t + j * s)) :
    HasDerivAt (finiteSamplingHead φ t N)
      (∑ j ∈ Finset.range (N + 1), (φ (t + j * s) + (j : ℝ) * s * deriv φ (t + j * s))) s := by
  have h : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (N + 1), y * φ (t + j * y))
      (∑ j ∈ Finset.range (N + 1), (φ (t + j * s) + (j : ℝ) * s * deriv φ (t + j * s))) s := by
    apply HasDerivAt.fun_sum
    intro j hj
    have hi := (hd j hj).hasDerivAt.comp s (((hasDerivAt_id s).const_mul (j : ℝ)).const_add t)
    refine ((hasDerivAt_id s).mul hi).congr_deriv ?_; dsimp; ring
  unfold finiteSamplingHead
  simpa only [Finset.mul_sum] using h

theorem hasDerivAt_finiteSamplingTail (φ : ℝ → ℝ) (t : ℝ) (N : ℕ) (s : ℝ)
    (hd : ∀ j ∈ Finset.range N, DifferentiableAt ℝ φ (t + ((j : ℝ) + 1) * s)) :
    HasDerivAt (finiteSamplingTail φ t N)
      (∑ j ∈ Finset.range N, (φ (t + ((j : ℝ) + 1) * s) +
        ((j : ℝ) + 1) * s * deriv φ (t + ((j : ℝ) + 1) * s))) s := by
  have h : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range N, y * φ (t + ((j : ℝ) + 1) * y))
      (∑ j ∈ Finset.range N, (φ (t + ((j : ℝ) + 1) * s) +
        ((j : ℝ) + 1) * s * deriv φ (t + ((j : ℝ) + 1) * s))) s := by
    apply HasDerivAt.fun_sum
    intro j hj
    have hi := (hd j hj).hasDerivAt.comp s
      (((hasDerivAt_id s).const_mul ((j : ℝ) + 1)).const_add t)
    refine ((hasDerivAt_id s).mul hi).congr_deriv ?_; dsimp; ring
  unfold finiteSamplingTail
  simpa only [Finset.mul_sum] using h

theorem finiteSamplingHead_deriv_nonneg {φ : ℝ → ℝ} {d t s : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ) (hp : ∀ x, d ≤ x → 0 ≤ φ x)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x) (ht : d ≤ t) (hs : 0 < s) (N : ℕ) :
    0 ≤ deriv (finiteSamplingHead φ t N) s := by
  have harg (j : ℕ) : d ≤ t + (j : ℝ) * s := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  rw [(hasDerivAt_finiteSamplingHead φ t N s (fun j _ => hd _ (harg j))).deriv]
  have hstep : ∀ j : ℕ, φ (t + (j + 1 : ℕ) * s) - φ (t + j * s) ≤
      s * deriv φ (t + (j + 1 : ℕ) * s) := by
    intro j
    have he : t + ((j + 1 : ℕ) : ℝ) * s = (t + (j : ℝ) * s) + s := by push_cast; ring
    rw [he]
    exact convex_secant_lower hc (harg j) hs (hd _ (by linarith [harg j]))
  have hb := finite_head_slope_bound (fun j => φ (t + j * s))
    (fun j => deriv φ (t + j * s)) s hstep N
  exact le_trans (mul_nonneg (by positivity) (hp _ (harg N))) hb

theorem finiteSamplingHead_monotone {φ : ℝ → ℝ} {d t : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ) (hp : ∀ x, d ≤ x → 0 ≤ φ x)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x) (ht : d ≤ t) (N : ℕ) :
    MonotoneOn (finiteSamplingHead φ t N) (Ioi 0) := by
  have hf (s : ℝ) (hs : 0 < s) := hasDerivAt_finiteSamplingHead φ t N s
    (fun j _ => hd _ (by have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith))
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro s hs
    exact (hf s hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hf s (by simpa using hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    exact finiteSamplingHead_deriv_nonneg hc hp hd ht (by simpa using hs) N

theorem samplingHead_monotone_of_convex {φ : ℝ → ℝ} {d t : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ) (hp : ∀ x, d ≤ x → 0 ≤ φ x)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x) (ht : d ≤ t)
    (hsum : ∀ s, 0 < s → Summable (fun j : ℕ => φ (t + j * s))) :
    MonotoneOn (samplingHead φ t) (Ioi 0) := by
  intro a ha b hb hab
  have hlim (s : ℝ) (hs : 0 < s) :
      Tendsto (fun N : ℕ => finiteSamplingHead φ t N s) atTop (𝓝 (samplingHead φ t s)) := by
    have hh := (hsum s hs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [finiteSamplingHead, samplingHead, Function.comp_apply] using hh.const_mul s
  exact le_of_tendsto_of_tendsto (hlim a ha) (hlim b hb)
    (Eventually.of_forall (fun N => finiteSamplingHead_monotone hc hp hd ht N ha hb hab))

end CenteredCircle.AllN

end ConvexFiniteSampling

section ConvexTailSampling

namespace CenteredCircle.AllN

open Set Filter
open scoped BigOperators Topology

theorem finiteSamplingTail_deriv_bound {φ : ℝ → ℝ} {d t s : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x)
    (ht : d ≤ t + s) (hs : 0 < s) (N : ℕ) :
    deriv (finiteSamplingTail φ t N) s ≤ (N : ℝ) * φ (t + ((N : ℝ) + 1) * s) := by
  have harg (j : ℕ) : d ≤ t + ((j : ℝ) + 1) * s := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  rw [(hasDerivAt_finiteSamplingTail φ t N s (fun j _ => hd _ (harg j))).deriv]
  have hstep : ∀ j : ℕ,
      s * deriv φ (t + (j + 1 : ℕ) * s) ≤
        φ (t + (j + 2 : ℕ) * s) - φ (t + (j + 1 : ℕ) * s) := by
    intro j
    have he : t + ((j + 2 : ℕ) : ℝ) * s = (t + ((j : ℝ) + 1) * s) + s := by
      push_cast
      ring
    rw [he]
    simpa only [Nat.cast_add, Nat.cast_one] using
      convex_secant_upper hc (harg j) hs (hd _ (harg j))
  simpa only [Nat.cast_add, Nat.cast_one] using
    finite_tail_slope_bound (fun j => φ (t + j * s))
      (fun j => deriv φ (t + j * s)) s hstep N

theorem cubic_sampling_remainder_bound {C t a s : ℝ} (hC : 0 ≤ C)
    (ht : 0 ≤ t) (ha : 0 < a) (has : a ≤ s) (N : ℕ) :
    (N : ℝ) * (C / (t + ((N : ℝ) + 1) * s) ^ 3) ≤
      (C / a ^ 3) / ((N : ℝ) + 1) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsmall : 0 < ((N : ℝ) + 1) * a := mul_pos hn1 ha
  have harg : ((N : ℝ) + 1) * a ≤ t + ((N : ℝ) + 1) * s := by nlinarith
  have hcub : (((N : ℝ) + 1) * a) ^ 3 ≤ (t + ((N : ℝ) + 1) * s) ^ 3 :=
    pow_le_pow_left₀ hsmall.le harg 3
  have hdiv := div_le_div_of_nonneg_left hC (pow_pos hsmall 3) hcub
  apply le_trans (mul_le_mul_of_nonneg_left hdiv hn)
  apply (le_div_iff₀ hn1).mpr
  apply (le_div_iff₀ (pow_pos ha 3)).mpr
  have he : ((N : ℝ) * (C / (((N : ℝ) + 1) * a) ^ 3) * ((N : ℝ) + 1)) * a ^ 3 =
      C * (N : ℝ) / ((N : ℝ) + 1) ^ 2 := by
    field_simp
  rw [he]
  apply (div_le_iff₀ (pow_pos hn1 2)).mpr
  have hpoly : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
  exact mul_le_mul_of_nonneg_left hpoly hC

theorem finiteSamplingTail_increment_bound {φ : ℝ → ℝ} {d C t a b : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x)
    (hC : 0 ≤ C) (hdecay : ∀ x, d ≤ x → 0 < x → φ x ≤ C / x ^ 3)
    (ht : 0 ≤ t) (ha : 0 < a) (hstart : d ≤ t + a) (hab : a ≤ b) (N : ℕ) :
    finiteSamplingTail φ t N b - finiteSamplingTail φ t N a ≤
      ((C / a ^ 3) / ((N : ℝ) + 1)) * (b - a) := by
  have hdiff (s : ℝ) (hs : s ∈ Icc a b) :=
    hasDerivAt_finiteSamplingTail φ t N s (fun j _ => hd _ (by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hsp : 0 < s := lt_of_lt_of_le ha hs.1
      nlinarith [hs.1]))
  apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdiff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    _ a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  intro s hs
  have hs' : s ∈ Icc a b := interior_subset hs
  have hsp : 0 < s := lt_of_lt_of_le ha hs'.1
  have hta : d ≤ t + s := by linarith [hs'.1]
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hdom : d ≤ t + ((N : ℝ) + 1) * s := by nlinarith
  have hpos : 0 < t + ((N : ℝ) + 1) * s := by positivity
  exact le_trans (finiteSamplingTail_deriv_bound hc hd hta hsp N)
    (le_trans (mul_le_mul_of_nonneg_left (hdecay _ hdom hpos) hn)
      (cubic_sampling_remainder_bound hC ht ha hs'.1 N))

theorem samplingTail_le_of_convex {φ : ℝ → ℝ} {d C t a b : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x)
    (hC : 0 ≤ C) (hdecay : ∀ x, d ≤ x → 0 < x → φ x ≤ C / x ^ 3)
    (ht : 0 ≤ t) (ha : 0 < a) (hstart : d ≤ t + a) (hab : a ≤ b)
    (hsa : Summable (fun j : ℕ => φ (t + (j + 1 : ℕ) * a)))
    (hsb : Summable (fun j : ℕ => φ (t + (j + 1 : ℕ) * b))) :
    samplingTail φ t b ≤ samplingTail φ t a := by
  have hlim (s : ℝ) (hs : Summable (fun j : ℕ => φ (t + (j + 1 : ℕ) * s))) :
      Tendsto (fun N : ℕ => finiteSamplingTail φ t N s) atTop (𝓝 (samplingTail φ t s)) := by
    simpa only [finiteSamplingTail, samplingTail, Nat.cast_add, Nat.cast_one] using
      hs.hasSum.tendsto_sum_nat.const_mul s
  have heps : Tendsto (fun N : ℕ => ((C / a ^ 3) / ((N : ℝ) + 1)) * (b - a)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C / a ^ 3)
    simpa only [mul_one_div, mul_zero, zero_mul] using h.mul_const (b - a)
  have hbound := le_of_tendsto_of_tendsto ((hlim b hsb).sub (hlim a hsa)) heps
    (Eventually.of_forall (fun N =>
      finiteSamplingTail_increment_bound hc hd hC hdecay ht ha hstart hab N))
  linarith

theorem samplingTail_antitone_of_convex {φ : ℝ → ℝ} {d C t : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x)
    (hC : 0 ≤ C) (hdecay : ∀ x, d ≤ x → 0 < x → φ x ≤ C / x ^ 3)
    (ht : 0 ≤ t) (hdom : d ≤ t)
    (hsum : ∀ s, 0 < s → Summable (fun j : ℕ => φ (t + (j + 1 : ℕ) * s))) :
    AntitoneOn (samplingTail φ t) (Ioi 0) := by
  intro a ha b hb hab
  have hap : 0 < a := ha
  exact samplingTail_le_of_convex hc hd hC hdecay ht ha (by linarith) hab
    (hsum a ha) (hsum b hb)

theorem samplingTail_boundary_antitone_of_convex {φ : ℝ → ℝ} {d C : ℝ}
    (hc : ConvexOn ℝ (Ici d) φ)
    (hd : ∀ x, d ≤ x → DifferentiableAt ℝ φ x)
    (hC : 0 ≤ C) (hdecay : ∀ x, d ≤ x → 0 < x → φ x ≤ C / x ^ 3)
    (hdpos : 0 < d)
    (hsum : ∀ s, d ≤ s → Summable (fun j : ℕ => φ ((j + 1 : ℕ) * s))) :
    AntitoneOn (samplingTail φ 0) (Ici d) := by
  intro a ha b hb hab
  apply samplingTail_le_of_convex hc hd hC hdecay (by norm_num)
    (lt_of_lt_of_le hdpos ha) (by simpa using ha) hab
  · simpa only [zero_add] using hsum a ha
  · simpa only [zero_add] using hsum b hb

end CenteredCircle.AllN

end ConvexTailSampling

section KernelQuadratureData

namespace CenteredCircle.AllN

open Set

structure QuadratureData (K : ℝ → ℝ) (d : ℝ) : Prop where
  nonneg : ∀ x, d ≤ x → 0 ≤ K x
  summable : ∀ x s, d ≤ x → 0 < s → Summable (fun j : ℕ => K (x + j * s))
  head_mono : ∀ x, d ≤ x → MonotoneOn (samplingHead K x) (Ioi 0)
  tail_anti : ∀ x, d ≤ x → AntitoneOn (samplingTail K x) (Ioi 0)
  boundary_anti : AntitoneOn (samplingTail K 0) (Ici d)

theorem summable_tail_shift {K : ℝ → ℝ} {t s : ℝ}
    (h : Summable (fun j : ℕ => K ((t + s) + j * s))) :
    Summable (fun j : ℕ => K (t + (j + 1 : ℕ) * s)) := by
  convert h using 1
  funext j
  congr 1
  push_cast
  ring

theorem convex_cubic_quadratureData {K : ℝ → ℝ} {d C : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hc : ConvexOn ℝ (Ici d) K) (hp : ∀ x, d ≤ x → 0 ≤ K x)
    (hdiff : ∀ x, d ≤ x → DifferentiableAt ℝ K x)
    (hbound : ∀ x, d ≤ x → K x ≤ C / x ^ 3)
    (hsum : ∀ x s, d ≤ x → 0 < s → Summable (fun j : ℕ => K (x + j * s))) :
    QuadratureData K d := by
  refine ⟨hp, hsum, ?_, ?_, ?_⟩
  · intro x hx
    exact samplingHead_monotone_of_convex hc hp hdiff hx (hsum x · hx ·)
  · intro x hx
    apply samplingTail_antitone_of_convex hc hdiff hC (fun x hx _ => hbound x hx)
      (le_trans hd.le hx) hx
    intro s hs
    exact summable_tail_shift (hsum (x + s) s (by linarith) hs)
  · apply samplingTail_boundary_antitone_of_convex hc hdiff hC
      (fun x hx _ => hbound x hx) hd
    intro s hs
    have hh := summable_tail_shift (t := 0)
      (by simpa only [zero_add] using hsum s s hs (lt_of_lt_of_le hd hs))
    simpa only [zero_add] using hh

end CenteredCircle.AllN

end KernelQuadratureData

section FiniteSourceQuadrature

namespace CenteredCircle.AllN

open Set Filter
open scoped BigOperators Topology

theorem finite_source_head_bound {ι : Type*} [DecidableEq ι]
    {K : ℝ → ℝ} {d : ℝ} (hK : QuadratureData K d) (t q : ι → ℝ) (S : Finset ι) :
    (∀ i ∈ S, d ≤ t i) → Set.InjOn t S →
    (∀ i ∈ S, ∀ j ∈ S, t i < t j → q i ≤ t j - t i ∧ q j ≤ t j - t i) →
    ∀ i ∈ S, ∀ s, 0 < s → (∀ j ∈ S, t i ≤ t j) → q i ≤ s →
      (∑ j ∈ S, q j * K (t j)) ≤ samplingHead K (t i) s := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro hdom hinj hpairs i hi s hs hmin hqi
  have hsplit : (∑ j ∈ S, q j * K (t j)) =
      (∑ j ∈ S.erase i, q j * K (t j)) + q i * K (t i) :=
    (Finset.sum_erase_add _ _ hi).symm
  by_cases he : (S.erase i).Nonempty
  · obtain ⟨j, hj, hjmin⟩ := (S.erase i).exists_min_image t he
    have hjS := Finset.mem_of_mem_erase hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have htij : t i < t j := lt_of_le_of_ne (hmin j hjS)
      (fun h => hji (hinj hjS hi h.symm))
    have hp := hpairs i hi j hjS htij
    have htail := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun k hk => hdom k (Finset.mem_of_mem_erase hk))
      (hinj.mono (by intro k hk; exact Finset.mem_of_mem_erase hk))
      (fun k hk l hl hkl => hpairs k (Finset.mem_of_mem_erase hk)
        l (Finset.mem_of_mem_erase hl) hkl)
      j hj (t j - t i) (sub_pos.mpr htij) hjmin hp.2
    have hstep := sampling_one_step K (t i) s (t j - t i) hs (sub_pos.mpr htij)
      (hK.summable _ _ (hdom i hi) hs)
      (hK.summable _ _ (hdom i hi) (sub_pos.mpr htij))
      (hK.head_mono _ (hdom i hi)) (hK.tail_anti _ (hdom i hi))
    rw [show t i + (t j - t i) = t j by ring] at hstep
    have hScaledInequality := mul_le_mul_of_nonneg_right (le_min hqi hp.1) (hK.nonneg _ (hdom i hi))
    rw [hsplit]
    linarith
  · have hzero : S.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [hsplit, hzero, Finset.sum_empty, zero_add,
      samplingHead_split K (t i) s (hK.summable _ _ (hdom i hi) hs)]
    have hScaledInequality := mul_le_mul_of_nonneg_right hqi (hK.nonneg _ (hdom i hi))
    have htail : 0 ≤ samplingTail K (t i) s := by
      rw [samplingTail_eq_shift]
      apply samplingHead_nonneg K (t i + s) s hs.le
      intro j
      apply hK.nonneg
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [hdom i hi]
    linarith

theorem finite_source_quadrature {ι : Type*} [DecidableEq ι]
    {K : ℝ → ℝ} {d : ℝ} (hK : QuadratureData K d) (hd : 0 < d)
    (t q : ι → ℝ) (S : Finset ι)
    (hdom : ∀ i ∈ S, d ≤ t i) (hinj : Set.InjOn t S)
    (hmass : ∀ i ∈ S, q i ≤ t i)
    (hpairs : ∀ i ∈ S, ∀ j ∈ S, t i < t j → q i ≤ t j - t i ∧ q j ≤ t j - t i) :
    (∑ i ∈ S, q i * K (t i)) ≤ samplingTail K 0 d := by
  by_cases he : S.Nonempty
  · obtain ⟨i, hi, himin⟩ := S.exists_min_image t he
    have hhead := finite_source_head_bound hK t q S hdom hinj hpairs i hi
      (t i) (lt_of_lt_of_le hd (hdom i hi)) himin (hmass i hi)
    have hb := hK.boundary_anti (by simp) (hdom i hi) (hdom i hi)
    rw [samplingTail_eq_shift, zero_add] at hb
    exact hhead.trans hb
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [hz, Finset.sum_empty, samplingTail_eq_shift, zero_add]
    apply samplingHead_nonneg K d d hd.le
    intro j
    apply hK.nonneg
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hd.le)

theorem countable_source_quadrature {ι : Type*} [Countable ι]
    {K : ℝ → ℝ} {d : ℝ} (hK : QuadratureData K d) (hd : 0 < d)
    (t q : ι → ℝ) (hdom : ∀ i, d ≤ t i) (hinj : Function.Injective t)
    (hmass : ∀ i, q i ≤ t i)
    (hpairs : ∀ i j, t i < t j → q i ≤ t j - t i ∧ q j ≤ t j - t i)
    (hsum : Summable (fun i => q i * K (t i))) :
    (∑' i, q i * K (t i)) ≤ samplingTail K 0 d := by
  classical
  apply le_of_tendsto hsum.hasSum
  exact Eventually.of_forall (fun S => finite_source_quadrature hK hd t q S
    (fun i _ => hdom i) (hinj.injOn) (fun i _ => hmass i)
    (fun i _ j _ => hpairs i j))

end CenteredCircle.AllN

end FiniteSourceQuadrature
