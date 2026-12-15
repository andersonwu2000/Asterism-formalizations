import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Positions on a circle, the force law, and the converse. -/

section PhysicalProjection

namespace CenteredCircle.AllN

open scoped BigOperators

theorem equal_radius_chord_projection {u v : ℂ} {R : ℝ}
    (hu : ‖u‖ = R) (hv : ‖v‖ = R) :
    ((v - u) * star u).re = -‖v - u‖ ^ 2 / 2 := by
  have hu' := Complex.normSq_eq_norm_sq u
  have hv' := Complex.normSq_eq_norm_sq v
  rw [hu, Complex.normSq_apply] at hu'
  rw [hv, Complex.normSq_apply] at hv'
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  nlinarith

end CenteredCircle.AllN

end PhysicalProjection

section PhysicalAngles

namespace CenteredCircle.AllN

set_option backward.isDefEq.respectTransparency false

noncomputable def unitRay (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem unitRay_periodic (θ : ℝ) : unitRay (θ + 2 * Real.pi) = unitRay θ := by
  simpa only [unitRay, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_mul_I_periodic (θ : ℂ)

theorem unitRay_add (θ η : ℝ) : unitRay (θ + η) = unitRay θ * unitRay η := by
  simp only [unitRay, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_unitRay (θ : ℝ) : ‖unitRay θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

noncomputable def positiveAngle (z : ℂ) : ℝ :=
  if Complex.arg z < 0 then Complex.arg z + 2 * Real.pi else Complex.arg z

theorem positiveAngle_range (z : ℂ) :
    0 ≤ positiveAngle z ∧ positiveAngle z < 2 * Real.pi := by
  unfold positiveAngle
  split_ifs with h
  · constructor <;> linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  · constructor <;> linarith [Complex.arg_le_pi z, Real.pi_pos]

theorem positiveAngle_ray {z : ℂ} (hz : ‖z‖ = 1) : unitRay (positiveAngle z) = z := by
  have he : unitRay (Complex.arg z) = z := by
    simpa only [hz, Complex.ofReal_one, one_mul, unitRay] using Complex.norm_mul_exp_arg_mul_I z
  unfold positiveAngle
  split_ifs with h
  · rw [unitRay_periodic]
    exact he
  · exact he

end CenteredCircle.AllN

end PhysicalAngles

section Physical

namespace ACS12

open scoped BigOperators
open CenteredCircle.AllN (unitRay equal_radius_chord_projection)

noncomputable def forceTerm (α m : ℝ) (d : ℂ) : ℂ :=
  (m / ‖d‖ ^ (α + 2) : ℝ) • d

@[simp] theorem forceTerm_zero (α m : ℝ) : forceTerm α m 0 = 0 := by
  simp [forceTerm]

structure Configuration (n : ℕ) (α : ℝ) where
  mass : Fin n → ℝ
  position : Fin n → ℂ
  center : ℂ
  radius : ℝ
  coefficient : ℝ
  mass_pos : ∀ i, 0 < mass i
  radius_pos : 0 < radius
  distinct : Function.Injective position
  on_circle : ∀ i, ‖position i - center‖ = radius
  centered : (∑ i, mass i • (position i - center)) = 0
  central : ∀ i,
    (∑ j ∈ Finset.univ.erase i, forceTerm α (mass j) (position j - position i)) =
      (-coefficient) • (position i - center)

def IsEqualMassRegular {n : ℕ} {α : ℝ} (F : Configuration n α) : Prop :=
  (∃ m : ℝ, 0 < m ∧ ∀ i, F.mass i = m) ∧
  ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n,
    F.position (σ k) = F.center + (F.radius : ℂ) *
      unitRay (θ + 2 * Real.pi * (k : ℝ) / (n : ℝ))

namespace Configuration

variable {n : ℕ} {α : ℝ} (F : Configuration n α)

theorem chord_pos {i j : Fin n} (hji : j ≠ i) :
    0 < ‖F.position j - F.position i‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (F.distinct.ne hji))

theorem radial_chord (i j : Fin n) :
    ((F.position j - F.position i) * star (F.position i - F.center)).re =
      -‖F.position j - F.position i‖ ^ 2 / 2 := by
  simpa only [sub_sub_sub_cancel_right] using
    equal_radius_chord_projection (F.on_circle i) (F.on_circle j)

theorem radial_row (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, F.mass j / ‖F.position j - F.position i‖ ^ α) =
      2 * F.coefficient * F.radius ^ 2 := by
  have h := congrArg (fun z : ℂ => (z * star (F.position i - F.center)).re) (F.central i)
  simp only [forceTerm, smul_mul_assoc, Complex.smul_re, smul_eq_mul, Finset.sum_mul,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, F.on_circle] at h
  have hterm (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      (F.mass j / ‖F.position j - F.position i‖ ^ (α + 2)) *
        ((F.position j - F.position i) * star (F.position i - F.center)).re =
      -(F.mass j / ‖F.position j - F.position i‖ ^ α) / 2 := by
    have hd := F.chord_pos (Finset.mem_erase.mp hj).1
    rw [F.radial_chord, Real.rpow_add hd, Real.rpow_two]
    field_simp [ne_of_gt hd, ne_of_gt (Real.rpow_pos_of_pos hd α)]
  simp only [Complex.star_def] at hterm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib] at h
  nlinarith

theorem tangential_row (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i,
      (F.mass j / ‖F.position j - F.position i‖ ^ (α + 2)) *
        ((F.position j - F.position i) * star (F.position i - F.center)).im) = 0 := by
  have h := congrArg (fun z : ℂ => (z * star (F.position i - F.center)).im) (F.central i)
  simpa only [forceTerm, smul_mul_assoc, Complex.smul_im, smul_eq_mul, Finset.sum_mul,
    Complex.im_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_im, mul_zero] using h

theorem coefficient_pos (hn : 2 ≤ n) : 0 < F.coefficient := by
  let i : Fin n := ⟨0, by omega⟩
  have hs : 0 < (∑ j ∈ Finset.univ.erase i, F.mass j /
      ‖F.position j - F.position i‖ ^ α) := by
    apply Finset.sum_pos
    · intro j hj
      exact div_pos (F.mass_pos j)
        (Real.rpow_pos_of_pos (F.chord_pos (Finset.mem_erase.mp hj).1) α)
    · exact ⟨⟨1, by omega⟩, by simp [i, Fin.ext_iff]⟩
  rw [F.radial_row] at hs
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * F.coefficient ≤ 0)
    (sq_nonneg F.radius))) hs

end Configuration

end ACS12

end Physical

section CircularSpacing

namespace CenteredCircle.AllN

noncomputable def shortArc (P a b : ℝ) : ℝ := min |b - a| (P - |b - a|)

theorem shortArc_symm (P a b : ℝ) : shortArc P a b = shortArc P b a := by
  simp only [shortArc, abs_sub_comm b a]

theorem shortArc_le_half (P a b : ℝ) : shortArc P a b ≤ P / 2 := by
  unfold shortArc
  apply min_le_iff.mpr
  rcases le_total |b - a| (P / 2) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem shortArc_pos {P a b : ℝ} (ha0 : 0 ≤ a) (haP : a < P)
    (hb0 : 0 ≤ b) (hbP : b < P) (hab : a ≠ b) : 0 < shortArc P a b := by
  apply lt_min
  · exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  · apply sub_pos.mpr
    rw [abs_lt]
    constructor <;> linarith

theorem normalized_mass_cap {mi ma di da : ℝ} (hma : 0 < ma) (hdi : 0 < di) (hda : 0 < da)
    (h : mi / di ≤ ma / da) : mi / ma ≤ di / da := by
  have hcross : mi * da ≤ ma * di := (div_le_div_iff₀ hdi hda).mp h
  apply (div_le_div_iff₀ hma hda).mpr
  simpa only [mul_comm] using hcross

theorem exists_density_maximal_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a m : ι → ℝ) {P : ℝ} (ha0 : ∀ i, 0 ≤ a i) (haP : ∀ i, a i < P)
    (hinj : Function.Injective a) (hm : ∀ i, 0 < m i) (hn : 1 < Fintype.card ι) :
    ∃ r b : ι, r ≠ b ∧ 0 < shortArc P (a r) (a b) ∧ shortArc P (a r) (a b) ≤ P / 2 ∧
      m b ≤ m r ∧ ∀ i j, i ≠ j →
        m i / m r ≤ shortArc P (a i) (a j) / shortArc P (a r) (a b) := by
  classical
  let S : Finset (ι × ι) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have htwo : ∃ r b : ι, r ≠ b := Fintype.one_lt_card_iff.mp hn
  have hS : S.Nonempty := by
    obtain ⟨r, b, hrb⟩ := htwo
    exact ⟨(r, b), by simp [S, hrb]⟩
  obtain ⟨p, hp, hpmax⟩ := S.exists_max_image
    (fun p : ι × ι => m p.1 / shortArc P (a p.1) (a p.2)) hS
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  have hd (i j : ι) (hij : i ≠ j) : 0 < shortArc P (a i) (a j) :=
    shortArc_pos (ha0 i) (haP i) (ha0 j) (haP j) (hinj.ne hij)
  have hcap (i j : ι) (hij : i ≠ j) :
      m i / m p.1 ≤ shortArc P (a i) (a j) / shortArc P (a p.1) (a p.2) := by
    apply normalized_mass_cap (hm p.1) (hd i j hij) (hd _ _ hne)
    exact hpmax (i, j) (by simp [S, hij])
  refine ⟨p.1, p.2, hne, hd _ _ hne, shortArc_le_half _ _ _, ?_, hcap⟩
  have hb := hcap p.2 p.1 (Ne.symm hne)
  rw [shortArc_symm P (a p.2) (a p.1), div_self (ne_of_gt (hd _ _ hne))] at hb
  exact (div_le_one (hm p.1)).mp hb

theorem density_pair_period_ge_two {P d : ℝ} (hd : 0 < d) (hhalf : d ≤ P / 2) :
    2 ≤ P / d := by
  apply (le_div_iff₀ hd).mpr
  linarith

end CenteredCircle.AllN

end CircularSpacing

section CircularRecenter

namespace CenteredCircle.AllN

noncomputable def clockwiseArc (P a b : ℝ) : ℝ :=
  if a ≤ b then b - a else b - a + P

theorem clockwiseArc_self (P a : ℝ) : clockwiseArc P a a = 0 := by simp [clockwiseArc]

theorem clockwiseArc_range {P a b : ℝ} (ha0 : 0 ≤ a) (haP : a < P)
    (hb0 : 0 ≤ b) (hbP : b < P) :
    0 ≤ clockwiseArc P a b ∧ clockwiseArc P a b < P := by
  unfold clockwiseArc
  split_ifs with h <;> constructor <;> linarith

theorem clockwiseArc_pos {P a b : ℝ} (_ha0 : 0 ≤ a) (haP : a < P)
    (hb0 : 0 ≤ b) (_hbP : b < P) (hne : a ≠ b) :
    0 < clockwiseArc P a b := by
  unfold clockwiseArc
  split_ifs with h
  · exact sub_pos.mpr (lt_of_le_of_ne h hne)
  · linarith

theorem clockwiseArc_shortArc {P a b : ℝ} (_ha0 : 0 ≤ a) (_haP : a < P)
    (_hb0 : 0 ≤ b) (_hbP : b < P) :
    min (clockwiseArc P a b) (P - clockwiseArc P a b) = shortArc P a b := by
  by_cases h : a ≤ b
  · simp only [clockwiseArc, if_pos h, shortArc, abs_of_nonneg (sub_nonneg.mpr h)]
  · have hab : b - a ≤ 0 := by linarith
    simp only [clockwiseArc, if_neg h, shortArc, abs_of_nonpos hab]
    rw [show P - (b - a + P) = a - b by ring,
      show -(b - a) = a - b by ring, show b - a + P = P - (a - b) by ring, min_comm]

theorem clockwiseArc_difference_abs {P r a b : ℝ}
    (ha0 : 0 ≤ a) (haP : a < P) (hb0 : 0 ≤ b) (hbP : b < P) :
    |clockwiseArc P r b - clockwiseArc P r a| = |b - a| ∨
    |clockwiseArc P r b - clockwiseArc P r a| = P - |b - a| := by
  by_cases ha : r ≤ a
  · by_cases hb : r ≤ b
    · left
      simp only [clockwiseArc, if_pos ha, if_pos hb]
      congr 1
      ring
    · right
      simp only [clockwiseArc, if_pos ha, if_neg hb]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
  · by_cases hb : r ≤ b
    · right
      simp only [clockwiseArc, if_neg ha, if_pos hb]
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
    · left
      simp only [clockwiseArc, if_neg ha, if_neg hb]
      congr 1
      ring

theorem clockwiseArc_shortArc_preserved {P r a b : ℝ}
    (ha0 : 0 ≤ a) (haP : a < P) (hb0 : 0 ≤ b) (hbP : b < P) :
    shortArc P (clockwiseArc P r a) (clockwiseArc P r b) = shortArc P a b := by
  rcases clockwiseArc_difference_abs (r := r) ha0 haP hb0 hbP with h | h
  · simp only [shortArc, h]
  · simp only [shortArc, h]
    rw [show P - (P - |b - a|) = |b - a| by ring, min_comm]

noncomputable def reverseCircle (P x : ℝ) : ℝ := if x = 0 then 0 else P - x

theorem reverseCircle_zero (P : ℝ) : reverseCircle P 0 = 0 := by simp [reverseCircle]

theorem reverseCircle_range {P x : ℝ} (hP : 0 < P) (hx0 : 0 ≤ x) (hxP : x < P) :
    0 ≤ reverseCircle P x ∧ reverseCircle P x < P := by
  unfold reverseCircle
  split_ifs with h
  · exact ⟨le_rfl, hP⟩
  · constructor <;> linarith [lt_of_le_of_ne hx0 (Ne.symm h)]

theorem reverseCircle_shortArc_preserved {P a b : ℝ}
    (ha0 : 0 ≤ a) (haP : a < P) (hb0 : 0 ≤ b) (hbP : b < P) :
    shortArc P (reverseCircle P a) (reverseCircle P b) = shortArc P a b := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp only [reverseCircle_zero]
    · have hab : 0 ≤ P - b := by linarith
      simp only [reverseCircle, if_neg hb, ite_true, shortArc, sub_zero,
        abs_of_nonneg hab, abs_of_nonneg hb0]
      rw [show P - (P - b) = b by ring, min_comm]
  · by_cases hb : b = 0
    · subst b
      have haa : 0 ≤ P - a := by linarith
      simp only [reverseCircle, if_neg ha, ite_true, shortArc, zero_sub,
        abs_neg, abs_of_nonneg haa, abs_of_nonneg ha0]
      rw [show P - (P - a) = a by ring, min_comm]
    · simp only [reverseCircle, if_neg ha, if_neg hb, shortArc]
      rw [show P - b - (P - a) = -(b - a) by ring, abs_neg]

noncomputable def orientedCircle (P r : ℝ) (forward : Bool) (x : ℝ) : ℝ :=
  if forward then clockwiseArc P r x else reverseCircle P (clockwiseArc P r x)

theorem orientedCircle_root (P r : ℝ) (forward : Bool) : orientedCircle P r forward r = 0 := by
  cases forward <;> simp [orientedCircle, clockwiseArc_self, reverseCircle_zero]

theorem orientedCircle_range {P r x : ℝ} (hP : 0 < P)
    (hr0 : 0 ≤ r) (hrP : r < P) (hx0 : 0 ≤ x) (hxP : x < P) (forward : Bool) :
    0 ≤ orientedCircle P r forward x ∧ orientedCircle P r forward x < P := by
  have h := clockwiseArc_range hr0 hrP hx0 hxP
  cases forward
  · exact reverseCircle_range hP h.1 h.2
  · exact h

theorem orientedCircle_shortArc {P r a b : ℝ} (_hP : 0 < P)
    (hr0 : 0 ≤ r) (hrP : r < P) (ha0 : 0 ≤ a) (haP : a < P)
    (hb0 : 0 ≤ b) (hbP : b < P) (forward : Bool) :
    shortArc P (orientedCircle P r forward a) (orientedCircle P r forward b) = shortArc P a b := by
  have ha := clockwiseArc_range hr0 hrP ha0 haP
  have hb := clockwiseArc_range hr0 hrP hb0 hbP
  cases forward
  · exact (reverseCircle_shortArc_preserved ha.1 ha.2 hb.1 hb.2).trans
      (clockwiseArc_shortArc_preserved ha0 haP hb0 hbP)
  · exact clockwiseArc_shortArc_preserved ha0 haP hb0 hbP

theorem exists_short_orientation {P r b : ℝ} (hr0 : 0 ≤ r) (hrP : r < P)
    (hb0 : 0 ≤ b) (hbP : b < P) (hne : r ≠ b) :
    ∃ forward : Bool, orientedCircle P r forward b = shortArc P r b := by
  have hp := clockwiseArc_pos hr0 hrP hb0 hbP hne
  have he := clockwiseArc_shortArc hr0 hrP hb0 hbP
  rcases le_total (clockwiseArc P r b) (P - clockwiseArc P r b) with h | h
  · exact ⟨true, by simpa [orientedCircle, min_eq_left h] using he⟩
  · refine ⟨false, ?_⟩
    simpa only [orientedCircle, Bool.false_eq_true, if_false, reverseCircle,
      if_neg (ne_of_gt hp), min_eq_right h] using he

end CenteredCircle.AllN

end CircularRecenter

section AnchoredSource

namespace CenteredCircle.AllN

open scoped BigOperators

noncomputable def imageTail (K : ℝ → ℝ) (L t : ℝ) : ℝ :=
  ∑' j : ℕ, K (t + j * L)

theorem imageTail_split (K : ℝ → ℝ) (L t : ℝ)
    (hs : Summable (fun j : ℕ => K (t + j * L))) :
    imageTail K L t = K t + imageTail K L (t + L) := by
  have h := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  rw [imageTail, h]
  congr 1
  apply tsum_congr
  intro j
  congr 1
  push_cast
  ring

theorem imageTail_shift (K : ℝ → ℝ) (L t a : ℝ) :
    imageTail (fun x => K (x + a)) L t = imageTail K L (t + a) := by
  apply tsum_congr
  intro j
  ring_nf

structure AnchoredCircleSource (ι : Type*) where
  period : ℝ
  period_ge_two : 2 ≤ period
  coordinate : ι → ℝ
  mass : ι → ℝ
  root : ι
  neighbor : ι
  coordinate_root : coordinate root = 0
  coordinate_neighbor : coordinate neighbor = 1
  coordinate_nonneg : ∀ i, 0 ≤ coordinate i
  coordinate_lt_period : ∀ i, coordinate i < period
  other_coordinate : ∀ i, i ≠ root → i ≠ neighbor → 1 < coordinate i
  coordinate_injective : Function.Injective coordinate
  mass_pos : ∀ i, 0 < mass i
  mass_root : mass root = 1
  mass_neighbor_le_one : mass neighbor ≤ 1

namespace AnchoredCircleSource

variable {ι : Type*} (F : AnchoredCircleSource ι)

theorem period_pos : 0 < F.period := lt_of_lt_of_le (by norm_num) F.period_ge_two

theorem root_ne_neighbor : F.root ≠ F.neighbor := by
  intro h
  have he := congrArg F.coordinate h
  rw [F.coordinate_root, F.coordinate_neighbor] at he
  norm_num at he

variable [DecidableEq ι]

noncomputable def leftDistance (i : ι) : ℝ := F.period - F.coordinate i

noncomputable def rightDistance (i : ι) : ℝ :=
  if i = F.root ∨ i = F.neighbor then F.coordinate i + F.period - 1
  else F.coordinate i - 1

omit [DecidableEq ι] in
theorem leftDistance_pos (i : ι) : 0 < F.leftDistance i :=
  sub_pos.mpr (F.coordinate_lt_period i)

theorem rightDistance_pos (i : ι) : 0 < F.rightDistance i := by
  unfold rightDistance
  split_ifs with h
  · have hc := F.coordinate_nonneg i
    have hL := F.period_ge_two
    linarith
  · have hh := F.other_coordinate i (fun hi => h (Or.inl hi)) (fun hi => h (Or.inr hi))
    linarith

theorem coordinate_pos_of_ne_root {i : ι} (hi : i ≠ F.root) : 0 < F.coordinate i := by
  by_cases hj : i = F.neighbor
  · rw [hj, F.coordinate_neighbor]
    norm_num
  · linarith [F.other_coordinate i hi hj]

theorem rightDistance_lt_period {i : ι} (hi : i ≠ F.neighbor) : F.rightDistance i < F.period := by
  by_cases hj : i = F.root
  · simp only [rightDistance, hj, true_or, ite_true, F.coordinate_root, zero_add]
    linarith
  · simp only [rightDistance, hj, hi, false_or, ite_false]
    linarith [F.coordinate_lt_period i]

variable [Fintype ι]

noncomputable def leftExterior (K : ℝ → ℝ) : ℝ :=
  ∑ i, F.mass i * imageTail K F.period (F.leftDistance i)

noncomputable def rightExterior (K : ℝ → ℝ) : ℝ :=
  ∑ i, F.mass i * imageTail K F.period (F.rightDistance i)

end AnchoredCircleSource

end CenteredCircle.AllN

end AnchoredSource

section PreliminaryMassBound

namespace CenteredCircle.AllN

open scoped BigOperators

namespace AnchoredCircleSource

variable {ι : Type*} (F : AnchoredCircleSource ι) [DecidableEq ι]

def HasCircularMassCaps : Prop :=
  ∀ i j, i ≠ j → F.mass i ≤ |F.coordinate j - F.coordinate i| ∧
    F.mass i ≤ F.period - |F.coordinate j - F.coordinate i|

theorem leftDistance_ge_one (hcaps : F.HasCircularMassCaps) (i : ι) :
    1 ≤ F.leftDistance i := by
  by_cases hi : i = F.root
  · rw [leftDistance, hi, F.coordinate_root, sub_zero]
    linarith [F.period_ge_two]
  · have h := (hcaps F.root i (Ne.symm hi)).2
    simpa only [F.mass_root, F.coordinate_root, sub_zero,
      abs_of_nonneg (F.coordinate_nonneg i), leftDistance] using h

theorem rightDistance_ge_neighbor (hcaps : F.HasCircularMassCaps) (i : ι) :
    F.mass F.neighbor ≤ F.rightDistance i := by
  by_cases hi : i = F.root ∨ i = F.neighbor
  · rw [rightDistance, if_pos hi]
    linarith [F.coordinate_nonneg i, F.period_ge_two, F.mass_neighbor_le_one]
  · have hni : i ≠ F.neighbor := fun h => hi (Or.inr h)
    have hri : i ≠ F.root := fun h => hi (Or.inl h)
    have h := (hcaps F.neighbor i (Ne.symm hni)).1
    have hp : 0 ≤ F.coordinate i - 1 := by linarith [F.other_coordinate i hri hni]
    rw [F.coordinate_neighbor, abs_of_nonneg hp] at h
    simpa only [rightDistance, if_neg hi] using h

variable [Fintype ι]

end AnchoredCircleSource

end CenteredCircle.AllN

end PreliminaryMassBound

section GeometricNormalization

namespace CenteredCircle.AllN

structure NormalizedCircleChart {ι : Type*} [DecidableEq ι]
    (a m : ι → ℝ) (P : ℝ) where
  scale : ℝ
  scale_pos : 0 < scale
  forward : Bool
  source : AnchoredCircleSource ι
  period_eq : source.period = P / scale
  mass_eq : ∀ i, source.mass i = m i / m source.root
  coordinate_eq : ∀ i, source.coordinate i = orientedCircle P (a source.root) forward (a i) / scale
  circular_caps : source.HasCircularMassCaps

theorem exists_normalized_circle_chart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a m : ι → ℝ) {P : ℝ} (ha0 : ∀ i, 0 ≤ a i) (haP : ∀ i, a i < P)
    (hinj : Function.Injective a) (hm : ∀ i, 0 < m i) (hn : 1 < Fintype.card ι) :
    Nonempty (NormalizedCircleChart a m P) := by
  classical
  obtain ⟨r, b, hrb, hd, hhalf, hmb, hcap⟩ :=
    exists_density_maximal_pair a m ha0 haP hinj hm hn
  obtain ⟨forward, hforward⟩ := exists_short_orientation
    (ha0 r) (haP r) (ha0 b) (haP b) (hinj.ne hrb)
  let d := shortArc P (a r) (a b)
  let σ := fun i => orientedCircle P (a r) forward (a i)
  let x := fun i => σ i / d
  let q := fun i => m i / m r
  have hP : 0 < P := lt_of_le_of_lt (ha0 r) (haP r)
  have hsig (i : ι) : 0 ≤ σ i ∧ σ i < P :=
    orientedCircle_range hP (ha0 r) (haP r) (ha0 i) (haP i) forward
  have hx (i : ι) : 0 ≤ x i ∧ x i < P / d :=
    ⟨div_nonneg (hsig i).1 hd.le, (div_lt_div_iff_of_pos_right hd).mpr (hsig i).2⟩
  have hqp (i : ι) : 0 < q i := div_pos (hm i) (hm r)
  have hqr : q r = 1 := div_self (ne_of_gt (hm r))
  have hxr : x r = 0 := by simp [x, σ, orientedCircle_root]
  have hxb : x b = 1 := by
    dsimp only [x, σ]
    rw [hforward]
    exact div_self (ne_of_gt hd)
  have hshort (i j : ι) : shortArc P (σ i) (σ j) = shortArc P (a i) (a j) :=
    orientedCircle_shortArc hP (ha0 r) (haP r) (ha0 i) (haP i) (ha0 j) (haP j) forward
  have hcaps (i j : ι) (hij : i ≠ j) :
      q i ≤ |x j - x i| ∧ q i ≤ P / d - |x j - x i| := by
    have hc : q i ≤ shortArc P (σ i) (σ j) / d := by
      rw [hshort]
      exact hcap i j hij
    have hfirst : shortArc P (σ i) (σ j) ≤ |σ j - σ i| := min_le_left _ _
    have hsecond : shortArc P (σ i) (σ j) ≤ P - |σ j - σ i| := min_le_right _ _
    have habs : |x j - x i| = |σ j - σ i| / d := by
      change |σ j / d - σ i / d| = _
      rw [← sub_div, abs_div, abs_of_pos hd]
    rw [habs]
    constructor
    · exact hc.trans (div_le_div_of_nonneg_right hfirst hd.le)
    · rw [← sub_div]
      exact hc.trans (div_le_div_of_nonneg_right hsecond hd.le)
  have hxi : Function.Injective x := by
    intro i j he
    by_contra hij
    have h := (hcaps i j hij).1
    rw [he, sub_self, abs_zero] at h
    linarith [hqp i]
  have hnear (i : ι) (hir : i ≠ r) : 1 ≤ x i := by
    have h := (hcaps r i (Ne.symm hir)).1
    simpa only [hqr, hxr, sub_zero, abs_of_nonneg (hx i).1] using h
  let F : AnchoredCircleSource ι := {
    period := P / d
    period_ge_two := density_pair_period_ge_two hd hhalf
    coordinate := x
    mass := q
    root := r
    neighbor := b
    coordinate_root := hxr
    coordinate_neighbor := hxb
    coordinate_nonneg := fun i => (hx i).1
    coordinate_lt_period := fun i => (hx i).2
    other_coordinate := fun i hir hib => lt_of_le_of_ne (hnear i hir)
      (fun he => hib (hxi (he.symm.trans hxb.symm)))
    coordinate_injective := hxi
    mass_pos := hqp
    mass_root := hqr
    mass_neighbor_le_one := (div_le_one (hm r)).mpr hmb
  }
  exact ⟨{
    scale := d
    scale_pos := hd
    forward := forward
    source := F
    period_eq := rfl
    mass_eq := fun _ => rfl
    coordinate_eq := fun _ => rfl
    circular_caps := hcaps
  }⟩

end CenteredCircle.AllN

end GeometricNormalization

section OrientedPhase

namespace CenteredCircle.AllN

set_option backward.isDefEq.respectTransparency false

theorem unitRay_neg (θ : ℝ) : unitRay (-θ) = (unitRay θ)⁻¹ := by
  simp only [unitRay, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

theorem unitRay_neg_congr {θ η : ℝ} (h : unitRay θ = unitRay η) : unitRay (-θ) = unitRay (-η) := by
  rw [unitRay_neg, unitRay_neg, h]

theorem unitRay_clockwise (r x : ℝ) :
    unitRay (clockwiseArc (2 * Real.pi) r x) = unitRay (x - r) := by
  unfold clockwiseArc
  split_ifs
  · rfl
  · exact unitRay_periodic _

theorem unitRay_reverseCircle (x : ℝ) :
    unitRay (reverseCircle (2 * Real.pi) x) = unitRay (-x) := by
  unfold reverseCircle
  split_ifs with h
  · simp [h]
  · rw [show 2 * Real.pi - x = -x + 2 * Real.pi by ring, unitRay_periodic]

noncomputable def orientedPhase (forward : Bool) (θ : ℝ) : ℝ := if forward then θ else -θ

theorem unitRay_orientedCircle (r x : ℝ) (forward : Bool) :
    unitRay (orientedCircle (2 * Real.pi) r forward x) =
      unitRay (orientedPhase forward (x - r)) := by
  cases forward
  · change unitRay (reverseCircle (2 * Real.pi) (clockwiseArc (2 * Real.pi) r x)) = unitRay (-(x-r))
    rw [unitRay_reverseCircle]
    exact unitRay_neg_congr (unitRay_clockwise r x)
  · exact unitRay_clockwise r x

theorem unitRay_phase_presentation (r x : ℝ) (forward : Bool) :
    unitRay x = unitRay r * unitRay (orientedPhase forward (orientedCircle (2 * Real.pi) r forward x)) := by
  have he : unitRay (orientedPhase forward (orientedCircle (2 * Real.pi) r forward x)) =
      unitRay (x - r) := by
    cases forward
    · have h := unitRay_neg_congr (unitRay_orientedCircle r x false)
      simpa only [orientedPhase, Bool.false_eq_true, if_false, neg_neg] using h
    · exact unitRay_orientedCircle r x true
  rw [he, ← unitRay_add]
  congr 1
  ring

namespace NormalizedCircleChart

variable {ι : Type*} [DecidableEq ι] {a m : ι → ℝ}
    (C : NormalizedCircleChart a m (2 * Real.pi))

theorem angular_scale : 2 * Real.pi / C.source.period = C.scale := by
  rw [C.period_eq]
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp

theorem phase_presentation (i : ι) :
    unitRay (a i) = unitRay (a C.source.root) *
      unitRay (orientedPhase C.forward (C.scale * C.source.coordinate i)) := by
  rw [C.coordinate_eq, mul_div_cancel₀ _ (ne_of_gt C.scale_pos)]
  exact unitRay_phase_presentation _ _ _

end NormalizedCircleChart

end CenteredCircle.AllN

end OrientedPhase

section TrigonometricKernel

namespace CenteredCircle.AllN

set_option backward.isDefEq.respectTransparency false

theorem unitRay_im (θ : ℝ) : (unitRay θ).im = Real.sin θ := by
  simp [unitRay, Complex.exp_im]

theorem unitRay_chord (θ : ℝ) : ‖unitRay θ - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one θ
  simpa only [unitRay, mul_comm Complex.I (θ : ℂ), Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h

theorem periodic_angle_sin_pos {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    0 < Real.sin (Real.pi * t / L) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ hL).mpr
  nlinarith [Real.pi_pos]

theorem periodic_chord_length {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    ‖unitRay (2 * Real.pi * t / L) - 1‖ = 2 * Real.sin (Real.pi * t / L) := by
  rw [unitRay_chord, show 2 * Real.pi * t / L / 2 = Real.pi * t / L by ring,
    abs_of_pos (periodic_angle_sin_pos hL ht htL)]

end CenteredCircle.AllN

end TrigonometricKernel

section PhasePairGeometry

namespace CenteredCircle.AllN

set_option backward.isDefEq.respectTransparency false

noncomputable def orientationSign (forward : Bool) : ℝ := if forward then 1 else -1

theorem orientationSign_ne_zero (forward : Bool) : orientationSign forward ≠ 0 := by
  cases forward <;> norm_num [orientationSign]

theorem unitRay_mul_star (θ : ℝ) : unitRay θ * star (unitRay θ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitRay]
  norm_num

theorem unitRay_pair_difference (θ η : ℝ) :
    unitRay η - unitRay θ = unitRay θ * (unitRay (η - θ) - 1) := by
  rw [mul_sub, ← unitRay_add, mul_one, show θ + (η - θ) = η by ring]

theorem unitRay_pair_norm (θ η : ℝ) :
    ‖unitRay η - unitRay θ‖ = ‖unitRay (η - θ) - 1‖ := by
  rw [unitRay_pair_difference, norm_mul, norm_unitRay, one_mul]

theorem unitRay_pair_torque (θ η : ℝ) :
    ((unitRay η - unitRay θ) * star (unitRay θ)).im = Real.sin (η - θ) := by
  rw [unitRay_pair_difference,
    show (unitRay θ * (unitRay (η - θ) - 1)) * star (unitRay θ) =
      (unitRay θ * star (unitRay θ)) * (unitRay (η - θ) - 1) by ring,
    unitRay_mul_star, one_mul, Complex.sub_im, Complex.one_im, sub_zero, unitRay_im]

theorem unitRay_neg_chord (θ : ℝ) : ‖unitRay (-θ) - 1‖ = ‖unitRay θ - 1‖ := by
  rw [unitRay_chord, unitRay_chord, neg_div, Real.sin_neg, abs_neg]

theorem oriented_pair_norm (forward : Bool) (θ η : ℝ) :
    ‖unitRay (orientedPhase forward η) - unitRay (orientedPhase forward θ)‖ =
      ‖unitRay (η - θ) - 1‖ := by
  cases forward
  · change ‖unitRay (-η) - unitRay (-θ)‖ = _
    rw [unitRay_pair_norm, show -η - -θ = -(η - θ) by ring, unitRay_neg_chord]
  · exact unitRay_pair_norm θ η

theorem oriented_pair_torque (forward : Bool) (θ η : ℝ) :
    ((unitRay (orientedPhase forward η) - unitRay (orientedPhase forward θ)) *
      star (unitRay (orientedPhase forward θ))).im = orientationSign forward * Real.sin (η - θ) := by
  cases forward
  · change ((unitRay (-η) - unitRay (-θ)) * star (unitRay (-θ))).im = -1 * Real.sin (η - θ)
    rw [unitRay_pair_torque, show -η - -θ = -(η - θ) by ring, Real.sin_neg]
    ring
  · simpa only [orientedPhase, orientationSign, if_true, one_mul] using unitRay_pair_torque θ η

theorem rotated_pair_norm (center γ : ℂ) (forward : Bool) (θ η : ℝ) :
    ‖(center + γ * unitRay (orientedPhase forward η)) -
      (center + γ * unitRay (orientedPhase forward θ))‖ =
      ‖γ‖ * ‖unitRay (η - θ) - 1‖ := by
  rw [show (center + γ * unitRay (orientedPhase forward η)) -
      (center + γ * unitRay (orientedPhase forward θ)) =
      γ * (unitRay (orientedPhase forward η) - unitRay (orientedPhase forward θ)) by ring,
    norm_mul, oriented_pair_norm]

theorem rotated_pair_torque (center γ : ℂ) (forward : Bool) (θ η : ℝ) :
    (((center + γ * unitRay (orientedPhase forward η)) -
        (center + γ * unitRay (orientedPhase forward θ))) *
      star ((center + γ * unitRay (orientedPhase forward θ)) - center)).im =
      ‖γ‖ ^ 2 * orientationSign forward * Real.sin (η - θ) := by
  have he : ((center + γ * unitRay (orientedPhase forward η)) -
        (center + γ * unitRay (orientedPhase forward θ))) *
      star ((center + γ * unitRay (orientedPhase forward θ)) - center) =
      (γ * star γ) * ((unitRay (orientedPhase forward η) - unitRay (orientedPhase forward θ)) *
        star (unitRay (orientedPhase forward θ))) := by
    simp only [add_sub_cancel_left, star_mul]
    ring
  rw [he, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.im_ofReal_mul, ← Complex.star_def, oriented_pair_torque]
  ring

end CenteredCircle.AllN

end PhasePairGeometry

section RegularPolygon

namespace CenteredCircle.AllN

open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

noncomputable def regularRoot (n : ℕ) : ℂ := unitRay (2 * Real.pi / (n : ℝ))
noncomputable def regularPoint (n : ℕ) (k : Fin n) : ℂ := regularRoot n ^ k.val

theorem regularPoint_phase (n : ℕ) (k : Fin n) :
    regularPoint n k = unitRay (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  unfold regularPoint regularRoot unitRay
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem regularRoot_primitive {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (regularRoot n) n := by
  have he : regularRoot n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by
    unfold regularRoot unitRay
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp n hn

theorem regularPoint_norm (n : ℕ) (k : Fin n) : ‖regularPoint n k‖ = 1 := by
  rw [regularPoint_phase, norm_unitRay]

theorem regularPoint_ne_zero (n : ℕ) (k : Fin n) : regularPoint n k ≠ 0 := by
  intro h
  have hh := regularPoint_norm n k
  rw [h, norm_zero] at hh
  norm_num at hh

theorem regularPoint_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (regularPoint n) := by
  intro i j h
  exact Fin.ext ((regularRoot_primitive hn).pow_inj i.isLt j.isLt h)

theorem regularPoint_sum {n : ℕ} (hn : 2 ≤ n) : (∑ k : Fin n, regularPoint n k) = 0 := by
  unfold regularPoint
  rw [Fin.sum_univ_eq_sum_range]
  exact (regularRoot_primitive (by omega : n ≠ 0)).geom_sum_eq_zero (by omega)

theorem regularPoint_zero (n : ℕ) [NeZero n] : regularPoint n 0 = 1 := by
  simp [regularPoint]

theorem regularPoint_add (n : ℕ) [NeZero n] (i j : Fin n) :
    regularPoint n (i + j) = regularPoint n i * regularPoint n j := by
  unfold regularPoint
  rw [Fin.val_add, ← pow_eq_pow_mod _ (regularRoot_primitive (NeZero.ne n)).pow_eq_one, pow_add]

theorem regularPoint_star (n : ℕ) [NeZero n] (i : Fin n) :
    regularPoint n (-i) = star (regularPoint n i) := by
  apply mul_right_cancel₀ (regularPoint_ne_zero n i)
  rw [← regularPoint_add, neg_add_cancel, regularPoint_zero]
  rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, regularPoint_norm]
  norm_num

end CenteredCircle.AllN

end RegularPolygon

section PhysicalConverse

namespace CenteredCircle.AllN

open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

noncomputable def regularPosition (n : ℕ) (O : ℂ) (R θ : ℝ) (k : Fin n) : ℂ :=
  O + ((R : ℂ) * unitRay θ) * regularPoint n k

theorem regularPosition_phase (n : ℕ) (O : ℂ) (R θ : ℝ) (k : Fin n) :
    regularPosition n O R θ k = O + (R : ℂ) * unitRay (θ + 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  rw [regularPosition, regularPoint_phase, mul_assoc, ← unitRay_add]

theorem regular_rotation_norm {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ‖(R : ℂ) * unitRay θ‖ = R := by
  rw [norm_mul, norm_unitRay, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]

theorem regularPosition_injective {n : ℕ} (hn : n ≠ 0) (O : ℂ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Function.Injective (regularPosition n O R θ) := by
  have hγ : (R : ℂ) * unitRay θ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [regular_rotation_norm hR]
    exact ne_of_gt hR
  intro i j hij
  exact (regularPoint_injective hn) (mul_left_cancel₀ hγ (add_left_cancel hij))

theorem regularPosition_on_circle (n : ℕ) (O : ℂ) {R : ℝ} (hR : 0 < R) (θ : ℝ) (i : Fin n) :
    ‖regularPosition n O R θ i - O‖ = R := by
  rw [regularPosition, add_sub_cancel_left, norm_mul, regular_rotation_norm hR,
    regularPoint_norm, mul_one]

theorem regularPosition_centered {n : ℕ} (hn : 2 ≤ n) (O : ℂ) (m R θ : ℝ) :
    (∑ i : Fin n, m • (regularPosition n O R θ i - O)) = 0 := by
  simp only [regularPosition, add_sub_cancel_left]
  rw [← Finset.smul_sum, ← Finset.mul_sum, regularPoint_sum hn, mul_zero, smul_zero]

end CenteredCircle.AllN

end PhysicalConverse

section Converse

namespace ACS12

open scoped BigOperators
open CenteredCircle.AllN
set_option backward.isDefEq.respectTransparency false

noncomputable def unitForce (α : ℝ) (n : ℕ) (i : Fin n) : ℂ :=
  ∑ j : Fin n, forceTerm α 1 (regularPoint n j - regularPoint n i)

private theorem unitForce_rotation (α : ℝ) (n : ℕ) [NeZero n] (i : Fin n) :
    unitForce α n i = regularPoint n i * unitForce α n 0 := by
  rw [unitForce, ← Equiv.sum_comp (Equiv.addLeft i)]
  change (∑ k : Fin n, forceTerm α 1 (regularPoint n (i + k) - regularPoint n i)) = _
  have hterm (k : Fin n) :
      forceTerm α 1 (regularPoint n (i + k) - regularPoint n i) =
      regularPoint n i * forceTerm α 1 (regularPoint n k - 1) := by
    rw [regularPoint_add,
      show regularPoint n i * regularPoint n k - regularPoint n i =
        regularPoint n i * (regularPoint n k - 1) by ring,
      forceTerm, norm_mul, regularPoint_norm, one_mul]
    simp only [forceTerm, Complex.real_smul]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
  simp only [unitForce, regularPoint_zero]

private theorem unitForce_zero_im (α : ℝ) (n : ℕ) [NeZero n] : (unitForce α n 0).im = 0 := by
  let f : Fin n → ℝ := fun k => (forceTerm α 1 (regularPoint n k - 1)).im
  have hterm (k : Fin n) : f (-k) = -f k := by
    simp only [f, forceTerm, Complex.smul_im, smul_eq_mul]
    rw [regularPoint_star, show star (regularPoint n k) - 1 = star (regularPoint n k - 1) by simp,
      norm_star]
    simp only [Complex.star_def, Complex.conj_im]
    ring
  have he := Equiv.sum_comp (Equiv.neg (Fin n)) f
  change (∑ k : Fin n, f (-k)) = ∑ k : Fin n, f k at he
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_neg_distrib] at he
  have hz : (∑ k : Fin n, f k) = 0 := by linarith
  simpa only [unitForce, regularPoint_zero, Complex.im_sum, f] using hz

private theorem unitForce_radial (α : ℝ) (n : ℕ) [NeZero n] (i : Fin n) :
    unitForce α n i = (unitForce α n 0).re • regularPoint n i := by
  have he : unitForce α n 0 = ((unitForce α n 0).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using unitForce_zero_im α n
  calc
    unitForce α n i = regularPoint n i * unitForce α n 0 := unitForce_rotation α n i
    _ = (unitForce α n 0).re • regularPoint n i := by
      conv_lhs => rw [he]
      rw [Complex.real_smul, mul_comm]

noncomputable def regularCoefficient (α : ℝ) (n : ℕ) [NeZero n] (m R : ℝ) : ℝ :=
  -(m / R ^ (α + 2)) * (unitForce α n 0).re

private theorem similarity_forceTerm (α m : ℝ) (O γ a b : ℂ) :
    forceTerm α m ((O + γ * b) - (O + γ * a)) =
      (m / ‖γ‖ ^ (α + 2) : ℝ) • (γ * forceTerm α 1 (b - a)) := by
  rw [show (O + γ * b) - (O + γ * a) = γ * (b - a) by ring, forceTerm, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  simp only [forceTerm, Complex.real_smul, div_eq_mul_inv, mul_inv_rev, one_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem regularPosition_force {n : ℕ} [NeZero n] (α : ℝ) (O : ℂ) {R : ℝ} (hR : 0 < R)
    (m θ : ℝ) (i : Fin n) :
    (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      forceTerm α m (regularPosition n O R θ j - regularPosition n O R θ i)) =
      (-regularCoefficient α n m R) • (regularPosition n O R θ i - O) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_self, forceTerm_zero, sub_zero]
  let γ := (R : ℂ) * unitRay θ
  change (∑ j : Fin n, forceTerm α m ((O + γ * regularPoint n j) -
    (O + γ * regularPoint n i))) = (-regularCoefficient α n m R) • (O + γ * regularPoint n i - O)
  rw [Finset.sum_congr rfl (fun j _ => similarity_forceTerm α m O γ
    (regularPoint n i) (regularPoint n j)), show ‖γ‖ = R from regular_rotation_norm hR θ,
    add_sub_cancel_left]
  rw [← Finset.smul_sum, ← Finset.mul_sum]
  change (m / R ^ (α + 2)) • (γ * unitForce α n i) = _
  rw [unitForce_radial]
  simp only [regularCoefficient, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

noncomputable def regularConfiguration {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (α : ℝ) (O : ℂ) (m R θ : ℝ) (hm : 0 < m) (hR : 0 < R) : Configuration n α where
  mass := fun _ => m
  position := regularPosition n O R θ
  center := O
  radius := R
  coefficient := regularCoefficient α n m R
  mass_pos := fun _ => hm
  radius_pos := hR
  distinct := regularPosition_injective (NeZero.ne n) O hR θ
  on_circle := regularPosition_on_circle n O hR θ
  centered := regularPosition_centered hn O m R θ
  central := regularPosition_force α O hR m θ

/-- Every regular polygon of any positive radius and common positive mass solves
the original centered equations. The force coefficient is strictly positive. -/
theorem regular_polygon_converse {n : ℕ} (hn : 2 ≤ n)
    (α : ℝ) (O : ℂ) (m R θ : ℝ) (hm : 0 < m) (hR : 0 < R) :
    ∃ F : Configuration n α,
      F.center = O ∧ F.radius = R ∧ (∀ i, F.mass i = m) ∧ 0 < F.coefficient ∧
      ∀ i, F.position i = O + (R : ℂ) * unitRay (θ + 2 * Real.pi * (i : ℝ) / (n : ℝ)) := by
  letI : NeZero n := ⟨by omega⟩
  let F := regularConfiguration hn α O m R θ hm hR
  exact ⟨F, rfl, rfl, fun _ => rfl, F.coefficient_pos hn, regularPosition_phase n O R θ⟩

end ACS12

end Converse

section Angular

namespace ACS12

open scoped BigOperators
open CenteredCircle.AllN
set_option backward.isDefEq.respectTransparency false

noncomputable def angularKernel (α t : ℝ) : ℝ :=
  Real.cos t / Real.sin t ^ (α + 1)

theorem angularKernel_strictAnti (α : ℝ) (hα : 0 ≤ α) :
    StrictAntiOn (angularKernel α) (Set.Ioo 0 Real.pi) := by
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioo 0 Real.pi) :
      HasDerivAt (angularKernel α)
        (-(Real.sin x ^ 2 + (α + 1) * Real.cos x ^ 2) /
          (Real.sin x * Real.sin x ^ (α + 1))) x := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hp := Real.rpow_pos_of_pos hs (α + 1)
    have h := (Real.hasDerivAt_cos x).div
      ((Real.hasDerivAt_sin x).rpow_const (p := α + 1) (Or.inl hs.ne'))
      hp.ne'
    rw [Real.rpow_sub hs, Real.rpow_one] at h
    refine h.congr_deriv ?_
    field_simp [hs.ne', hp.ne']; ring
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hmem : x ∈ Set.Ioo 0 Real.pi := interior_subset hx
    have hs := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    rw [(hderiv x hmem).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs)
      (mul_nonneg (by linarith) (sq_nonneg _)))) (mul_pos hs (Real.rpow_pos_of_pos hs _))

noncomputable def halfArc {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (a j - a i + if j < i then 2 * Real.pi else 0) / 2

theorem halfArc_mem {n : ℕ} {a : Fin n → ℝ}
    (ha : StrictMono a) (ha0 : ∀ i, 0 ≤ a i) (ha2π : ∀ i, a i < 2 * Real.pi)
    {i j : Fin n} (hji : j ≠ i) : halfArc a i j ∈ Set.Ioo 0 Real.pi := by
  have hi0 := ha0 i
  have hj0 := ha0 j
  have hiπ := ha2π i
  have hjπ := ha2π j
  unfold halfArc
  rw [Set.mem_Ioo]
  split_ifs with h
  · have := ha h
    constructor <;> linarith
  · have := ha (lt_of_le_of_ne (le_of_not_gt h) hji.symm)
    constructor <;> linarith

theorem halfArc_phase {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    unitRay (2 * halfArc a i j) = unitRay (a j - a i) := by
  have h : 2 * halfArc a i j = a j - a i + if j < i then 2 * Real.pi else 0 := by
    unfold halfArc
    ring
  rw [h]
  split_ifs
  · exact unitRay_periodic _
  · rw [add_zero]

namespace Configuration

variable {n : ℕ} {α : ℝ} (F : Configuration n α)

theorem chord_eq_halfArc (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hphase : ∀ i, F.position (σ i) = F.center + (F.radius : ℂ) * unitRay (a i))
    {i j : Fin n} (ht : halfArc a i j ∈ Set.Ioo 0 Real.pi) :
    ‖F.position (σ j) - F.position (σ i)‖ = (2 * F.radius) * Real.sin (halfArc a i j) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hnorm : ‖(F.radius : ℂ)‖ = F.radius := by
    rw [Complex.norm_real, Real.norm_of_nonneg F.radius_pos.le]
  rw [hphase j, hphase i]
  have h := rotated_pair_norm F.center (F.radius : ℂ) true (a i) (a j)
  simp only [orientedPhase, if_true, hnorm] at h
  rw [h, ← halfArc_phase, unitRay_chord, show 2 * halfArc a i j / 2 = halfArc a i j by ring,
    abs_of_pos hs]
  ring

private theorem angular_pair (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hphase : ∀ i, F.position (σ i) = F.center + (F.radius : ℂ) * unitRay (a i))
    {i j : Fin n} (ht : halfArc a i j ∈ Set.Ioo 0 Real.pi) :
    (F.mass (σ j) / ‖F.position (σ j) - F.position (σ i)‖ ^ (α + 2)) *
      ((F.position (σ j) - F.position (σ i)) * star (F.position (σ i) - F.center)).im =
      (2 * F.radius ^ 2 / (2 * F.radius) ^ (α + 2)) *
        (F.mass (σ j) * angularKernel α (halfArc a i j)) := by
  let t := halfArc a i j
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hR := F.radius_pos
  have hnorm : ‖(F.radius : ℂ)‖ = F.radius := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hangle : Real.sin (a j - a i) = Real.sin (2 * t) := by
    simpa only [unitRay_im] using (congrArg Complex.im (halfArc_phase a i j)).symm
  have hd : ‖F.position (σ j) - F.position (σ i)‖ = (2 * F.radius) * Real.sin t :=
    F.chord_eq_halfArc a σ hphase ht
  have him :
      ((F.position (σ j) - F.position (σ i)) * star (F.position (σ i) - F.center)).im =
        F.radius ^ 2 * Real.sin (2 * t) := by
    rw [hphase j, hphase i]
    have h := rotated_pair_torque F.center (F.radius : ℂ) true (a i) (a j)
    simpa only [orientedPhase, if_true, orientationSign, hnorm, mul_one, hangle] using h
  change _ = (2 * F.radius ^ 2 / (2 * F.radius) ^ (α + 2)) *
    (F.mass (σ j) * angularKernel α t)
  rw [hd, him, Real.mul_rpow (by positivity) hs.le, Real.sin_two_mul, angularKernel]
  rw [show (Real.sin t) ^ (α + 2) = Real.sin t ^ (α + 1) * Real.sin t by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.rpow_add hs, Real.rpow_one]]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hs (α + 1)).ne',
    (Real.rpow_pos_of_pos (show 0 < 2 * F.radius by positivity) (α + 2)).ne']

theorem weighted_angular_row (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (ha : StrictMono a) (ha0 : ∀ i, 0 ≤ a i) (ha2π : ∀ i, a i < 2 * Real.pi)
    (hphase : ∀ i, F.position (σ i) = F.center + (F.radius : ℂ) * unitRay (a i)) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, F.mass (σ j) * angularKernel α (halfArc a i j)) = 0 := by
  let f : Fin n → ℝ := fun j =>
    (F.mass j / ‖F.position j - F.position (σ i)‖ ^ (α + 2)) *
      ((F.position j - F.position (σ i)) * star (F.position (σ i) - F.center)).im
  have hz : f (σ i) = 0 := by simp [f]
  have h : (∑ j ∈ Finset.univ.erase i, f (σ j)) = 0 := by
    calc
      _ = ∑ j, f (σ j) := by rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hz, sub_zero]
      _ = ∑ j, f j := Equiv.sum_comp σ f
      _ = ∑ j ∈ Finset.univ.erase (σ i), f j := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ (σ i)), hz, sub_zero]
      _ = 0 := F.tangential_row (σ i)
  have hterm (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      f (σ j) = (2 * F.radius ^ 2 / (2 * F.radius) ^ (α + 2)) *
        (F.mass (σ j) * angularKernel α (halfArc a i j)) :=
    F.angular_pair a σ hphase (halfArc_mem ha ha0 ha2π (Finset.mem_erase.mp hj).1)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h
  have hR := F.radius_pos
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (by positivity))

private theorem angular_row (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (ha : StrictMono a) (ha0 : ∀ i, 0 ≤ a i) (ha2π : ∀ i, a i < 2 * Real.pi)
    (hphase : ∀ i, F.position (σ i) = F.center + (F.radius : ℂ) * unitRay (a i))
    {m : ℝ} (hm : 0 < m) (hmass : ∀ i, F.mass i = m) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, angularKernel α (halfArc a i j)) = 0 := by
  have h := F.weighted_angular_row a σ ha ha0 ha2π hphase i
  simp only [hmass, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hm.ne'

noncomputable def phase (i : Fin n) : ℝ :=
  positiveAngle (F.radius⁻¹ • (F.position i - F.center))

theorem phase_eq (i : Fin n) :
    F.position i = F.center + (F.radius : ℂ) * unitRay (F.phase i) := by
  have hu : ‖F.radius⁻¹ • (F.position i - F.center)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr F.radius_pos.le), F.on_circle]
    exact inv_mul_cancel₀ F.radius_pos.ne'
  rw [phase, positiveAngle_ray hu, ← Complex.real_smul, smul_smul,
    mul_inv_cancel₀ F.radius_pos.ne', one_smul]
  abel

theorem phase_injective : Function.Injective F.phase := by
  intro i j hij
  apply F.distinct
  rw [F.phase_eq i, F.phase_eq j, hij]

/-- Equal positive masses and the original individual torques force one common
angular displacement from a regular polygon. -/
theorem equal_mass_regular (hn : 2 ≤ n) (hα : 0 ≤ α)
    {m : ℝ} (hm : 0 < m) (hmass : ∀ i, F.mass i = m) : IsEqualMassRegular F := by
  let σ := Tuple.sort F.phase
  let a : Fin n → ℝ := F.phase ∘ σ
  have ha : StrictMono a := by
    exact (Tuple.monotone_sort F.phase).strictMono_of_injective
      (F.phase_injective.comp σ.injective)
  have ha0 (i : Fin n) : 0 ≤ a i := (positiveAngle_range _).1
  have ha2π (i : Fin n) : a i < 2 * Real.pi := (positiveAngle_range _).2
  have haRow := F.angular_row a σ ha ha0 ha2π (fun i => F.phase_eq (σ i)) hm hmass
  let b : Fin n → ℝ := fun i => 2 * Real.pi * (i : ℝ) / (n : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : StrictMono b := by
    intro i j hij
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact (div_lt_div_iff_of_pos_right hnR).mpr
      (mul_lt_mul_of_pos_left hcast (by positivity))
  have hb0 (i : Fin n) : 0 ≤ b i := by dsimp [b]; positivity
  have hb2π (i : Fin n) : b i < 2 * Real.pi := by
    apply (div_lt_iff₀ hnR).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) (by positivity)
  letI : NeZero n := ⟨by omega⟩
  let G := regularConfiguration hn α 0 m 1 0 hm one_pos
  have hbRow := G.angular_row b (Equiv.refl _) hb hb0 hb2π
    (fun i => by
      change regularPosition n 0 1 0 i = 0 + (1 : ℂ) * unitRay (b i)
      simp only [regularPosition_phase, zero_add, Complex.ofReal_one, b]) hm (fun _ => rfl)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => a j - b j)
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  have harc (j : Fin n) : halfArc a i j ≤ halfArc b i j := by
    have h := hi j (Finset.mem_univ j)
    unfold halfArc
    linarith
  have heq (j : Fin n) : a j - b j = a i - b i := by
    by_cases hji : j = i
    · rw [hji]
    by_contra! hne
    have hlt : halfArc a i j < halfArc b i j := by
      have h := lt_of_le_of_ne (hi j (Finset.mem_univ j)) hne
      unfold halfArc
      linarith
    have hsum : (∑ k ∈ Finset.univ.erase i, angularKernel α (halfArc b i k)) <
        ∑ k ∈ Finset.univ.erase i, angularKernel α (halfArc a i k) := by
      apply Finset.sum_lt_sum
      · intro k hk
        have hk' := (Finset.mem_erase.mp hk).1
        exact (angularKernel_strictAnti α hα).antitoneOn
          (halfArc_mem ha ha0 ha2π hk') (halfArc_mem hb hb0 hb2π hk') (harc k)
      · exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
          angularKernel_strictAnti α hα (halfArc_mem ha ha0 ha2π hji)
            (halfArc_mem hb hb0 hb2π hji) hlt⟩
    rw [haRow i, hbRow i] at hsum
    exact (lt_irrefl 0) hsum
  refine ⟨⟨m, hm, hmass⟩, a i - b i, σ, ?_⟩
  intro j
  rw [F.phase_eq (σ j)]
  have hj : F.phase (σ j) = (a i - b i) + 2 * Real.pi * (j : ℝ) / (n : ℝ) := by
    change a j = a i - b i + b j
    linarith [heq j]
  rw [hj]

end Configuration

/-- The zero exponent uses the logarithmic force law. -/
theorem logarithmic {n : ℕ} (hn : 2 ≤ n) (F : Configuration n 0) :
    IsEqualMassRegular F := by
  have radial (i : Fin n) :
      ∑ j ∈ Finset.univ.erase i, F.mass j = 2 * F.coefficient * F.radius ^ 2 := by
    simpa only [Real.rpow_zero, div_one] using F.radial_row i
  have total (i : Fin n) :
      (∑ j, F.mass j) = 2 * F.coefficient * F.radius ^ 2 + F.mass i := by
    rw [← radial i]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  let i : Fin n := ⟨0, by omega⟩
  apply F.equal_mass_regular hn le_rfl (F.mass_pos i)
  intro j
  linarith [total i, total j]

end ACS12

end Angular

section ShortCycle

namespace ACS12.Configuration

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

private theorem chord_coefficients_zero {n : ℕ} {p : ℝ} (F : Configuration n p)
    {i j k : Fin n} (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    {a b : ℝ} (h : a • (F.position j - F.position i) + b • (F.position k - F.position i) = 0) :
    a = 0 ∧ b = 0 := by
  let d := F.position j - F.position i
  let e := F.position k - F.position i
  have hd : d ≠ 0 := sub_ne_zero.mpr (F.distinct.ne hji)
  have he : e ≠ 0 := sub_ne_zero.mpr (F.distinct.ne hki)
  change a • d + b • e = 0 at h
  have hb : b = 0 := by
    by_contra hn
    let t := -a / b
    have hc : b • e = (-a) • d := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
      exact h
    have hline : e = t • d := by
      calc
        e = b⁻¹ • (b • e) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
        _ = t • d := by rw [hc, smul_smul]; congr 1; dsimp [t]; ring
    have hj := F.radial_chord i j
    have hk := F.radial_chord i k
    change (d * star (F.position i - F.center)).re = -‖d‖ ^ 2 / 2 at hj
    change (e * star (F.position i - F.center)).re = -‖e‖ ^ 2 / 2 at hk
    rw [hline, smul_mul_assoc, Complex.smul_re, smul_eq_mul, Complex.real_smul (x := t) (z := d), norm_mul, Complex.norm_real, hj, mul_pow,
      Real.norm_eq_abs, sq_abs] at hk
    have ht : t * (t - 1) = 0 := by
      apply (mul_eq_zero.mp (show (t * (t - 1)) * ‖d‖ ^ 2 = 0 by linarith)).resolve_right
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
    rcases mul_eq_zero.mp ht with hzero | hone
    · exact he (by rw [hline, hzero, zero_smul])
    · have h1 : t = 1 := by linarith
      rw [h1, one_smul] at hline
      change F.position k - F.position i = F.position j - F.position i at hline
      exact hkj (F.distinct ((sub_left_inj).mp hline))
  rw [hb, zero_smul, add_zero, smul_eq_zero] at h
  exact ⟨h.resolve_right hd, hb⟩

private theorem weighted_displacements {n : ℕ} {p : ℝ} (F : Configuration n p) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, F.mass j • (F.position j - F.position i)) =
      -(∑ j, F.mass j) • (F.position i - F.center) := by
  have hfull (j : Fin n) : F.mass j • (F.position j - F.position i) =
      F.mass j • (F.position j - F.center) - F.mass j • (F.position i - F.center) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  calc
    _ = ∑ j, F.mass j • (F.position j - F.position i) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [sub_self, smul_zero, add_zero]
    _ = _ := by
      simp only [hfull, Finset.sum_sub_distrib, F.centered, ← Finset.sum_smul, zero_sub, neg_smul]

private theorem coefficient_equation {n : ℕ} {p : ℝ} (F : Configuration n p)
    [Nonempty (Fin n)] (i : Fin n) :
    let c := F.coefficient / ∑ j, F.mass j
    (∑ j ∈ Finset.univ.erase i,
      (F.mass j / ‖F.position j - F.position i‖ ^ (p + 2) - c * F.mass j) •
        (F.position j - F.position i)) = 0 := by
  dsimp only
  let M := ∑ j, F.mass j
  let c := F.coefficient / M
  have hM : 0 < M := Finset.sum_pos (fun j _ => F.mass_pos j) Finset.univ_nonempty
  have hc : c * (-M) = -F.coefficient := by dsimp [c]; field_simp [hM.ne']
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  change (∑ j ∈ Finset.univ.erase i, forceTerm p (F.mass j) (F.position j - F.position i)) -
    c • (∑ j ∈ Finset.univ.erase i, F.mass j • (F.position j - F.position i)) = 0
  rw [F.central, F.weighted_displacements, smul_smul, hc, sub_self]

private theorem two_sites_equal_mass {p : ℝ} (F : Configuration 2 p) :
    F.mass 0 = F.mass 1 := by
  have h₀ := F.radial_row 0
  have h₁ := F.radial_row 1
  have E₀ : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have E₁ : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [E₀, Finset.sum_singleton] at h₀
  rw [E₁, Finset.sum_singleton, norm_sub_rev] at h₁
  have hD := (Real.rpow_pos_of_pos (F.chord_pos (by decide : (1 : Fin 2) ≠ 0)) p).ne'
  exact (div_left_inj' hD).mp (h₁.trans h₀.symm)

theorem two_sites_regular {p : ℝ} (F : Configuration 2 p) (hp : 0 ≤ p) : IsEqualMassRegular F := by
  apply F.equal_mass_regular (by omega) hp (F.mass_pos 0)
  intro i
  fin_cases i
  · rfl
  · exact F.two_sites_equal_mass.symm

private theorem three_sites_same_chord {p : ℝ} (F : Configuration 3 p) (hp : 0 ≤ p)
    (i j k : Fin 3) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    ‖F.position j - F.position i‖ = ‖F.position k - F.position i‖ := by
  have hE : Finset.univ.erase i = {j,k} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩
    · simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hkj.symm]
      decide
  have h := F.coefficient_equation i
  dsimp only at h
  rw [hE, Finset.sum_pair hkj.symm] at h
  obtain ⟨ha, hb⟩ := F.chord_coefficients_zero hji hki hkj h
  have hd := F.chord_pos hji
  have he := F.chord_pos hki
  have hc₁ : (‖F.position j - F.position i‖ ^ (p + 2))⁻¹ =
      F.coefficient / ∑ l, F.mass l := by
    apply mul_left_cancel₀ (F.mass_pos j).ne'
    rw [← div_eq_mul_inv]
    linarith [ha]
  have hc₂ : (‖F.position k - F.position i‖ ^ (p + 2))⁻¹ =
      F.coefficient / ∑ l, F.mass l := by
    apply mul_left_cancel₀ (F.mass_pos k).ne'
    rw [← div_eq_mul_inv]
    linarith [hb]
  exact (Real.rpow_left_inj hd.le he.le (by linarith : p + 2 ≠ 0)).mp
    (inv_inj.mp (hc₁.trans hc₂.symm))

theorem three_sites_regular {p : ℝ} (F : Configuration 3 p) (hp : 0 ≤ p) : IsEqualMassRegular F := by
  let d := ‖F.position 1 - F.position 0‖
  have hd : 0 < d := F.chord_pos (by decide : (1 : Fin 3) ≠ 0)
  have h01 : ‖F.position 0 - F.position 1‖ = d := norm_sub_rev _ _
  have h20 : ‖F.position 2 - F.position 0‖ = d :=
    (F.three_sites_same_chord hp 0 1 2 (by decide) (by decide) (by decide)).symm
  have h21 : ‖F.position 2 - F.position 1‖ = d :=
    (F.three_sites_same_chord hp 1 2 0 (by decide) (by decide) (by decide)).trans h01
  have h02 : ‖F.position 0 - F.position 2‖ = d := (norm_sub_rev _ _).trans h20
  have h12 : ‖F.position 1 - F.position 2‖ = d := (norm_sub_rev _ _).trans h21
  have h₀ := F.radial_row 0
  have h₁ := F.radial_row 1
  have h₂ := F.radial_row 2
  have E₀ : (Finset.univ.erase (0 : Fin 3)) = {1,2} := by decide
  have E₁ : (Finset.univ.erase (1 : Fin 3)) = {0,2} := by decide
  have E₂ : (Finset.univ.erase (2 : Fin 3)) = {0,1} := by decide
  rw [E₀, Finset.sum_pair (by decide), h20] at h₀
  rw [E₁, Finset.sum_pair (by decide), h01, h21] at h₁
  rw [E₂, Finset.sum_pair (by decide), h02, h12] at h₂
  change F.mass 1 / d ^ p + F.mass 2 / d ^ p = _ at h₀
  have hD := (Real.rpow_pos_of_pos hd p).ne'
  apply F.equal_mass_regular (by omega) hp (F.mass_pos 0)
  intro i
  fin_cases i
  · rfl
  · change F.mass 1 = F.mass 0
    apply (div_left_inj' hD).mp
    linarith
  · change F.mass 2 = F.mass 0
    apply (div_left_inj' hD).mp
    linarith

end ACS12.Configuration

end ShortCycle

section Statement

namespace ACS12

open CenteredCircle.AllN (unitRay)

theorem regular_forces {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (m : Fin n → ℝ)
    (z : Fin n → ℂ) (O : ℂ) {R : ℝ} (hR : 0 < R)
    (hm : ∃ b : ℝ, 0 < b ∧ ∀ i, m i = b)
    (hz : ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n,
      z (σ k) = O + (R:ℂ) * unitRay (θ+2*Real.pi*(k:ℝ)/(n:ℝ))) :
    (∑ i, m i • (z i - O)) = 0 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ i,
      (∑ j ∈ Finset.univ.erase i, (m j / ‖z j - z i‖ ^ (α+2)) • (z j - z i)) =
        (-c) • (z i - O) := by
  obtain ⟨b,hb,he⟩ := hm
  obtain ⟨θ,σ,hs⟩ := hz
  obtain ⟨G,ho,_,hg,hpos,hz'⟩ := regular_polygon_converse hn α O b R θ hb hR
  have hμ (j : Fin n) : m (σ j) = G.mass j := (he _).trans (hg j).symm
  have hσ (j : Fin n) : z (σ j) = G.position j := (hs j).trans (hz' j).symm
  constructor
  · rw [← Equiv.sum_comp σ (fun i => m i • (z i - O))]
    simp only [hμ,hσ]
    simpa only [ho] using G.centered
  refine ⟨G.coefficient,hpos,?_⟩
  intro i
  obtain ⟨k,rfl⟩ := σ.surjective i
  change (∑ j ∈ Finset.univ.erase (σ k), forceTerm α (m j) (z j-z (σ k))) = _
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (σ k)),sub_self,forceTerm_zero,sub_zero,
    ← Equiv.sum_comp σ (fun i => forceTerm α (m i) (z i-z (σ k)))]
  simp only [hμ,hσ]
  have h := G.central k
  rwa [Finset.sum_erase_eq_sub (Finset.mem_univ k),sub_self,forceTerm_zero,sub_zero,ho] at h

end ACS12

end Statement
