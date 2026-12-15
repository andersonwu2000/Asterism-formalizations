import ACS12.Cancellation
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalitiesPow

/-! Pressure at a selected arc and one-sided row estimates. -/

section NativeCellRow

namespace ACS12.NativeCells

open Set

noncomputable def center (edge : ℕ → ℝ) (i : ℕ) : ℝ := (edge i + edge (i + 1)) / 2

noncomputable def halfWidth (edge : ℕ → ℝ) (i : ℕ) : ℝ := (edge (i + 1) - edge i) / 2

noncomputable def cellEntry (s : ℝ) (edge : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then 0 else Real.cosh (s * (Real.pi - |center edge j - center edge i|))

theorem center_strictMono {n : ℕ} {edge : ℕ → ℝ} (he : StrictMonoOn edge (Icc (0 : ℕ) n)) :
    StrictMono (fun i : Fin n => center edge i) := by
  intro i j hij
  have hi := he (show i.val ∈ Icc 0 n from ⟨Nat.zero_le _, i.isLt.le⟩)
    (show i.val + 1 ∈ Icc 0 n from ⟨Nat.zero_le _, i.isLt⟩) (Nat.lt_succ_self _)
  have hj := he (show j.val ∈ Icc 0 n from ⟨Nat.zero_le _, j.isLt.le⟩)
    (show j.val + 1 ∈ Icc 0 n from ⟨Nat.zero_le _, j.isLt⟩) (Nat.lt_succ_self _)
  have h := he.monotoneOn (show i.val + 1 ∈ Icc 0 n from ⟨Nat.zero_le _, i.isLt⟩)
    (show j.val ∈ Icc 0 n from ⟨Nat.zero_le _, j.isLt.le⟩) (show i.val + 1 ≤ j.val from hij)
  unfold center
  linarith only [hi,hj,h]

theorem halfWidth_pos {n : ℕ} {edge : ℕ → ℝ} (he : StrictMonoOn edge (Icc (0 : ℕ) n)) (i : Fin n) :
    0 < halfWidth edge i := by
  have h := he (show i.val ∈ Icc 0 n from ⟨Nat.zero_le _, i.isLt.le⟩)
    (show i.val + 1 ∈ Icc 0 n from ⟨Nat.zero_le _, i.isLt⟩) (Nat.lt_succ_self _)
  exact half_pos (sub_pos.mpr h)

private theorem sinh_cosh_eq (a b : ℝ) :
    Real.sinh b * Real.cosh a = (Real.sinh (a + b) - Real.sinh (a - b)) / 2 := by
  rw [Real.sinh_add, Real.sinh_sub]
  ring

private theorem cellEntry_nonneg (s : ℝ) (edge : ℕ → ℝ) (i j : ℕ) : 0 ≤ cellEntry s edge i j := by
  unfold cellEntry
  split_ifs
  · exact le_rfl
  · exact (Real.cosh_pos _).le

theorem cellEntry_row {n : ℕ} {edge : ℕ → ℝ} (he : StrictMonoOn edge (Icc (0 : ℕ) n))
    (h0 : edge 0 = 0) (hN : edge n = 2 * Real.pi) (s : ℝ) (i : Fin n) :
    (∑ j : Fin n, Real.sinh (s * halfWidth edge j) * cellEntry s edge i j) =
      Real.sinh (s * (Real.pi - halfWidth edge i)) := by
  let c := center edge i
  let f (j : ℕ) := Real.sinh (s * halfWidth edge j) * cellEntry s edge i j
  let l (j : ℕ) := Real.sinh (s * (Real.pi - c + edge j))
  let r (j : ℕ) := Real.sinh (s * (Real.pi + c - edge j))
  have hL (j : ℕ) (hj : j < i.val) : f j = (l (j + 1) - l j) / 2 := by
    have hjN := hj.trans i.isLt
    have hC : center edge j < c := center_strictMono he (show (⟨j,hjN⟩ : Fin n) < i from hj)
    have hne : i.val ≠ j := (Nat.ne_of_lt hj).symm
    dsimp only [f,cellEntry]
    rw [if_neg hne, abs_of_neg (sub_neg.mpr hC), sinh_cosh_eq]
    dsimp only [l,c,center,halfWidth]
    have h₁ : s * (Real.pi - -((edge j + edge (j + 1)) / 2 - (edge i + edge (i + 1)) / 2)) +
        s * ((edge (j + 1) - edge j) / 2) =
      s * (Real.pi - (edge i + edge (i + 1)) / 2 + edge (j + 1)) := by ring
    have h₂ : s * (Real.pi - -((edge j + edge (j + 1)) / 2 - (edge i + edge (i + 1)) / 2)) -
        s * ((edge (j + 1) - edge j) / 2) =
      s * (Real.pi - (edge i + edge (i + 1)) / 2 + edge j) := by ring
    rw [h₁,h₂]
  have hR (j : ℕ) (hij : i.val < j) (hj : j < n) : f j = (r j - r (j + 1)) / 2 := by
    have hC : c < center edge j := center_strictMono he (show i < (⟨j,hj⟩ : Fin n) from hij)
    dsimp only [f,cellEntry]
    rw [if_neg (Nat.ne_of_lt hij), abs_of_pos (sub_pos.mpr hC), sinh_cosh_eq]
    dsimp only [r,c,center,halfWidth]
    have h₁ : s * (Real.pi - ((edge j + edge (j + 1)) / 2 - (edge i + edge (i + 1)) / 2)) +
        s * ((edge (j + 1) - edge j) / 2) =
      s * (Real.pi + (edge i + edge (i + 1)) / 2 - edge j) := by ring
    have h₂ : s * (Real.pi - ((edge j + edge (j + 1)) / 2 - (edge i + edge (i + 1)) / 2)) -
        s * ((edge (j + 1) - edge j) / 2) =
      s * (Real.pi + (edge i + edge (i + 1)) / 2 - edge (j + 1)) := by ring
    rw [h₁,h₂]
  have hSelf : f i = 0 := by simp [f,cellEntry]
  let k := n - (i.val + 1)
  have hk : i.val + 1 + k = n := Nat.add_sub_of_le i.isLt
  have hsumL : (∑ j ∈ Finset.range i.val, f j) = (l i.val - l 0) / 2 := by
    rw [← Finset.sum_range_sub l, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j hj => hL j (Finset.mem_range.mp hj))
  have hsumR : (∑ j ∈ Finset.range k, f (i.val + 1 + j)) = (r (i.val + 1) - r n) / 2 := by
    let g (j : ℕ) := r (i.val + 1 + j)
    have h := Finset.sum_range_sub' g k
    dsimp only [g] at h
    rw [add_zero,hk] at h
    rw [← h, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j hj => by
      have hj' := Finset.mem_range.mp hj
      have hjn : i.val + 1 + j < n := by omega
      rw [hR _ (by omega) hjn]
      simp only [Nat.add_assoc])
  change (∑ j : Fin n, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f]
  conv_lhs => rw [← hk, Finset.sum_range_add]
  rw [Finset.sum_range_succ, hSelf, add_zero, hsumL, hsumR]
  have hA : l i.val = Real.sinh (s * (Real.pi - halfWidth edge i)) := by
    dsimp only [l,c,center,halfWidth]
    congr 1
    ring
  have hB : r (i.val + 1) = Real.sinh (s * (Real.pi - halfWidth edge i)) := by
    dsimp only [r,c,center,halfWidth]
    congr 1
    ring
  have hC : r n = -l 0 := by
    dsimp only [r,l]
    rw [hN,h0,add_zero, show s * (Real.pi + c - 2 * Real.pi) = -(s * (Real.pi - c)) by ring, Real.sinh_neg]
  rw [hA,hB,hC]
  ring

theorem cellEnergy_frequency_square {n : ℕ} {edge : ℕ → ℝ}
    (he : StrictMonoOn edge (Icc (0 : ℕ) n)) (h0 : edge 0 = 0) (hN : edge n = 2 * Real.pi)
    (v : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    let h (i : Fin n) := Real.sinh (s * halfWidth edge i)
    let c (i : Fin n) := v i / h i
    (∑ i : Fin n, v i ^ 2 * (Real.sinh (s * (Real.pi - halfWidth edge i)) / h i)) -
      (∑ i : Fin n, ∑ j : Fin n, v i * v j * cellEntry s edge i j) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (c i - c j) ^ 2 * (h i * h j * cellEntry s edge i j) := by
  dsimp only
  let h (i : Fin n) := Real.sinh (s * halfWidth edge i)
  let c (i : Fin n) := v i / h i
  let F (i j : Fin n) := h i * h j * cellEntry s edge i j
  let S (i : Fin n) := Real.sinh (s * (Real.pi - halfWidth edge i))
  have hh (i : Fin n) : 0 < h i := Real.sinh_pos_iff.mpr (mul_pos hs (NativeCells.halfWidth_pos he i))
  have hc (i : Fin n) : c i * h i = v i := div_mul_cancel₀ _ (hh i).ne'
  have hSym (i j : Fin n) : F i j = F j i := by
    unfold F
    rw [mul_comm (h i)]
    congr 1
    by_cases e : i = j
    · subst j
      rfl
    · have e' : i.val ≠ j.val := fun e' => e (Fin.ext e')
      simp only [cellEntry,e',e'.symm,if_false,abs_sub_comm]
  have hRow (i : Fin n) : (∑ j : Fin n, F i j) = h i * S i := by
    unfold S
    rw [← cellEntry_row he h0 hN s i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold F h
    ring
  have hDiag : (∑ i : Fin n, ∑ j : Fin n, c i ^ 2 * F i j) =
      ∑ i : Fin n, v i ^ 2 * (S i / h i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,hRow]
    change (v i / h i) ^ 2 * (h i * S i) = _
    field_simp [(hh i).ne']
  have hSwap : (∑ i : Fin n, ∑ j : Fin n, c j ^ 2 * F i j) =
      ∑ i : Fin n, ∑ j : Fin n, c i ^ 2 * F i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym j i]
  have hCross : (∑ i : Fin n, ∑ j : Fin n, c i * c j * F i j) =
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * cellEntry s edge i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← hc i,← hc j]
    unfold F
    ring
  change (∑ i : Fin n, v i ^ 2 * (S i / h i)) -
    (∑ i : Fin n, ∑ j : Fin n, v i * v j * cellEntry s edge i j) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 * F i j
  simp_rw [show ∀ i j : Fin n, (c i - c j) ^ 2 * F i j =
      c i ^ 2 * F i j + c j ^ 2 * F i j - 2 * (c i * c j * F i j) from fun i j => by ring,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hDouble : (∑ i : Fin n, ∑ j : Fin n, 2 * (c i * c j * F i j)) =
      2 * (∑ i : Fin n, ∑ j : Fin n, v i * v j * cellEntry s edge i j) := by
    simp_rw [← Finset.mul_sum]
    rw [hCross]
  rw [hDouble,hSwap,hDiag]
  ring

theorem cellEnergy_frequency_le {n : ℕ} {edge : ℕ → ℝ}
    (he : StrictMonoOn edge (Icc (0 : ℕ) n)) (h0 : edge 0 = 0) (hN : edge n = 2 * Real.pi)
    (v : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    (∑ i : Fin n, ∑ j : Fin n, v i * v j * cellEntry s edge i j) ≤
      ∑ i : Fin n, v i ^ 2 * (Real.sinh (s * (Real.pi - halfWidth edge i)) / Real.sinh (s * halfWidth edge i)) := by
  have hId:=cellEnergy_frequency_square he h0 hN v hs
  have hNonneg : 0≤(1/2:ℝ)*∑ i : Fin n,∑ j : Fin n,
      (v i/Real.sinh (s*halfWidth edge i)-v j/Real.sinh (s*halfWidth edge j))^2*
        (Real.sinh (s*halfWidth edge i)*Real.sinh (s*halfWidth edge j)*cellEntry s edge i j) := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (sq_nonneg _)
    exact mul_nonneg (mul_nonneg
      (Real.sinh_pos_iff.mpr (mul_pos hs (halfWidth_pos he i))).le
      (Real.sinh_pos_iff.mpr (mul_pos hs (halfWidth_pos he j))).le) (cellEntry_nonneg _ _ _ _)
  dsimp only at hId
  linarith only [hId,hNonneg]

end ACS12.NativeCells

end NativeCellRow

section NativeCellAnalytic

namespace ACS12.NativeCells

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaMeasure (gammaDensity gammaDensity_pos gammaDensity_cosh_moment)

private def extendWidth {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then w ⟨i,h⟩ else 0

noncomputable def massCells {n : ℕ} (w : Fin n → ℝ) (j : ℕ) : ℝ :=
  2 * Real.pi * ∑ i ∈ Finset.range j, extendWidth w i

@[simp] theorem massCells_zero {n : ℕ} (w : Fin n → ℝ) : massCells w 0 = 0 := by simp [massCells]

theorem massCells_end {n : ℕ} {w : Fin n → ℝ} (hw : (∑ i, w i) = 1) :
    massCells w n = 2 * Real.pi := by
  unfold massCells
  rw [← Fin.sum_univ_eq_sum_range, show (∑ i : Fin n, extendWidth w i.val) = ∑ i : Fin n, w i by
    apply Finset.sum_congr rfl
    intro i _
    simp only [extendWidth, dif_pos i.isLt], hw, mul_one]

private theorem massCells_step {n : ℕ} {w : Fin n → ℝ} (i : Fin n) :
    massCells w (i.val + 1) = massCells w i.val + 2 * Real.pi * w i := by
  unfold massCells
  rw [Finset.sum_range_succ, extendWidth, dif_pos i.isLt, mul_add]

theorem massCells_strictMonoOn {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    StrictMonoOn (massCells w) (Icc (0 : ℕ) n) := by
  apply (strictMonoOn_Iic_of_lt_succ (n := n) (ψ := massCells w) ?_).mono
    Set.Icc_subset_Iic_self
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  change massCells w i.val < massCells w (i.val + 1)
  rw [massCells_step i]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hw i))

theorem massCells_halfWidth {n : ℕ} {w : Fin n → ℝ} (i : Fin n) :
    halfWidth (massCells w) i = Real.pi * w i := by
  unfold halfWidth
  rw [massCells_step i]
  ring

theorem center_mem {n : ℕ} {edge : ℕ → ℝ} (he : StrictMonoOn edge (Icc (0 : ℕ) n))
    (h0 : edge 0 = 0) (hN : edge n = 2 * Real.pi) (i : Fin n) :
    center edge i ∈ Ioo 0 (2 * Real.pi) := by
  have hi : i.val ∈ Icc (0 : ℕ) n := ⟨Nat.zero_le _,i.isLt.le⟩
  have hj : i.val + 1 ∈ Icc (0 : ℕ) n := ⟨Nat.zero_le _,i.isLt⟩
  have hL := he.monotoneOn (show (0 : ℕ) ∈ Icc 0 n from ⟨le_rfl,Nat.zero_le _⟩) hi (Nat.zero_le _)
  have hU := he.monotoneOn hj (show n ∈ Icc (0 : ℕ) n from ⟨Nat.zero_le _,le_rfl⟩) i.isLt
  have hI := he hi hj (Nat.lt_succ_self _)
  rw [h0] at hL
  rw [hN] at hU
  unfold center
  exact ⟨by linarith only [hL,hI], by linarith only [hU,hI]⟩

noncomputable def rowAtFrequency (w s : ℝ) : ℝ :=
  Real.sinh (s * (Real.pi - Real.pi * w)) / Real.sinh (s * (Real.pi * w))

noncomputable def analyticRow (p N : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, 2 * gammaDensity p s * rowAtFrequency N⁻¹ s

private theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let f (t : ℝ) := t * Real.cosh t - Real.sinh t
  have hD (t : ℝ) : HasDerivAt f (t * Real.sinh t) t := by
    refine (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv ?_
    simp only [id_eq, one_mul, add_sub_cancel_left]
  have hM : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hD t).continuousAt.continuousWithinAt
    · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := show t ∈ Ici (0 : ℝ) from interior_subset ht
      rw [(hD t).deriv]
      exact mul_nonneg ht' (Real.sinh_nonneg_iff.mpr ht')
  have h := hM (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  have h0 : f 0 = 0 := by simp [f]
  exact sub_nonneg.mp (h0 ▸ h)

private theorem rowAtFrequency_bounds {w s : ℝ} (hw : 0 < w) (hw₁ : w < 1) (hs : 0 < s) :
    0 < rowAtFrequency w s ∧ rowAtFrequency w s ≤
      ((1 - w) / w) * Real.cosh (s * (Real.pi - Real.pi * w)) := by
  let a := s * (Real.pi * w)
  let b := s * (Real.pi - Real.pi * w)
  have ha : 0 < a := mul_pos hs (mul_pos Real.pi_pos hw)
  have hb : 0 < b := mul_pos hs (sub_pos.mpr (mul_lt_of_lt_one_right Real.pi_pos hw₁))
  have hA : a ≤ Real.sinh a := (Real.self_lt_sinh_iff.mpr ha).le
  have hB := sinh_le_mul_cosh hb.le
  have hS := Real.sinh_pos_iff.mpr ha
  refine ⟨div_pos (Real.sinh_pos_iff.mpr hb) hS, ?_⟩
  change Real.sinh b / Real.sinh a ≤ ((1 - w) / w) * Real.cosh b
  calc
    _ ≤ (b * Real.cosh b) / a :=
      div_le_div_of_nonneg_left (Real.sinh_pos_iff.mpr hb).le ha hA |>.trans
        (div_le_div_of_nonneg_right hB ha.le)
    _ = _ := by
      dsimp only [a,b]
      field_simp [hs.ne',hw.ne',Real.pi_pos.ne']

theorem gammaCosh_integrable {p y : ℝ} (hp : 0 < p) (hy : |y| < Real.pi) :
    IntegrableOn (fun s => 2 * gammaDensity p s * Real.cosh (s * y)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gammaDensity_cosh_moment hp hy]
  exact (Real.rpow_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_lt.mp hy).1],
    by linarith only [(abs_lt.mp hy).2]⟩) _).ne'

theorem analyticRow_integrable {p N : ℝ} (hp : 0 < p) (hN : 1 < N) :
    IntegrableOn (fun s => 2 * gammaDensity p s * rowAtFrequency N⁻¹ s) (Ioi 0) := by
  let w := N⁻¹
  have hw : 0 < w := inv_pos.mpr (zero_lt_one.trans hN)
  have hw₁ : w < 1 := inv_lt_one_of_one_lt₀ hN
  have hy₀ : 0 ≤ Real.pi - Real.pi * w := sub_nonneg.mpr (mul_le_of_le_one_right Real.pi_pos.le hw₁.le)
  have hy : |Real.pi - Real.pi * w| < Real.pi := by
    rw [abs_of_nonneg hy₀]
    linarith only [mul_pos Real.pi_pos hw]
  have hC := (gammaCosh_integrable hp hy).const_mul ((1 - w) / w)
  have hM : Measurable (fun s => 2 * gammaDensity p s * rowAtFrequency w s) := by
    exact (measurable_const.mul (GammaMeasure.continuous_gammaDensity hp).measurable).mul
      (by unfold rowAtFrequency; fun_prop)
  apply hC.mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  obtain ⟨hP,hB⟩ := rowAtFrequency_bounds hw hw₁ hs₀
  have hG := mul_pos (by norm_num : (0 : ℝ) < 2) (gammaDensity_pos hp s)
  rw [Real.norm_of_nonneg (mul_nonneg hG.le hP.le)]
  have h := mul_le_mul_of_nonneg_left hB hG.le
  change 2 * gammaDensity p s * rowAtFrequency w s ≤
    ((1 - w) / w) * (2 * gammaDensity p s * Real.cosh (s * (Real.pi - Real.pi * w)))
  nlinarith only [h]

theorem analyticRow_pos {p N : ℝ} (hp : 0 < p) (hN : 1 < N) : 0 < analyticRow p N := by
  have hw : 0 < N⁻¹ := inv_pos.mpr (zero_lt_one.trans hN)
  have hw₁ : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN
  letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
  have h := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ))) (integrable_zero ℝ ℝ _)
    (analyticRow_integrable hp hN) ?_
  · simpa only [analyticRow, Pi.zero_apply, integral_zero] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_pos (mul_pos (by norm_num) (gammaDensity_pos hp s)) (rowAtFrequency_bounds hw hw₁ hs).1

end ACS12.NativeCells

end NativeCellAnalytic

section NativeBoseRow

namespace ACS12.NativeCells

open MeasureTheory Set Filter
open GammaMeasure (gammaDensity)

noncomputable def boseRow (p N : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0,
    2 * gammaDensity p s * (2 * Real.sinh (Real.pi * s) / (Real.exp (2 * Real.pi * s / N) - 1))

theorem boseRow_frequency_eq {N s : ℝ} (hN : 0 < N) (hs : 0 < s) :
    2 * Real.sinh (Real.pi * s) / (Real.exp (2 * Real.pi * s / N) - 1) =
      rowAtFrequency N⁻¹ s + Real.exp (-(Real.pi * s)) := by
  let a := Real.pi * s
  let b := a / N
  have ha : 0 < a := mul_pos Real.pi_pos hs
  have hb : 0 < b := div_pos ha hN
  have hA : s * (Real.pi - Real.pi * N⁻¹) = a - b := by dsimp only [a,b,div_eq_mul_inv]; ring
  have hB : s * (Real.pi * N⁻¹) = b := by dsimp only [a,b,div_eq_mul_inv]; ring
  have hC : 2 * Real.pi * s / N = b + b := by dsimp only [b,a]; ring
  unfold rowAtFrequency
  rw [hA,hB,hC,Real.exp_add]
  change 2 * Real.sinh a / (Real.exp b * Real.exp b - 1) =
    Real.sinh (a - b) / Real.sinh b + Real.exp (-a)
  rw [Real.sinh_eq, Real.sinh_eq,Real.sinh_eq, Real.exp_sub,
    show -(a - b) = b - a by ring,Real.exp_sub]
  simp only [Real.exp_neg]
  have hExp : Real.exp b ≠ 0 := Real.exp_ne_zero _
  have hEa : Real.exp a ≠ 0 := Real.exp_ne_zero _
  have hDen : Real.exp b * Real.exp b - 1 ≠ 0 := by
    rw [← Real.exp_add]
    exact sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (add_pos hb hb)))
  have hDen' : Real.exp b - (Real.exp b)⁻¹ ≠ 0 := by
    have h := Real.sinh_pos_iff.mpr hb
    rw [Real.sinh_eq,Real.exp_neg] at h
    exact ne_of_gt (by linarith only [h])
  have hDen₂ : Real.exp b ^ 2 - 1 ≠ 0 := by simpa only [pow_two] using hDen
  have hFact : Real.exp b - (Real.exp b)⁻¹ = (Real.exp b ^ 2 - 1) / Real.exp b := by
    field_simp [hExp]
  rw [← pow_two,hFact]
  field_simp [hExp,hEa,hDen₂]
  ring

private theorem selfRow_integrable {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun s => 2 * gammaDensity p s * Real.exp (-(Real.pi * s))) (Ioi 0) := by
  have h := gammaCosh_integrable hp (y := 0) (by simpa only [abs_zero] using Real.pi_pos)
  simp only [mul_zero,Real.cosh_zero,mul_one] at h
  have hM : AEStronglyMeasurable (fun s => 2 * gammaDensity p s * Real.exp (-(Real.pi * s)))
      (volume.restrict (Ioi 0)) := (((GammaMeasure.continuous_gammaDensity hp).const_mul 2).mul
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (-(Real.pi * s))))).aestronglyMeasurable
  apply h.mono' hM
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  have hρ : 0 ≤ 2 * gammaDensity p s := mul_nonneg (by norm_num) (GammaMeasure.gammaDensity_pos hp s).le
  rw [Real.norm_of_nonneg (mul_nonneg hρ (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hρ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hs₀.le)))

theorem boseRow_sub_self {p N : ℝ} (hp : 0 < p) (hN : 1 < N) :
    boseRow p N - boseRow p 1 = analyticRow p N := by
  have hI := analyticRow_integrable hp hN
  have hSelf := selfRow_integrable hp
  have hOne : boseRow p 1 =
      ∫ s : ℝ in Ioi 0, 2 * gammaDensity p s * Real.exp (-(Real.pi * s)) := by
    unfold boseRow
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [boseRow_frequency_eq zero_lt_one hs]
    simp [rowAtFrequency]
  rw [hOne]
  have hE : boseRow p N = analyticRow p N + ∫ s : ℝ in Ioi 0, 2 * gammaDensity p s * Real.exp (-(Real.pi * s)) := by
    unfold boseRow analyticRow
    rw [← integral_add hI hSelf]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [boseRow_frequency_eq (zero_lt_one.trans hN) hs,mul_add]
  rw [hE,add_sub_cancel_right]

end ACS12.NativeCells

end NativeBoseRow

section PressureMoments

namespace ACS12.Pressure

open Set

noncomputable def massTotal {n : ℕ} (m : Fin n → ℝ) : ℝ := ∑ i, m i

noncomputable def massWeight {n : ℕ} (m : Fin n → ℝ) (i : Fin n) : ℝ := m i / massTotal m

noncomputable def massGeometricMean {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  Real.exp (∑ i, massWeight m i * Real.log (m i))

noncomputable def centeredLogMass {n : ℕ} (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (massGeometricMean m / m i)

noncomputable def centeredMoment {n : ℕ} (m : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∑ i, massWeight m i * Real.exp (c * centeredLogMass m i)

theorem massTotal_pos {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    0 < massTotal m := by
  exact Finset.sum_pos (fun i _ => hm i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem massWeight_sum_one {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    (∑ i, massWeight m i) = 1 := by
  unfold massWeight
  rw [← Finset.sum_div, ← massTotal, div_self (massTotal_pos hn hm).ne']

theorem centeredLogMass_mean_zero {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    (∑ i, massWeight m i * centeredLogMass m i) = 0 := by
  have hg : 0 < massGeometricMean m := Real.exp_pos _
  simp_rw [centeredLogMass, Real.log_div hg.ne' (hm _).ne', mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, massWeight_sum_one hn hm, one_mul, massGeometricMean,
    Real.log_exp, sub_self]

theorem centeredMoment_ge_one {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (c : ℝ) :
    1 ≤ centeredMoment m c := by
  unfold centeredMoment
  have h : (∑ i, massWeight m i * (c * centeredLogMass m i + 1)) ≤
      ∑ i, massWeight m i * Real.exp (c * centeredLogMass m i) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (div_nonneg (hm i).le (massTotal_pos hn hm).le))
  simp only [mul_add, mul_one] at h
  rw [Finset.sum_add_distrib, massWeight_sum_one hn hm] at h
  have hX : (∑ i, massWeight m i * (c * centeredLogMass m i)) = 0 := by
    calc
      _ = c * ∑ i, massWeight m i * centeredLogMass m i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [centeredLogMass_mean_zero hn hm, mul_zero]
  simpa only [hX, zero_add] using h

theorem centeredMoment_mass_power {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (c : ℝ) :
    centeredMoment m c = massGeometricMean m ^ c / massTotal m * ∑ i, m i ^ (1 - c) := by
  have hg : 0 < massGeometricMean m := Real.exp_pos _
  unfold centeredMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hE : Real.exp (c * centeredLogMass m i) = (massGeometricMean m / m i) ^ c := by
    rw [centeredLogMass, Real.rpow_def_of_pos (div_pos hg (hm i)), mul_comm]
  rw [hE, Real.div_rpow hg.le (hm i).le, Real.rpow_sub (hm i) 1, Real.rpow_one]
  unfold massWeight
  field_simp [(massTotal_pos hn hm).ne', (Real.rpow_pos_of_pos (hm i) c).ne']

end ACS12.Pressure

end PressureMoments

section JointMomentScaling

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity signedDensity)

theorem pureIntegral_integrable_scale {p t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => lineDensity p s * f s) (Ioi 0)) :
    IntegrableOn (fun s => lineDensity p s * f (t * s)) (Ioi 0) := by
  let g (s : ℝ) := lineDensity p s * f s
  have h := (integrableOn_Ioi_comp_mul_left_iff g 0 ht).mpr (by simpa only [mul_zero] using hf)
  apply (h.const_mul (t ^ (-(p - 1)))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  have hD : lineDensity p (t * s) = t ^ (p - 1) * lineDensity p s := by
    unfold lineDensity
    rw [Real.mul_rpow ht.le hs₀.le]
    ring
  have hP : t ^ (-(p - 1)) * t ^ (p - 1) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  change t ^ (-(p - 1)) * (lineDensity p (t * s) * f (t * s)) = _
  rw [hD, ← mul_assoc, ← mul_assoc, hP, one_mul]

end ACS12.GammaMeasure

end JointMomentScaling

section PressureCothConvex

namespace ACS12.Pressure

open Set CenteredCircle.AllN

noncomputable def rowBoseBeta (x : ℝ) : ℝ := 1 / (Real.exp x - 1)

theorem rowBoseBeta_eq_decay {x : ℝ} (hx : 0 < x) :
    rowBoseBeta x = Real.exp (-x) / (1 - Real.exp (-x)) := by
  have h := BoseShape.expTail_eq_decay hx
  unfold expTailFactor at h
  unfold rowBoseBeta
  apply (mul_right_inj' hx.ne').mp
  simpa only [← mul_div_assoc,mul_one] using h

private theorem rowBoseBeta_add_half_eq {x : ℝ} (hx : 0 < x) :
    rowBoseBeta x + 1 / 2 = Real.cosh (x / 2) / (2 * Real.sinh (x / 2)) := by
  have hx' : 0 < x / 2 := half_pos hx
  let E := Real.exp (x / 2)
  have hE : 0 < E := Real.exp_pos _
  have hE' : E ^ 2 - 1 ≠ 0 := by
    have h : 1 < E := Real.one_lt_exp_iff.mpr hx'
    nlinarith only [h,sq_nonneg (E - 1)]
  have hS : E - E⁻¹ ≠ 0 := by
    have h : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.mpr hx'
    rw [Real.sinh_eq,Real.exp_neg] at h
    exact ne_of_gt (by linarith only [h])
  have hX : Real.exp x = E ^ 2 := by
    unfold E
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [rowBoseBeta,hX,Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
  change 1 / (E ^ 2 - 1) + 1 / 2 = ((E + E⁻¹) / 2) / (2 * ((E - E⁻¹) / 2))
  field_simp [hE.ne',hE',hS]
  ring

private theorem sinh_sub_self_cosh_nonpos {x : ℝ} (hx : 0 < x) :
    Real.sinh x - x * Real.cosh x ≤ 0 := by
  let f (x : ℝ) := x * Real.cosh x - Real.sinh x
  have hD (x : ℝ) : HasDerivAt f (x * Real.sinh x) x := by
    refine (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv ?_
    simp only [id_eq,one_mul,add_sub_cancel_left]
  have h := BoseShape.positive_of_derivative (by simp [f]) hD
    (fun x hx => mul_pos hx (Real.sinh_pos_iff.mpr hx)) hx
  dsimp only [f] at h
  linarith only [h]

private theorem self_div_sinh_anti : AntitoneOn (fun x : ℝ => x / Real.sinh x) (Ioi 0) := by
  have hD (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x => x / Real.sinh x) ((Real.sinh x - x * Real.cosh x) / Real.sinh x ^ 2) x := by
    refine ((hasDerivAt_id x).div (Real.hasDerivAt_sinh x)
      (Real.sinh_pos_iff.mpr hx).ne').congr_deriv ?_
    simp only [id_eq,one_mul]
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx₀ : 0 < x := interior_subset hx
    rw [(hD x hx₀).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sinh_sub_self_cosh_nonpos hx₀) (sq_nonneg _)

private noncomputable def cothLog (p s v : ℝ) : ℝ :=
  -p * v + Real.log (Real.cosh (s * Real.exp (-v) / 2)) -
    Real.log (Real.sinh (s * Real.exp (-v) / 2))

private theorem cothLog_deriv {p s : ℝ} (hs : 0 < s) (v : ℝ) :
    HasDerivAt (cothLog p s) (-p + (s * Real.exp (-v)) / Real.sinh (s * Real.exp (-v))) v := by
  let z := s * Real.exp (-v) / 2
  have hz : 0 < z := by dsimp only [z]; positivity
  have hZ : HasDerivAt (fun v => s * Real.exp (-v) / 2) (-z) v := by
    refine ((((hasDerivAt_id v).neg.exp).const_mul s).div_const 2).congr_deriv ?_
    simp only [Pi.neg_apply,id_eq,z]
    ring
  have hC := hZ.cosh.log (Real.cosh_pos z).ne'
  have hS := hZ.sinh.log (Real.sinh_pos_iff.mpr hz).ne'
  refine ((((hasDerivAt_id v).const_mul (-p)).add hC).sub hS).congr_deriv ?_
  symm
  change -p + s * Real.exp (-v) / Real.sinh (s * Real.exp (-v)) =
    -p * 1 + Real.sinh z * -z / Real.cosh z - Real.cosh z * -z / Real.sinh z
  have hT : s * Real.exp (-v) = z + z := by dsimp only [z]; ring
  have hDen : Real.sinh z * Real.cosh z + Real.cosh z * Real.sinh z ≠ 0 :=
    (add_pos (mul_pos (Real.sinh_pos_iff.mpr hz) (Real.cosh_pos z))
      (mul_pos (Real.cosh_pos z) (Real.sinh_pos_iff.mpr hz))).ne'
  have hM : s * Real.exp (-v) / Real.sinh (s * Real.exp (-v)) = z / (Real.sinh z * Real.cosh z) := by
    rw [hT,Real.sinh_add]
    field_simp [(Real.cosh_pos z).ne',(Real.sinh_pos_iff.mpr hz).ne',hDen]
  rw [hM]
  field_simp [(Real.cosh_pos z).ne',(Real.sinh_pos_iff.mpr hz).ne']
  linear_combination -z * (Real.cosh_sq_sub_sinh_sq z)

noncomputable def calibratedBose (p s v : ℝ) : ℝ :=
  Real.exp (-p * v) * (rowBoseBeta (s * Real.exp (-v)) + 1 / 2)

private theorem calibratedBose_eq {p s v : ℝ} (hs : 0 < s) :
    calibratedBose p s v = (1 / 2) * Real.exp (cothLog p s v) := by
  have hT := mul_pos hs (Real.exp_pos (-v))
  have hS : 0 < Real.sinh (s * Real.exp (-v) / 2) := Real.sinh_pos_iff.mpr (by positivity)
  unfold calibratedBose cothLog
  rw [rowBoseBeta_add_half_eq hT,Real.exp_sub,Real.exp_add,
    Real.exp_log (Real.cosh_pos _),Real.exp_log hS]
  ring

private theorem cothLog_strictAnti {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) :
    StrictAnti (cothLog p s) := by
  apply strictAnti_of_deriv_neg
  intro v
  rw [(cothLog_deriv hs v).deriv]
  have hX := mul_pos hs (Real.exp_pos (-v))
  have h := (div_lt_one (Real.sinh_pos_iff.mpr hX)).mpr (Real.self_lt_sinh_iff.mpr hX)
  linarith only [hp,h]

theorem calibratedBose_strictConvex {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) :
    StrictConvexOn ℝ univ (calibratedBose p s) := by
  have hD (v : ℝ) := cothLog_deriv (p := p) hs v
  have hLog : ConvexOn ℝ univ (cothLog p s) := by
    apply MonotoneOn.convexOn_of_deriv convex_univ
    · exact fun v _ => (hD v).continuousAt.continuousWithinAt
    · exact fun v _ => (hD v).differentiableAt.differentiableWithinAt
    · intro x hx y hy h
      rw [(hD x).deriv,(hD y).deriv]
      have hE := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) hs.le
      exact add_le_add_right (self_div_sinh_anti (mul_pos hs (Real.exp_pos _))
        (mul_pos hs (Real.exp_pos _)) hE) _
  refine ⟨convex_univ,?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul,calibratedBose_eq hs]
  have hA := hLog.2 hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hA
  have hB := strictConvexOn_exp.2 (mem_univ (cothLog p s x)) (mem_univ (cothLog p s y))
    ((cothLog_strictAnti hp hs).injective.ne hxy) ha hb hab
  simp only [smul_eq_mul] at hB
  have h := (Real.exp_le_exp.mpr hA).trans_lt hB
  linarith only [h]

theorem calibratedBose_strictAnti {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) :
    StrictAnti (calibratedBose p s) := by
  intro x y h
  rw [calibratedBose_eq hs,calibratedBose_eq hs]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (cothLog_strictAnti hp hs h)) (by norm_num)

end ACS12.Pressure

end PressureCothConvex

section PressureActualRow

namespace ACS12.Pressure

open Set Filter MeasureTheory CenteredCircle.AllN
open GammaDeficit (lineDensity signedDensity)
open GammaMeasure (continuous_imageDensity imageDensity_eq_spectral imageDensity_pos
  imageSelf imageSelf_eq_tail imageTail_integral signedDensity_pos signedDensity_total
  pureIntegral_integrable_scale pureIntegral_scale powerTail boseMoment_integrable boseMoment_integral)
open NativeCells (boseRow analyticRow boseRow_sub_self)

noncomputable def pressureLogCountRow (p v : ℝ) : ℝ :=
  Real.exp (-p * v) * analyticRow p (Real.exp v)

theorem canonical_boseRow_eq {p N : ℝ} (_hp : 0 < p) (_hN : 0 < N) :
    boseRow p N = (2 / Real.pi ^ p) *
      ∫ s : ℝ in Ioi 0, GammaMeasure.imageDensity p 1 s * rowBoseBeta (s / N) := by
  let c := 2 * Real.pi
  let G (s : ℝ) := GammaMeasure.imageDensity p 1 s * rowBoseBeta (s / N)
  have hc : 0 < c := mul_pos (by norm_num) Real.pi_pos
  have hI := integral_comp_mul_right_Ioi G 0 hc
  rw [zero_mul,smul_eq_mul] at hI
  have hGI : (∫ s : ℝ in Ioi 0, G s) = c * ∫ s : ℝ in Ioi 0, G (s * c) := by
    rw [hI,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have hB : boseRow p N = ∫ s : ℝ in Ioi 0, (2 / Real.pi ^ p) * (c * G (s * c)) := by
    unfold boseRow
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hS : 0 < s := hs
    have hArg : (1 : ℝ) * (s * c) / (2 * Real.pi) = s := by
      unfold c
      rw [one_mul,mul_div_cancel_right₀ _ hc.ne']
    have hArg' : 1 * (s * c) / 2 = Real.pi * s := by dsimp only [c]; ring
    have hX : s * c / N = 2 * Real.pi * s / N := by dsimp only [c]; ring
    dsimp only [G]
    rw [imageDensity_eq_spectral p zero_lt_one,hArg,hArg',div_one,hX,
      Real.rpow_sub_one Real.pi_ne_zero,rowBoseBeta]
    field_simp [(Real.rpow_pos_of_pos Real.pi_pos p).ne',Real.pi_ne_zero]
    dsimp only [c]
    ring
  change boseRow p N = (2 / Real.pi ^ p) * ∫ s : ℝ in Ioi 0, G s
  rw [hB,integral_const_mul,integral_const_mul,← hGI]

private theorem pureBose_integral {p N : ℝ} (hp : 1 < p) (hN : 0 < N) :
    let f (s : ℝ) := lineDensity p s * rowBoseBeta (s / N)
    IntegrableOn f (Ioi 0) ∧ (∫ s : ℝ in Ioi 0, f s) = N ^ p * powerTail p 1 := by
  let Γ := Real.Gamma p
  let f (s : ℝ) := lineDensity p s * rowBoseBeta s
  let G (s : ℝ) := s ^ (p - 1) * (Real.exp (-s * 1) / (1 - Real.exp (-s)))
  have hp₀ := zero_lt_one.trans hp
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos hp₀
  have hGI : IntegrableOn G (Ioi 0) := by
    simpa only [G,Nat.cast_one] using boseMoment_integrable (sub_pos.mpr hp) (m := 1) (by decide)
  have hGE : (∫ s : ℝ in Ioi 0, G s) = Γ * powerTail p 1 := by
    simpa only [G,Γ,Nat.cast_one,sub_add_cancel] using
      boseMoment_integral (sub_pos.mpr hp) (m := 1) (by decide)
  have hF (s : ℝ) (hs : 0 < s) : f s = Γ⁻¹ * G s := by
    unfold f G lineDensity Γ
    rw [rowBoseBeta_eq_decay hs,mul_one,div_eq_mul_inv]
    ring
  have hI : IntegrableOn f (Ioi 0) := by
    apply (hGI.const_mul Γ⁻¹).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hF s hs).symm
  have hE : (∫ s : ℝ in Ioi 0, f s) = powerTail p 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hF s (mem_Ioi.mp hs)),integral_const_mul,hGE,
      ← mul_assoc,inv_mul_cancel₀ hΓ.ne',one_mul]
  have hN' := inv_pos.mpr hN
  have hJ := pureIntegral_integrable_scale (f := rowBoseBeta) hN' hI
  have hJE := pureIntegral_scale (p := p) hN' rowBoseBeta
  rw [show (N⁻¹) ^ (-p) = N ^ p by rw [Real.inv_rpow hN.le,Real.rpow_neg hN.le,inv_inv]] at hJE
  change _ = N ^ p * (∫ s : ℝ in Ioi 0, f s) at hJE
  rw [hE] at hJE
  simpa only [div_eq_mul_inv,mul_comm _ N⁻¹] using And.intro hJ hJE

private theorem canonicalBose_parts {p N : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hN : 0 < N) :
    let T (s : ℝ) := rowBoseBeta (s / N)
    IntegrableOn (fun s => GammaMeasure.imageDensity p 1 s * T s) (Ioi 0) ∧
      IntegrableOn (fun s => signedDensity p 1 s * T s) (Ioi 0) := by
  let T (s : ℝ) := rowBoseBeta (s / N)
  let w := GammaMeasure.imageDensity p 1
  let e := signedDensity p 1
  let ρ := lineDensity p
  have hρ : IntegrableOn (fun s => ρ s * T s) (Ioi 0) := (pureBose_integral hp hN).1
  have hp₀ := zero_lt_one.trans hp
  have hMT : Measurable T := by unfold T rowBoseBeta; fun_prop
  have hMw : Measurable w := (continuous_imageDensity hp₀ zero_lt_one).measurable
  have hMρ : Measurable ρ := by unfold ρ lineDensity; fun_prop
  have hP (s : ℝ) (hs : 0 < s) : 0 ≤ T s := div_nonneg zero_le_one (expTail_den_pos (div_pos hs hN)).le
  have hA (s : ℝ) (hs : 0 < s) : 0 ≤ w s ∧ 0 ≤ e s ∧ w s ≤ ρ s ∧ e s ≤ ρ s := by
    have hw := (imageDensity_pos hp₀ zero_lt_one hs).le
    have he := (signedDensity_pos hp.le hp₂ zero_lt_one hs).le
    have hE : e s = ρ s - w s := rfl
    exact ⟨hw,he,by linarith only [hE,he],by linarith only [hE,hw]⟩
  constructor
  · apply hρ.mono' (hMw.mul hMT).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨hw,_,hU,_⟩ := hA s hs
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg hw (hP s hs))]
    exact mul_le_mul_of_nonneg_right hU (hP s hs)
  · apply hρ.mono' ((hMρ.sub hMw).mul hMT).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨_,he,_,hU⟩ := hA s hs
    change ‖e s * T s‖ ≤ ρ s * T s
    rw [Real.norm_of_nonneg (mul_nonneg he (hP s hs))]
    exact mul_le_mul_of_nonneg_right hU (hP s hs)

theorem actualRow_calibrated {p v : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hv : 0 < v) :
    let G (s : ℝ) := signedDensity p 1 s * calibratedBose p s v
    IntegrableOn G (Ioi 0) ∧ pressureLogCountRow p v =
      (2 / Real.pi ^ p) * (powerTail p 1 - ∫ s : ℝ in Ioi 0, G s) := by
  let N := Real.exp v
  let T (s : ℝ) := rowBoseBeta (s / N)
  let w := GammaMeasure.imageDensity p 1
  let e := signedDensity p 1
  let G (s : ℝ) := e s * calibratedBose p s v
  have hp₀ := zero_lt_one.trans hp
  have hN : 1 < N := Real.one_lt_exp_iff.mpr hv
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hY : ∀ s : ℝ, s * Real.exp (-v) = s / N := by simp only [N,Real.exp_neg,div_eq_mul_inv,implies_true]
  obtain ⟨hW,hE⟩ := canonicalBose_parts hp hp₂ hN₀
  obtain ⟨he,heE⟩ := signedDensity_total hp.le hp₂ (L := 1) zero_lt_one
  have hG (s : ℝ) : G s = Real.exp (-p * v) * (e s * T s + (1 / 2) * e s) := by
    dsimp only [G,calibratedBose,T]
    rw [hY]
    ring
  have hA : IntegrableOn (fun s => e s * T s + (1 / 2) * e s) (Ioi 0) := hE.add (he.const_mul _)
  refine ⟨(hA.const_mul _).congr (Eventually.of_forall fun s => (hG s).symm),?_⟩
  have hSelf : boseRow p 1 = (imageSelf p 1) / Real.pi ^ p := by
    rw [canonical_boseRow_eq hp₀ zero_lt_one,imageSelf_eq_tail,imageTail_integral hp₀ zero_lt_one zero_lt_one]
    have hI : (∫ s : ℝ in Ioi 0, GammaMeasure.imageDensity p 1 s * rowBoseBeta (s / 1)) =
        ∫ s : ℝ in Ioi 0, GammaMeasure.imageTailIntegrand p 1 1 s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [div_one,rowBoseBeta_eq_decay hs]
      simp only [GammaMeasure.imageTailIntegrand,mul_one]
    rw [hI]
    ring
  have hComp : (∫ s : ℝ in Ioi 0, w s * T s) =
      N ^ p * powerTail p 1 - ∫ s : ℝ in Ioi 0, e s * T s := by
    have hEq (s : ℝ) : w s * T s + e s * T s = lineDensity p s * T s := by
      unfold e w signedDensity
      ring
    have hI := setIntegral_congr_fun (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) (fun s _ => hEq s)
    rw [integral_add hW hE] at hI
    change _ = ∫ s : ℝ in Ioi 0, lineDensity p s * rowBoseBeta (s / N) at hI
    rw [(pureBose_integral hp hN₀).2] at hI
    linarith only [hI]
  have hPow : Real.exp (-p * v) * N ^ p = 1 := by
    have hNExp : N ^ p = Real.exp (p * v) := by
      dsimp only [N]
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [hNExp,← Real.exp_add]
    simp only [neg_mul,neg_add_cancel,Real.exp_zero]
  change Real.exp (-p * v) * analyticRow p N = (2 / Real.pi ^ p) * (powerTail p 1 - ∫ s : ℝ in Ioi 0, G s)
  rw [← boseRow_sub_self hp₀ hN,canonical_boseRow_eq hp₀ hN₀,hSelf]
  change _ * ((2 / Real.pi ^ p) * (∫ s : ℝ in Ioi 0, w s * T s) - _) = _
  rw [hComp,setIntegral_congr_fun measurableSet_Ioi (fun s _ => hG s),integral_const_mul,
    integral_add hE (he.const_mul _),integral_const_mul,heE]
  linear_combination (2 / Real.pi ^ p) * powerTail p 1 * hPow

end ACS12.Pressure

end PressureActualRow

section PressurePairCalibration

namespace ACS12.Pressure

open Set
open NativeCells (analyticRow)

theorem massTotal_gt_mass {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (i : Fin n) : m i < massTotal m := by
  have hNon : (Finset.univ.erase i : Finset (Fin n)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  have h := Finset.sum_pos (s := Finset.univ.erase i) (fun j _ => hm j) hNon
  rwa [Finset.sum_erase_eq_sub (Finset.mem_univ i),sub_pos] at h

theorem massGeometricMean_lt_total {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    massGeometricMean m < massTotal m := by
  have hM := massTotal_pos (by omega) hm
  have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    (fun i _ => mul_lt_mul_of_pos_left (Real.log_lt_log (hm i) (massTotal_gt_mass hn hm i))
      (div_pos (hm i) hM))
  rw [← Finset.sum_mul] at h
  change (∑ i, massWeight m i * Real.log (m i)) < (∑ i, massWeight m i) * Real.log (massTotal m) at h
  rw [massWeight_sum_one (by omega) hm,one_mul] at h
  exact (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log hM)

end ACS12.Pressure

end PressurePairCalibration
