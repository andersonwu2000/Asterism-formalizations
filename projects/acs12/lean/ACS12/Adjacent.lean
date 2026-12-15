import ACS12.Returns
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A comparison of the two adjacent returns. -/

section ConvexRightSampling

namespace CenteredCircle.AllN

open Set Filter
open scoped BigOperators Topology

private theorem convex_right_derivative {K : ℝ → ℝ}
    (hK : ConvexOn ℝ (Ioi 0) K) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt K (derivWithin K (Ioi t) t) (Ici t) t := by
  have h := hK.hasDerivWithinAt_rightDeriv_of_mem_interior
    (show t ∈ interior (Ioi (0 : ℝ)) by simpa only [interior_Ioi, mem_Ioi] using ht)
  have he : insert t (Ioi t) = Ici t := by
    ext x
    simp only [mem_insert_iff, mem_Ioi, mem_Ici, le_iff_eq_or_lt, eq_comm]
  have hd := h.hasFDerivWithinAt.insert.hasDerivWithinAt
  rw [he] at hd
  simpa using hd

private theorem right_increment_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hD : ∀ s ∈ Ico a b, HasDerivWithinAt f (f' s) (Ici s) s)
    (hB : ∀ s ∈ Ico a b, f' s ≤ C) :
    f b ≤ f a + C * (b - a) := by
  let B (s : ℝ) := f a + C * (s - a)
  have hB' (s : ℝ) : HasDerivAt B C s := by
    exact ((((hasDerivAt_id s).sub_const a).const_mul C).const_add (f a)).congr_deriv (mul_one C)
  exact image_le_of_deriv_right_le_deriv_boundary hf hD (by simp [B])
    (fun s _ => (hB' s).continuousAt.continuousWithinAt)
    (fun s _ => (hB' s).hasDerivWithinAt) hB ⟨hab, le_rfl⟩

private theorem hasDerivWithinAt_weightedSamples {K : ℝ → ℝ}
    (hK : ConvexOn ℝ (Ioi 0) K) (t s : ℝ) {N : ℕ} (c : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j) (ht : ∀ j ∈ Finset.range N, 0 < t + c j * s) :
    HasDerivWithinAt (fun r : ℝ => r * ∑ j ∈ Finset.range N, K (t + c j * r))
      (∑ j ∈ Finset.range N, (K (t + c j * s) +
        c j * s * derivWithin K (Ioi (t + c j * s)) (t + c j * s))) (Ici s) s := by
  have h : HasDerivWithinAt (fun r : ℝ => ∑ j ∈ Finset.range N, r * K (t + c j * r))
      (∑ j ∈ Finset.range N, (K (t + c j * s) +
        c j * s * derivWithin K (Ioi (t + c j * s)) (t + c j * s))) (Ici s) s := by
    apply HasDerivWithinAt.fun_sum
    intro j hj
    have hIn : HasDerivAt (fun r : ℝ => t + c j * r) (c j) s := by
      exact (((hasDerivAt_id s).const_mul (c j)).const_add t).congr_deriv (mul_one (c j))
    have hMap : MapsTo (fun r : ℝ => t + c j * r) (Ici s) (Ici (t + c j * s)) :=
      fun r hr => add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (hc j))
    have hC := HasDerivWithinAt.comp (h := fun r : ℝ => t + c j * r) s
      (convex_right_derivative hK (ht j hj)) hIn.hasDerivWithinAt hMap
    refine ((hasDerivAt_id s).hasDerivWithinAt.mul hC).congr_deriv ?_
    simp only [id_eq, Function.comp_apply]
    ring
  simpa only [Finset.mul_sum] using h

private theorem head_right_monotone {K : ℝ → ℝ} (hK : ConvexOn ℝ (Ioi 0) K)
    (hP : ∀ t > 0, 0 ≤ K t) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    MonotoneOn (finiteSamplingHead K t N) (Ioi 0) := by
  intro a ha b hb hab
  have ha₀ : 0 < a := ha
  let f := finiteSamplingHead K t N
  let f' (s : ℝ) := ∑ j ∈ Finset.range (N + 1), (K (t + j * s) +
    (j : ℝ) * s * derivWithin K (Ioi (t + j * s)) (t + j * s))
  have hCont : ContinuousOn f (Icc a b) := by
    have hC : ContinuousOn K (Ioi (0 : ℝ)) := by
      simpa only [interior_Ioi] using hK.continuousOn_interior
    have hsum : ContinuousOn (fun s : ℝ => ∑ j ∈ Finset.range (N + 1), K (t + (j : ℝ) * s))
        (Icc a b) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact hC.comp (by fun_prop) (fun s hs =>
        add_pos_of_pos_of_nonneg ht (mul_nonneg (Nat.cast_nonneg j) (ha₀.trans_le hs.1).le))
    exact continuousOn_id.mul hsum
  have hD (s : ℝ) (hs : s ∈ Ico a b) : HasDerivWithinAt f (f' s) (Ici s) s :=
    hasDerivWithinAt_weightedSamples hK t s (fun j => (j : ℝ)) Nat.cast_nonneg
      (fun j _ => add_pos_of_pos_of_nonneg ht (mul_nonneg (Nat.cast_nonneg j) (ha₀.trans_le hs.1).le))
  have hB (s : ℝ) (hs : s ∈ Ico a b) : 0 ≤ f' s := by
    have hs₀ : 0 < s := ha₀.trans_le hs.1
    let x (j : ℕ) := t + (j : ℝ) * s
    have hx (j : ℕ) : 0 < x j := add_pos_of_pos_of_nonneg ht (mul_nonneg (Nat.cast_nonneg j) hs₀.le)
    have hStep (j : ℕ) : K (x (j + 1)) - K (x j) ≤
        s * derivWithin K (Ioi (x (j + 1))) (x (j + 1)) := by
      have hEq : x (j + 1) = x j + s := by simp [x, Nat.cast_add]; ring
      have hlt : x j < x (j + 1) := by rw [hEq]; linarith
      have hIn : x (j + 1) ∈ interior (Ioi (0 : ℝ)) := by
        simpa only [interior_Ioi, mem_Ioi] using hx (j + 1)
      have h := (hK.slope_le_leftDeriv_of_mem_interior (mem_Ioi.mpr (hx j)) hIn hlt).trans
        (hK.leftDeriv_le_rightDeriv_of_mem_interior hIn)
      rw [slope_def_field, show x (j + 1) - x j = s by rw [hEq]; ring] at h
      exact (div_le_iff₀ hs₀).mp h |>.trans_eq (mul_comm _ _)
    exact (mul_nonneg (by positivity : 0 ≤ (N : ℝ) + 1) (hP _ (hx N))).trans
      (finite_head_slope_bound (K ∘ x) (fun j => derivWithin K (Ioi (x j)) (x j)) s hStep N)
  have h := right_increment_le (f := -f) (f' := -f') hab hCont.neg
    (fun s hs => (hD s hs).neg) (fun s hs => neg_nonpos.mpr (hB s hs))
  change -f b ≤ -f a + 0 * (b - a) at h
  exact (neg_le_neg_iff.mp (by simpa only [zero_mul, add_zero] using h))

private theorem tail_right_increment {K : ℝ → ℝ} (hK : ConvexOn ℝ (Ioi 0) K)
    {t a b ε : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hab : a ≤ b) (N : ℕ)
    (hB : ∀ s ≥ a, (N : ℝ) * K (t + ((N : ℝ) + 1) * s) ≤ ε) :
    finiteSamplingTail K t N b ≤ finiteSamplingTail K t N a + ε * (b - a) := by
  let f := finiteSamplingTail K t N
  let x (s : ℝ) (j : ℕ) := t + (j : ℝ) * s
  let f' (s : ℝ) := ∑ j ∈ Finset.range N, (K (x s (j + 1)) +
    ((j : ℝ) + 1) * s * derivWithin K (Ioi (x s (j + 1))) (x s (j + 1)))
  have hx (s : ℝ) (hs : 0 < s) (j : ℕ) : 0 < x s (j + 1) :=
    add_pos_of_nonneg_of_pos ht (mul_pos (by positivity) hs)
  have hCont : ContinuousOn f (Icc a b) := by
    have hCts : ContinuousOn K (Ioi (0 : ℝ)) := by simpa only [interior_Ioi] using hK.continuousOn_interior
    have hsum : ContinuousOn (fun s : ℝ => ∑ j ∈ Finset.range N, K (t + ((j : ℝ) + 1) * s))
        (Icc a b) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      apply hCts.comp (by fun_prop)
      intro s hs
      simpa only [x, Nat.cast_add, Nat.cast_one, mem_Ioi] using hx s (ha.trans_le hs.1) j
    exact continuousOn_id.mul hsum
  have hD (s : ℝ) (hs : s ∈ Ico a b) : HasDerivWithinAt f (f' s) (Ici s) s := by
    have h := hasDerivWithinAt_weightedSamples hK t s (fun j => (j : ℝ) + 1) (fun _ => by positivity)
      (N := N) (fun j _ => by
        simpa only [x, Nat.cast_add, Nat.cast_one] using hx s (ha.trans_le hs.1) j)
    simp only [f, f', x, Nat.cast_add, Nat.cast_one]
    exact h
  apply right_increment_le hab hCont hD
  intro s hs
  have hs₀ : 0 < s := ha.trans_le hs.1
  have hStep (j : ℕ) : s * derivWithin K (Ioi (x s (j + 1))) (x s (j + 1)) ≤
      K (x s (j + 2)) - K (x s (j + 1)) := by
    have hEq : x s (j + 2) = x s (j + 1) + s := by simp [x, Nat.cast_add]; ring
    have hlt : x s (j + 1) < x s (j + 2) := by rw [hEq]; linarith
    have hIn : x s (j + 1) ∈ interior (Ioi (0 : ℝ)) := by
      simpa only [interior_Ioi, mem_Ioi] using hx s hs₀ j
    have h := hK.rightDeriv_le_slope_of_mem_interior hIn (mem_Ioi.mpr (hx s hs₀ (j + 1))) hlt
    rw [slope_def_field, show x s (j + 2) - x s (j + 1) = s by rw [hEq]; ring] at h
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hs₀).mp h)
  have hF : f' s ≤ (N : ℝ) * K (x s (N + 1)) := by
    simpa only [f', Nat.cast_add, Nat.cast_one, Function.comp_apply] using
      finite_tail_slope_bound (K ∘ x s) (fun j => derivWithin K (Ioi (x s j)) (x s j)) s hStep N
  exact hF.trans (by simpa only [x, Nat.cast_add, Nat.cast_one] using hB s hs.1)

private theorem quadratic_sampling_remainder {C t a s : ℝ} (hC : 0 ≤ C)
    (ht : 0 ≤ t) (ha : 0 < a) (has : a ≤ s) (N : ℕ) :
    (N : ℝ) * (C / (t + ((N : ℝ) + 1) * s) ^ 2) ≤
      (C / a ^ 2) / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hX : ((N : ℝ) + 1) * a ≤ t + ((N : ℝ) + 1) * s :=
    (mul_le_mul_of_nonneg_left has hN'.le).trans (le_add_of_nonneg_left ht)
  have hPos := mul_pos hN' ha
  calc
    _ ≤ (N : ℝ) * (C / (((N : ℝ) + 1) * a) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC (sq_pos_of_pos hPos)
        (pow_le_pow_left₀ hPos.le hX 2)) hN
    _ ≤ ((N : ℝ) + 1) * (C / (((N : ℝ) + 1) * a) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by field_simp

theorem convex_right_quadratureData_of_quadratic_decay {K : ℝ → ℝ} {d : ℝ}
    (hK : ConvexOn ℝ (Ioi 0) K) (hP : ∀ t > 0, 0 ≤ K t)
    (hdecay : ∀ a > 0, ∃ C ≥ 0, ∀ x ≥ a, K x ≤ C / x ^ 2) (hd : 0 < d) :
    QuadratureData K d := by
  have hSum (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : Summable (fun j : ℕ => K (t + j * s)) := by
    obtain ⟨C, hC, hB⟩ := hdecay t ht
    have hMaj := summable_of_power_decay (fun x : ℝ => C / x ^ 2) C t s 2 (by decide)
      hC ht hs (fun x hx => div_nonneg hC (sq_nonneg x)) (fun _ _ => le_rfl)
    apply hMaj.of_nonneg_of_le
    · intro j
      exact hP _ (add_pos_of_pos_of_nonneg ht (mul_nonneg (Nat.cast_nonneg j) hs.le))
    · intro j
      exact hB _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hs.le))
  have hTail (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 < a) (hab : a ≤ b) :
      samplingTail K t b ≤ samplingTail K t a := by
    obtain ⟨C, hC, hB⟩ := hdecay a ha
    have hlim (s : ℝ) (hs : 0 < s) :
        Tendsto (fun N : ℕ => finiteSamplingTail K t N s) atTop (𝓝 (samplingTail K t s)) := by
      have h := (hSum (t + s) s (add_pos_of_nonneg_of_pos ht hs) hs).hasSum.tendsto_sum_nat.const_mul s
      rw [samplingTail_eq_shift]
      simpa only [finiteSamplingTail, samplingHead,
        show ∀ j : ℕ, t + s + j * s = t + ((j : ℝ) + 1) * s from fun _ => by ring] using h
    have hε : Tendsto (fun N : ℕ => ((C / a ^ 2) / ((N : ℝ) + 1)) * (b - a)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C / a ^ 2)
      simpa only [mul_one_div, mul_zero, zero_mul] using h.mul_const (b - a)
    have h := le_of_tendsto_of_tendsto (hlim b (ha.trans_le hab)) ((hlim a ha).add hε)
      (Eventually.of_forall fun N => tail_right_increment hK ht ha hab N (by
        intro s hs
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hS := ha.le.trans hs
        have hx : a ≤ t + ((N : ℝ) + 1) * s := by
          nlinarith [mul_nonneg hN hS]
        exact (mul_le_mul_of_nonneg_left (hB _ hx) hN).trans
          (quadratic_sampling_remainder hC ht ha hs N)))
    simpa only [add_zero] using h
  refine ⟨fun x hx => hP x (hd.trans_le hx), fun x s hx hs => hSum x s (hd.trans_le hx) hs, ?_, ?_, ?_⟩
  · intro x hx a ha b hb hab
    have hlim (s : ℝ) (hs : 0 < s) :
        Tendsto (fun N : ℕ => finiteSamplingHead K x N s) atTop (𝓝 (samplingHead K x s)) := by
      have h := (hSum x s (hd.trans_le hx) hs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [finiteSamplingHead, samplingHead, Function.comp_def] using h.const_mul s
    exact le_of_tendsto_of_tendsto (hlim a ha) (hlim b hb)
      (Eventually.of_forall fun N => head_right_monotone hK hP (hd.trans_le hx) N ha hb hab)
  · intro x hx a ha b _ hab
    exact hTail x a b (hd.le.trans hx) ha hab
  · intro a ha b _ hab
    exact hTail 0 a b le_rfl (hd.trans_le ha) hab

theorem convex_right_quadratureData {K : ℝ → ℝ} {C d : ℝ}
    (hK : ConvexOn ℝ (Ioi 0) K) (hP : ∀ t > 0, 0 ≤ K t)
    (hC : 0 ≤ C) (hdecay : ∀ x > 0, K x ≤ C / x ^ 3) (hd : 0 < d) :
    QuadratureData K d := by
  apply convex_right_quadratureData_of_quadratic_decay hK hP _ hd
  intro a ha
  refine ⟨C / a, div_nonneg hC ha.le, ?_⟩
  intro x hx
  have hx₀ := ha.trans_le hx
  calc
    K x ≤ C / x ^ 3 := hdecay x hx₀
    _ = (C / x) / x ^ 2 := by ring
    _ ≤ (C / a) / x ^ 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hC ha hx) (sq_nonneg x)

end CenteredCircle.AllN

end ConvexRightSampling

section WeightedPositivePart

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter

private theorem monotone_product_test {w q f : ℝ → ℝ}
    (hw : IntegrableOn w (Ioi 0))
    (hq : IntegrableOn (fun s => w s * q s) (Ioi 0))
    (hf : IntegrableOn (fun s => w s * f s) (Ioi 0))
    (hprod : IntegrableOn (fun s => w s * q s * f s) (Ioi 0))
    (hwpos : ∀ s > 0, 0 < w s) (hf₀ : ∀ s > 0, 0 ≤ f s)
    (hQ : MonotoneOn q (Ioi 0)) (hF : MonotoneOn f (Ioi 0))
    (hq₀ : 0 ≤ ∫ s : ℝ in Ioi 0, w s * q s) :
    0 ≤ ∫ s : ℝ in Ioi 0, w s * q s * f s := by
  have h := integral_product_comparison hprod hw hq hf ?_
  · have hPos : 0 < ∫ s : ℝ in Ioi 0, w s := by
      letI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨positiveHalfLine_ne_zero⟩
      have hI := integral_strict_of_ae_lt (volume.restrict (Ioi (0 : ℝ))) (integrable_zero ℝ ℝ _) hw ?_
      · simpa only [Pi.zero_apply, integral_zero] using hI
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact hwpos s hs
    have hF₀ : 0 ≤ ∫ s : ℝ in Ioi 0, w s * f s := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (hwpos s hs).le (hf₀ s hs)
    by_contra! hneg
    exact (not_lt_of_ge ((mul_nonneg hq₀ hF₀).trans h)) (mul_neg_of_neg_of_pos hneg hPos)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hE : (w x * q x * f x) * w y + (w y * q y * f y) * w x -
        (w x * q x) * (w y * f y) - (w y * q y) * (w x * f x) =
        (w x * w y) * ((q x - q y) * (f x - f y)) := by ring
    rw [hE]
    apply mul_nonneg (mul_nonneg (hwpos x hx).le (hwpos y hy).le)
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hQ hx hy hxy))
        (sub_nonpos.mpr (hF hx hy hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hQ hy hx hyx)) (sub_nonneg.mpr (hF hy hx hyx))

theorem weightedPositivePart_antitone {G : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (hW : ∀ t > 0, IntegrableOn (W t) (Ioi 0))
    (hQ : ∀ t > 0, IntegrableOn (fun s => W t s * q s) (Ioi 0))
    (hRep : ∀ t > 0, G t = ∫ s : ℝ in Ioi 0, W t s * q s)
    (hPos : ∀ t s, 0 < s → 0 < W t s)
    (hTilt : ∀ t x s, W t s * Real.exp (s * (t - x)) = W x s)
    (hMono : MonotoneOn q (Ioi 0)) :
    AntitoneOn (fun t => max 0 (G t)) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  change max 0 (G y) ≤ max 0 (G x)
  by_cases h : 0 ≤ G y
  · rw [max_eq_right h]
    apply le_max_of_le_right
    let w := W y
    let f (s : ℝ) := Real.exp (s * (y - x)) - 1
    have hfE (s : ℝ) : w s * f s = W x s - w s := by
      change W y s * (Real.exp (s * (y - x)) - 1) =
        W x s - W y s
      rw [mul_sub (W y s), mul_one, hTilt]
    have hqE (s : ℝ) : w s * q s * f s =
        W x s * q s - w s * q s := by
      rw [mul_right_comm, hfE, sub_mul]
    have hw : IntegrableOn w (Ioi 0) := hW y hy
    have hqX := hQ x hx
    have hqY := hQ y hy
    have hfI := ((hW x hx).sub hw).congr (Eventually.of_forall fun s =>
      (hfE s).symm)
    have hI := (hqX.sub hqY).congr (Eventually.of_forall fun s => (hqE s).symm)
    have hfPos (s : ℝ) (hs : 0 < s) : 0 ≤ f s :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hs.le (sub_nonneg.mpr hxy)))
    have hfMono : MonotoneOn f (Ioi 0) := by
      intro s hs t ht hst
      exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr hxy))) _
    have hnon := monotone_product_test hw hqY hfI hI (fun s hs => hPos y s hs)
      hfPos hMono hfMono ((hRep y hy) ▸ h)
    have hSum : (∫ s : ℝ in Ioi 0, w s * q s * f s) =
        G x - G y := by
      simp_rw [hqE]
      exact (integral_sub hqX hqY).trans (by rw [hRep x hx, hRep y hy])
    exact sub_nonneg.mp (hSum ▸ hnon)
  · rw [max_eq_left (le_of_not_ge h)]
    exact le_max_left _ _

private noncomputable def blendTilt (c d δ s : ℝ) : ℝ :=
  c * Real.exp (s * (d * δ)) + d * Real.exp (s * (-c * δ)) - 1

private theorem blendTilt_nonneg {c d : ℝ} (hC : 0 ≤ c) (hD : 0 ≤ d)
    (hCD : c + d = 1) (δ s : ℝ) : 0 ≤ blendTilt c d δ s := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s * (d * δ))) hC
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s * (-c * δ))) hD
  unfold blendTilt
  nlinarith only [h₁, h₂, hCD]

private theorem blendTilt_mono {c d : ℝ} (hC : 0 ≤ c) (hD : 0 ≤ d) (δ : ℝ) :
    MonotoneOn (blendTilt c d δ) (Ioi 0) := by
  have hDer (s : ℝ) : HasDerivAt (blendTilt c d δ)
      (c * d * δ * (Real.exp (s * (d * δ)) - Real.exp (s * (-c * δ)))) s := by
    have h₁ := (((hasDerivAt_id s).mul_const (d * δ)).exp).const_mul c
    have h₂ := (((hasDerivAt_id s).mul_const (-c * δ)).exp).const_mul d
    refine ((h₁.add h₂).sub_const 1).congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun s _ => (hDer s).continuousAt.continuousWithinAt
  · exact fun s _ => (hDer s).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs₀ : 0 < s := by simpa only [interior_Ioi, mem_Ioi] using hs
    rw [(hDer s).deriv, mul_assoc (c * d)]
    apply mul_nonneg (mul_nonneg hC hD)
    by_cases hδ : 0 ≤ δ
    · apply mul_nonneg hδ
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by
        have h₁ := mul_nonneg hD hδ
        have h₂ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) hδ
        exact mul_le_mul_of_nonneg_left (h₂.trans h₁) hs₀.le))
    · have hδ₀ : δ ≤ 0 := (lt_of_not_ge hδ).le
      apply mul_nonneg_of_nonpos_of_nonpos hδ₀
      exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by
        have h₁ := mul_nonpos_of_nonneg_of_nonpos hD hδ₀
        have h₂ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC) hδ₀
        exact mul_le_mul_of_nonneg_left (h₁.trans h₂) hs₀.le))

theorem weightedPositivePart_convex {G : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (hW : ∀ t > 0, IntegrableOn (W t) (Ioi 0))
    (hQ : ∀ t > 0, IntegrableOn (fun s => W t s * q s) (Ioi 0))
    (hRep : ∀ t > 0, G t = ∫ s : ℝ in Ioi 0, W t s * q s)
    (hPos : ∀ t s, 0 < s → 0 < W t s)
    (hTilt : ∀ t x s, W t s * Real.exp (s * (t - x)) = W x s)
    (hMono : MonotoneOn q (Ioi 0)) :
    ConvexOn ℝ (Ioi 0) (fun t => max 0 (G t)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy c d hc hd hcd
  have hx₀ : 0 < x := hx
  have hy₀ : 0 < y := hy
  simp only [smul_eq_mul]
  let t := c * x + d * y
  have ht : 0 < t := convex_Ioi (0 : ℝ) hx hy hc hd hcd
  change max 0 (G t) ≤ c * max 0 (G x) + d * max 0 (G y)
  by_cases hGt : 0 ≤ G t
  · rw [max_eq_right hGt]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hd))
    let w := W t
    let f := blendTilt c d (y - x)
    have htX : t - x = d * (y - x) := by
      dsimp only [t]
      linear_combination x * hcd
    have htY : t - y = -c * (y - x) := by
      dsimp only [t]
      linear_combination y * hcd
    have hfE (s : ℝ) : w s * f s = c * W x s + d * W y s - w s := by
      change w s * (c * Real.exp (s * (d * (y - x))) +
        d * Real.exp (s * (-c * (y - x))) - 1) = _
      rw [← htX, ← htY, mul_sub (w s), mul_add (w s), mul_one, mul_left_comm (w s) c,
        mul_left_comm (w s) d]
      dsimp only [w]
      rw [hTilt, hTilt]
    have hqE (s : ℝ) : w s * q s * f s =
        c * (W x s * q s) + d * (W y s * q s) - w s * q s := by
      rw [mul_right_comm, hfE]
      ring
    have hw : IntegrableOn w (Ioi 0) := hW t ht
    have hqX := hQ x hx₀
    have hqY := hQ y hy₀
    have hqT := hQ t ht
    have hfI := ((((hW x hx₀).const_mul c).add
      ((hW y hy₀).const_mul d)).sub hw).congr
      (Eventually.of_forall fun s => (hfE s).symm)
    have hI := (((hqX.const_mul c).add (hqY.const_mul d)).sub hqT).congr
      (Eventually.of_forall fun s => (hqE s).symm)
    have hNon := monotone_product_test hw hqT hfI hI
      (fun _ hs => hPos t _ hs) (fun s _ => blendTilt_nonneg hc hd hcd (y - x) s)
      hMono (blendTilt_mono hc hd (y - x))
      ((hRep t ht) ▸ hGt)
    have hSum : (∫ s : ℝ in Ioi 0, w s * q s * f s) = c * G x + d * G y - G t := by
      simp_rw [hqE]
      calc
        _ = (∫ s : ℝ in Ioi 0, c * (W x s * q s) +
              d * (W y s * q s)) -
            ∫ s : ℝ in Ioi 0, w s * q s :=
          integral_sub ((hqX.const_mul c).add (hqY.const_mul d)) hqT
        _ = _ := by
          rw [integral_add (hqX.const_mul c) (hqY.const_mul d), integral_const_mul, integral_const_mul]
          simp only [hRep x hx₀, hRep y hy₀, hRep t ht, w]
    exact sub_nonneg.mp (hSum ▸ hNon)
  · rw [max_eq_left (le_of_not_ge hGt)]
    exact add_nonneg (mul_nonneg hc (le_max_left _ _)) (mul_nonneg hd (le_max_left _ _))

end ACS12.GammaMeasure

end WeightedPositivePart

section RightClip

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter

noncomputable def rightMultiplier (a z s : ℝ) : ℝ :=
  z + a * Real.exp (-s) - (1 - Real.exp (-s)) / s

theorem rightMultiplier_bound (a z : ℝ) {s : ℝ} (hs : 0 < s) :
    |rightMultiplier a z s| ≤ |z| + |a| + 1 := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  have h₀ : 0 ≤ (1 - Real.exp (-s)) / s := div_nonneg (sub_nonneg.mpr he) hs.le
  have h₁ : (1 - Real.exp (-s)) / s ≤ 1 := by
    apply (div_le_one hs).mpr
    linarith [Real.add_one_le_exp (-s)]
  unfold rightMultiplier
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg h₀]
  apply add_le_add _ h₁
  refine (show |z + a * Real.exp (-s)| ≤ |z| + |a * Real.exp (-s)| by
    simpa only [Real.norm_eq_abs] using norm_add_le z (a * Real.exp (-s))).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) he)

theorem rightMultiplier_mono {a z : ℝ} (ha : a ≤ 1 / 2) :
    MonotoneOn (rightMultiplier a z) (Ioi 0) := by
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (rightMultiplier a z)
      (Real.exp (-s) * ((Real.exp s - 1 - s) / s ^ 2 - a)) s := by
    have he := (hasDerivAt_neg s).exp
    have h := ((he.const_mul a).const_add z).sub ((he.const_sub 1).div (hasDerivAt_id s) hs.ne')
    refine h.congr_deriv ?_
    simp only [id_eq]
    have hE : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hs.ne']
    linear_combination (-1) * hE
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro s hs
    exact (hd s hs).continuousAt.continuousWithinAt
  · intro s hs
    have hs₀ : 0 < s := by simpa only [interior_Ioi, mem_Ioi] using hs
    exact (hd s hs₀).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs₀ : 0 < s := by simpa only [interior_Ioi, mem_Ioi] using hs
    rw [(hd s hs₀).deriv]
    apply mul_nonneg (Real.exp_pos _).le
    apply sub_nonneg.mpr
    apply ha.trans
    apply (le_div_iff₀ (sq_pos_of_pos hs₀)).mpr
    linarith [Real.quadratic_le_exp_of_nonneg hs₀.le]

noncomputable def rightWeight (p L t s : ℝ) : ℝ :=
  imageDensity p L s * s * Real.exp (-s * t)

private theorem rightWeight_pos {p L t s : ℝ} (hp : 0 < p) (hL : 0 < L) (hs : 0 < s) :
    0 < rightWeight p L t s := mul_pos (mul_pos (imageDensity_pos hp hL hs) hs) (Real.exp_pos _)

private theorem rightWeight_mul_integrable {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t)
    (a z : ℝ) :
    IntegrableOn (fun s => rightWeight p L t s * rightMultiplier a z s) (Ioi 0) := by
  have hW := imageSlope_integrable hp hL ht
  have hM : Measurable (rightMultiplier a z) := by unfold rightMultiplier; fun_prop
  refine (hW.const_mul (|z| + |a| + 1)).mono' (hW.aestronglyMeasurable.mul hM.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hP := (rightWeight_pos (t := t) hp hL (mem_Ioi.mp hs)).le
  rw [norm_mul, Real.norm_of_nonneg hP, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (rightMultiplier_bound a z hs) hP).trans_eq (mul_comm _ _)

theorem rightTest_eq_integral {p L t : ℝ} (hp : 0 < p) (hL : 0 < L) (ht : 0 < t)
    (a z : ℝ) :
    rightTest p L a z t = ∫ s : ℝ in Ioi 0, rightWeight p L t s * rightMultiplier a z s := by
  let f (s : ℝ) := imageDensity p L s * s * Real.exp (-s * t)
  let g (s : ℝ) := imageDensity p L s * s * Real.exp (-s * (t + 1))
  let h (s : ℝ) := imageDensity p L s * Real.exp (-s * t)
  let k (s : ℝ) := imageDensity p L s * Real.exp (-s * (t + 1))
  have hf := imageSlope_integrable hp hL ht
  have hg := imageSlope_integrable hp hL (show 0 < t + 1 by positivity)
  have hh := imagePotential_integrable hp hL ht
  have hk := imagePotential_integrable hp hL (show 0 < t + 1 by positivity)
  have hPoint (s : ℝ) (hs : 0 < s) :
      z * f s + a * g s - h s + k s = rightWeight p L t s * rightMultiplier a z s := by
    dsimp only [f, g, h, k, rightWeight, rightMultiplier]
    rw [show -s * (t + 1) = -s * t + -s by ring, Real.exp_add]
    field_simp [hs.ne']
    ring
  have hI : (∫ s : ℝ in Ioi 0, z * f s + a * g s - h s + k s) =
      ∫ s : ℝ in Ioi 0, rightWeight p L t s * rightMultiplier a z s :=
    setIntegral_congr_fun measurableSet_Ioi hPoint
  have hCalc := integral_four_terms (μ := volume.restrict (Ioi (0 : ℝ))) hf hg hh hk z a 1 (-1)
  simp only [one_mul, neg_one_mul, sub_neg_eq_add] at hCalc
  exact hCalc.symm.trans hI

noncomputable def rightClip (p L a z t : ℝ) : ℝ := max 0 (rightTest p L a z t)

private theorem rightWeight_tilt (p L t x s : ℝ) :
    rightWeight p L t s * Real.exp (s * (t - x)) = rightWeight p L x s := by
  rw [rightWeight, mul_assoc, ← Real.exp_add,
    show -s * t + s * (t - x) = -s * x by ring]
  rfl

theorem rightClip_antitone {p L a z : ℝ} (hp : 0 < p) (hL : 0 < L) (ha : a ≤ 1 / 2) :
    AntitoneOn (rightClip p L a z) (Ioi 0) :=
  weightedPositivePart_antitone (fun _ ht => imageSlope_integrable hp hL ht)
    (fun _ ht => rightWeight_mul_integrable hp hL ht a z)
    (fun _ ht => rightTest_eq_integral hp hL ht a z)
    (fun _ _ hs => rightWeight_pos hp hL hs) (rightWeight_tilt p L) (rightMultiplier_mono ha)

theorem rightClip_convex {p L a z : ℝ} (hp : 0 < p) (hL : 0 < L) (ha : a ≤ 1 / 2) :
    ConvexOn ℝ (Ioi 0) (rightClip p L a z) :=
  weightedPositivePart_convex (fun _ ht => imageSlope_integrable hp hL ht)
    (fun _ ht => rightWeight_mul_integrable hp hL ht a z)
    (fun _ ht => rightTest_eq_integral hp hL ht a z)
    (fun _ _ hs => rightWeight_pos hp hL hs) (rightWeight_tilt p L) (rightMultiplier_mono ha)

theorem rightClip_quadratureData {p L a z d : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ha : a ≤ 1 / 2) (hd : 0 < d) :
    QuadratureData (rightClip p L a z) d := by
  obtain ⟨C, hC, hBound⟩ := imageDensity_linear_bound hp hp₂ hL
  let B := |z| + |a| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply convex_right_quadratureData (C := B * C * 2)
    (rightClip_convex hp hL ha) (fun t _ => le_max_left 0 _) (by positivity) _ hd
  intro t ht
  have hJ := GammaDeficit.integrable_gamma_exp (a := 3) (by norm_num) ht
  have hJ' : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-s * t)) (Ioi 0) := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two, neg_mul, mul_comm t] using hJ
  have hCmp : |rightTest p L a z t| ≤ B * C * 2 / t ^ 3 := by
    rw [rightTest_eq_integral hp hL ht, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hM := (rightWeight_mul_integrable hp hL ht a z).norm
    have hN := hJ'.const_mul (B * C)
    refine (integral_mono_ae hM hN ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change 0 < s at hs
      rw [norm_mul, Real.norm_of_nonneg (rightWeight_pos (t := t) hp hL hs).le,
        Real.norm_eq_abs]
      calc
        rightWeight p L t s * |rightMultiplier a z s| ≤ rightWeight p L t s * B :=
          mul_le_mul_of_nonneg_left (rightMultiplier_bound a z hs) (rightWeight_pos hp hL hs).le
        _ ≤ (C * s * s * Real.exp (-s * t)) * B := by
          unfold rightWeight
          gcongr
          exact hBound s hs
        _ = B * C * (s ^ 2 * Real.exp (-s * t)) := by ring
    · rw [integral_const_mul]
      have hEq := GammaDeficit.gamma_exp_integral (a := 3) (by norm_num) ht
      have hGam : Real.Gamma 3 = 2 := by
        rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num [Nat.factorial]
      have hPow : t ^ (-(3 : ℝ)) = (t ^ (3 : ℕ))⁻¹ := by
        rw [Real.rpow_neg ht.le, ← Real.rpow_natCast]
        norm_num
      rw [hGam, show (3 : ℝ) - 1 = 2 by norm_num, hPow] at hEq
      have hEq' : (∫ s : ℝ in Ioi 0, s ^ 2 * Real.exp (-s * t)) = 2 * (t ^ 3)⁻¹ := by
        simpa only [Real.rpow_two, neg_mul, mul_comm t] using hEq
      rw [hEq']
      ring
  exact max_le (by positivity) ((le_abs_self _).trans hCmp)

end ACS12.GammaMeasure

end RightClip

section LeftShape

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set

noncomputable def leftMultiplier (a z s : ℝ) : ℝ :=
  1 - Real.exp (-s) - a * s - z * s * Real.exp (-s)

theorem leftMultiplier_abs_le (a z : ℝ) {s : ℝ} (hs : 0 < s) :
    |leftMultiplier a z s| ≤ (1 + |a| + |z|) * s := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  have h₀ : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr he
  have h₁ : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  unfold leftMultiplier
  calc
    _ ≤ |1 - Real.exp (-s) - a * s| + |z * s * Real.exp (-s)| := abs_sub _ _
    _ ≤ (|1 - Real.exp (-s)| + |a * s|) + |z * s * Real.exp (-s)| :=
      add_le_add_left (abs_sub _ _) _
    _ ≤ s + |a| * s + |z| * s := by
      rw [abs_of_nonneg h₀, abs_mul a s, abs_of_pos hs, abs_mul (z * s),
        abs_mul z s, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
      exact add_le_add (add_le_add_left h₁ _) (mul_le_of_le_one_right (by positivity) he)
    _ = _ := by ring

/-- A positive initial sign and a negative terminal sign on the whole ray. -/
theorem leftMultiplier_one_cut {a z : ℝ} (ha : 0 < a) (ha₂ : a < 1 / 2)
    (hz : 0 ≤ z) (haz : a + z ≤ 1) :
    ∃ c > 0, (∀ s ∈ Ioo 0 c, 0 < leftMultiplier a z s) ∧
      leftMultiplier a z c = 0 ∧ (∀ s > c, leftMultiplier a z s < 0) := by
  let f (s : ℝ) := (1 - a * s) * Real.exp s - 1 - z * s
  let d₁ (s : ℝ) := (1 - a - a * s) * Real.exp s - z
  let d₂ (s : ℝ) := (1 - 2 * a - a * s) * Real.exp s
  have hD₁ (s : ℝ) : HasDerivAt f (d₁ s) s := by
    have h := (((((hasDerivAt_id s).const_mul a).const_sub 1).mul
      (Real.hasDerivAt_exp s)).sub_const 1).sub ((hasDerivAt_id s).const_mul z)
    refine h.congr_deriv ?_
    simp only [d₁, id_eq, mul_one]
    ring
  have hD₂ (s : ℝ) : HasDerivAt d₁ (d₂ s) s := by
    have h := (((hasDerivAt_id s).const_mul a).const_sub (1 - a)).mul (Real.hasDerivAt_exp s)
    refine (h.sub_const z).congr_deriv ?_
    simp only [d₂, id_eq, mul_one]
    ring
  let b := (1 - 2 * a) / a
  let e := (1 - a) / a
  let q := 1 / a
  have hb : 0 < b := div_pos (by linarith) ha
  have hbe : b < e := div_lt_div_of_pos_right (by linarith) ha
  have heq : e < q := div_lt_div_of_pos_right (by linarith) ha
  have hab : a * b = 1 - 2 * a := by
    dsimp [b]
    field_simp
  have hae : a * e = 1 - a := by
    dsimp [e]
    field_simp
  have haq : a * q = 1 := by
    dsimp [q]
    field_simp
  have hInc : StrictMonoOn d₁ (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun s _ => (hD₂ s).continuousAt.continuousWithinAt
    · intro s hs
      have hsB : s < b := ((interior_Icc (a := (0 : ℝ)) (b := b)) ▸ hs).2
      rw [(hD₂ s).deriv]
      unfold d₂
      have h := mul_lt_mul_of_pos_left hsB ha
      exact mul_pos (by linarith) (Real.exp_pos _)
  have hDec : StrictAntiOn d₁ (Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun s _ => (hD₂ s).continuousAt.continuousWithinAt
    · intro s hs
      have hsB : b < s := by simpa only [interior_Ici, mem_Ioi] using hs
      rw [(hD₂ s).deriv]
      unfold d₂
      have h := mul_lt_mul_of_pos_left hsB ha
      exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have hd₀ : 0 ≤ d₁ 0 := by
    norm_num [d₁]
    linarith
  have hdB : 0 < d₁ b := hd₀.trans_lt (hInc ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb)
  have hdE : d₁ e ≤ 0 := by
    unfold d₁
    rw [hae, sub_self, zero_mul, zero_sub]
    exact neg_nonpos.mpr hz
  have hdC : ContinuousOn d₁ (Icc b e) := fun s _ => (hD₂ s).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hbe.le hdC ⟨hdE, hdB.le⟩
  have hR : 0 < r := hb.trans_le hr.1
  have hf₀ : f 0 = 0 := by norm_num [f]
  have hfInc : StrictMonoOn f (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun s _ => (hD₁ s).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : s ∈ Ioo 0 r := by simpa only [interior_Icc] using hs
      rw [(hD₁ s).deriv]
      rcases le_total s b with hsb | hbs
      · exact hd₀.trans_lt (hInc ⟨le_rfl, hb.le⟩ ⟨hs'.1.le, hsb⟩ hs'.1)
      · rw [← hr0]
        exact hDec hbs hr.1 hs'.2
  have hfDec : StrictAntiOn f (Ici r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun s _ => (hD₁ s).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : r < s := by simpa only [interior_Ici, mem_Ioi] using hs
      rw [(hD₁ s).deriv, ← hr0]
      exact hDec hr.1 (hr.1.trans hs'.le) hs'
  have hfR : 0 < f r := by
    rw [← hf₀]
    exact hfInc ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR
  have hfQ : f q < 0 := by
    unfold f
    rw [haq, sub_self, zero_mul, zero_sub]
    have hq₀ : 0 ≤ q := (hR.trans (hr.2.trans_lt heq)).le
    linarith [mul_nonneg hz hq₀]
  have hfC : ContinuousOn f (Icc r q) := fun s _ => (hD₁ s).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (hr.2.trans heq.le) hfC ⟨hfQ.le, hfR.le⟩
  have hFactor (s : ℝ) : leftMultiplier a z s * Real.exp s = f s := by
    have h : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    unfold leftMultiplier f
    linear_combination -(1 + z * s) * h
  refine ⟨c, hR.trans_le hc.1, ?_, ?_, ?_⟩
  · intro s hs
    have hPos : 0 < f s := by
      rcases le_total s r with hsr | hrs
      · rw [← hf₀]
        exact hfInc ⟨le_rfl, hR.le⟩ ⟨hs.1.le, hsr⟩ hs.1
      · rw [← hc0]
        exact hfDec hrs hc.1 hs.2
    exact pos_of_mul_pos_left ((hFactor s).symm ▸ hPos) (Real.exp_pos s).le
  · exact (mul_eq_zero.mp ((hFactor c).trans hc0)).resolve_right (Real.exp_ne_zero _)
  · intro s hs
    have hNeg : f s < 0 := by
      rw [← hc0]
      exact hfDec hc.1 (hc.1.trans hs.le) hs
    exact neg_of_mul_neg_left ((hFactor s).symm ▸ hNeg) (Real.exp_pos s).le

/-- The signed integral stays positive under a positive decreasing multiplier. -/
theorem positive_integral_of_one_cut {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : IntegrableOn f (Ioi 0)) (hG : IntegrableOn (fun s => f s * g s) (Ioi 0))
    (hBefore : ∀ s ∈ Ioo 0 c, 0 ≤ f s) (hAfter : ∀ s > c, f s ≤ 0)
    (hg : AntitoneOn g (Ioi 0)) (hgc : 0 < g c)
    (hP : 0 < ∫ s : ℝ in Ioi 0, f s) :
    0 < ∫ s : ℝ in Ioi 0, f s * g s := by
  have h := integral_mono_ae (hF.mul_const (g c)) hG ?_
  · rw [integral_mul_const] at h
    exact (mul_pos hP hgc).trans_le h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rcases lt_trichotomy s c with hsc | hsc | hcs
    · exact mul_le_mul_of_nonneg_left (hg hs hc hsc.le) (hBefore s ⟨hs, hsc⟩)
    · subst s
      rfl
    · exact mul_le_mul_of_nonpos_left (hg hc hs hcs.le) (hAfter s hcs)

end ACS12.GammaMeasure

end LeftShape

section RightPacking

namespace ACS12.GammaMeasure

open CenteredCircle.AllN Set
open scoped BigOperators

private theorem rightTest_samples_summable {p L t : ℝ}
    (hp : 0 < p) (hL : 0 < L) (ht : 0 < t) (a z : ℝ) :
    Summable (fun j : ℕ => rightTest p L a z (t + j * L)) := by
  have hk := imagePotential_samples_summable hp hL ht
  have hk' : Summable (fun j : ℕ => imagePotential p L (t + j * L + 1)) := by
    simpa only [add_right_comm] using imagePotential_samples_summable hp hL (show 0 < t + 1 by positivity)
  have hu := (imageSlope_samples_hasSum hp hL ht).summable
  have hu' : Summable (fun j : ℕ => imageSlope p L (t + j * L + 1)) := by
    simpa only [add_right_comm] using (imageSlope_samples_hasSum hp hL (show 0 < t + 1 by positivity)).summable
  exact (((hu.mul_left z).add (hu'.mul_left a)).sub hk).add hk'

private theorem samplingHead_antitone_base {K : ℝ → ℝ} {d t v r : ℝ}
    (hK : QuadratureData K d) (hA : AntitoneOn K (Ici d)) (hd : d ≤ t) (htv : t ≤ v)
    (hr : 0 < r) :
    samplingHead K v r ≤ samplingHead K t r := by
  unfold samplingHead
  refine mul_le_mul_of_nonneg_left ((hK.summable _ _ (hd.trans htv) hr).tsum_le_tsum ?_
    (hK.summable _ _ hd hr)) hr.le
  intro j
  have hj : 0 ≤ (j : ℝ) * r := by positivity
  exact hA (hd.trans (le_add_of_nonneg_right hj)) (hd.trans (htv.trans (le_add_of_nonneg_right hj)))
    (add_le_add_left htv _)

theorem clipHead_le_tail {p L a z u v m r : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (ha : a ≤ 1 / 2) (hu : 0 < u)
    (hm : 0 < m) (hr : 0 < r) (hmv : m ≤ v) (hrv : r ≤ v) :
    samplingHead (rightClip p L a z) (u + v) r ≤
      samplingTail (rightClip p L a z) u m := by
  let J := rightClip p L a z
  have hJ := rightClip_quadratureData (z := z) hp hp₂ hL ha hu
  have hA : AntitoneOn J (Ici u) := (rightClip_antitone hp hL ha).mono
    (fun _ h => hu.trans_le h)
  rcases le_total r m with hrm | hmr
  · rw [samplingTail_eq_shift]
    exact (samplingHead_antitone_base hJ hA (le_add_of_nonneg_right hm.le)
      (add_le_add_right hmv u) hr).trans (hJ.head_mono _ (le_add_of_nonneg_right hm.le) hr hm hrm)
  · refine (samplingHead_antitone_base hJ hA (le_add_of_nonneg_right hr.le)
      (add_le_add_right hrv u) hr).trans ?_
    rw [← samplingTail_eq_shift]
    exact hJ.tail_anti u le_rfl hm hr hmr

/-- The full original right side, retaining the sign of the third atom. -/
theorem _root_.ACS12.Configuration.rightExterior_le_clipped {n : ℕ} {p : ℝ}
    (F : Configuration n p) (hn : 2 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 2)
    (C : NormalizedCircleChart F.phase F.mass (2 * Real.pi)) {j k : Fin n}
    (hj : C.source.IsNext C.source.neighbor j) (hk : C.source.IsNext j k)
    (a z : ℝ) (ha : a ≤ 1 / 2) :
    let S := C.source
    let L := S.period
    let u := S.forwardDistance S.neighbor j
    let v := S.forwardDistance j k
    S.forwardExterior (rightTest p L a z) S.neighbor ≤
      S.mass j * rightTest p L a z u + samplingHead (rightClip p L a z) (u + v) (S.mass k) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let S := C.source
  let L := S.period
  let u := S.forwardDistance S.neighbor j
  let v := S.forwardDistance j k
  let G := rightTest p L a z
  let J := rightClip p L a z
  have hL : 0 < L := S.period_pos
  have hu : 0 < u := S.forwardDistance_pos _ _
  have hv : 0 < v := S.forwardDistance_pos _ _
  have hJ := rightClip_quadratureData (z := z) hp hp₂ hL ha hu
  have hShift := shift_quadratureData hJ hv
  have hCmp : S.forwardExterior (fun t => G (t + u)) j ≤
      S.forwardExterior (fun t => J (t + u)) j := by
    unfold AnchoredCircleSource.forwardExterior
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (S.mass_pos i).le
    unfold imageTail
    have hD : 0 < S.forwardDistance j i + u := add_pos (S.forwardDistance_pos _ _) hu
    have hG : Summable (fun t : ℕ => G (S.forwardDistance j i + t * L + u)) := by
      simpa only [add_right_comm] using rightTest_samples_summable hp hL hD a z
    have hC : Summable (fun t : ℕ => J (S.forwardDistance j i + t * L + u)) := by
      simpa only [add_right_comm] using hJ.summable (S.forwardDistance j i + u) L
        (le_add_of_nonneg_left (S.forwardDistance_pos _ _).le) hL
    exact hG.tsum_le_tsum (fun _ => le_max_right _ _) hC
  have hPack := S.forwardExterior_le_head C.circular_caps hv hShift j k (hk.forward_le S) le_rfl
    (S.mass_pos k) le_rfl
  have hShiftEq : samplingHead (fun t => J (t + u)) v (S.mass k) =
      samplingHead J (u + v) (S.mass k) := by
    unfold samplingHead
    exact congrArg (S.mass k * ·) (tsum_congr fun q => congrArg J (by ring))
  rw [hShiftEq] at hPack
  dsimp only
  change S.forwardExterior G S.neighbor ≤ S.mass j * G u + _
  rw [S.forwardExterior_edge G hj.1 hj.2 (rightTest_samples_summable hp hL hu a z)]
  exact add_le_add_right (hCmp.trans hPack) _

end ACS12.GammaMeasure

end RightPacking

section LeftPacking

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open scoped Topology

noncomputable def leftDensity (p L a z s : ℝ) : ℝ :=
  imageDensity p L s * leftMultiplier a z s

theorem leftDensity_measurable {p L : ℝ} (hp : 0 < p) (hL : 0 < L) (a z : ℝ) :
    Measurable (leftDensity p L a z) := by
  unfold leftDensity leftMultiplier
  exact (continuous_imageDensity hp hL).measurable.mul (by fun_prop)

theorem leftDensity_bound {p L : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (hL : 0 < L)
    (a z : ℝ) : ∃ B ≥ 0, ∀ s > 0, |leftDensity p L a z s| ≤ B * s ^ 2 := by
  obtain ⟨B, hB, h⟩ := imageDensity_linear_bound hp hp₂ hL
  refine ⟨B * (1 + |a| + |z|), by positivity, ?_⟩
  intro s hs
  rw [leftDensity, abs_mul, abs_of_pos (imageDensity_pos hp hL hs)]
  calc
    _ ≤ (B * s) * ((1 + |a| + |z|) * s) :=
      mul_le_mul (h s hs) (leftMultiplier_abs_le a z hs) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem leftTest_eq_signedLaplace {p L t : ℝ} (hp : 0 < p) (hL : 0 < L)
    (ht : 0 < t) (a z : ℝ) :
    leftTest p L a z t = signedLaplace (leftDensity p L a z) t := by
  have h₁ := imagePotential_integrable hp hL ht
  have h₂ := imagePotential_integrable hp hL (show 0 < t + 1 by positivity)
  have h₃ := (imageSlope_integrable hp hL ht).const_mul a
  have h₄ := (imageSlope_integrable hp hL (show 0 < t + 1 by positivity)).const_mul z
  have h₁₂ : IntegrableOn (fun s => imageDensity p L s * Real.exp (-s * t) -
      imageDensity p L s * Real.exp (-s * (t + 1))) (Ioi 0) := h₁.sub h₂
  have h₁₂₃ : IntegrableOn (fun s => imageDensity p L s * Real.exp (-s * t) -
      imageDensity p L s * Real.exp (-s * (t + 1)) -
      a * (imageDensity p L s * s * Real.exp (-s * t))) (Ioi 0) := h₁₂.sub h₃
  unfold leftTest signedLaplace imagePotential imageSlope
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h₁ h₂,
    ← integral_sub h₁₂ h₃, ← integral_sub h₁₂₃ h₄]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [leftDensity, leftMultiplier, show -s * (t + 1) = -s * t + -s by ring, Real.exp_add]
  ring

end ACS12.GammaMeasure

end LeftPacking

section OuterReturnShape

namespace ACS12.GammaMeasure

open CenteredCircle.AllN Set

theorem boseC_lt_half {x : ℝ} (hx : 0 < x) : BoseShape.C x < 1 / 2 := by
  unfold BoseShape.C
  apply (div_lt_iff₀ (sq_pos_of_pos (expTail_den_pos hx))).mpr
  have h := Real.self_lt_sinh_iff.mpr hx
  rw [Real.sinh_eq] at h
  have hP := mul_lt_mul_of_pos_right h (Real.exp_pos x)
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith only [hP, he]

private theorem cubic_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  let f (t : ℝ) := Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hd (t : ℝ) : HasDerivAt f (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    have hP := (((hasDerivAt_id t).const_add 1).add (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((hasDerivAt_id t).pow 3).div_const 6)
    refine ((Real.hasDerivAt_exp t).sub hP).congr_deriv ?_
    norm_num [id_eq, show (2 - 1 : ℕ) = 1 by decide, show (3 - 1 : ℕ) = 2 by decide]; ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
      rw [(hd t).deriv]
      exact sub_nonneg.mpr (Real.quadratic_le_exp_of_nonneg h.le)
  have h := hm (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx) hx
  have h0 : f 0 = 0 := by norm_num [f]
  rw [h0] at h
  exact sub_nonneg.mp h

private noncomputable def kReturnPoly (x : ℝ) : ℝ :=
  BoseShape.expQuad 3 0 0 1 x + BoseShape.expQuad 2 (-2) 6 (-5) x +
    BoseShape.expQuad 1 0 (-8) 7 x + 2 * x - 3

private theorem kReturnPoly_pos {x : ℝ} (hx : 0 < x) : 0 < kReturnPoly x := by
  let f₁ (t : ℝ) := BoseShape.expQuad 3 0 0 3 t + BoseShape.expQuad 2 (-4) 8 (-4) t +
    BoseShape.expQuad 1 0 (-8) (-1) t + 2
  let f₂ (t : ℝ) := BoseShape.expQuad 3 0 0 9 t + BoseShape.expQuad 2 (-8) 8 0 t +
    BoseShape.expQuad 1 0 (-8) (-9) t
  let f₃ (t : ℝ) := BoseShape.expQuad 3 0 0 27 t + BoseShape.expQuad 2 (-16) 0 8 t +
    BoseShape.expQuad 1 0 (-8) (-17) t
  have h₁ (t : ℝ) : HasDerivAt kReturnPoly (f₁ t) t := by
    refine ((((((BoseShape.expQuad_deriv 3 0 0 1 t).add
      (BoseShape.expQuad_deriv 2 (-2) 6 (-5) t)).add
      (BoseShape.expQuad_deriv 1 0 (-8) 7 t)).add ((hasDerivAt_id t).const_mul 2)).sub_const 3)).congr_deriv ?_
    norm_num [f₁]
  have h₂ (t : ℝ) : HasDerivAt f₁ (f₂ t) t := by
    refine (((((BoseShape.expQuad_deriv 3 0 0 3 t).add
      (BoseShape.expQuad_deriv 2 (-4) 8 (-4) t)).add
      (BoseShape.expQuad_deriv 1 0 (-8) (-1) t)).add_const 2)).congr_deriv ?_
    norm_num [f₂]
  have h₃ (t : ℝ) : HasDerivAt f₂ (f₃ t) t := by
    refine ((((BoseShape.expQuad_deriv 3 0 0 9 t).add
      (BoseShape.expQuad_deriv 2 (-8) 8 0 t)).add
      (BoseShape.expQuad_deriv 1 0 (-8) (-9) t))).congr_deriv ?_
    norm_num [f₃]
  have hP₃ (t : ℝ) (ht : 0 < t) : 0 < f₃ t := by
    have hExp := cubic_le_exp ht.le
    have he : 0 < 27 * Real.exp t - 16 * t ^ 2 + 8 - (17 + 8 * t) := by
      by_cases h1 : t ≤ 1
      · have h2 := pow_le_pow_left₀ ht.le h1 2
        nlinarith only [hExp, h2, ht, pow_nonneg ht.le 3]
      · have h2 := mul_le_mul_of_nonneg_right (le_of_not_ge h1) (sq_nonneg t)
        nlinarith only [hExp, h2, ht, sq_nonneg t]
    have he' := mul_pos he (sq_pos_of_pos (Real.exp_pos t))
    have hComp := mul_nonneg (show 0 ≤ (17 + 8 * t) * Real.exp t by positivity)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))
    have hE₂ : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hE₃ : Real.exp (3 * t) = Real.exp t ^ 3 := by
      rw [show 3 * t = 2 * t + t by ring, Real.exp_add, hE₂]
      ring
    simp only [f₃, BoseShape.expQuad, hE₂, hE₃, one_mul]
    nlinarith only [he', hComp]
  have hP₂ (t : ℝ) (ht : 0 < t) : 0 < f₂ t :=
    BoseShape.positive_of_derivative (by norm_num [f₂, BoseShape.expQuad]) h₃ hP₃ ht
  have hP₁ (t : ℝ) (ht : 0 < t) : 0 < f₁ t :=
    BoseShape.positive_of_derivative (by norm_num [f₁, BoseShape.expQuad]) h₂ hP₂ ht
  exact BoseShape.positive_of_derivative (by norm_num [kReturnPoly, BoseShape.expQuad]) h₁ hP₁ hx

theorem outerPeanoC_upper {x : ℝ} (hx : 0 < x) :
    polyA x + polyB x * BoseShape.C x < (3 / 2) * (1 - Real.exp (-x)) := by
  have hEq : 2 * Real.exp x * (Real.exp x - 1) ^ 2 *
      ((3 / 2) * (1 - Real.exp (-x)) - (polyA x + polyB x * BoseShape.C x)) =
        kReturnPoly x := by
    have hE₂ : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hE₃ : Real.exp (3 * x) = Real.exp x ^ 3 := by
      rw [show 3 * x = 2 * x + x by ring, Real.exp_add, hE₂]
      ring
    simp only [kReturnPoly, BoseShape.expQuad, polyA, polyB, BoseShape.C, Real.exp_neg,
      hE₂, hE₃, one_mul]
    field_simp [(expTail_den_pos hx).ne', Real.exp_ne_zero x]
    ring
  apply sub_pos.mp
  exact pos_of_mul_pos_right (hEq.symm ▸ kReturnPoly_pos hx)
    (mul_nonneg (by positivity) (sq_nonneg _))

end ACS12.GammaMeasure

end OuterReturnShape

section OuterNative

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity signedDensity)

noncomputable def lawUnitSlope (p L θ : ℝ) : ℝ :=
  samplingTail (lawMoment p L θ 1) 0 1

theorem lawUnitSlope_integral {p L θ : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun s => lawDensity p L θ s * s * scaledExpTail s 1) (Ioi 0) ∧
      lawUnitSlope p L θ = ∫ s : ℝ in Ioi 0, lawDensity p L θ s * s * scaledExpTail s 1 := by
  let g (s : ℝ) := lawDensity p L θ s * s
  obtain ⟨B, _, hB⟩ := lawDensity_linear_envelope hp hp₂ hL hθ
  have hM : Measurable g := (lawDensity_measurable (zero_lt_one.trans_le hp) hL).mul measurable_id
  have hG (s : ℝ) (hs : 0 < s) : |g s| ≤ B * (s + s ^ 2) := by
    change |lawDensity p L θ s * s| ≤ _
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_right (hB s hs) hs.le).trans_eq (by ring)
  have h := signedTail_sampling_of_majorant (t := 0) hM zero_lt_one
    (signedTail_majorant_linearQuadratic hM hG le_rfl zero_lt_one)
  have hEq : lawMoment p L θ 1 = signedLaplace g := by
    funext t
    simp only [lawMoment, signedLaplace, g, pow_one]
  rw [lawUnitSlope, hEq]
  simpa only [g, mul_zero, Real.exp_zero, mul_one] using h

end ACS12.GammaMeasure

end OuterNative

section OuterAdjacentComparison

namespace ACS12.GammaMeasure

open CenteredCircle.AllN Set

noncomputable def adjacentDiagonal (p L θ u m : ℝ) : ℝ :=
  adjacentSourceLaw p L θ u m m m

end ACS12.GammaMeasure

end OuterAdjacentComparison

section AdjacentReturnRoot

namespace ACS12.GammaMeasure

open CenteredCircle.AllN Set Filter
open scoped Topology

theorem adjacentDiagonal_secant_lt {p L θ u x y : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hx : 0 < x) (hxy : x < y) :
    adjacentDiagonal p L θ u y <
      adjacentDiagonal p L θ u x - (y - x) * outerLawDenom p L θ u := by
  have h := adjacentSourceLaw_advance_lt (m := x) hp hp₂ hL hθ hu hx hxy hx (hx.trans hxy)
    (by linarith only [hxy])
  have hE : adjacentSourceLaw p L θ u y y y = adjacentSourceLaw p L θ u y x y -
      (y - x) * outerLawDenom p L θ u := by
    unfold adjacentSourceLaw outerLawDenom
    ring
  unfold adjacentDiagonal
  rw [hE]
  exact sub_lt_sub_right h _

end ACS12.GammaMeasure

end AdjacentReturnRoot

section AdjacentReturnDensity

namespace ACS12.GammaMeasure

open CenteredCircle.AllN MeasureTheory Set Filter
open GammaDeficit (lineDensity signedDensity)

noncomputable def adjacentBoseGap (u m s : ℝ) : ℝ :=
  u - m + scaledExpTail s u - scaledExpTail s m

noncomputable def adjacentEffectiveMass (u m s : ℝ) : ℝ :=
  u - adjacentBoseGap u m s

noncomputable def adjacentSourceResponse (u m s : ℝ) : ℝ :=
  outerSourceResponse u (adjacentEffectiveMass u m s) s

theorem adjacentBoseGap_bounds {u m s : ℝ} (hs : 0 < s) (hm : 0 < m) (hmu : m ≤ u) :
    0 ≤ adjacentBoseGap u m s ∧ adjacentBoseGap u m s ≤ u - m := by
  let f (x : ℝ) := x + scaledExpTail s x
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt f (1 - BoseShape.C (s * x)) x := by
    exact (hasDerivAt_id x).add (scaledExpTail_derivative hs hx)
  have hM : MonotoneOn f (Icc m u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hD x (hm.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (hm.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc m u := interior_subset hx
      have hx₀ := hm.trans_le hx'.1
      rw [(hD x hx₀).deriv]
      linarith only [boseC_lt_half (mul_pos hs hx₀)]
  have hF := hM (show m ∈ Icc m u from ⟨le_rfl, hmu⟩) (show u ∈ Icc m u from ⟨hmu, le_rfl⟩) hmu
  have hB := (scaledExpTail_strictAnti hs).antitoneOn hm (hm.trans_le hmu) hmu
  unfold adjacentBoseGap
  dsimp only [f] at hF
  exact ⟨by linarith only [hF], by linarith only [hB]⟩

theorem affineLaw_integral_difference {p L θ₁ θ₂ : ℝ} {F : ℝ → ℝ}
    (h0 : IntegrableOn (fun s => lineDensity p s * F s) (Ioi 0))
    (h1 : IntegrableOn (fun s => imageDensity p L s * F s) (Ioi 0)) :
    IntegrableOn (fun s => signedDensity p L s * F s) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, lawDensity p L θ₂ s * F s) -
        (∫ s : ℝ in Ioi 0, lawDensity p L θ₁ s * F s) =
      -(θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, signedDensity p L s * F s := by
  have hEq (s : ℝ) : signedDensity p L s * F s =
      lineDensity p s * F s - imageDensity p L s * F s := by unfold signedDensity; ring
  constructor
  · exact (h0.sub h1).congr (Eventually.of_forall fun s => (hEq s).symm)
  · rw [lawIntegral_eq h0 h1, lawIntegral_eq h0 h1,
      setIntegral_congr_fun measurableSet_Ioi (fun s _ => hEq s), integral_sub h0 h1]
    ring

private theorem lawPeanoA_difference {p L θ₁ θ₂ u q : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hL : 0 < L) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1)
    (hu : 0 < u) (hq : 0 < q) :
    let F (s : ℝ) := polyA (u * s) * scaledExpTail s q
    IntegrableOn (fun s => signedDensity p L s * F s) (Ioi 0) ∧
      samplingTail (lawPeanoKernel p L θ₂ u .a) 0 q - samplingTail (lawPeanoKernel p L θ₁ u .a) 0 q =
        -(θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, signedDensity p L s * F s := by
  let F (s : ℝ) := polyA (u * s) * scaledExpTail s q
  have h (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      IntegrableOn (fun s => lawDensity p L θ s * F s) (Ioi 0) ∧
        samplingTail (lawPeanoKernel p L θ u .a) 0 q = ∫ s : ℝ in Ioi 0, lawDensity p L θ s * F s := by
    obtain ⟨hI, hE⟩ := lawPeanoTail_sampling hp hp₂ hL hθ hu (t := 0) le_rfl hq .a
    simp only [mul_zero, Real.exp_zero, mul_one, lawPeanoDensity, densityPolynomial] at hI hE
    have hF (s : ℝ) : lawDensity p L θ s * polyA (u * s) * scaledExpTail s q =
        lawDensity p L θ s * F s := by dsimp only [F]; ring
    exact ⟨hI.congr (Eventually.of_forall hF), hE.trans (setIntegral_congr_fun measurableSet_Ioi (fun s _ => hF s))⟩
  have h0 : IntegrableOn (fun s => lineDensity p s * F s) (Ioi 0) := by
    simpa only [lawDensity, sub_zero, one_mul, zero_mul, add_zero] using (h 0 ⟨le_rfl, zero_le_one⟩).1
  have h1 : IntegrableOn (fun s => imageDensity p L s * F s) (Ioi 0) := by
    simpa only [lawDensity, sub_self, zero_mul, one_mul, zero_add] using (h 1 ⟨zero_le_one, le_rfl⟩).1
  rw [(h θ₂ hθ₂).2, (h θ₁ hθ₁).2]
  exact affineLaw_integral_difference h0 h1

theorem adjacentDiagonal_law_difference {p L θ₁ θ₂ u m : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (hL : 0 < L) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1)
    (hu : 0 < u) (hm : 0 < m) :
    IntegrableOn (fun s => signedDensity p L s * adjacentSourceResponse u m s) (Ioi 0) ∧
      adjacentDiagonal p L θ₂ u m - adjacentDiagonal p L θ₁ u m =
        (θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, signedDensity p L s * adjacentSourceResponse u m s := by
  let e := signedDensity p L
  let Q := outerSourceResponse u m
  let A (q s : ℝ) := polyA (u * s) * scaledExpTail s q
  obtain ⟨hI, hE⟩ := outerSourceLaw_difference (m := m) hp hp₂ hL hθ₁ hθ₂ hu
  obtain ⟨hmI, hmE⟩ := lawPeanoA_difference hp hp₂.le hL hθ₁ hθ₂ hu hm
  obtain ⟨huI, huE⟩ := lawPeanoA_difference hp hp₂.le hL hθ₁ hθ₂ hu hu
  have hEq (s : ℝ) : e s * adjacentSourceResponse u m s = e s * Q s - e s * A m s + e s * A u s := by
    unfold adjacentSourceResponse adjacentEffectiveMass adjacentBoseGap
    dsimp only [Q, A, outerSourceResponse]
    ring
  have hDiag (θ : ℝ) : adjacentDiagonal p L θ u m = adjacentSourceLaw p L θ u u m u +
      samplingTail (lawPeanoKernel p L θ u .a) 0 m - samplingTail (lawPeanoKernel p L θ u .a) 0 u := by
    have hShift (q : ℝ) : samplingTail (lawPeanoKernel p L θ u .a) 0 q =
        samplingHead (lawPeanoKernel p L θ u .a) q q := by
      rw [samplingTail_eq_shift, zero_add]
    unfold adjacentDiagonal adjacentSourceLaw
    rw [hShift m, hShift u]
    ring
  constructor
  · exact ((hI.sub hmI).add huI).congr (Eventually.of_forall fun s => (hEq s).symm)
  · rw [hDiag θ₂, hDiag θ₁, setIntegral_congr_fun measurableSet_Ioi (fun s _ => hEq s)]
    let F (s : ℝ) := e s * Q s
    let G (s : ℝ) := e s * A m s
    let H (s : ℝ) := e s * A u s
    change _ = (θ₂ - θ₁) * ∫ s : ℝ in Ioi 0, ((F - G) s + H s)
    have hF : IntegrableOn F (Ioi 0) := hI
    have hG : IntegrableOn G (Ioi 0) := hmI
    have hH : IntegrableOn H (Ioi 0) := huI
    rw [integral_add (hF.sub hG) hH]
    change _ = (θ₂ - θ₁) * ((∫ s : ℝ in Ioi 0, F s - G s) + ∫ s : ℝ in Ioi 0, H s)
    rw [integral_sub hF hG]
    dsimp only [F, G, H, e, Q, A]
    nlinarith only [hE, hmE, huE]

end ACS12.GammaMeasure

end AdjacentReturnDensity
