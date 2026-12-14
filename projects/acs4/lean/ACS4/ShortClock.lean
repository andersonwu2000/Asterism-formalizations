import ACS4.ShortDefs
import ACS4.ShortTwoBranch

/-!
# ShortClock: the radial clock (Lemma 3.9)

`1/d ≥ 1/d₀ + S²/4`, `∫dt/d ≤ π√d₀` and `ḋ ≤ -S/2`, valid across switches of the nearer label,
together with the time-reversed form (Lemma 3.9(b)).
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

theorem hasDerivAt_intervalIntegral_of_continuousOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) {a t : ℝ} (hsub : uIcc a t ⊆ U) :
    HasDerivAt (fun τ => ∫ σ in a..τ, f σ) (f t) t := by
  have ht : t ∈ U := hsub right_mem_uIcc
  have hint : IntervalIntegrable f MeasureTheory.volume a t := (hf.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    ((hf.stronglyMeasurableAtFilter hU) t ht) (hf.continuousAt (hU.mem_nhds ht))

theorem clock' {ρ ρ' ρ'' : Bool → ℝ → ℝ} {U : Set ℝ} {a c : ℝ} (hU : IsOpen U)
    (hac : a ≤ c) (hsub : Icc a c ⊆ U)
    (hρ : ∀ i, ∀ t ∈ U, HasDerivAt (ρ i) (ρ' i t) t)
    (hρ' : ∀ i, ∀ t ∈ Icc a c, HasDerivAt (ρ' i) (ρ'' i t) t)
    (hc'' : ∀ i, ContinuousOn (ρ'' i) (Icc a c))
    (hpos : ∀ i, ∀ t ∈ U, 0 < ρ i t)
    (hacc : ∀ t ∈ Ico a c, ∀ i, Out ρ ρ' i t → ρ'' i t ≤ -1 / (2 * ρ i t ^ 2))
    (hstart : ∀ i, Out ρ ρ' i a → ρ' i a ≤ 0) :
    (∀ t ∈ Icc a c, 1 / dminF ρ a + Sclock ρ a t ^ 2 / 4 ≤ 1 / dminF ρ t) ∧
    (∀ t ∈ Icc a c, Lclock ρ a t ≤ Real.pi * Real.sqrt (dminF ρ a)) ∧
    (∀ t ∈ Icc a c, ∀ i, Out ρ ρ' i t → ρ' i t ≤ -Sclock ρ a t / 2) ∧
    (∀ t ∈ Ioc a c, ∀ i, Inc ρ ρ' i t → ρ' i t ≤ -Sclock ρ a t / 2) := by
  have hρc : ∀ i, ContinuousOn (ρ i) U := fun i t ht => (hρ i t ht).continuousAt.continuousWithinAt
  have hdc : ContinuousOn (dminF ρ) U := ContinuousOn.inf (hρc false) (hρc true)
  have hdpos : ∀ t ∈ U, 0 < dminF ρ t := fun t ht => lt_min (hpos false t ht) (hpos true t ht)
  have hsubt : ∀ t ∈ Icc a c, uIcc a t ⊆ U := fun t ht => by
    rw [uIcc_of_le ht.1]
    exact (Icc_subset_Icc_right ht.2).trans hsub
  have hd2c : ContinuousOn (fun σ => 1 / dminF ρ σ ^ 2) U :=
    continuousOn_const.div (hdc.pow 2) (fun σ hσ => pow_ne_zero 2 (hdpos σ hσ).ne')
  have hd1c : ContinuousOn (fun σ => 1 / dminF ρ σ) U :=
    continuousOn_const.div hdc (fun σ hσ => (hdpos σ hσ).ne')
  have hS : ∀ t ∈ Icc a c, HasDerivAt (fun τ => Sclock ρ a τ) (1 / dminF ρ t ^ 2) t :=
    fun t ht => hasDerivAt_intervalIntegral_of_continuousOn hU hd2c (hsubt t ht)
  have hL : ∀ t ∈ Icc a c, HasDerivAt (fun τ => Lclock ρ a τ) (1 / dminF ρ t) t :=
    fun t ht => hasDerivAt_intervalIntegral_of_continuousOn hU hd1c (hsubt t ht)
  have hSc : ContinuousOn (fun τ => Sclock ρ a τ) (Icc a c) :=
    fun t ht => (hS t ht).continuousAt.continuousWithinAt
  have hLc : ContinuousOn (fun τ => Lclock ρ a τ) (Icc a c) :=
    fun t ht => (hL t ht).continuousAt.continuousWithinAt
  have hS0 : Sclock ρ a a = 0 := by simp [Sclock]
  have hL0 : Lclock ρ a a = 0 := by simp [Lclock]
  have hd0 : 0 < dminF ρ a := hdpos a (hsub ⟨le_rfl, hac⟩)
  have hρ'c : ∀ i, ContinuousOn (ρ' i) (Icc a c) :=
    fun i t ht => (hρ' i t ht).continuousAt.continuousWithinAt
  have hρIcc : ∀ i, ∀ t ∈ Icc a c, HasDerivAt (ρ i) (ρ' i t) t := fun i t ht => hρ i t (hsub ht)
  -- Step 1: the momentum bound
  have step1 := two_branch (ρ := ρ) (ρ' := ρ') (g := fun i t => -ρ' i t)
    (g' := fun i t => -ρ'' i t) (Λ := fun t => Sclock ρ a t / 2)
    (lam := fun t => 1 / dminF ρ t ^ 2 / 2) hac hρIcc
    (fun i t ht => (hρ' i t ht).neg)
    (fun t ht => (hS t ht).div_const 2)
    (fun i => (hc'' i).neg.sub (((hd2c.mono hsub)).div_const 2))
    (fun t ht i hi => by
      have hact := sb_act_of_out hi
      have := hacc t ht i hi
      show 1 / dminF ρ t ^ 2 / 2 ≤ -ρ'' i t
      rw [sb_dmin_eq hact]
      have e : -1 / (2 * ρ i t ^ 2) = -(1 / ρ i t ^ 2 / 2) := by ring
      linarith)
    (fun t ht i _ h => by
      show -ρ' (!i) t ≤ -ρ' i t
      linarith)
    (fun i hi => by
      show Sclock ρ a a / 2 ≤ -ρ' i a
      rw [hS0]
      have := hstart i hi
      linarith)
  obtain ⟨h1out, h1inc⟩ := step1
  have hmom : ∀ t ∈ Icc a c, ∀ i, Out ρ ρ' i t → ρ' i t ≤ -Sclock ρ a t / 2 := by
    intro t ht i hi
    have := h1out t ht i hi
    change Sclock ρ a t / 2 ≤ -ρ' i t at this
    linarith
  -- Step 2: the clock inequality
  have hρne : ∀ i, ∀ t ∈ Icc a c, ρ i t ≠ 0 := fun i t ht => (hpos i t (hsub ht)).ne'
  have step2 := two_branch (ρ := ρ) (ρ' := ρ') (g := fun i t => 1 / ρ i t - Sclock ρ a t ^ 2 / 4)
    (g' := fun i t => -ρ' i t / ρ i t ^ 2 - Sclock ρ a t * (1 / dminF ρ t ^ 2) / 2)
    (Λ := fun _ => 1 / dminF ρ a) (lam := fun _ => 0) hac hρIcc
    (fun i t ht => by
      have h1 := (hasDerivAt_const t (1 : ℝ)).div (hρIcc i t ht) (hρne i t ht)
      have h2 := ((hS t ht).pow 2).div_const 4
      refine (h1.sub h2).congr_deriv ?_
      field_simp
      ring)
    (fun t ht => hasDerivAt_const t _)
    (fun i => by
      have h1 : ContinuousOn (fun t => -ρ' i t / ρ i t ^ 2) (Icc a c) :=
        (hρ'c i).neg.div ((hρc i).mono hsub |>.pow 2) (fun t ht => pow_ne_zero 2 (hρne i t ht))
      have h2 : ContinuousOn (fun t => Sclock ρ a t * (1 / dminF ρ t ^ 2) / 2) (Icc a c) :=
        (hSc.mul (hd2c.mono hsub)).div_const 2
      exact (h1.sub h2).sub continuousOn_const)
    (fun t ht i hi => by
      have hact := sb_act_of_out hi
      have := hmom t ⟨ht.1, ht.2.le⟩ i hi
      show (0 : ℝ) ≤ -ρ' i t / ρ i t ^ 2 - Sclock ρ a t * (1 / dminF ρ t ^ 2) / 2
      rw [sb_dmin_eq hact]
      have hp := hpos i t (hsub ⟨ht.1, ht.2.le⟩)
      have e : -ρ' i t / ρ i t ^ 2 - Sclock ρ a t * (1 / ρ i t ^ 2) / 2
          = (-ρ' i t - Sclock ρ a t / 2) / ρ i t ^ 2 := by ring
      rw [e]
      exact div_nonneg (by linarith) (sq_nonneg _))
    (fun t ht i h _ => by
      show 1 / ρ (!i) t - Sclock ρ a t ^ 2 / 4 ≤ 1 / ρ i t - Sclock ρ a t ^ 2 / 4
      rw [← h])
    (fun i hi => by
      show 1 / dminF ρ a ≤ 1 / ρ i a - Sclock ρ a a ^ 2 / 4
      rw [hS0, sb_dmin_eq (sb_act_of_out hi)]
      norm_num)
  have hclock : ∀ t ∈ Icc a c, 1 / dminF ρ a + Sclock ρ a t ^ 2 / 4 ≤ 1 / dminF ρ t := by
    intro t ht
    obtain ⟨i, hi⟩ := exists_out ρ ρ' t
    have := step2.1 t ht i hi
    change 1 / dminF ρ a ≤ 1 / ρ i t - Sclock ρ a t ^ 2 / 4 at this
    rw [sb_dmin_eq (sb_act_of_out hi)]
    linarith
  -- Step 3: the arctan antiderivative
  set q := Real.sqrt (dminF ρ a) with hq
  have hqq : q * q = dminF ρ a := Real.mul_self_sqrt hd0.le
  have hqpos : 0 < q := Real.sqrt_pos.mpr hd0
  have hH : ∀ t ∈ Icc a c, HasDerivAt
      (fun τ => 2 * q * Real.arctan (q * Sclock ρ a τ / 2) - Lclock ρ a τ)
      (2 * q * (1 / (1 + (q * Sclock ρ a t / 2) ^ 2) * (q * (1 / dminF ρ t ^ 2) / 2))
        - 1 / dminF ρ t) t := by
    intro t ht
    have h1 := (((hS t ht).const_mul q).div_const 2).arctan
    exact (h1.const_mul (2 * q)).sub (hL t ht)
  have hHnn : ∀ t ∈ Icc a c, 0 ≤ 2 * q * (1 / (1 + (q * Sclock ρ a t / 2) ^ 2)
      * (q * (1 / dminF ρ t ^ 2) / 2)) - 1 / dminF ρ t := by
    intro t ht
    have hdt := hdpos t (hsub ht)
    have hc := hclock t ht
    set d := dminF ρ t with hd
    set S := Sclock ρ a t with hSdef
    have hD : 0 < 1 + (q * S / 2) ^ 2 := by positivity
    have key : d * (1 + (q * S / 2) ^ 2) ≤ q * q := by
      rw [hqq]
      have h1 : 0 < d * dminF ρ a := mul_pos hdt hd0
      have h2 := mul_le_mul_of_nonneg_left hc h1.le
      have e1 : d * dminF ρ a * (1 / dminF ρ a + S ^ 2 / 4) = d + d * dminF ρ a * S ^ 2 / 4 := by
        field_simp
      have e2 : d * dminF ρ a * (1 / d) = dminF ρ a := by field_simp
      rw [e1, e2] at h2
      have e3 : (q * S / 2) ^ 2 = (q * q) * S ^ 2 / 4 := by ring
      rw [e3, hqq]
      nlinarith
    have e : 2 * q * (1 / (1 + (q * S / 2) ^ 2) * (q * (1 / d ^ 2) / 2)) - 1 / d
        = (q * q - d * (1 + (q * S / 2) ^ 2)) / (d ^ 2 * (1 + (q * S / 2) ^ 2)) := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  have hmono : MonotoneOn (fun τ => 2 * q * Real.arctan (q * Sclock ρ a τ / 2) - Lclock ρ a τ)
      (Icc a c) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a c)
    · intro t ht
      exact ((hH t ht).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hH t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hHnn t ⟨ht.1.le, ht.2.le⟩
  refine ⟨hclock, ?_, hmom, ?_⟩
  · intro t ht
    have h := hmono ⟨le_rfl, hac⟩ ht ht.1
    simp only [hS0, hL0, mul_zero, zero_div, Real.arctan_zero, sub_zero] at h
    have hlt := Real.arctan_lt_pi_div_two (q * Sclock ρ a t / 2)
    have : 2 * q * Real.arctan (q * Sclock ρ a t / 2) ≤ Real.pi * q := by nlinarith
    linarith
  · intro t ht i hi
    have := h1inc t ht i hi
    change Sclock ρ a t / 2 ≤ -ρ' i t at this
    linarith

/-- Corollary of `clock'` (first conclusion): `d · S² ≤ 4`. Same hypotheses as `clock'`. -/
theorem clock_dS {ρ ρ' ρ'' : Bool → ℝ → ℝ} {U : Set ℝ} {a c : ℝ} (hU : IsOpen U)
    (hac : a ≤ c) (hsub : Icc a c ⊆ U)
    (hρ : ∀ i, ∀ t ∈ U, HasDerivAt (ρ i) (ρ' i t) t)
    (hρ' : ∀ i, ∀ t ∈ Icc a c, HasDerivAt (ρ' i) (ρ'' i t) t)
    (hc'' : ∀ i, ContinuousOn (ρ'' i) (Icc a c))
    (hpos : ∀ i, ∀ t ∈ U, 0 < ρ i t)
    (hacc : ∀ t ∈ Ico a c, ∀ i, Out ρ ρ' i t → ρ'' i t ≤ -1 / (2 * ρ i t ^ 2))
    (hstart : ∀ i, Out ρ ρ' i a → ρ' i a ≤ 0) :
    ∀ t ∈ Icc a c, dminF ρ t * Sclock ρ a t ^ 2 ≤ 4 := by
  intro t ht
  have h := (clock' hU hac hsub hρ hρ' hc'' hpos hacc hstart).1 t ht
  have hdt : 0 < dminF ρ t := lt_min (hpos false t (hsub ht)) (hpos true t (hsub ht))
  have hd0 : 0 < dminF ρ a :=
    lt_min (hpos false a (hsub ⟨le_rfl, hac⟩)) (hpos true a (hsub ⟨le_rfl, hac⟩))
  have h1 : 0 ≤ 1 / dminF ρ a := by positivity
  have h2 : Sclock ρ a t ^ 2 / 4 ≤ 1 / dminF ρ t := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hdt.le
  have e : dminF ρ t * (1 / dminF ρ t) = 1 := by field_simp
  rw [e] at h3
  linarith

/-- Time-reversed use of the clock on `[s, ts]` (reversal about `ts`): by `out_reverse` the
reversed `Out` labels are the original `Inc` labels, so only `Inc` is constrained. -/
theorem clock_rev {ρ ρ' ρ'' : Bool → ℝ → ℝ} {U : Set ℝ} {s ts : ℝ} (hU : IsOpen U)
    (hst : s ≤ ts) (hsub : Icc s ts ⊆ U)
    (hρ : ∀ i, ∀ t ∈ U, HasDerivAt (ρ i) (ρ' i t) t)
    (hρ' : ∀ i, ∀ t ∈ Icc s ts, HasDerivAt (ρ' i) (ρ'' i t) t)
    (hc'' : ∀ i, ContinuousOn (ρ'' i) (Icc s ts))
    (hpos : ∀ i, ∀ t ∈ U, 0 < ρ i t)
    (hacc : ∀ t ∈ Ioc s ts, ∀ i, Inc ρ ρ' i t → ρ'' i t ≤ -1 / (2 * ρ i t ^ 2))
    (hstart : ∀ i, Inc ρ ρ' i ts → 0 ≤ ρ' i ts) :
    ∫ τ in s..ts, 1 / dminF ρ τ ≤ Real.pi * Real.sqrt (dminF ρ ts) := by
  have hU' : IsOpen ((fun τ => ts - τ) ⁻¹' U) :=
    hU.preimage (continuous_const.sub continuous_id)
  have hmem : ∀ τ ∈ Icc 0 (ts - s), ts - τ ∈ Icc s ts :=
    fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have key := clock' (ρ := fun i τ => ρ i (ts - τ)) (ρ' := fun i τ => -ρ' i (ts - τ))
    (ρ'' := fun i τ => ρ'' i (ts - τ)) (U := (fun τ => ts - τ) ⁻¹' U) (a := 0) (c := ts - s)
    hU' (by linarith) (fun τ hτ => hsub (hmem τ hτ))
    (fun i τ hτ => (hρ i (ts - τ) hτ).comp_const_sub ts τ)
    (fun i τ hτ => by
      have h1 := (hρ' i (ts - τ) (hmem τ hτ)).comp_const_sub ts τ
      have h2 : HasDerivAt (fun x => -ρ' i (ts - x)) (-(-ρ'' i (ts - τ))) τ := h1.neg
      rwa [neg_neg] at h2)
    (fun i => (hc'' i).comp (continuous_const.sub continuous_id).continuousOn
      (fun τ hτ => hmem τ hτ))
    (fun i τ hτ => hpos i (ts - τ) hτ)
    (fun τ hτ i hi => by
      have hi' := (out_reverse ρ ρ' ts τ i).mp hi
      exact hacc (ts - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ i hi')
    (fun i hi => by
      have hi' := (out_reverse ρ ρ' ts 0 i).mp hi
      rw [sub_zero] at hi'
      have := hstart i hi'
      show -ρ' i (ts - 0) ≤ 0
      rw [sub_zero]
      linarith)
  have h2 := key.2.1 (ts - s) ⟨by linarith, le_rfl⟩
  have e1 : Lclock (fun i τ => ρ i (ts - τ)) 0 (ts - s) = ∫ τ in s..ts, 1 / dminF ρ τ := by
    unfold Lclock
    have : ∀ τ, dminF (fun i τ => ρ i (ts - τ)) τ = dminF ρ (ts - τ) := fun τ => rfl
    simp only [this]
    rw [intervalIntegral.integral_comp_sub_left (fun x => 1 / dminF ρ x) ts]
    simp
  have e2 : dminF (fun i τ => ρ i (ts - τ)) 0 = dminF ρ ts := by
    show dminF ρ (ts - 0) = _
    rw [sub_zero]
  rw [e1, e2] at h2
  exact h2

end ACS4.Short
