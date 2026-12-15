import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coarse constants by one-variable comparisons. -/
namespace ACS12
open Set

private theorem endpoint_rise {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∀ t ∈ Icc 0 x, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo 0 x, 0 < g t) : f 0 < f x := by
  have hm : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hf t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      exact hg t ht
  exact hm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx

private theorem arctan_bounds {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 3 < Real.arctan x ∧ Real.arctan x < x - x ^ 3 / 3 + x ^ 5 / 5 := by
  let p (t : ℝ) := t - t ^ 3 / 3
  have h (t : ℝ) : HasDerivAt p (1 - t ^ 2) t := by
    refine ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)).congr_deriv ?_
    simp [id_eq]
  have h₁ := endpoint_rise hx (fun t _ => (Real.hasDerivAt_arctan t).sub (h t)) (by
    intro t ht
    have ht₀ := ht.1
    change 0 < 1 / (1 + t ^ 2) - (1 - t ^ 2)
    have hd : 0 < 1 + t ^ 2 := by positivity
    field_simp
    nlinarith only [show 0 < t ^ 4 by positivity])
  have h₂ := endpoint_rise hx (fun t _ =>
    ((h t).add (((hasDerivAt_id t).pow 5).div_const 5)).sub (Real.hasDerivAt_arctan t)) (by
    intro t ht
    have ht₀ := ht.1
    norm_num [id_eq]
    have hd : 0 < 1 + t ^ 2 := by positivity
    field_simp
    nlinarith only [show 0 < t ^ 6 by positivity])
  norm_num [p] at h₁ h₂
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

/-- Machin's identity and the first two alternating bounds for the arctangent. -/
theorem pi_bounds : (314:ℝ)/100 < Real.pi ∧ Real.pi < 22/7 := by
  obtain ⟨h₁,h₂⟩ := arctan_bounds (by norm_num : 0 < (5:ℝ)⁻¹)
  obtain ⟨h₃,h₄⟩ := arctan_bounds (by norm_num : 0 < (239:ℝ)⁻¹)
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h]

theorem pi_lower : (314:ℝ)/100 < Real.pi := pi_bounds.1
theorem pi_upper : Real.pi < 22/7 := pi_bounds.2

/-- Integrate the two bounds on the residual term of 2/(1-t²). -/
theorem log_ratio_bounds {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    2*x + 2*x^3/3 < Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) < 2*x + 2*x^3/3 + 2*x^5/(5*(1-x^2)) := by
  let f (t : ℝ) := Real.log (1+t) - Real.log (1-t)
  have h (t : ℝ) (ht : t ∈ Icc 0 x) :
      HasDerivAt f (2+2*t^2+2*t^4/(1-t^2)) t := by
    have ha : 0 < 1+t := by linarith only [ht.1]
    have hb : 0 < 1-t := by linarith only [ht.2,hx']
    refine ((((hasDerivAt_id t).const_add 1).log ha.ne').sub
      (((hasDerivAt_id t).const_sub 1).log hb.ne')).congr_deriv ?_
    simp only [id_eq]
    rw [show (1:ℝ)-t^2=(1-t)*(1+t) by ring]
    field_simp
    ring
  let g (t : ℝ) := 2*t + 2*t^3/3
  have hg (t : ℝ) : HasDerivAt g (2+2*t^2) t := by
    have h := hasDerivAt_id t
    refine ((h.const_mul 2).add (((h.pow 3).const_mul 2).div_const 3)).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  let r (t : ℝ) := 2*t^5/(5*(1-x^2))
  have hd : 0 < 1-x^2 := by nlinarith only [hx,hx']
  have hr (t : ℝ) : HasDerivAt r (2*t^4/(1-x^2)) t := by
    refine ((((hasDerivAt_id t).pow 5).const_mul 2).div_const (5*(1-x^2))).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hl := endpoint_rise hx (fun t ht => (h t ht).sub (hg t)) (by
    intro t ht
    have ht₀ := ht.1
    have hm : 0 < 1-t^2 := by nlinarith only [ht.1,ht.2,hx']
    exact sub_pos.mpr (lt_add_of_pos_right _ (by positivity)))
  have hu := endpoint_rise hx (fun t ht => ((hg t).add (hr t)).sub (h t ht)) (by
    intro t ht
    have ht₀ := ht.1
    have hlt : 1-x^2 < 1-t^2 := by nlinarith only [ht.1,ht.2]
    exact sub_pos.mpr (add_lt_add_right (div_lt_div_of_pos_left (by positivity) hd hlt) _))
  rw [Real.log_div (by positivity) (sub_pos.mpr hx').ne']
  change g x < f x ∧ f x < g x + r x
  have h0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g]
  have hr0 : r 0 = 0 := by simp [r]
  simp only [Pi.sub_apply, Pi.add_apply, h0, hg0, hr0] at hl hu
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem log_two_bounds : (69:ℝ)/100 < Real.log 2 ∧ Real.log 2 < 2773/4000 := by
  have h := log_ratio_bounds (show (0 : ℝ) < 1/3 by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith only [h.1,h.2]

theorem log_two_lower : (69:ℝ)/100 < Real.log 2 := log_two_bounds.1
theorem log_two_upper : Real.log 2 < 25/36 := by linarith only [log_two_bounds.2]

theorem log_quarter_bounds :
    (223:ℝ)/1000 < Real.log (5/4) ∧ Real.log (5/4) < 279/1250 := by
  have h := log_ratio_bounds (show (0 : ℝ) < 1/9 by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith only [h.1,h.2]

theorem log_five_upper : Real.log 5 < 161 / 100 := by
  have h : Real.log 5 = 2*Real.log 2 + Real.log (5/4) := by
    rw [show (5:ℝ) = (2*2)*(5/4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring_nf
  linarith only [h,log_two_bounds.2, log_quarter_bounds.2]

theorem log_ten_upper : Real.log 10 < 231 / 100 := by
  have h : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith only [h,log_two_upper,log_five_upper]
end ACS12
