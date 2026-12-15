import ACS12.Quartic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! Sine tangents and the quartic energy bound. -/

section ConcaveSupport

namespace ACS12

theorem concave_tangent_upper {s : Set ℝ} {f : ℝ → ℝ} {x y d : ℝ}
    (h : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f d y) :
    f x ≤ f y + d * (x - y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hS := h.le_slope_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hS
    linarith only [hS]
  · simp
  · have hS := h.slope_le_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hS
    linarith only [hS]

end ACS12

end ConcaveSupport

section QuarticCotSeries

namespace ACS12.NativeCells

open Set Filter
open scoped Topology

noncomputable def quarticLogSinc (y : ℝ) : ℝ := Real.log (Real.sin (Real.pi*y)/y)

noncomputable def quarticLogSincSlope (y : ℝ) : ℝ :=
  Real.pi*Real.cos (Real.pi*y)/Real.sin (Real.pi*y)-1/y

noncomputable def quarticLogSincCurvature (y : ℝ) : ℝ :=
  1/y^2-Real.pi^2/(Real.sin (Real.pi*y))^2

private theorem quarticSin_pos {y : ℝ} (hy : 0 < y) (hY : y < 1/2) :
    0 < Real.sin (Real.pi*y) := by
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy)
  nlinarith only [Real.pi_pos,mul_lt_mul_of_pos_left hY Real.pi_pos]

theorem quarticLogSinc_hasDerivAt {y : ℝ} (hy : 0 < y) (hY : y < 1/2) :
    HasDerivAt quarticLogSinc (quarticLogSincSlope y) y := by
  have hSin := quarticSin_pos hy hY
  have hd := hasDerivAt_id y
  have hDiv := (hd.const_mul Real.pi).sin.div hd hy.ne'
  have h := hDiv.log (div_pos hSin hy).ne'
  refine h.congr_deriv ?_
  simp only [quarticLogSincSlope,Pi.div_apply,id_eq,mul_one]
  field_simp [hy.ne',hSin.ne']

theorem quarticLogSincSlope_hasDerivAt {y : ℝ} (hy : 0 < y) (hY : y < 1/2) :
    HasDerivAt quarticLogSincSlope (quarticLogSincCurvature y) y := by
  have hSin := quarticSin_pos hy hY
  have hd := hasDerivAt_id y
  have hPi := hd.const_mul Real.pi
  have h := ((hPi.cos.const_mul Real.pi).div hPi.sin hSin.ne').sub ((hasDerivAt_const y (1:ℝ)).div hd hy.ne')
  refine h.congr_deriv ?_
  simp only [quarticLogSincCurvature,id_eq,mul_one,zero_mul,zero_sub]
  have hTrig : Real.pi*(-Real.sin (Real.pi*y)*Real.pi)*Real.sin (Real.pi*y) -
      Real.pi*Real.cos (Real.pi*y)*(Real.cos (Real.pi*y)*Real.pi) = -Real.pi^2 := by
    linear_combination -(Real.pi^2)*Real.sin_sq_add_cos_sq (Real.pi*y)
  rw [hTrig]
  ring

noncomputable def quarticCotTerm (n : ℕ) (y : ℝ) : ℝ :=
  2*y/(((n:ℝ)+1)^2-y^2)

noncomputable def quarticCotCurvatureTerm (n : ℕ) (y : ℝ) : ℝ :=
  2*(((n:ℝ)+1)^2+y^2)/(((n:ℝ)+1)^2-y^2)^2

private theorem quarticCot_den_lower (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (-(1/2):ℝ) (1/2)) :
    (3/4)*((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^2-y^2 := by
  have hN : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
  have hY : y^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2.le) (show 0 ≤ 1/2+y by linarith only [hy.1])]
  linarith only [hN,hY]

private theorem quarticCotTerm_deriv (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt (quarticCotTerm n) (quarticCotCurvatureTerm n y) y := by
  have hDen : 0 < ((n:ℝ)+1)^2-y^2 :=
    (mul_pos (by norm_num) (by positivity)).trans_le (quarticCot_den_lower n hy)
  have hd := hasDerivAt_id y
  have h := (hd.const_mul 2).div ((hd.pow 2).const_sub (((n:ℝ)+1)^2)) hDen.ne'
  refine h.congr_deriv ?_
  simp only [quarticCotCurvatureTerm,id_eq,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [hDen.ne']
  ring

private theorem quarticCot_curvature_bound (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (-(1/2):ℝ) (1/2)) :
    ‖quarticCotCurvatureTerm n y‖ ≤ 5/((n:ℝ)+1)^2 := by
  let r := ((n:ℝ)+1)^2
  have hr : 0 < r := by unfold r; positivity
  have hD : (3/4)*r ≤ r-y^2 := quarticCot_den_lower n hy
  have hD₀ : 0 < r-y^2 := (mul_pos (by norm_num) hr).trans_le hD
  have hNum : 2*(r+y^2) ≤ (5/2)*r := by linarith only [hD]
  have hDen := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4)*r) hD 2
  unfold quarticCotCurvatureTerm
  change ‖2*(r+y^2)/(r-y^2)^2‖ ≤ 5/r
  rw [Real.norm_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (pow_pos hD₀ _) hr).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hNum hr.le,hDen,sq_nonneg r]

private theorem quarticCot_inverse_square_hasSum :
    HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (Real.pi^2/6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa [Nat.cast_add,Finset.sum_range_succ] using h

private theorem quarticCot_majorant_summable : Summable (fun n : ℕ => 5/((n:ℝ)+1)^2) := by
  simpa only [mul_one_div,mul_one] using quarticCot_inverse_square_hasSum.summable.mul_left (5:ℝ)

theorem quarticCotTerm_summable {y : ℝ} (hy : 0 < y) (hY : y < 1/2) :
    Summable (fun n => quarticCotTerm n y) := by
  have h0 : (0:ℝ) ∈ Ioo (-(1/2):ℝ) (1/2) := by norm_num
  have hS : Summable (fun n => quarticCotTerm n 0) := by simp [quarticCotTerm]
  have hMem : y ∈ Ioo (-(1/2):ℝ) (1/2) := ⟨(by norm_num : (-(1/2):ℝ) < 0).trans hy,hY⟩
  exact summable_of_summable_hasDerivAt_of_isPreconnected quarticCot_majorant_summable isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n _ h => quarticCotTerm_deriv n h)
    (fun n _ h => quarticCot_curvature_bound n h) h0 hS hMem

theorem quarticCotCurvatureTerm_summable {y : ℝ} (hy : 0 < y) (hY : y < 1/2) :
    Summable (fun n => quarticCotCurvatureTerm n y) := by
  have hMem : y ∈ Ioo (-(1/2):ℝ) (1/2) := ⟨(by norm_num : (-(1/2):ℝ) < 0).trans hy,hY⟩
  exact Summable.of_norm_bounded quarticCot_majorant_summable (fun n => quarticCot_curvature_bound n hMem)

theorem quarticCotCurvatureTerm_zero_hasSum :
    HasSum (fun n => quarticCotCurvatureTerm n 0) (Real.pi^2/3) := by
  convert quarticCot_inverse_square_hasSum.mul_left (2:ℝ) using 1
  · funext n
    unfold quarticCotCurvatureTerm
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_zero]
    field_simp [show (n:ℝ)+1 ≠ 0 by positivity]
  · ring

theorem quarticCotCurvatureTerm_tsum_zero :
    (∑' n, quarticCotCurvatureTerm n 0) = Real.pi^2/3 := quarticCotCurvatureTerm_zero_hasSum.tsum_eq

theorem quarticLogSincSlope_eq_neg_tsum {y : ℝ} (hy : 0 < y) (hY : y < 1/2) :
    quarticLogSincSlope y = -(∑' n, quarticCotTerm n y) := by
  have hz : (y:ℂ) ∈ Complex.integerComplement := by
    intro hz
    obtain ⟨k,hk⟩ := hz
    have hR := congrArg Complex.re hk
    simp only [Complex.intCast_re,Complex.ofReal_re] at hR
    have hk₀ : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < (k:ℝ) by linarith only [hy,hR])
    have hk₁ : 1 ≤ k := by omega
    have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk₁
    linarith only [hY,hR,hkR]
  have hBoth : y ∈ Ioo (-(1/2):ℝ) (1/2) := ⟨(by norm_num : (-(1/2):ℝ) < 0).trans hy,hY⟩
  have hTerm (n : ℕ) : cotTerm (y:ℂ) n = -(quarticCotTerm n y:ℂ) := by
    have hn : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hm : y-((n:ℝ)+1) ≠ 0 := by linarith only [hY,hn]
    have hp : y+((n:ℝ)+1) ≠ 0 := by positivity
    have hDen : 0 < ((n:ℝ)+1)^2-y^2 :=
      (mul_pos (by norm_num) (by positivity)).trans_le (quarticCot_den_lower n hBoth)
    have hR : 1/(y-((n:ℝ)+1))+1/(y+((n:ℝ)+1)) = -quarticCotTerm n y := by
      unfold quarticCotTerm
      field_simp [hm,hp,hDen.ne']
      ring
    unfold cotTerm
    exact_mod_cast hR
  have hC := cot_series_rep' hz
  change (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*(y:ℂ))-1/(y:ℂ) = ∑' n, cotTerm (y:ℂ) n at hC
  simp_rw [hTerm, ← Complex.ofReal_neg] at hC
  rw [← Complex.ofReal_tsum,tsum_neg,Complex.cot_eq_cos_div_sin] at hC
  apply Complex.ofReal_injective
  simpa only [quarticLogSincSlope, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_cos, Complex.ofReal_sin, mul_div_assoc] using hC

theorem quarticLogSincCurvature_eq_neg_tsum {y : ℝ} (hy : 0 < y) (hY : y < 1/2) :
    quarticLogSincCurvature y = -(∑' n, quarticCotCurvatureTerm n y) := by
  have h0 : (0:ℝ) ∈ Ioo (-(1/2):ℝ) (1/2) := by norm_num
  have hS : Summable (fun n => quarticCotTerm n 0) := by simp [quarticCotTerm]
  have hMem : y ∈ Ioo (-(1/2):ℝ) (1/2) := ⟨(by norm_num : (-(1/2):ℝ) < 0).trans hy,hY⟩
  have hD := (hasDerivAt_tsum_of_isPreconnected quarticCot_majorant_summable isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n _ h => quarticCotTerm_deriv n h)
    (fun n _ h => quarticCot_curvature_bound n h) h0 hS hMem).neg
  have hEq : (fun z => -(∑' n, quarticCotTerm n z)) =ᶠ[𝓝 y] quarticLogSincSlope := by
    filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ Ioo (0:ℝ) (1/2) from ⟨hy,hY⟩)] with z hz
    exact (quarticLogSincSlope_eq_neg_tsum hz.1 hz.2).symm
  exact (quarticLogSincSlope_hasDerivAt hy hY).unique (hD.congr_of_eventuallyEq hEq.symm)

end ACS12.NativeCells

end QuarticCotSeries

section QuarticErrors

namespace ACS12.NativeCells

noncomputable def quarticReverseEntropy {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  -(∑ i,Real.log ((n:ℝ)*w i))/(n:ℝ)
noncomputable def quarticWidthVariance {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  (∑ i,(w i-1/(n:ℝ))^2)/(n:ℝ)
noncomputable def quarticErrorA {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  7*quarticReverseEntropy w+(23/2)*quarticWidthVariance w
noncomputable def quarticErrorB {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  quarticReverseEntropy w+2*quarticWidthVariance w

theorem quarticReverseEntropy_eq {n : ℕ} {w : Fin n → ℝ} (hW : ∑ i,w i=1) :
    quarticReverseEntropy w = (∑ i : Fin n, ((n:ℝ)*w i-1-Real.log ((n:ℝ)*w i)))/(n:ℝ) := by
  unfold quarticReverseEntropy
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hW,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self,zero_sub]

theorem quarticError_nonneg {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i,0<w i) (hW : ∑ i,w i=1) :
    0 ≤ quarticErrorA w ∧ 0 ≤ quarticErrorB w ∧ quarticErrorB w ≤ 4*quarticErrorA w/23 := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hR : 0 ≤ quarticReverseEntropy w := by
    rw [quarticReverseEntropy_eq hW]
    apply div_nonneg (Finset.sum_nonneg _) hN.le
    intro i _
    linarith [Real.log_le_sub_one_of_pos (mul_pos hN (hw i))]
  have hV : 0 ≤ quarticWidthVariance w := by unfold quarticWidthVariance; positivity
  unfold quarticErrorA quarticErrorB
  constructor
  · positivity
  constructor
  · positivity
  · nlinarith

end ACS12.NativeCells

end QuarticErrors

section QuarticSineTangents

namespace ACS12.NativeCells
open Set

private theorem cot_curvature_mono (n : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    quarticCotCurvatureTerm n x ≤ quarticCotCurvatureTerm n y := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hk : (1:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hdx : 0 < ((n:ℝ)+1)^2-x^2 := by nlinarith
  have hdy : 0 < ((n:ℝ)+1)^2-y^2 := by nlinarith
  have hsq : x^2 ≤ y^2 := pow_le_pow_left₀ hx hxy 2
  have he (t : ℝ) (ht : ((n:ℝ)+1)^2-t^2 ≠ 0) :
      quarticCotCurvatureTerm n t = 2/(((n:ℝ)+1)^2-t^2)+
        4*t^2/(((n:ℝ)+1)^2-t^2)^2 := by
    unfold quarticCotCurvatureTerm
    field_simp
    ring
  rw [he x hdx.ne',he y hdy.ne']
  gcongr

private theorem cot_normalized_mono (n : ℕ) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    2*quarticCotTerm n x/x+quarticCotCurvatureTerm n x ≤
      2*quarticCotTerm n y/y+quarticCotCurvatureTerm n y := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hk : (1:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hdy : 0 < ((n:ℝ)+1)^2-y^2 := by nlinarith
  have hs := pow_le_pow_left₀ hx.le hxy 2
  have he (t : ℝ) (ht : t ≠ 0) :
      2*quarticCotTerm n t/t = 4/(((n:ℝ)+1)^2-t^2) := by
    unfold quarticCotTerm
    field_simp
    norm_num
  rw [he x hx.ne',he y hy0.ne']
  apply add_le_add _ (cot_curvature_mono n hx.le hxy hy)
  gcongr

private theorem quarticSlope_quarter : quarticLogSincSlope (1/4) = Real.pi-4 := by
  unfold quarticLogSincSlope
  rw [show Real.pi*((1:ℝ)/4)=Real.pi/4 by ring,Real.sin_pi_div_four,Real.cos_pi_div_four]
  field_simp

private theorem quarticCurvature_quarter : quarticLogSincCurvature (1/4) = 16-2*Real.pi^2 := by
  have hs : Real.sin (Real.pi/4)^2 = 1/2 := by
    have hh := Real.cos_two_mul_eq_one_sub (Real.pi/4)
    rw [show 2*(Real.pi/4)=Real.pi/2 by ring,Real.cos_pi_div_two] at hh
    linarith
  unfold quarticLogSincCurvature
  rw [show Real.pi*((1:ℝ)/4)=Real.pi/4 by ring,hs]
  ring

/-- Both curvature bounds come from the same positive cotangent series. -/
theorem quarticLogSinc_curvature_bounds {y : ℝ} (hy : 0 < y) (hycap : y ≤ 1/4) :
    -4 ≤ quarticLogSincCurvature y ∧ quarticLogSincCurvature y ≤ -Real.pi^2/3 := by
  have hyhalf : y < 1/2 := by linarith
  have h0 := quarticCotCurvatureTerm_zero_hasSum.summable
  have hY := quarticCotCurvatureTerm_summable hy hyhalf
  have hQ := quarticCotCurvatureTerm_summable (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2)
  have hlo := h0.tsum_le_tsum (fun n => cot_curvature_mono n le_rfl hy.le hycap) hY
  have hhi := hY.tsum_le_tsum (fun n => cot_curvature_mono n hy.le hycap le_rfl) hQ
  rw [quarticCotCurvatureTerm_tsum_zero] at hlo
  have ey := quarticLogSincCurvature_eq_neg_tsum hy hyhalf
  have eq := quarticLogSincCurvature_eq_neg_tsum (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2)
  rw [quarticCurvature_quarter] at eq
  constructor
  · nlinarith [pow_le_pow_left₀ Real.pi_pos.le ACS12.pi_upper.le 2]
  · linarith

theorem quarticLogSinc_perspective_curvature {y : ℝ} (hy : 0 < y) (hycap : y ≤ 1/4) :
    0 ≤ 2*quarticLogSincSlope y+y*quarticLogSincCurvature y+(54/5)*y := by
  have hsum (t : ℝ) (ht : 0 < t) (htcap : t ≤ 1/4) :
      Summable (fun n => 2*quarticCotTerm n t/t+quarticCotCurvatureTerm n t) :=
    ((quarticCotTerm_summable ht (by linarith)).mul_left 2 |>.div_const t).add
      (quarticCotCurvatureTerm_summable ht (by linarith))
  have hid (t : ℝ) (ht : 0 < t) (htcap : t ≤ 1/4) :
      (∑' n : ℕ, (2*quarticCotTerm n t/t+quarticCotCurvatureTerm n t)) =
        -2*quarticLogSincSlope t/t-quarticLogSincCurvature t := by
    rw [Summable.tsum_add (((quarticCotTerm_summable ht (by linarith)).mul_left 2).div_const t)
      (quarticCotCurvatureTerm_summable ht (by linarith)),tsum_div_const,tsum_mul_left,
      quarticLogSincSlope_eq_neg_tsum ht (by linarith),
      quarticLogSincCurvature_eq_neg_tsum ht (by linarith)]
    ring
  have hh := (hsum y hy hycap).tsum_le_tsum
    (fun n => cot_normalized_mono n hy hycap le_rfl)
    (hsum (1/4) (by norm_num) le_rfl)
  rw [hid y hy hycap,hid (1/4) (by norm_num) le_rfl,
    quarticSlope_quarter,quarticCurvature_quarter] at hh
  have hpi : -2*(Real.pi-4)/(1/4)-(16-2*Real.pi^2) ≤ (54:ℝ)/5 := by
    nlinarith [pow_le_pow_left₀ Real.pi_pos.le ACS12.pi_upper.le 2, ACS12.pi_lower]
  have hb := hh.trans hpi
  have hm := mul_le_mul_of_nonneg_right hb hy.le
  field_simp at hm
  nlinarith

theorem quarticSineDeficit_lower {n : ℕ} (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ 1/4) (hW : ∑ i, w i = 1) :
    ((∑ i, let u := (n:ℝ)*w i; (u*Real.log u-u+1) -
      (9/5)*(u-1)^2*(u+2)/(n:ℝ)^2)/(n:ℝ)) ≤ quarticSineDeficit w := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  let x : ℝ := 1/n
  let k : ℝ := 9/5
  let f : ℝ → ℝ := fun y => y*quarticLogSinc y+k*y^3
  let f' : ℝ → ℝ := fun y => quarticLogSinc y+y*quarticLogSincSlope y+3*k*y^2
  let f'' : ℝ → ℝ := fun y => 2*quarticLogSincSlope y+y*quarticLogSincCurvature y+6*k*y
  have hx : x ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by dsimp [x]; positivity, (div_le_iff₀ hN).mpr (by linarith)⟩
  have hD (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) : HasDerivAt f (f' y) y := by
    refine (((hasDerivAt_id y).mul (quarticLogSinc_hasDerivAt hy.1 (by linarith [hy.2]))).add
      (((hasDerivAt_id y).pow 3).const_mul k)).congr_deriv ?_; dsimp [f,f']; ring
  have hDD (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) : HasDerivAt f' (f'' y) y := by
    refine (((quarticLogSinc_hasDerivAt hy.1 (by linarith [hy.2])).add
      ((hasDerivAt_id y).mul (quarticLogSincSlope_hasDerivAt hy.1 (by linarith [hy.2])))).add
      (((hasDerivAt_id y).pow 2).const_mul (3*k))).congr_deriv ?_; dsimp [f',f'']; ring
  have hconv : ConvexOn ℝ (Ioc (0:ℝ) (1/4)) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc _ _)
      (fun y hy => (hD y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hD y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => (hDD y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    have hy' : y ∈ Ioc (0:ℝ) (1/4) := interior_subset hy
    simpa [f'',k,show (6:ℝ)*(9/5)=54/5 by norm_num] using quarticLogSinc_perspective_curvature hy'.1 hy'.2
  have htan (i : Fin n) : f x+f' x*(w i-x) ≤ f (w i) := by
    have hh := ACS12.concave_tangent_upper hconv.neg ⟨hw i,hcap i⟩ hx (hD x hx).neg
    change -f (w i) ≤ -f x+(-f' x)*(w i-x) at hh
    linarith
  have hbal : ∑ i : Fin n, (w i-x) = 0 := by
    simp [Finset.sum_sub_distrib,hW,x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hN.ne']
  have hsum : (n:ℝ)*f x ≤ ∑ i, f (w i) := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ:Finset (Fin n))) => htan i)
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,hbal] using hh
  have hs (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) : 0 < Real.sin (Real.pi*y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1)
      (by nlinarith [Real.pi_pos,hy.2])
  have he (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) :
      f y = y*Real.log (Real.sin (Real.pi*y))-y*Real.log y+k*y^3 := by
    dsimp [f,quarticLogSinc]
    rw [Real.log_div (hs y hy).ne' hy.1.ne']
    ring
  have hFsum : (∑ i, f (w i)) =
      (∑ i, w i*Real.log (Real.sin (Real.pi*w i))) -
      (∑ i, w i*Real.log (w i)) + k*(∑ i, w i^3) := by
    simp_rw [he _ ⟨hw _,hcap _⟩]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  have hFx : (n:ℝ)*f x = Real.log (Real.sin (Real.pi/n))+Real.log (n:ℝ)+k/(n:ℝ)^2 := by
    rw [he x hx]
    dsimp [x]
    rw [show Real.pi*(1/(n:ℝ))=Real.pi/n by ring,Real.log_div (by norm_num) hN.ne',Real.log_one]
    field_simp
    ring
  have hTerm (i : Fin n) :
      (((n:ℝ)*w i)*Real.log ((n:ℝ)*w i)-(n:ℝ)*w i+1-
        k*((n:ℝ)*w i-1)^2*((n:ℝ)*w i+2)/(n:ℝ)^2)/(n:ℝ) =
      w i*Real.log (w i)+w i*Real.log (n:ℝ)-w i+1/(n:ℝ)-k*w i^3+
        3*k*w i/(n:ℝ)^2-2*k/(n:ℝ)^3 := by
    rw [Real.log_mul hN.ne' (hw i).ne']
    field_simp
    ring
  have hL : ((∑ i, let u := (n:ℝ)*w i; (u*Real.log u-u+1) -
      k*(u-1)^2*(u+2)/(n:ℝ)^2)/(n:ℝ)) =
      (∑ i, w i*Real.log (w i))+Real.log (n:ℝ)-k*(∑ i,w i^3)+k/(n:ℝ)^2 := by
    calc
      _ = ∑ i, (w i*Real.log (w i)+w i*Real.log (n:ℝ)-w i+1/(n:ℝ)-k*w i^3+
          3*k*w i/(n:ℝ)^2-2*k/(n:ℝ)^3) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => hTerm i)
      _ = _ := by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
          ← Finset.mul_sum,← Finset.sum_div,hW,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        ring
  change _ ≤ quarticSineDeficit w
  rw [show (9:ℝ)/5=k from rfl,hL]
  rw [hFsum,hFx] at hsum
  unfold quarticSineDeficit
  linarith

end ACS12.NativeCells

end QuarticSineTangents

section QuarticRankLogBounds

namespace ACS12.NativeCells
open Set

noncomputable def quarticLogGauge (y : ℝ) : ℝ :=
  quarticPolyLog y+4*quarticLogSinc y-Real.log 45

noncomputable def quarticLogGaugeSlope (y : ℝ) : ℝ :=
  -2*y/(1-y^2)+22*y/(1+11*y^2)+4*quarticLogSincSlope y

noncomputable def quarticLogGaugeCurvature (y : ℝ) : ℝ :=
  -2*(1+y^2)/(1-y^2)^2+22*(1-11*y^2)/(1+11*y^2)^2+4*quarticLogSincCurvature y

theorem quarticLogGauge_eq_row {y : ℝ} (hy : 0 < y) (hycap : y ≤ 1/4) :
    quarticLogGauge y = Real.log (analyticRow 4 y⁻¹)+4*Real.log (Real.sin (Real.pi*y)) := by
  have hs : 0 < Real.sin (Real.pi*y) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hy) (by nlinarith [Real.pi_pos])
  rw [quarticLogGauge,quarticLogSinc,Real.log_div hs.ne' hy.ne',quartic_log_row_inverse hy hycap]
  ring

theorem quarticLogGauge_hasDerivAt {y : ℝ} (hy : y ∈ Ioc (0:ℝ) (1/4)) :
    HasDerivAt quarticLogGauge (quarticLogGaugeSlope y) y := by
  exact ((quarticPolyLog_deriv ⟨hy.1.le,hy.2⟩).add
    ((quarticLogSinc_hasDerivAt hy.1 (by linarith [hy.2])).const_mul 4)).sub_const _

theorem quarticLogGaugeSlope_hasDerivAt {y : ℝ} (hy : y ∈ Ioc (0:ℝ) (1/4)) :
    HasDerivAt quarticLogGaugeSlope (quarticLogGaugeCurvature y) y := by
  have hsq : y^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ hy.1.le hy.2 2
  have hm : 0 < 1-y^2 := by nlinarith
  have hp : 0 < 1+11*y^2 := by positivity
  have hd := hasDerivAt_id y
  have hd2 := hd.pow 2
  have h1 := (hd.const_mul (-2)).div (hd2.const_sub 1) hm.ne'
  have h2 := (hd.const_mul 22).div ((hd2.const_mul 11).const_add 1) hp.ne'
  have h3 := (quarticLogSincSlope_hasDerivAt hy.1 (by linarith [hy.2])).const_mul 4
  refine ((h1.add h2).add h3).congr_deriv ?_; dsimp [quarticLogGaugeSlope,quarticLogGaugeCurvature];
    field_simp; ring

theorem quarticLogGauge_curvature_le {y : ℝ} (hy : y ∈ Ioc (0:ℝ) (1/4)) :
    quarticLogGaugeCurvature y ≤ 7 := by
  have hsq : y^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ hy.1.le hy.2 2
  have hm : 0 < 1-y^2 := by nlinarith
  have hp : 0 < 1+11*y^2 := by positivity
  have h1 : -2*(1+y^2)/(1-y^2)^2 ≤ -2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 3-y^2 by linarith)]
  have h2 : 22*(1-11*y^2)/(1+11*y^2)^2 ≤ 22 := by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    nlinarith [sq_nonneg y,sq_nonneg (y^2)]
  have h3 := (quarticLogSinc_curvature_bounds hy.1 hy.2).2
  unfold quarticLogGaugeCurvature
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 314/100) ACS12.pi_lower.le 2]

theorem quarticLogGauge_mean_le {n : ℕ} (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hcap : ∀ i,w i ≤ 1/4) (hW : ∑ i,w i=1) :
    (∑ i,quarticLogGauge (w i))/(n:ℝ) ≤ quarticLogGauge (1/(n:ℝ))+
      (7/2)*(∑ i,(w i-1/(n:ℝ))^2)/(n:ℝ) := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  let x : ℝ := 1/n
  let f : ℝ → ℝ := fun y => quarticLogGauge y-(7/2)*(y-x)^2
  let f' : ℝ → ℝ := fun y => quarticLogGaugeSlope y-7*(y-x)
  have hx : x ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by dsimp [x]; positivity,(div_le_iff₀ hN).mpr (by linarith)⟩
  have hd (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) : HasDerivAt f (f' y) y := by
    refine ((quarticLogGauge_hasDerivAt hy).sub
      ((((hasDerivAt_id y).sub_const x).pow 2).const_mul (7/2))).congr_deriv ?_; dsimp [f,f']; ring
  have hdd (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) :
      HasDerivAt f' (quarticLogGaugeCurvature y-7) y := by
    refine ((quarticLogGaugeSlope_hasDerivAt hy).sub (((hasDerivAt_id y).sub_const x).const_mul 7)).congr_deriv ?_
    simp
  have hc : ConcaveOn ℝ (Ioc (0:ℝ) (1/4)) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => (hdd y (interior_subset hy)).hasDerivWithinAt)
    exact fun y hy => sub_nonpos.mpr (quarticLogGauge_curvature_le (interior_subset hy))
  have hh := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ:Finset (Fin n))) =>
    ACS12.concave_tangent_upper hc ⟨hw i,hcap i⟩ hx (hd x hx))
  have hb : (∑ i,(w i-x))=0 := by
    simp [Finset.sum_sub_distrib,hW,x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hN.ne']
  have hs : (∑ i,f (w i)) ≤ (n:ℝ)*f x := by
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,hb] using hh
  dsimp [f] at hs
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  simp only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,sub_zero] at hs
  apply (div_le_iff₀ hN).mpr
  dsimp [x] at hs
  rw [add_mul,div_mul_cancel₀ _ hN.ne']
  nlinarith

theorem quarticLogSinc_mean_lower {n : ℕ} (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i,0<w i) (hcap : ∀ i,w i≤1/4) (hW : ∑ i,w i=1) :
    quarticLogSinc (1/(n:ℝ))-2*(∑ i,(w i-1/(n:ℝ))^2)/(n:ℝ) ≤
      (∑ i,quarticLogSinc (w i))/(n:ℝ) := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  let x : ℝ := 1/n
  let f : ℝ → ℝ := fun y => quarticLogSinc y+2*(y-x)^2
  let f' : ℝ → ℝ := fun y => quarticLogSincSlope y+4*(y-x)
  have hx : x ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by dsimp [x]; positivity,(div_le_iff₀ hN).mpr (by linarith)⟩
  have hd (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) : HasDerivAt f (f' y) y := by
    refine ((quarticLogSinc_hasDerivAt hy.1 (by linarith [hy.2])).add
      ((((hasDerivAt_id y).sub_const x).pow 2).const_mul 2)).congr_deriv ?_; dsimp [f,f']; ring
  have hdd (y : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/4)) :
      HasDerivAt f' (quarticLogSincCurvature y+4) y := by
    refine ((quarticLogSincSlope_hasDerivAt hy.1 (by linarith [hy.2])).add
      (((hasDerivAt_id y).sub_const x).const_mul 4)).congr_deriv ?_
    simp
  have hc : ConvexOn ℝ (Ioc (0:ℝ) (1/4)) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => (hdd y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    have hy' := interior_subset hy
    linarith [(quarticLogSinc_curvature_bounds hy'.1 hy'.2).1]
  have ht (i : Fin n) : f x+f' x*(w i-x) ≤ f (w i) := by
    have hh := ACS12.concave_tangent_upper hc.neg ⟨hw i,hcap i⟩ hx (hd x hx).neg
    change -f (w i) ≤ -f x+(-f' x)*(w i-x) at hh
    linarith
  have hb : (∑ i,(w i-x))=0 := by
    simp [Finset.sum_sub_distrib,hW,x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hN.ne']
  have hs : (n:ℝ)*f x ≤ ∑ i,f (w i) := by
    have hh := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ:Finset (Fin n))) => ht i)
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,hb] using hh
  dsimp [f] at hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  simp only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero] at hs
  apply (le_div_iff₀ hN).mpr
  dsimp [x] at hs
  rw [sub_mul,div_mul_cancel₀ _ hN.ne']
  nlinarith

theorem quarticLogSin_mean_lower {n : ℕ} (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i,0<w i) (hcap : ∀ i,w i≤1/4) (hW : ∑ i,w i=1) :
    Real.log (Real.sin (Real.pi/n))+(∑ i,Real.log ((n:ℝ)*w i))/(n:ℝ)-
      2*(∑ i,(w i-1/(n:ℝ))^2)/(n:ℝ) ≤ (∑ i,Real.log (Real.sin (Real.pi*w i)))/(n:ℝ) := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hs (i : Fin n) : 0 < Real.sin (Real.pi*w i) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (hw i)) (by nlinarith [Real.pi_pos,hcap i])
  have hsx : 0 < Real.sin (Real.pi/n) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hN).mpr (by nlinarith [Real.pi_pos]))
  have hh := quarticLogSinc_mean_lower hn hw hcap hW
  unfold quarticLogSinc at hh
  simp_rw [Real.log_div (hs _).ne' (hw _).ne'] at hh
  rw [show Real.pi*(1/(n:ℝ))=Real.pi/n by ring,Real.log_div hsx.ne' (by positivity),
    Real.log_div (by norm_num) hN.ne',Real.log_one,Finset.sum_sub_distrib] at hh
  simp_rw [Real.log_mul hN.ne' (hw _).ne']
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp at hh ⊢
  nlinarith

end ACS12.NativeCells

end QuarticRankLogBounds

section QuarticRankEnergy

namespace ACS12.NativeCells

open Finset
set_option backward.isDefEq.respectTransparency false

noncomputable def quarticRankFactor (w : ℝ) : ℝ :=
  Real.sqrt (w / analyticRow 4 w⁻¹) / Real.sin (Real.pi * w) ^ 2

noncomputable def quarticRankScale (n : ℕ) : ℝ :=
  quarticRankFactor (1 / (n : ℝ)) ^ 2

noncomputable def quarticRankPrefactor {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  quarticRankFactor (w i) * quarticRankFactor (w j) / quarticRankScale n

private theorem width_sine_pos {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    0 < Real.sin (Real.pi * w) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw)
    (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hw₁)])

theorem quarticRankFactor_pos {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    0 < quarticRankFactor w :=
  div_pos (Real.sqrt_pos.mpr (div_pos hw (analyticRow_pos (by norm_num) ((one_lt_inv₀ hw).mpr hw₁))))
    (sq_pos_of_pos (width_sine_pos hw hw₁))

theorem quarticRankScale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < quarticRankScale n := by
  have hN : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  exact sq_pos_of_pos (quarticRankFactor_pos (one_div_pos.mpr (zero_lt_one.trans hN))
    ((div_lt_one (zero_lt_one.trans hN)).mpr hN))

theorem quarticRankPrefactor_pos {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hw₁ : ∀ i, w i < 1) (i j : Fin n) :
    0 < quarticRankPrefactor w i j :=
  div_pos (mul_pos (quarticRankFactor_pos (hw i) (hw₁ i)) (quarticRankFactor_pos (hw j) (hw₁ j)))
    (quarticRankScale_pos hn)

theorem quarticRankFactor_log {w : ℝ} (hw : 0 < w) (hcap : w ≤ 1 / 4) :
    2 * Real.log (quarticRankFactor w) = Real.log w - quarticLogGauge w := by
  have hw₁ : w < 1 := by linarith only [hcap]
  have hR := analyticRow_pos (by norm_num : (0 : ℝ) < 4) ((one_lt_inv₀ hw).mpr hw₁)
  have hs := width_sine_pos hw hw₁
  have hQ := div_pos hw hR
  rw [quarticRankFactor, Real.log_div (Real.sqrt_pos.mpr hQ).ne' (sq_pos_of_pos hs).ne',
    Real.log_sqrt hQ.le, Real.log_div hw.ne' hR.ne', Real.log_pow,
    quarticLogGauge_eq_row hw hcap]
  ring

private theorem quarticGauge_eq_factor (p : ℝ) {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    quarticGauge p w = quarticRankFactor w * Real.sin (Real.pi * w) ^ (p / 2) := by
  have hs := width_sine_pos hw hw₁
  unfold quarticGauge quarticRankFactor
  rw [show p / 2 = 2 + (p - 4) / 2 by ring, Real.rpow_add hs, Real.rpow_ofNat]
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]

theorem quartic_pair_energy {n : ℕ} {p : ℝ} {w : Fin n → ℝ} (hn : 2 ≤ n)
    (hw : ∀ i, 0 < w i) (hw₁ : ∀ i, w i < 1) (hW : ∑ i, w i = 1)
    {i j : Fin n} (hij : j ≠ i) :
    quarticGauge p (w i) * quarticGauge p (w j) * angularCost p (halfArc (quarticCellAngle w) i j) =
      quarticRankScale n * (quarticRankPrefactor w i j * Real.exp (-p * quarticActualGap w i j)) := by
  let a := quarticCellAngle w
  let v (i : Fin n) := Real.sin (Real.pi * w i)
  let s := Real.sin (halfArc a i j)
  have ha : StrictMono a := center_strictMono (massCells_strictMonoOn hw)
  have hb (k : Fin n) : a k ∈ Set.Ioo 0 (2 * Real.pi) :=
    center_mem (massCells_strictMonoOn hw) (massCells_zero w) (massCells_end hW) k
  have hArc := halfArc_mem ha (fun k => (hb k).1.le) (fun k => (hb k).2) hij
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hArc.1 hArc.2
  have hv (k : Fin n) : 0 < v k := width_sine_pos (hw k) (hw₁ k)
  have hSQ := Real.sqrt_pos.mpr (mul_pos (hv i) (hv j))
  have hE : Real.exp (-p * quarticActualGap w i j) = (Real.sqrt (v i * v j) / s) ^ p := by
    change Real.exp (-p * Real.log (s / Real.sqrt (v i * v j))) = _
    rw [neg_mul, Real.exp_neg, mul_comm p,
      ← Real.rpow_def_of_pos (div_pos hs hSQ), Real.div_rpow hs.le hSQ.le, inv_div,
      ← Real.div_rpow hSQ.le hs.le]
  have hFactor : (Real.sqrt (v i * v j)) ^ p = v i ^ (p / 2) * v j ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos (hv i) (hv j)).le,
      show (1 / 2 : ℝ) * p = p / 2 by ring, Real.mul_rpow (hv i).le (hv j).le]
  rw [quarticGauge_eq_factor p (hw i) (hw₁ i), quarticGauge_eq_factor p (hw j) (hw₁ j), hE]
  unfold quarticRankPrefactor angularCost
  change (quarticRankFactor (w i) * v i ^ (p / 2)) * (quarticRankFactor (w j) * v j ^ (p / 2)) *
      (1 / s ^ p) = _
  rw [Real.div_rpow hSQ.le hs.le, hFactor]
  field_simp [(quarticRankScale_pos hn).ne', (Real.rpow_pos_of_pos hs p).ne']

theorem quarticZ_rank_sum {n : ℕ} [NeZero n] {p : ℝ} {w : Fin n → ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (hw : ∀ i, 0 < w i) (hw₁ : ∀ i, w i < 1) (hW : ∑ i, w i = 1) :
    quarticZ p w = quarticRankScale n * ∑ r ∈ (univ : Finset (Fin n)).erase 0,
      ∑ i, quarticRankPrefactor w i (i + r) * Real.exp (-p * quarticActualGap w i (i + r)) := by
  let a := quarticCellAngle w
  let v (i : Fin n) := quarticGauge p (w i)
  let f (i j : Fin n) := v i * v j * angularCost p (halfArc a i j)
  have hZero (i : Fin n) : f i i = 0 := by
    simp [f, halfArc_self, angularCost, Real.zero_rpow hp.ne']
  have hRow (i : Fin n) : (∑ j, f i j) = ∑ r ∈ (univ : Finset (Fin n)).erase 0, f i (i + r) := by
    rw [sum_erase_eq_sub (mem_univ (0 : Fin n)), add_zero, hZero, sub_zero]
    exact (Equiv.sum_comp (Equiv.addLeft i) (f i)).symm
  change (∑ i, ∑ j, f i j) = _
  simp_rw [hRow]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hr0 := (mem_erase.mp hr).1
  exact quartic_pair_energy hn hw hw₁ hW (fun h => hr0 (add_left_cancel (h.trans (add_zero i).symm)))

/-- The regular normalization uses exactly the same finite rank sum at every exponent. -/
theorem quarticRegular_rank_sum {n : ℕ} [NeZero n] {p : ℝ} (hn : 2 ≤ n) (hp : 0 < p) :
    quarticRegularRatio p n = ((n : ℝ) * quarticRankScale n) *
      ∑ r ∈ (univ : Finset (Fin n)).erase 0, Real.exp (-p * quarticRegularGap r) := by
  let s := Real.sin (Real.pi / (n : ℝ))
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁ : 1 < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hR := analyticRow_pos (by norm_num : (0 : ℝ) < 4) hN₁
  have hs : 0 < s := nearest_sine_pos hn
  have hTerm (r : Fin n) (hr : r ∈ (univ : Finset (Fin n)).erase 0) :
      Real.exp (-p * quarticRegularGap r) = s ^ p * angularCost p (Real.pi * (r : ℝ) / (n : ℝ)) := by
    have hsr := rank_sine_pos (mem_erase.mp hr).1
    calc
      _ = (Real.exp (-quarticRegularGap r)) ^ p := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        ring
      _ = _ := by
        rw [exp_neg_regular_gap hn (mem_erase.mp hr).1, Real.div_rpow hs.le hsr.le, angularCost]
        ring
  have hScale :
      ((n : ℝ) * quarticRankScale n) * s ^ p = s ^ (p - 4) / analyticRow 4 n := by
    unfold quarticRankScale quarticRankFactor
    rw [div_pow, Real.sq_sqrt (div_nonneg (by positivity) (by
      convert hR.le using 1
      rw [one_div, inv_inv])), show (1 / (n : ℝ))⁻¹ = n by rw [one_div, inv_inv],
      show Real.pi * (1 / (n : ℝ)) = Real.pi / n by ring, ← pow_mul]
    change (n : ℝ) * ((1 / (n : ℝ)) / analyticRow 4 n / s ^ (4 : ℕ)) * s ^ p = _
    have hPow : s ^ p = s ^ (p-4) * s ^ (4:ℕ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hs]
      congr 1
      norm_num
    rw [hPow]
    field_simp [hN.ne', hR.ne', hs.ne']
  rw [sum_congr rfl hTerm, ← mul_sum, ← analyticRow_integer hn hp, ← mul_assoc, hScale]
  unfold quarticRegularRatio
  ring

theorem quarticNearest_lower_regular {n : ℕ} [NeZero n] {p : ℝ} (hn : 5 ≤ n) (hp : 0 < p) :
    2 * ((n : ℝ) * quarticRankScale n) ≤ quarticRegularRatio p n := by
  have hn₂ : 2 ≤ n := by omega
  have h₁ : ((1 : Fin n) : ℕ) = 1 :=
    (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hm : ((-1 : Fin n) : ℕ) = n - 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp
  have h10 : (1 : Fin n) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at *; omega
  have hm0 : (-1 : Fin n) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at *; omega
  have hm1 : (-1 : Fin n) ≠ 1 := by intro h; have := congrArg Fin.val h; omega
  let T := (univ : Finset (Fin n)).erase 0
  let f (r : Fin n) := Real.exp (-p * quarticRegularGap r)
  have hmem1 : (1 : Fin n) ∈ T := mem_erase.mpr ⟨h10, mem_univ _⟩
  have hmemM : (-1 : Fin n) ∈ T.erase 1 :=
    mem_erase.mpr ⟨hm1, mem_erase.mpr ⟨hm0, mem_univ _⟩⟩
  obtain ⟨hs₁, hsm⟩ := nearest_sines hn₂
  have hOne : quarticRegularGap (1 : Fin n) = 0 := by
    rw [quarticRegularGap, hs₁, div_self (nearest_sine_pos hn₂).ne', Real.log_one]
  have hNeg : quarticRegularGap (-1 : Fin n) = 0 := by
    rw [quarticRegularGap, hsm, div_self (nearest_sine_pos hn₂).ne', Real.log_one]
  have h1 : f 1 = 1 := by simp [f, hOne]
  have h2 : f (-1) = 1 := by simp [f, hNeg]
  have hSum : (2 : ℝ) ≤ ∑ i ∈ T, f i := by
    have hNon : 0 ≤ ∑ i ∈ (T.erase 1).erase (-1), f i :=
      sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    rw [sum_erase_eq_sub hmemM, sum_erase_eq_sub hmem1, h1, h2] at hNon
    linarith only [hNon]
  rw [quarticRegular_rank_sum hn₂ hp, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hSum (mul_nonneg (Nat.cast_nonneg _) (quarticRankScale_pos hn₂).le)

end ACS12.NativeCells

end QuarticRankEnergy

section QuarticRankMeans

namespace ACS12.NativeCells

open Finset
set_option backward.isDefEq.respectTransparency false

theorem quarticRankPrefactor_mean_lower {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ 1 / 4) (hW : ∑ i, w i = 1)
    (r : Fin n) :
    (∑ i, Real.log ((n : ℝ) * w i)) / n - (7 / 2) * (∑ i, (w i - 1 / (n : ℝ)) ^ 2) / n ≤
      (∑ i, Real.log (quarticRankPrefactor w i (i + r))) / n := by
  let x := 1 / (n : ℝ)
  let L (i : Fin n) := Real.log (quarticRankFactor (w i))
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < x := by dsimp [x]; positivity
  have hxCap : x ≤ 1 / 4 := (div_le_iff₀ hN).mpr (by linarith)
  have hw₁ (i : Fin n) : w i < 1 := by linarith only [hcap i]
  have hF (i : Fin n) := quarticRankFactor_pos (hw i) (hw₁ i)
  have hS := quarticRankScale_pos (show 2 ≤ n by omega)
  have hCycle : (∑ i, L (i + r)) = ∑ i, L i := Equiv.sum_comp (Equiv.addRight r) L
  have hSum :
      (∑ i, Real.log (quarticRankPrefactor w i (i + r))) =
        (∑ i, (Real.log (w i) - quarticLogGauge (w i))) -
          (n : ℝ) * (Real.log x - quarticLogGauge x) := by
    have hTerm (i : Fin n) :
        Real.log (quarticRankPrefactor w i (i + r)) = L i + L (i + r) - 2 * Real.log (quarticRankFactor x) := by
      rw [quarticRankPrefactor, Real.log_div (mul_pos (hF i) (hF (i + r))).ne' hS.ne',
        Real.log_mul (hF i).ne' (hF (i + r)).ne', quarticRankScale, Real.log_pow]
      rfl
    simp only [hTerm, sum_sub_distrib, sum_add_distrib, hCycle, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ i, L i) + ∑ i, L i - _ = _
    rw [← two_mul, mul_sum]
    simp only [L, quarticRankFactor_log (hw _) (hcap _), sum_sub_distrib]
    have hg := quarticRankFactor_log hx hxCap
    linarith only [congrArg ((n : ℝ) * ·) hg]
  have hLogx : Real.log (n : ℝ) = -Real.log x := by
    dsimp [x]
    rw [Real.log_div (by norm_num) hN.ne', Real.log_one, zero_sub, neg_neg]
  have hLog (i : Fin n) : Real.log ((n : ℝ) * w i) = Real.log (w i) - Real.log x := by
    rw [Real.log_mul hN.ne' (hw i).ne', hLogx]
    ring
  rw [hSum]
  simp only [hLog, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hGauge : (∑ i,quarticLogGauge (w i))/(n:ℝ) ≤
      quarticLogGauge x + (7/2)*(∑ i,(w i-x)^2)/(n:ℝ) := quarticLogGauge_mean_le hn hw hcap hW
  have hG := (div_le_iff₀ hN).mp hGauge
  rw [add_mul,div_mul_cancel₀ _ hN.ne'] at hG
  apply (le_div_iff₀ hN).mpr
  rw [sub_mul,div_mul_cancel₀ _ hN.ne',div_mul_cancel₀ _ hN.ne']
  linarith only [hG]

theorem quarticActualGap_mean_upper {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ 1 / 4) (hW : ∑ i, w i = 1)
    {r : Fin n} (hr : r ≠ 0) :
    (∑ i, quarticActualGap w i (i + r)) / n ≤ quarticRegularGap r -
      (∑ i, Real.log ((n : ℝ) * w i)) / n + 2 * (∑ i, (w i - 1 / (n : ℝ)) ^ 2) / n := by
  let a := quarticCellAngle w
  let t (i : Fin n) := halfArc a i (i + r)
  let L (i : Fin n) := Real.log (Real.sin (Real.pi * w i))
  let θ := Real.pi * (r : ℝ) / (n : ℝ)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁ : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  have ha := center_strictMono (massCells_strictMonoOn hw)
  have hb (i : Fin n) : a i ∈ Set.Ioo 0 (2 * Real.pi) :=
    center_mem (massCells_strictMonoOn hw) (massCells_zero w) (massCells_end hW) i
  have hDiff (i : Fin n) : i + r ≠ i := fun h => hr (add_left_cancel (h.trans (add_zero i).symm))
  have ht (i : Fin n) : t i ∈ Set.Ioo 0 Real.pi :=
    halfArc_mem ha (fun k => (hb k).1.le) (fun k => (hb k).2) (hDiff i)
  have hSin (i : Fin n) : 0 < Real.sin (t i) := Real.sin_pos_of_pos_of_lt_pi (ht i).1 (ht i).2
  have hWsin (i : Fin n) : 0 < Real.sin (Real.pi * w i) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hw i)) (by nlinarith only [Real.pi_pos, hcap i])
  have hCycle : (∑ i, L (i + r)) = ∑ i, L i := Equiv.sum_comp (Equiv.addRight r) L
  have hGap :
      (∑ i, quarticActualGap w i (i + r)) = (∑ i, Real.log (Real.sin (t i))) - ∑ i, L i := by
    have hTerm (i : Fin n) : quarticActualGap w i (i + r) = Real.log (Real.sin (t i)) - (L i + L (i + r)) / 2 := by
      change Real.log (Real.sin (t i) / Real.sqrt (Real.sin (Real.pi * w i) * Real.sin (Real.pi * w (i + r)))) = _
      rw [Real.log_div (hSin i).ne' (Real.sqrt_pos.mpr (mul_pos (hWsin i) (hWsin (i + r)))).ne',
        Real.log_sqrt (mul_nonneg (hWsin i).le (hWsin (i + r)).le),
        Real.log_mul (hWsin i).ne' (hWsin (i + r)).ne']
    simp only [hTerm, sum_sub_distrib, ← sum_div, sum_add_distrib, hCycle]
    ring
  have hConst : (∑ i : Fin n, (n : ℝ)⁻¹) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := (univ : Finset (Fin n)))
    (w := fun _ => (n : ℝ)⁻¹) (p := fun i => Real.sin (t i))
    (fun _ _ => (inv_pos.mpr hN).le) hConst (fun i _ => show Real.sin (t i) ∈ Set.Ioi 0 from hSin i)
  have hJ' : (∑ i,Real.log (Real.sin (t i)))/(n:ℝ) ≤ Real.log ((∑ i,Real.sin (t i))/(n:ℝ)) := by
    simpa only [smul_eq_mul,← mul_sum,div_eq_inv_mul] using hJ
  have hMean := Rank.sine_sum_bound univ ⟨0, mem_univ 0⟩ t (fun i _ => Set.Ioo_subset_Icc_self (ht i))
  rw [card_univ, Fintype.card_fin, show (∑ i, t i) = (n : ℝ) * θ from Rank.halfArc_rank_sum n a r,
    mul_div_cancel_left₀ _ hN.ne'] at hMean
  have hSMean : (∑ i,Real.sin (t i))/(n:ℝ) ≤ Real.sin θ :=
    (div_le_iff₀ hN).mpr (by simpa only [mul_comm] using hMean)
  have hR : (∑ i, Real.log (Real.sin (t i))) / n ≤ Real.log (Real.sin θ) :=
    hJ'.trans (Real.log_le_log (div_pos (sum_pos (fun i _ => hSin i) ⟨0, mem_univ 0⟩) hN) hSMean)
  have hWidth := quarticLogSin_mean_lower hn hw hcap hW
  rw [hGap, quarticRegularGap, Real.log_div (rank_sine_pos hr).ne' (nearest_sine_pos (by omega : 2 ≤ n)).ne',
    sub_div]
  change (∑ i, Real.log (Real.sin (t i))) / n - (∑ i, L i) / n ≤
    Real.log (Real.sin θ) - _ - _ + _
  linarith only [hR, hWidth]

end ACS12.NativeCells

end QuarticRankMeans

section QuarticRankComparison

namespace ACS12.NativeCells

open Finset Set

/-- Both arcs contribute their actual positive intervening mass and the
resulting logarithmic comparison retains the same cyclic endpoints. -/
theorem quartic_rank_comparison {n : ℕ} [NeZero n] (hn : 5 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ 1/4) (hW : ∑ i, w i = 1)
    {r : Fin n} (hr : r ∈ quarticFarRanks n) :
    (∀ i, 0 < quarticActualGap w i (i+r)) ∧
      (∑ i, Real.log (quarticActualGap w i (i+r) / quarticRegularGap r)) ≥
        2*(∑ i, Real.log ((n:ℝ)*w i)) := by
  obtain ⟨hrL,hrR,hrSum⟩ := quarticRankFar_sizes hn hr
  let N := (n:ℝ)
  let T (i : Fin n) := (w i+w (i+r))/2
  let I (i : Fin n) := quarticIntervening w i r.val
  let J (i : Fin n) := quarticIntervening w (i+r) (-r).val
  let T₀ := 1/N
  let I₀ := ((r.val-1:ℕ):ℝ)/N
  let J₀ := (((-r).val-1:ℕ):ℝ)/N
  have hN : 0 < N := Nat.cast_pos.mpr (NeZero.pos n)
  have hNR : 1 < N := Nat.one_lt_cast.mpr (by omega)
  have hT₀ : 0 < T₀ := one_div_pos.mpr hN
  have hI₀ : 0 < I₀ := div_pos (Nat.cast_pos.mpr (by omega)) hN
  have hJ₀ : 0 < J₀ := div_pos (Nat.cast_pos.mpr (by omega)) hN
  have hr₀ : r ≠ 0 := by intro e; subst r; simp at hrL
  have hr₀' : -r ≠ 0 := neg_ne_zero.mpr hr₀
  have hS₀ : 2*T₀+I₀+J₀=1 := by
    have hR : (r.val:ℝ)+((-r).val:ℝ)=N := by
      unfold N
      rw [← Nat.cast_add,hrSum]
    unfold T₀ I₀ J₀
    rw [Nat.cast_sub (by omega : 1 ≤ r.val), Nat.cast_sub (by omega : 1 ≤ (-r).val),Nat.cast_one]
    field_simp [hN.ne']
    linarith only [hR]
  have hCase (i : Fin n) : 0 < T i ∧ 2*T i+I i+J i=1 ∧
      quarticArcLog (T i+I i)-quarticArcLog (T i) ≤ quarticActualGap w i (i+r) := by
    have hji : i+r ≠ i := fun h => hr₀ (add_left_cancel (h.trans (add_zero i).symm))
    have hF := quarticForwardPathLength_rank i r hr₀
    have hR : Pressure.forwardPathLength (i+r) i = (-r).val := by
      simpa only [add_neg_cancel_right] using quarticForwardPathLength_rank (i+r) (-r) hr₀'
    have h := quarticMidpoint_comparison hw hcap hW hji
    dsimp only at h
    rw [hF,hR] at h
    exact ⟨h.1,h.2.2.2.1,h.2.2.2.2⟩
  have hI (i : Fin n) : 0 < I i := quarticIntervening_pos hw i hrL
  have hJ (i : Fin n) : 0 < J i := quarticIntervening_pos hw (i+r) hrR
  have hMeanT : (∑ i,T i)=N*T₀ := by
    unfold T T₀
    rw [← sum_div,sum_add_distrib,show (∑ i:Fin n,w (i+r))=∑ i,w i from Equiv.sum_comp (Equiv.addRight r) w,
      hW,one_add_one_eq_two,div_self (by norm_num : (2:ℝ)≠0), mul_one_div_cancel hN.ne']
  have hMeanI : (∑ i,I i)=N*I₀ := by
    unfold I I₀
    rw [quarticIntervening_sum hW]
    field_simp [hN.ne']
  have hMeanJ : (∑ i,J i)=N*J₀ := by
    unfold J J₀
    rw [show (∑ i:Fin n,quarticIntervening w (i+r) (-r).val) = ∑ i,quarticIntervening w i (-r).val from
      Equiv.sum_comp (Equiv.addRight r) (fun i => quarticIntervening w i (-r).val),quarticIntervening_sum hW]
    field_simp [hN.ne']
  have hRef : quarticRegularGap r = quarticArcLog (T₀+I₀)-quarticArcLog T₀ := by
    have hU : T₀ ∈ Ioo (0:ℝ) 1 := ⟨hT₀,(div_lt_one hN).mpr hNR⟩
    have hX : T₀+I₀ ∈ Ioo (0:ℝ) 1 := ⟨add_pos hT₀ hI₀,by linarith only [hT₀,hJ₀,hS₀]⟩
    have hE : T₀+I₀=(r:ℝ)/N := by
      unfold T₀ I₀
      rw [← add_div,Nat.cast_sub (by omega : 1 ≤ r.val),Nat.cast_one]
      change (1+((r.val:ℝ)-1))/N=(r.val:ℝ)/N
      ring
    have hR : Real.pi*(T₀+I₀)=Real.pi*(r:ℝ)/(n:ℝ) := by rw [hE]; unfold N; ring
    have hT : Real.pi*T₀=Real.pi/(n:ℝ) := by unfold T₀ N; ring
    unfold quarticRegularGap quarticArcLog
    rw [← hR, ← hT,Real.log_div (quarticArcSin_pos hX).ne' (quarticArcSin_pos hU).ne']
  have hRec := quarticInterveningArc_log_comparison (fun i => (hCase i).1) hI hJ
    (fun i => (hCase i).2.1) hT₀ hI₀ hJ₀ hS₀ hMeanT hMeanI hMeanJ (fun i => (hCase i).2.2) hRef
  have hTermBoundI : (∑ i, Real.log (N*w i)) ≤ ∑ i, Real.log (I i/I₀) :=
    quarticIntervening_log_lower hw r.val hrL
  have hTermBoundJ : (∑ i, Real.log (N*w i)) ≤ ∑ i, Real.log (J i/J₀) := by
    unfold J
    rw [show (∑ i:Fin n,Real.log (quarticIntervening w (i+r) (-r).val/J₀)) =
        ∑ i,Real.log (quarticIntervening w i (-r).val/J₀) from
      Equiv.sum_comp (Equiv.addRight r) (fun i => Real.log (quarticIntervening w i (-r).val/J₀))]
    exact quarticIntervening_log_lower hw (-r).val hrR
  refine ⟨hRec.1,?_⟩
  change 2*(∑ i,Real.log (N*w i)) ≤ _
  linarith only [hRec.2,hTermBoundI,hTermBoundJ]

end ACS12.NativeCells

end QuarticRankComparison

section QuarticRankJensen

namespace ACS12.NativeCells

open Finset
set_option backward.isDefEq.respectTransparency false

theorem quarticRank_rate_lower {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ 1 / 4)
    (hW : ∑ i, w i = 1) {r : Fin n} (hr : r ∈ quarticFarRanks n) {t : ℝ} (ht : 0 ≤ t) :
    quarticRegularGap r * Real.exp (-(4 + t) * quarticRegularGap r) *
      Real.exp (-(quarticErrorA w + quarticErrorB w * t)) ≤
      (∑ i, quarticRankPrefactor w i (i + r) * quarticActualGap w i (i + r) *
        Real.exp (-(4 + t) * quarticActualGap w i (i + r))) / n := by
  let p := 4 + t
  let g := quarticRegularGap r
  let G (i : Fin n) := quarticActualGap w i (i + r)
  let c (i : Fin n) := quarticRankPrefactor w i (i + r)
  let X (i : Fin n) := Real.log (c i) + Real.log (G i / g) - p * (G i - g)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hg : 0 < g := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (quarticRegularGap_lower hn hr)
  have hw₁ (i : Fin n) : w i < 1 := by linarith only [hcap i]
  obtain ⟨hG, hLogG⟩ := quartic_rank_comparison hn hw hcap hW hr
  have hC (i : Fin n) : 0 < c i := quarticRankPrefactor_pos (by omega) hw hw₁ i _
  have hr₀ : r ≠ 0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hr).2).2).1
  have hLogC := quarticRankPrefactor_mean_lower hn hw hcap hW r
  have hMeanG := quarticActualGap_mean_upper hn hw hcap hW hr₀
  have hLogG' := div_le_div_of_nonneg_right hLogG hN.le
  have hMeanX :
      -(quarticErrorA w + quarticErrorB w * t) ≤ (∑ i, X i) / n := by
    have hSum : (∑ i, X i) = (∑ i, Real.log (c i)) + (∑ i, Real.log (G i / g)) -
        p * ((∑ i, G i) - (n : ℝ) * g) := by
      simp only [X, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hUpper := mul_le_mul_of_nonneg_left hMeanG hp
    rw [hSum, sub_div, add_div, mul_div_assoc, sub_div, mul_div_cancel_left₀ _ hN.ne']
    unfold quarticErrorA quarticErrorB quarticReverseEntropy quarticWidthVariance
    dsimp only [p, c, g, G] at *
    simp only [div_eq_mul_inv] at *
    linarith only [hLogC, hUpper, hLogG']
  have hWeights : (∑ i : Fin n, (n : ℝ)⁻¹) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have hJ := convexOn_exp.map_sum_le (t := (univ : Finset (Fin n)))
    (w := fun _ => (n : ℝ)⁻¹) (p := X)
    (fun _ _ => (inv_pos.mpr hN).le) hWeights (fun i _ => Set.mem_univ (X i))
  simp only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div] at hJ
  have h := (Real.exp_le_exp.mpr hMeanX).trans hJ
  have hScale : 0 ≤ g * Real.exp (-p * g) := mul_nonneg hg.le (Real.exp_pos _).le
  have hFinal := mul_le_mul_of_nonneg_left h hScale
  rw [← mul_div_assoc, mul_sum] at hFinal
  have hTerm (i : Fin n) : g * Real.exp (-p * g) * Real.exp (X i) =
      c i * G i * Real.exp (-p * G i) := by
    dsimp only [X]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (hC i), Real.exp_log (div_pos (hG i) hg)]
    rw [show p * (G i - g) = p * G i + (-p * g) by ring, Real.exp_add,
      show -p * G i = -(p * G i) by ring, Real.exp_neg]
    change g * Real.exp (-p * g) * (c i * (G i / g) / (Real.exp (p * G i) * Real.exp (-p * g))) = _
    field_simp [hg.ne', (Real.exp_pos (-p * g)).ne', (Real.exp_pos (p * G i)).ne']
  rwa [sum_congr rfl (fun i _ => hTerm i)] at hFinal

end ACS12.NativeCells

end QuarticRankJensen
