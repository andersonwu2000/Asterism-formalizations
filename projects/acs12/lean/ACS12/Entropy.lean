import ACS12.MassRatio
import ACS12.Tangent

/-! The entropy inequality and the weighted mass comparison. -/

section EntropyShape

namespace ACS12.Analytic

open Set

noncomputable section

theorem entropyC_pos {p : ℝ} (hp : 2 ≤ p) : 0 < entropyC p := by
  unfold entropyC
  exact div_pos (by norm_num) (by linarith)

theorem entropyD_pos {p : ℝ} (hp : 2 ≤ p) : 0 < entropyD p := by
  unfold entropyD entropyC
  apply sub_pos.mpr
  exact (div_lt_iff₀ (by linarith : 0 < 5*p-1)).mpr (by linarith)

theorem entropyD_le {p : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4) : entropyD p ≤ 7/10 := by
  unfold entropyD entropyC
  have hc : 3/10 ≤ 6/(5*p-1) := (le_div_iff₀ (by linarith : 0 < 5*p-1)).mpr (by linarith)
  linarith

theorem entropyWeight_pos {p u : ℝ} (hp : 2 ≤ p) (hu : 0 < u) :
    0 < entropyWeight p u := by
  unfold entropyWeight
  exact add_pos (mul_pos (entropyC_pos hp) hu) (entropyD_pos hp)

def entropyScaled (p u : ℝ) : ℝ :=
  entropyD p*(u-entropyD p)+(p-2)*u*entropyWeight p u*(1-u^2)/(1+u^2)^2

theorem entropyScaled_high {p u : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4) (hu : 1 ≤ u) :
    0 ≤ entropyScaled p u := by
  let c := entropyC p
  let d := entropyD p
  have hc : 0 < c := entropyC_pos hp
  have hd : 0 < d := entropyD_pos hp
  have hD : d ≤ 7/10 := entropyD_le hp hP
  have hu₀ : 0 < u := by linarith
  have hdc : (p-2)*c ≤ d := by
    change (p-2)*entropyC p ≤ entropyD p
    unfold entropyD
    have hh : (p-1)*entropyC p ≤ 1 := by
      unfold entropyC
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by linarith : 0 < 5*p-1)).mpr (by linarith)
    linarith only [hh]
  have hW : (p-2)*entropyWeight p u ≤ d*(u+2) := by
    have h₁ := mul_le_mul_of_nonneg_right hdc hu₀.le
    have h₂ := mul_le_mul_of_nonneg_right (show p-2 ≤ 2 by linarith) hd.le
    change (p-2)*(c*u+d) ≤ _
    linarith only [h₁,h₂]
  let x := u-1
  have hx : 0 ≤ x := sub_nonneg.mpr hu
  have hP₀ : 0 ≤ 32*x^2-6*x+4 := by
    nlinarith only [sq_nonneg (x-3/32)]
  have hP₁ : 0 < 10*x^5+33*x^4+x*(32*x^2-6*x+4)+12 := by positivity
  have he : 10*((u-(7/10))*(1+u^2)^2-u*(u+2)*(u^2-1)) =
      10*x^5+33*x^4+x*(32*x^2-6*x+4)+12 := by unfold x; ring
  have hbase : u*(u+2)*(u^2-1) ≤ (u-(7/10))*(1+u^2)^2 := by
    nlinarith only [he,hP₁]
  have hU : 0 ≤ u^2-1 := by nlinarith only [hu,sq_nonneg (u-1)]
  have hW' := mul_le_mul_of_nonneg_right hW (show 0 ≤ u*(u^2-1) by positivity)
  have hBase := mul_le_mul_of_nonneg_left hbase hd.le
  have hDD := mul_le_mul_of_nonneg_right (show u-(7/10) ≤ u-d by linarith) (show 0 ≤ d*(1+u^2)^2 by positivity)
  change 0 ≤ d*(u-d)+(p-2)*u*entropyWeight p u*(1-u^2)/(1+u^2)^2
  have hden : 0 < (1+u^2)^2 := by positivity

  have hN : 0 ≤ d*(u-d)*(1+u^2)^2+(p-2)*u*entropyWeight p u*(1-u^2) := by
    linarith only [hW',hBase,hDD]
  have hEq : d*(u-d)+(p-2)*u*entropyWeight p u*(1-u^2)/(1+u^2)^2 =
      (d*(u-d)*(1+u^2)^2+(p-2)*u*entropyWeight p u*(1-u^2))/(1+u^2)^2 := by
    field_simp
  rw [hEq]
  exact div_nonneg hN hden.le

private def logRatio (p u : ℝ) : ℝ :=
  Real.log u + Real.log (entropyWeight p u)+Real.log (1-u^2) -
    Real.log (entropyD p-u)-2*Real.log (1+u^2)

private def ratio (p u : ℝ) : ℝ :=
  u*entropyWeight p u*(1-u^2)/((entropyD p-u)*(1+u^2)^2)

private theorem logRatio_deriv {p u : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4) (hu : 0 < u)
    (hU : u < entropyD p) :
    HasDerivAt (logRatio p)
      (1/u + entropyC p/entropyWeight p u - 2*u/(1-u^2) +
       1/(entropyD p-u)-4*u/(1+u^2)) u := by
  have hρ := entropyWeight_pos hp hu
  have hD : 0 < entropyD p-u := by linarith
  have hU' : u < 1 := hU.trans_le ((entropyD_le hp hP).trans (by norm_num))
  have hminus : 0 < 1-u^2 := by
    have hh := mul_lt_mul_of_pos_right hU' hu
    nlinarith only [hh,hU']
  have hplus : 0 < 1+u^2 := by positivity
  have h₀ : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have h₁ : HasDerivAt (entropyWeight p) (entropyC p) u := by
    unfold entropyWeight
    simpa using ((h₀.const_mul (entropyC p)).add_const (entropyD p))
  have h₂ := ((h₀.pow 2).const_sub 1).log hminus.ne'
  have h₃ := ((h₀.const_sub (entropyD p))).log hD.ne'
  have h₄ := ((h₀.pow 2).const_add 1).log hplus.ne'
  refine (((((h₀.log hu.ne').add (h₁.log hρ.ne')).add h₂).sub h₃).sub (h₄.const_mul 2)).congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

private theorem logRatio_deriv_pos {p u : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4)
    (hu : 0 < u) (hU : u < entropyD p) :
    0 < 1/u + entropyC p/entropyWeight p u - 2*u/(1-u^2) +
       1/(entropyD p-u)-4*u/(1+u^2) := by
  let d := entropyD p
  have hd : 0 < d := entropyD_pos hp
  have hD : d ≤ 7/10 := entropyD_le hp hP
  have hu₁ : u ≤ 7/10 := hU.le.trans hD
  have hdu : 0 < d-u := sub_pos.mpr hU
  have ht : u^2 ≤ (7/10)^2 := by
    have hh := mul_le_mul hu₁ hu₁ hu.le (by norm_num : (0:ℝ)≤7/10)
    nlinarith only [hh]
  have hminus : 0 < 1-u^2 := by linarith
  have A : 5 < 1/u+1/(d-u) := by
    have he : 1/u+1/(d-u)=d/(u*(d-u)) := by field_simp [hu.ne',hdu.ne']; ring
    rw [he]
    apply (lt_div_iff₀ (mul_pos hu hdu)).mpr
    have hs : 4*u*(d-u) ≤ d^2 := by nlinarith only [sq_nonneg (2*u-d)]
    have hh := mul_le_mul_of_nonneg_right hD hd.le
    nlinarith only [hs,hh,hd]
  have B : 2*u/(1-u^2) ≤ 3 := (div_le_iff₀ hminus).mpr (by linarith only [ht,hu₁])
  have C : 4*u/(1+u^2) ≤ 2 := (div_le_iff₀ (by positivity : 0 < 1+u^2)).mpr (by
    nlinarith only [sq_nonneg (u-1)])
  have hh : 0 ≤ entropyC p/entropyWeight p u :=
    div_nonneg (entropyC_pos hp).le (entropyWeight_pos hp hu).le
  change 0 < 1/u + entropyC p/entropyWeight p u - 2*u/(1-u^2) + 1/(d-u)-4*u/(1+u^2)
  linarith only [A,B,C,hh]

private theorem ratio_monotone {p : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4) :
    MonotoneOn (ratio p) (Ioo 0 (entropyD p)) := by
  have hlog : MonotoneOn (logRatio p) (Ioo 0 (entropyD p)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun x hx => (logRatio_deriv hp hP hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      have hx := interior_subset hx
      exact (logRatio_deriv hp hP hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(logRatio_deriv hp hP hx.1 hx.2).deriv]
      exact (logRatio_deriv_pos hp hP hx.1 hx.2).le
  have hD := entropyD_le hp hP
  have he (x : ℝ) (hx : x ∈ Ioo 0 (entropyD p)) : logRatio p x = Real.log (ratio p x) := by
    have hx₁ : x < 1 := by linarith only [hx.2,hD]
    have hρ := entropyWeight_pos hp hx.1
    have h₁ : 0 < 1-x^2 := by
      have hh := mul_lt_mul_of_pos_right hx₁ hx.1
      nlinarith only [hh,hx₁]
    have h₂ : 0 < entropyD p-x := sub_pos.mpr hx.2
    have h₃ : 0 < 1+x^2 := by positivity
    unfold logRatio ratio
    have hnum := mul_pos (mul_pos hx.1 hρ) h₁
    have hden := mul_pos h₂ (sq_pos_of_pos h₃)
    rw [Real.log_div hnum.ne' hden.ne',Real.log_mul (mul_pos hx.1 hρ).ne' h₁.ne',
      Real.log_mul hx.1.ne' hρ.ne',Real.log_mul h₂.ne' (by positivity),Real.log_pow]
    push_cast
    ring
  intro x hx y hy hxy
  have hf := hlog hx hy hxy
  rw [he _ hx,he _ hy] at hf
  have hr (x : ℝ) (hx : x ∈ Ioo 0 (entropyD p)) : 0 < ratio p x := by
    have hx₁ : x < 1 := by linarith only [hx.2,hD]
    have hρ := entropyWeight_pos hp hx.1
    have h₁ : 0 < 1-x^2 := by
      have hh := mul_lt_mul_of_pos_right hx₁ hx.1
      nlinarith only [hh,hx₁]
    have h₂ : 0 < entropyD p-x := sub_pos.mpr hx.2
    unfold ratio
    exact div_pos (mul_pos (mul_pos hx.1 hρ) h₁) (by positivity)
  exact (Real.log_le_log_iff (hr x hx) (hr y hy)).mp hf

theorem entropyScaled_one_cut {p u v : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) (hneg : entropyScaled p v ≤ 0) :
    entropyScaled p u ≤ 0 := by
  let d := entropyD p
  have hd : 0 < d := entropyD_pos hp
  have hv₀ : 0 < v := hu.trans huv
  by_cases hV : v < d
  · have hU : u < d := huv.trans hV
    have hh := ratio_monotone hp hP ⟨hu,hU⟩ ⟨hv₀,hV⟩ huv.le
    have he (x : ℝ) (hx : x < d) :
        entropyScaled p x=d*(d-x)*((p-2)/d*ratio p x-1) := by
      have h₂ : 0 < d-x := sub_pos.mpr hx
      have h₃ : 0 < 1+x^2 := by positivity
      unfold d at *
      unfold entropyScaled ratio
      field_simp [hd.ne',h₂.ne',h₃.ne']
      ring
    rw [he v hV] at hneg
    have hvn : (p-2)/d*ratio p v-1 ≤ 0 :=
      nonpos_of_mul_nonpos_right hneg (mul_pos hd (sub_pos.mpr hV))
    have h₀ : 0 ≤ (p-2)/d := div_nonneg (sub_nonneg.mpr hp) hd.le
    have hUp := mul_le_mul_of_nonneg_left hh h₀
    rw [he u hU]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le (sub_nonneg.mpr hU.le)) (by linarith only [hvn,hUp])
  · have hV' : d ≤ v := le_of_not_gt hV
    have hρ := entropyWeight_pos hp hv₀
    have hu₂ : 0 ≤ 1-v^2 := by have hh := mul_le_mul hv.le hv.le hv₀.le zero_le_one; nlinarith only [hh]
    have hterm : 0 ≤ (p-2)*v*entropyWeight p v*(1-v^2)/(1+v^2)^2 := by
      have hh := sub_nonneg.mpr hp
      positivity
    change d*(v-d)+(p-2)*v*entropyWeight p v*(1-v^2)/(1+v^2)^2 ≤ 0 at hneg
    have hvd : v=d := le_antisymm (by
      by_contra! hh
      have hpos := mul_pos hd (sub_pos.mpr hh)
      linarith only [hneg,hterm,hpos]) hV'
    have hpp : p=2 := by
      have h' : 0 < 1-v^2 := by have hh := mul_lt_mul_of_pos_right hv hv₀; nlinarith only [hh,hv]
      by_contra! h
      have hlt := lt_of_le_of_ne hp (Ne.symm h)
      have hpos : 0 < (p-2)*v*entropyWeight p v*(1-v^2)/(1+v^2)^2 := by
        have hlt := sub_pos.mpr hlt
        positivity
      rw [hvd, sub_self, mul_zero, zero_add] at hneg
      have he : (p-2)*d*entropyWeight p d*(1-d^2)/(1+d^2)^2 =
          (p-2)*v*entropyWeight p v*(1-v^2)/(1+v^2)^2 := by rw [hvd]
      linarith only [hneg,hpos,he]
    have hU : u < entropyD p := by change u < d; simpa only [hvd] using huv
    unfold entropyScaled
    have hh := mul_nonpos_of_nonneg_of_nonpos (entropyD_pos hp).le (sub_nonpos.mpr hU.le)
    simpa only [hpp, sub_self, zero_mul, zero_div, add_zero] using hh

end

end ACS12.Analytic

end EntropyShape

section EntropyDerivative

namespace ACS12.Analytic

open Set

noncomputable section

def entropyFirst (p u : ℝ) : ℝ :=
  (p-1)*(Real.log u+1) -
    entropyBeta p*(Real.log ((1+u^2)/2)+2*u^2/(1+u^2)) - (1+entropyBeta p) +
    entropyC p*Real.log u+entropyWeight p u/u -
    entropyL p*entropyC p*(Real.log (entropyWeight p u)+1) + entropyC p

def entropySecond (p u : ℝ) : ℝ :=
  (p-1)/u - entropyBeta p*(2*u/(1+u^2)+4*u/(1+u^2)^2) +
    2*entropyC p/u - entropyWeight p u/u^2 -
    entropyL p*(entropyC p)^2/entropyWeight p u

private theorem weight_deriv (p u : ℝ) :
    HasDerivAt (entropyWeight p) (entropyC p) u := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  unfold entropyWeight
  simpa only [mul_one] using (hi.const_mul (entropyC p)).add_const (entropyD p)

private theorem log_square_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log ((1+t^2)/2)) (2*u/(1+u^2)) u := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have H : 0 < (1+u^2)/2 := by positivity
  convert (((hi.pow 2).const_add 1).div_const 2).log H.ne' using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem square_quot_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ => 2*t^2/(1+t^2)) (4*u/(1+u^2)^2) u := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have H : 0 < 1+u^2 := by positivity
  convert ((hi.pow 2).const_mul 2).div ((hi.pow 2).const_add 1) H.ne' using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem entropyPoint_deriv {p u : ℝ} (hp : 2 ≤ p) (hu : 0 < u) :
    HasDerivAt (entropyPoint p) (entropyFirst p u) u := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hl := hi.log hu.ne'
  have hW := weight_deriv p u
  have hρ := entropyWeight_pos hp hu
  have hA := (hi.mul hl).const_mul (p-1)
  have hB := (hi.mul (log_square_deriv u)).const_mul (entropyBeta p)
  have hC := (hi.sub_const 1).const_mul (1+entropyBeta p)
  have hD := hW.mul hl
  have hE := (hW.mul (hW.log hρ.ne')).const_mul (entropyL p)
  have hF := (hi.sub_const 1).const_mul (entropyC p)
  convert (((((hA.sub hB).sub hC).add hD).sub hE).add hF) using 1
  · funext t
    simp only [entropyPoint, entropyCost, Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring
  · unfold entropyFirst
    field_simp [hu.ne',hρ.ne']
    ring

theorem entropyFirst_deriv {p u : ℝ} (hp : 2 ≤ p) (hu : 0 < u) :
    HasDerivAt (entropyFirst p) (entropySecond p u) u := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hl := hi.log hu.ne'
  have hW := weight_deriv p u
  have hρ := entropyWeight_pos hp hu
  have hA := (hl.add_const 1).const_mul (p-1)
  have hB := ((log_square_deriv u).add (square_quot_deriv u)).const_mul (entropyBeta p)
  have hC := hasDerivAt_const u (1+entropyBeta p)
  have hD := hl.const_mul (entropyC p)
  have hE := hW.div hi hu.ne'
  have hF := ((hW.log hρ.ne').add_const 1).const_mul (entropyL p*entropyC p)
  have hG := hasDerivAt_const u (entropyC p)
  refine (((((((hA.sub hB).sub hC).add hD).add hE).sub hF).add hG)).congr_deriv ?_
  · unfold entropySecond
    field_simp [hu.ne',hρ.ne']
    ring

theorem entropyScaled_eq {p u : ℝ} (hp : 2 ≤ p) (hu : 0 < u) :
    entropyScaled p u = u^2*entropyWeight p u*entropySecond p u := by
  have hρ := entropyWeight_pos hp hu
  have hp₀ : (5*p-1) ≠ 0 := by linarith
  have hq : 0 < 1+u^2 := by positivity
  have hW : entropyWeight p u = (6*u+5*p-7)/(5*p-1) := by
    unfold entropyWeight entropyD entropyC
    field_simp [hp₀]
    ring
  have hW₀ : (6*u+5*p-7) ≠ 0 := by
    have hh : 0 < 6*u+5*p-7 := by linarith
    exact hh.ne'
  unfold entropyScaled entropySecond entropyL entropyBeta
  rw [hW]
  unfold entropyD entropyC
  field_simp [hu.ne',hp₀,hW₀,hq.ne']
  ring

@[simp] theorem entropyPoint_one (p : ℝ) : entropyPoint p 1 = 0 := by
  have hw : entropyWeight p 1=1 := by unfold entropyWeight entropyD; ring
  norm_num [entropyPoint,entropyCost,hw]

@[simp] theorem entropyFirst_one {p : ℝ} (hp : 2 ≤ p) : entropyFirst p 1 = 0 := by
  have hw : entropyWeight p 1=1 := by unfold entropyWeight entropyD; ring
  have hc : entropyL p*entropyC p=entropyC p+1 := by
    unfold entropyL entropyC
    field_simp [show 5*p-1 ≠ 0 by linarith]
    ring
  norm_num [entropyFirst,hw]
  rw [show entropyL p*entropyC p=entropyC p+1 from hc]
  unfold entropyBeta
  ring

theorem entropySecond_nonneg_high {p u : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4) (hu : 1 ≤ u) :
    0 ≤ entropySecond p u := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hh := entropyScaled_high hp hP hu
  rw [entropyScaled_eq hp hu₀] at hh
  have hρ := entropyWeight_pos hp hu₀
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem entropySecond_one_cut {p u v : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) (hneg : entropySecond p v ≤ 0) :
    entropySecond p u ≤ 0 := by
  have hv₀ := hu.trans huv
  have hρv := entropyWeight_pos hp hv₀
  have hρu := entropyWeight_pos hp hu
  have hnv : entropyScaled p v ≤ 0 := by
    rw [entropyScaled_eq hp hv₀]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  have h := entropyScaled_one_cut hp hP hu huv hv hnv
  rw [entropyScaled_eq hp hu] at h
  exact nonpos_of_mul_nonpos_right h (by positivity)

theorem entropyPoint_high {p u : ℝ} (hp : 2 ≤ p) (hP : p ≤ 4) (hu : 1 ≤ u) :
    0 ≤ entropyPoint p u := by
  have hm : MonotoneOn (entropyFirst p) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (entropyFirst_deriv hp (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (entropyFirst_deriv hp (zero_lt_one.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx : 1 ≤ x := interior_subset hx
      rw [(entropyFirst_deriv hp (zero_lt_one.trans_le hx)).deriv]
      exact entropySecond_nonneg_high hp hP hx
  have hm' : MonotoneOn (entropyPoint p) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (entropyPoint_deriv hp (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (entropyPoint_deriv hp (zero_lt_one.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx : 1 ≤ x := interior_subset hx
      rw [(entropyPoint_deriv hp (zero_lt_one.trans_le hx)).deriv,← entropyFirst_one hp]
      exact hm (Set.mem_Ici.mpr (le_refl (1:ℝ))) hx hx
  rw [← entropyPoint_one p]
  exact hm' (Set.mem_Ici.mpr (le_refl (1:ℝ))) hu hu

end

end ACS12.Analytic

end EntropyDerivative

section EntropyEndpoint

namespace ACS12.Analytic

open Set

private theorem endpoint_log_ten : Real.log 10 < 231 / 100 := ACS12.log_ten_upper

private theorem endpoint_neg_log_ge {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    2 * t / (2 - t) ≤ -Real.log (1 - t) := by
  let f (x : ℝ) := -Real.log (1 - x) - 2 * x / (2 - x)
  have hD (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt f (x ^ 2 / ((1 - x) * (2 - x) ^ 2)) x := by
    have hn₁ : 1 - x ≠ 0 := (sub_pos.mpr (hx.2.trans_lt ht₁)).ne'
    have hn₂ : 2 - x ≠ 0 := by linarith only [hx.2, ht₁]
    have h₁ := (((hasDerivAt_id x).const_sub 1).log hn₁).neg
    have h₂ := ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_sub 2) hn₂
    refine (h₁.sub h₂).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp [hn₁, hn₂]
    ring
  have hM : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hD x hx').deriv]
      exact div_nonneg (sq_nonneg x)
        (mul_nonneg (by linarith only [hx'.2, ht₁]) (sq_nonneg (2 - x)))
  have h := hM ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h₀ : f 0 = 0 := by norm_num [f, Real.log_one]
  rw [h₀] at h
  exact sub_nonneg.mp h

private noncomputable def endpointG (y : ℝ) : ℝ :=
  -(6 * y / 5 - 7) * Real.log y + (y - 10) / 15 + y * (y - 1) / 10 +
    y + 2 - 24 / (y - 3) - 6

private theorem endpointG_deriv {y : ℝ} (hy : 10 ≤ y) :
    HasDerivAt endpointG (y / 5 - 7 / 30 + 7 / y + 24 / (y - 3) ^ 2 - (6 / 5) * Real.log y) y := by
  have hy₀ : y ≠ 0 := by linarith
  have hy' : y - 3 ≠ 0 := by linarith
  have h := hasDerivAt_id y
  have h1 := ((((h.const_mul 6).div_const 5).sub_const 7).neg).mul (Real.hasDerivAt_log hy₀)
  have h2 := (h.sub_const 10).div_const 15
  have h3 := (h.mul (h.sub_const 1)).div_const 10
  have h4 := (hasDerivAt_const y (24 : ℝ)).div (h.sub_const 3) hy'
  unfold endpointG
  refine ((((((h1.add h2).add h3).add h).add_const 2).sub h4).sub_const 6).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq, mul_one, zero_mul, zero_sub]
  field_simp [hy₀, hy']
  ring

private theorem endpointG_slope_pos {y : ℝ} (hy : 10 ≤ y) :
    0 < y / 5 - 7 / 30 + 7 / y + 24 / (y - 3) ^ 2 - (6 / 5) * Real.log y := by
  have hy₀ : 0 < y := by linarith
  have hy₃ : 0 < y - 3 := by linarith
  have hL := Real.log_le_sub_one_of_pos (div_pos hy₀ (by norm_num : (0 : ℝ) < 10))
  rw [Real.log_div hy₀.ne' (by norm_num)] at hL
  have hLog : Real.log y < y / 10 + 131 / 100 := by
    linarith only [hL, endpoint_log_ten]
  have hT₁ : 7 / 15 - (7 / 225) * (y - 15) ≤ 7 / y := by
    apply (le_div_iff₀ hy₀).mpr
    nlinarith only [sq_nonneg (y - 15)]
  have hT₂ : 24 / 100 - (48 / 1000) * (y - 13) ≤ 24 / (y - 3) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hy₃)).mpr
    have h := mul_nonneg (sq_nonneg (y - 13))
      (show 0 ≤ 2 * y + 4 by linarith)
    nlinarith only [h]
  linarith only [hLog, hT₁, hT₂, hy]

private theorem endpointG_pos {y : ℝ} (hy : 10 ≤ y) : 0 < endpointG y := by
  have hM : MonotoneOn endpointG (Ici 10) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (endpointG_deriv hx).continuousAt.continuousWithinAt
    · exact fun x hx => (endpointG_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(endpointG_deriv hx').deriv]
      exact (endpointG_slope_pos hx').le
  have h0 : 0 < endpointG 10 := by
    norm_num [endpointG]
    linarith only [endpoint_log_ten]
  exact h0.trans_le (hM (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy)

private theorem endpoint_formula {y : ℝ} (hy : 10 ≤ y) :
    y * entropyPoint (y / 5) (1 / y) =
      -(6 * y / 5 - 7) * Real.log y + (y - 10) / 10 * Real.log (2 / (1 + (1 / y) ^ 2)) +
      y * (y - 1) / 10 - (y + 5) * (y - 6) / 6 * Real.log (1 - 6 / y) - 6 := by
  have hy₀ : 0 < y := by linarith
  have hy₁ : y - 1 ≠ 0 := by linarith
  have hc : entropyC (y / 5) = 6 / (y - 1) := by
    unfold entropyC
    congr 1
    ring
  have hW : entropyWeight (y / 5) (1 / y) = 1 - 6 / y := by
    unfold entropyWeight entropyD
    rw [hc]
    field_simp [hy₀.ne', hy₁]
    ring
  have hl : Real.log (1 / y) = -Real.log y := by rw [one_div, Real.log_inv]
  have harg : 0 < 1 + (1 / y) ^ 2 := by positivity
  have hflip : Real.log ((1 + (1 / y) ^ 2) / 2) = -Real.log (2 / (1 + (1 / y) ^ 2)) := by
    rw [Real.log_div harg.ne' (by norm_num), Real.log_div (by norm_num) harg.ne']
    ring
  unfold entropyPoint entropyCost entropyBeta entropyL
  rw [hW, hl, hflip, hc]
  field_simp [hy₀.ne', hy₁]
  ring

theorem entropy_endpoint {p : ℝ} (hp : 2 ≤ p) (_hP : p ≤ 4) :
    0 < entropyPoint p (1 / (5 * p)) := by
  let y := 5 * p
  have hy : 10 ≤ y := by dsimp [y]; linarith
  have hy₀ : 0 < y := by linarith
  have hy₃ : 0 < y - 3 := by linarith
  have hG := endpointG_pos hy
  have hIdentity := endpoint_formula hy
  have hpEq : y / 5 = p := by dsimp [y]; ring
  rw [hpEq] at hIdentity
  have hInv : 1 / y ≤ 1 / 10 := by
    exact one_div_le_one_div_of_le (by norm_num) hy
  have hLog₁ := Real.log_le_sub_one_of_pos (show 0 < 1 + (1 / y) ^ 2 by positivity)
  have hLog₂ : (69 / 100 : ℝ) < Real.log 2 := by linarith only [ACS12.log_two_lower]
  have hLogRatio : (2 / 3 : ℝ) ≤ Real.log (2 / (1 + (1 / y) ^ 2)) := by
    rw [Real.log_div (by norm_num) (by positivity)]
    have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / y) hInv 2
    linarith only [hSq, hLog₁, hLog₂]
  have ht : (6 : ℝ) / y < 1 := (div_lt_one hy₀).mpr (by linarith)
  have hLogNeg := endpoint_neg_log_ge (show 0 ≤ 6 / y by positivity) ht
  have hNeg : 6 / (y - 3) ≤ -Real.log (1 - 6 / y) := by
    have he : 2 * (6 / y) / (2 - 6 / y) = 6 / (y - 3) := by
      apply (div_eq_iff (show 2 - 6 / y ≠ 0 by linarith)).mpr
      field_simp [hy₀.ne', hy₃.ne']
      ring
    rwa [he] at hLogNeg
  have hTerm₁ := mul_le_mul_of_nonneg_left hLogRatio
    (show 0 ≤ (y - 10) / 10 by linarith)
  have hTerm₂ := mul_le_mul_of_nonneg_left hNeg
    (show 0 ≤ (y + 5) * (y - 6) / 6 by
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
  have he : (y + 5) * (y - 6) / 6 * (6 / (y - 3)) = y + 2 - 24 / (y - 3) := by
    field_simp [hy₃.ne']
    ring
  rw [he] at hTerm₂
  change 0 < entropyPoint p (1 / y)
  apply pos_of_mul_pos_right _ hy₀.le
  unfold endpointG at hG
  linarith only [hIdentity, hTerm₁, hTerm₂, hG]

end ACS12.Analytic

end EntropyEndpoint

section Entropy

namespace ACS12.Analytic

open Set

theorem entropy_point {p u : ℝ} (hp : 2 ≤ p) (hp₄ : p ≤ 4) (hu : 1/(5*p) ≤ u) :
    0 ≤ entropyPoint p u := by
  by_cases hu₁ : 1 ≤ u
  · exact entropyPoint_high hp hp₄ hu₁
  · have h : u < 1 := lt_of_not_ge hu₁
    have hp₀ : 0 < p := by linarith
    have h₀ : 0 < 1/(5*p) := by positivity
    apply le_of_lt
    apply positive_to_left (f := entropyPoint p) (d := entropyFirst p) (e := entropySecond p)
      (a := 1/(5*p)) (b := 1) hu h
    · exact fun t ht => entropyPoint_deriv hp (h₀.trans_le ht.1)
    · exact fun t ht => entropyFirst_deriv hp (h₀.trans_le ht.1)
    · exact entropyPoint_one p
    · exact entropyFirst_one hp
    · exact entropy_endpoint hp hp₄
    · intro u v hua huv hv hn
      exact entropySecond_one_cut hp hp₄ (h₀.trans hua) huv hv hn

end ACS12.Analytic

end Entropy

section WeightedRange

namespace ACS12.Analytic
open ACS12.Pressure ACS12.NativeCells

theorem relative_floor {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i j, m i ≤ 5*p*m j)
    (j : Fin n) : 1/(5*p) ≤ relativeMass m j := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hM : 0 < meanMass m := div_pos (massTotal_pos hn hm) hN
  have h : meanMass m ≤ 5*p*m j := by
    rw [meanMass,div_le_iff₀ hN]
    exact (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hc i j).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])
  rw [relativeMass,div_le_div_iff₀ (by positivity) hM,one_mul,mul_comm (m j)]
  exact h

theorem two_four_of_pointwise {n : ℕ} {p : ℝ} (hn : 5 ≤ n) (hp : 2 ≤ p) (hp₄ : p ≤ 4)
    (F : Configuration n p)
    (hpoint : ∀ x : ℝ, 1/(5*p) ≤ x → 0 ≤ entropyPoint p x) :
    IsEqualMassRegular F := by
  let m := sortedPressureMass F
  let u := relativeMass m
  have hm (i : Fin n) : 0 < m i := F.mass_pos _
  have hn₀ : 0 < n := by omega
  have hn₂ : 2 ≤ n := by omega
  have hp₀ : 0 < p := by linarith
  have hM : 0 < meanMass m := div_pos (massTotal_pos hn₀ hm) (Nat.cast_pos.mpr hn₀)
  have hu (i : Fin n) : 0 < u i := div_pos (hm i) hM
  have hratio (i j : Fin n) : F.mass i ≤ 5*p*F.mass j := by
    have h := (div_lt_iff₀ (by positivity : 0 < 5*p)).mp (analytic_mass_floor_high hn hp hp₄ F j i)
    exact h.le.trans_eq (mul_comm _ _)
  by_cases hne : ∃ i, u i ≠ 1
  · have hr := weighted_high hn₂ hp hp₄ F (fun i j => (hratio i j).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp₄]) (F.mass_pos j).le))
    have hhalf := (joint_mean_half hp hp₄ (show 5 ≤ (n:ℝ) by exact_mod_cast hn)).le
    have ht := average_cost_lt hn₂ hp hp₄ hhalf hm hne
    have hE := entropy_average hn₀ hp hu (relativeMass_sum hn₀ hm)
      (fun i => hpoint (u i) (relative_floor hn₀ hp₀ hm (fun i j => hratio _ _) i))
    have he := (add_lt_add_right ht (entropyL p * Real.log (avgPow u (1/entropyL p))))
    exact ((lt_of_le_of_lt hE he).not_ge hr).elim
  push Not at hne
  apply F.equal_mass_regular hn₂ hp₀.le hM
  intro i
  have h := (div_eq_one_iff_eq hM.ne').mp (hne ((Tuple.sort F.phase).symm i))
  simpa only [m,sortedPressureMass,Function.comp_apply,Equiv.apply_symm_apply] using h

theorem lower_weighted_range {n : ℕ} {p : ℝ} (hn : 5 ≤ n) (hp : 7/4 ≤ p) (hp₂ : p ≤ 2)
    (F : Configuration n p) : IsEqualMassRegular F := by
  apply weighted_low (by omega) hp hp₂ F
  intro i j
  linarith only [analytic_mass_floor_low hn hp hp₂ F j i]

end ACS12.Analytic

end WeightedRange
