import ACS12.LineTrial

/-! Comparison with the line and rigidity through exponent seven quarters. -/

section LineSamples

namespace ACS12.Line

open Set MeasureTheory Filter GammaMeasure CenteredCircle.AllN
open GammaDeficit (lineDensity lineDensity_exp_integral lineDensity_exp_integrable)

noncomputable section

theorem power_samples_summable {s t q : ℝ} (hs : 1 < s) (ht : 0 < t) (hq : 0 < q) :
    Summable (fun n : ℕ => (t+(n:ℝ)*q)^(-s)) := by
  let k := min t q
  have hk : 0 < k := lt_min ht hq
  apply ((powerTail_summable hs (1:ℕ)).mul_left (k^(-s))).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    have hN : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hbase : k*(1+(n:ℝ)) ≤ t+(n:ℝ)*q := by
      have h₁ : k ≤ t := min_le_left _ _
      have h₂ := mul_le_mul_of_nonneg_left (min_le_right t q) hN
      nlinarith only [h₁,h₂]
    have hh := Real.rpow_le_rpow_of_nonpos (show 0 < k*(1+(n:ℝ)) by positivity) hbase
      (show -s ≤ 0 by linarith)
    rw [Real.mul_rpow hk.le (show 0 ≤ 1+(n:ℝ) by positivity)] at hh
    simpa only [Nat.cast_one] using hh

theorem J_samples_summable {p t q : ℝ} (hp : 1 ≤ p) (ht : 0 < t) (hq : 0 < q) :
    Summable (fun n : ℕ => J p (t+(n:ℝ)*q)) := by
  have h₁ := (power_samples_summable (s := p+1) (by linarith) ht hq).mul_left (A*p)
  have ht' : 0 < t+1 := by positivity
  have h₂ := (power_samples_summable (s := p+1) (by linarith) ht' hq).mul_left ((1-A)*p)
  have h₃ := (power_samples_summable (s := p+2) (by linarith) ht' hq).mul_left (a*p*(p+1))
  convert (h₁.add h₂).add h₃ using 1
  funext n
  simp only [J, slope, curvature]
  rw [show t+1+(n:ℝ)*q=t+(n:ℝ)*q+1 by ring]
  ring

private theorem rpow_sampling_antitone {s t : ℝ} (hs : 1 < s) (ht : 0 < t) :
    AntitoneOn (samplingTail (fun x : ℝ => x^(-s)) t) (Ioi 0) := by
  let ρ := lineDensity s
  let μ := densityMeasure ρ
  have hρ : Measurable ρ := by unfold ρ lineDensity; fun_prop
  have hs₀ : 0 < s := by linarith
  have hpos (u : ℝ) (hu : 0 < u) : 0 < ρ u := lineDensity_pos hs₀ hu
  letI : NeZero μ := ⟨densityMeasure_ne_zero ρ hρ hpos⟩
  have hi (x : ℝ) (hx : 0 < x) : Integrable (fun u : ℝ => Real.exp (-u*x)) μ := by
    unfold μ densityMeasure
    apply (integrable_withDensity_iff_integrable_smul' (hρ.ennreal_ofReal) (by simp)).mpr
    apply (lineDensity_exp_integrable hs₀ hx).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [ENNReal.toReal_ofReal (hpos u hu).le, smul_eq_mul]
  have hl (x : ℝ) (hx : 0 < x) : laplaceKernel μ x = x^(-s) := by
    rw [laplace_density_integral ρ hρ (fun u hu => (hpos u hu).le)]
    exact lineDensity_exp_integral hs₀ hx
  have hsum (x q : ℝ) (hx : 0 < x) (hq : 0 < q) :
      Summable (fun n : ℕ => laplaceKernel μ (x+(n:ℝ)*q)) := by
    exact (power_samples_summable hs hx hq).congr
      (fun n => (hl _ (by positivity)).symm)
  have hanti := (strictAntiOn_samplingTail_laplace μ t ht.le
    (densityMeasure_positive_support ρ hρ) hi hsum).antitoneOn
  intro j hj k hk hjk
  have hj₀ : 0 < j := hj
  have hk₀ : 0 < k := hk
  have he (q : ℝ) (hq : 0 < q) : samplingTail (fun x : ℝ => x^(-s)) t q =
      samplingTail (laplaceKernel μ) t q := by
    unfold samplingTail
    congr 1
    apply tsum_congr
    intro n
    exact (hl _ (by positivity)).symm
  rw [he _ hj₀,he _ hk₀]
  exact hanti hj hk hjk

theorem J_tail_ge_unit {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hQ : q ≤ 1) :
    samplingTail (J p) 1 1 ≤ samplingTail (J p) 1 q := by
  have hs : 1 < p+1 := by linarith
  have hv : 1 < p+2 := by linarith
  have hA : 0 ≤ A*p := by unfold A a b; positivity
  have hB : 0 ≤ (1-A)*p := by
    apply mul_nonneg (by norm_num [A,a,b])
    linarith
  have hC : 0 ≤ a*p*(p+1) := by unfold a; positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (rpow_sampling_antitone hs (by norm_num : (0:ℝ)<1) (show q ∈ Ioi (0:ℝ) from hq) (by norm_num : (1:ℝ) ∈ Ioi 0) hQ) hA
  have h₂ := mul_le_mul_of_nonneg_left
    (rpow_sampling_antitone hs (by norm_num : (0:ℝ)<2) (show q ∈ Ioi (0:ℝ) from hq) (by norm_num : (1:ℝ) ∈ Ioi 0) hQ) hB
  have h₃ := mul_le_mul_of_nonneg_left
    (rpow_sampling_antitone hv (by norm_num : (0:ℝ)<2) (show q ∈ Ioi (0:ℝ) from hq) (by norm_num : (1:ℝ) ∈ Ioi 0) hQ) hC
  have he (r : ℝ) (hr : 0 < r) : samplingTail (J p) 1 r =
      A*p*samplingTail (fun x : ℝ => x^(-(p+1))) 1 r +
      (1-A)*p*samplingTail (fun x : ℝ => x^(-(p+1))) 2 r +
      a*p*(p+1)*samplingTail (fun x : ℝ => x^(-(p+2))) 2 r := by
    unfold samplingTail
    have he₁ (n : ℕ) : 1+(n+1:ℕ)*r=1+r+(n:ℝ)*r := by push_cast; ring
    have he₂ (n : ℕ) : 2+(n+1:ℕ)*r=2+r+(n:ℝ)*r := by push_cast; ring
    have he₃ (n : ℕ) : J p (1+(n+1:ℕ)*r)=
        A*p*(1+(n+1:ℕ)*r)^(-(p+1)) + (1-A)*p*(2+(n+1:ℕ)*r)^(-(p+1)) +
          a*p*(p+1)*(2+(n+1:ℕ)*r)^(-(p+2)) := by
      unfold J slope curvature
      rw [show 1+(n+1:ℕ)*r+1=2+(n+1:ℕ)*r by ring]
      ring
    simp_rw [he₃]
    have h₁ := (power_samples_summable hs (t := 1+r) (by positivity) hr).mul_left (A*p)
    have h₂ := (power_samples_summable hs (t := 2+r) (by positivity) hr).mul_left ((1-A)*p)
    have h₃ := (power_samples_summable hv (t := 2+r) (by positivity) hr).mul_left (a*p*(p+1))
    simp_rw [he₁,he₂]
    rw [(h₁.add h₂).tsum_add h₃, h₁.tsum_add h₂]
    simp only [tsum_mul_left]
    ring
  rw [he _ zero_lt_one,he _ hq]
  linarith only [h₁,h₂,h₃]

theorem J_unit_sum {p : ℝ} (hp : 1 ≤ p) :
    samplingHead (J p) 1 1 = pureZ p-(1-A)*p+a*(pureQ p-p*(p+1)) := by
  have hs : 1 < p+1 := by linarith
  have hv : 1 < p+2 := by linarith
  unfold samplingHead
  simp only [mul_one,one_mul]
  have he (j : ℕ) : J p (1+(j:ℝ)) =
      A*p*(1+(j:ℝ))^(-(p+1))+(1-A)*p*(2+(j:ℝ))^(-(p+1))+
      a*p*(p+1)*(2+(j:ℝ))^(-(p+2)) := by
    unfold J curvature slope
    rw [show 1+(j:ℝ)+1=2+(j:ℝ) by ring]
    ring
  simp_rw [he]
  have h₁ := (powerTail_summable hs (1:ℕ)).mul_left (A*p)
  have h₂ := (powerTail_summable hs (2:ℕ)).mul_left ((1-A)*p)
  have h₃ := (powerTail_summable hv (2:ℕ)).mul_left (a*p*(p+1))
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h₁ h₂ h₃
  rw [(h₁.add h₂).tsum_add h₃,h₁.tsum_add h₂]
  simp only [tsum_mul_left]
  have ht (r : ℝ) (m : ℕ) : (∑' j : ℕ, ((m:ℝ)+(j:ℝ))^(-r)) = powerTail r m := by
    unfold powerTail
    apply tsum_congr
    intro j
    ring_nf
  rw [show (1:ℝ)=((1:ℕ):ℝ) by norm_num,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ht,ht,ht]
  have hS := powerTail_shift hs 1
  have hV := powerTail_shift hv 1
  norm_num only [Nat.reduceAdd,Nat.cast_one,Real.one_rpow] at hS hV
  norm_num only [Nat.cast_one,Nat.cast_ofNat]
  rw [hS,hV]
  unfold pureZ pureQ
  ring

end

end ACS12.Line

end LineSamples

section LineTaylor

namespace ACS12.Line

open Set

noncomputable section

theorem rpow_taylor_lower {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 2) (hu : 0 < u) (hU : u ≤ 1) :
    1-p*(1-u)+p*(p-1)*(1-u)^2/2 ≤ u^p := by
  let f (x : ℝ) := x^p -(1-p*(1-x)+p*(p-1)*(1-x)^2/2)
  let g (x : ℝ) := p*x^(p-1)-(p-p*(p-1)*(1-x))
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have hi : HasDerivAt (fun t : ℝ => 1-p*(1-t)+p*(p-1)*(1-t)^2/2)
        (p-p*(p-1)*(1-x)) x := by
      have h₁ : HasDerivAt (fun t : ℝ => 1-t) (-1) x := (hasDerivAt_id x).const_sub 1
      convert (((hasDerivAt_const x (1:ℝ)).sub (h₁.const_mul p)).add
        (((h₁.pow 2).const_mul (p*(p-1))).div_const 2)) using 1
      ring
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub hi
  have hG (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (p*(p-1)*(x^(p-2)-1)) x := by
    have h₁ : HasDerivAt (fun t : ℝ => p-p*(p-1)*(1-t)) (p*(p-1)) x := by
      refine ((hasDerivAt_const x p).sub
        (((hasDerivAt_id x).const_sub 1).const_mul (p*(p-1)))).congr_deriv ?_
      ring
    convert ((Real.hasDerivAt_rpow_const (p := p-1) (Or.inl hx.ne')).const_mul p).sub h₁ using 1
    rw [show p-1-1=p-2 by ring]
    ring
  have hm : MonotoneOn g (Icc u 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hG x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (hG x (hu.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hG x (hu.trans_le hx.1)).deriv]
      have hx' : 1 ≤ x^(p-2) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
          (hu.trans_le hx.1) hx.2 (sub_nonpos.mpr hP)
      exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hp)) (sub_nonneg.mpr hx')
  have g1 : g 1=0 := by unfold g; rw [Real.one_rpow]; ring
  have hn : AntitoneOn f (Icc u 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hD x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (hu.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      rw [(hD x (hu.trans_le hx.1)).deriv,← g1]
      exact hm hx ⟨hU,le_rfl⟩ hx.2
  have he := hn ⟨le_rfl,hU⟩ ⟨hU,le_rfl⟩ hU
  unfold f at he
  rw [Real.one_rpow] at he
  linarith only [he]

end

end ACS12.Line

end LineTaylor

section LineComparison

namespace ACS12.Line

open Set GammaMeasure CenteredCircle.AllN

noncomputable section

private theorem unit_G_lower {p : ℝ} (hp : 1 ≤ p) : (1/2-a)*p ≤ kernel p 0 1 := by
  have hp₀ : 0 ≤ p := by linarith
  have hc : ContinuousOn (slope p) (Icc 1 2) := fun x hx =>
    (slope_deriv (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
  have hc₁ : ContinuousOn (fun x => p*slope 1 x) (Icc 1 2) := fun x hx =>
    ((slope_deriv (zero_lt_one.trans_le hx.1)).const_mul p).continuousAt.continuousWithinAt
  have he₀ : (1:ℝ)+1=2 := by norm_num
  have hI : (∫ x in (1:ℝ)..2, slope p x) ≤ ∫ x in (1:ℝ)..2, p*slope 1 x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hc.intervalIntegrable_of_Icc (by norm_num)) (hc₁.intervalIntegrable_of_Icc (by norm_num))
    intro x hx
    unfold slope
    have hh := Real.rpow_le_rpow_of_exponent_le hx.1 (show -(p+1) ≤ -(1+1:ℝ) by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_left hh hp₀
  have hK : diff (radial p) 1 1 ≤ p/2 := by
    rw [← he₀, ← diff_radial_integral zero_lt_one zero_le_one, intervalIntegral.integral_const_mul,
      ← diff_radial_integral zero_lt_one zero_le_one] at hI
    have hh : diff (radial 1) 1 1 = 1/2 := by
      norm_num [diff,radial,Real.rpow_neg_one]
    rw [hh] at hI
    linarith only [hI]
  have hS : slope p 1=p := by simp [slope]
  have ha : 0 ≤ a := by norm_num [a]
  have hU : 0 ≤ slope p (1+1) := slope_nonneg hp₀ (by norm_num)
  unfold kernel diff
  simp only [mul_zero,add_zero]
  rw [hS]
  unfold diff at hK
  linear_combination hK + mul_nonneg ha hU

private theorem unit_J_upper {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) : J p 1 ≤ 9/16*p := by
  have hp₀ : 0 ≤ p := by linarith
  have hX : (2:ℝ)^(-(p+1)) ≤ 1/4 := by
    calc _ ≤ (2:ℝ)^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_neg (by norm_num),Real.rpow_two]; norm_num
  have hC : 0 ≤ 1-A+a*(p+1)/2 := by unfold A a b; linarith
  have hD : 1-A+a*(p+1)/2 ≤ 307/300 := by unfold A a b; linarith
  have hmul := mul_le_mul hX hD hC (by norm_num : (0:ℝ)≤1/4)
  have hh : J p 1=p*(A+(1-A+a*(p+1)/2)*(2:ℝ)^(-(p+1))) := by
    unfold J
    norm_num only [one_add_one_eq_two]
    rw [curvature_ratio (by norm_num : (0:ℝ)<2)]
    simp only [slope, Real.one_rpow,mul_one]
    ring
  rw [hh]
  have hm := mul_le_mul_of_nonneg_left hmul hp₀
  unfold A a b at hm ⊢
  linear_combination hm

private theorem first_clip {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 < u) (hU : u < 1) :
    let d := 1-u
    let q := 1-h p d
    q*max 0 (kernel p (1/u-1) 1) ≤
      q*kernel p 0 1-d*J p 1-p*d^2*(1/25+2*d/5) := by
  let d := 1-u
  let q := 1-h p d
  have hd : 0 < d := by unfold d; linarith
  have hD : d < 1/3 := by unfold d; linarith
  have hQ : 17/20 ≤ q := by unfold q; have := h_le hP hd.le hD.le; linarith
  have hq : 0 ≤ q := by linarith
  have hp₀ : 0 ≤ p := by linarith
  have hG := unit_G_lower hp
  have hG₀ : 0 ≤ (1/2-a)*p := by unfold a; positivity
  have hE := mul_le_mul hQ hG hG₀ hq
  have h₁ := mul_le_mul_of_nonneg_left (unit_J_upper hp hP) hd.le
  have h₂ := mul_le_mul_of_nonneg_right hD.le (show 0 ≤ 9/16*p by positivity)
  have hD₂ : d^2 ≤ 1/9 := by
    have hh := mul_le_mul hD.le hD.le hd.le (show (0:ℝ)≤1/3 by norm_num)
    nlinarith only [hh]
  have h₃ : p*d^2*(1/25+2*d/5) ≤ p*(1/9)*(13/75) := by
    have hh := mul_le_mul hD₂ (show 1/25+2*d/5 ≤ (13/75:ℝ) by linarith) (by positivity) (by norm_num)
    convert mul_le_mul_of_nonneg_left hh hp₀ using 1 <;> ring
  have hR : 0 ≤ q*kernel p 0 1-d*J p 1-p*d^2*(1/25+2*d/5) := by
    unfold a at hE
    linarith only [hE,h₁,h₂,h₃,hp₀]
  have hG' := first_gain hp hP hu hU
  change d*J p 1+p*d^2*(1/25+2*d/5) ≤ q*loss p (1/u-1) 1 at hG'
  unfold loss at hG'
  change q*max 0 (kernel p (1/u-1) 1) ≤ _
  rw [mul_max_of_nonneg _ _ hq,mul_zero]
  exact max_le hR (by linarith only [hG'])

private theorem kernel_scale {p u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    kernel p (1/u-1) t = u^p*lineG p u (u*t) := by
  have hℓ : 0 < t+1/u := by positivity
  have ht' : u*t+1=u*(t+1/u) := by field_simp [hu.ne']
  have ha : (a+A*(1/u-1))*u=fixedA u := by
    unfold A a b fixedA
    field_simp [hu.ne']
    ring
  unfold kernel diff slope radial lineG fixedZ
  rw [show 1+(1/u-1)=1/u by ring, ht']
  rw [Real.mul_rpow hu.le ht.le,Real.mul_rpow hu.le ht.le,
    Real.mul_rpow hu.le hℓ.le,Real.mul_rpow hu.le hℓ.le]
  have he : u^p*u^(-p)=1 := by rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
  have hE : u^p*u^(-(p+1))=u⁻¹ := by rw [← Real.rpow_add hu, show p+ -(p+1)= -1 by ring, Real.rpow_neg_one]
  have heA : fixedA u*u⁻¹=a+A*(1/u-1) := by
    rw [← ha, mul_assoc,mul_inv_cancel₀ hu.ne',mul_one]
  calc
    _ = (u*u⁻¹-fixedA u*u⁻¹)*p*t^(-(p+1))+
        fixedA u*u⁻¹*p*(t+1/u)^(-(p+1)) - 1*t^(-p)+1*(t+1/u)^(-p) := by
      rw [heA,mul_inv_cancel₀ hu.ne']
      ring
    _ = _ := by
      linear_combination -((u-fixedA u)*p*t^(-(p+1))+fixedA u*p*(t+1/u)^(-(p+1)))*hE +
        (t^(-p)-(t+1/u)^(-p))*he

private theorem correction_bound {p d q : ℝ} (hp : 1 ≤ p) (hd : 0 < d) (hD : d ≤ 1/3)
    (hq : 0 < q) (hQ : q ≤ 1) (hc : 1/5 < Btail d*q) :
    let t := fun j : ℕ => 1+((j:ℝ)+1)*q
    Summable (fun j : ℕ => max 0 (d*J p (t j)-kernel p 0 (t j))) ∧
    q * (∑' j : ℕ, max 0 (d*J p (t j)-kernel p 0 (t j))) ≤ d^2*tailCost p d := by
  obtain ⟨hS,hT⟩ := discard_sum hp hd hD hq hQ hc
  refine ⟨hS,hT.trans_eq ?_⟩
  have h : 0 < 5*d/(p+1) := by positivity
  have he : (5*d/(p+1))^p=(5*d/(p+1))^(p-1)*(5*d/(p+1)) := by
    calc
      _ = (5*d/(p+1))^((p-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add h,Real.rpow_one]
  rw [he]
  unfold tailCost
  field_simp [show p+1 ≠ 0 by linarith]

private theorem clipped_collect {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 < u) (hU : u < 1) :
    let d := 1-u
    let q := 1-h p d
    q * (∑' j : ℕ, max 0 (kernel p (1/u-1) (1+(j:ℝ)*q))) ≤
      W p (pureZ p) - (h p d-(h p d)^2/4)*M p (pureZ p) (pureQ p) -
        d*(pureZ p-(1-A)*p+a*(pureQ p-p*(p+1))) +
        d^2*(tailCost p d-p*(1/25+2*d/5)) := by
  let d := 1-u
  let q := 1-h p d
  let s := fun j : ℕ => 1+(j:ℝ)*q
  let t := fun j : ℕ => 1+((j:ℝ)+1)*q
  let g := fun j : ℕ => max 0 (kernel p (1/u-1) (s j))
  let c := fun j : ℕ => max 0 (d*J p (t j)-kernel p 0 (t j))
  let y := fun j : ℕ => kernel p 0 (t j)-d*J p (t j)+c j
  have hd : 0 < d := by unfold d; linarith
  have hD : d < 1/3 := by unfold d; linarith
  have hτ := h_pos hp hd hD
  have hQ : 17/20 ≤ q := by unfold q; have := h_le hP hd.le hD.le; linarith
  have hq : 0 < q := by linarith
  have hQ' : q ≤ 1 := by unfold q; linarith
  have hP' : p ≤ 2 := by linarith
  have hB : 1/2-6/25-(1/15)*(1/3) ≤ Btail d := by unfold Btail a b; linarith
  have hC : 1/5 < Btail d*q := by
    have hh := mul_le_mul hB hQ (show 0 ≤ (17/20:ℝ) by norm_num) (by linarith : 0 ≤ Btail d)
    linarith only [hh]
  obtain ⟨hc,hcBound⟩ := correction_bound hp hd hD.le hq hQ' hC
  change Summable c at hc
  change q*(∑' j,c j) ≤ d^2*tailCost p d at hcBound
  have hs₀ (j : ℕ) : 1 ≤ t j := by unfold t; linarith only [show 0 ≤ ((j:ℝ)+1)*q by positivity]
  have he (j : ℕ) : s (j+1)=t j := by unfold s t; push_cast; ring
  have hh (j : ℕ) : g (j+1) ≤ y j := by
    unfold g y c
    rw [he]
    have hp' := kernel_change hp hP hu.le hU.le (hs₀ j)
    have he' : max 0 (kernel p 0 (t j)-d*J p (t j)) =
        kernel p 0 (t j)-d*J p (t j)+max 0 (d*J p (t j)-kernel p 0 (t j)) := by
      by_cases h0 : 0 ≤ kernel p 0 (t j)-d*J p (t j)
      · rw [max_eq_right h0,max_eq_left (by linarith : d*J p (t j)-kernel p 0 (t j) ≤ 0), add_zero]
      · rw [max_eq_left (le_of_not_ge h0),max_eq_right (by linarith : 0 ≤ d*J p (t j)-kernel p 0 (t j))]
        ring
    rw [← he']
    exact max_le_max le_rfl (by unfold loss at hp'; linarith only [hp'])
  have ht' (j : ℕ) : t j=1+q+(j:ℝ)*q := by unfold t; ring
  have hgS : Summable (fun j : ℕ => kernel p 0 (t j)) := by
    simp_rw [ht']
    exact head_kernel_summable hp hP' (by positivity) hq
  have hJS : Summable (fun j : ℕ => J p (t j)) := by
    simp_rw [ht']
    exact J_samples_summable hp (by positivity) hq
  have hy : Summable y := (hgS.sub (hJS.mul_left d)).add hc
  have hg' : Summable (fun j : ℕ => g (j+1)) :=
    hy.of_nonneg_of_le (fun _ => le_max_left _ _) hh
  have hg : Summable g := (summable_nat_add_iff 1).mp hg'
  have hsum := mul_le_mul_of_nonneg_left (hg'.tsum_le_tsum hh hy) hq.le
  have hF := first_clip hp hP hu hU
  have hF' : q*g 0 ≤ q*kernel p 0 1-d*J p 1-p*d^2*(1/25+2*d/5) := by
    simpa [g,s,d,q] using hF
  have h₁ : q*(∑' j, g j) ≤ q*kernel p 0 1-d*J p 1-p*d^2*(1/25+2*d/5)+q*(∑' j,y j) := by
    rw [hg.tsum_eq_zero_add,mul_add]
    exact add_le_add hF' hsum
  have hys : q*(∑' j,y j) =
      samplingTail (kernel p 0) 1 q - d*samplingTail (J p) 1 q + q*(∑' j,c j) := by
    unfold y
    rw [(hgS.sub (hJS.mul_left d)).tsum_add hc, hgS.tsum_sub (hJS.mul_left d),tsum_mul_left]
    unfold samplingTail
    push_cast
    ring
  have hG := line_head_bound hp hP hτ.le (show h p d < 1 by linarith)
  change samplingHead (kernel p 0) 1 q ≤ _ at hG
  have hGs := samplingHead_split (kernel p 0) 1 q
    (head_kernel_summable hp hP' zero_lt_one hq)
  have hJ := mul_le_mul_of_nonneg_left (J_tail_ge_unit hp hq hQ') hd.le
  have hJs := samplingHead_split (J p) 1 1 (J_samples_summable hp zero_lt_one zero_lt_one)
  rw [J_unit_sum hp,one_mul] at hJs
  rw [hys] at h₁
  change q*(∑' j,g j) ≤ _
  linear_combination h₁ + hG - hGs + hJ + d*hJs + hcBound

private theorem lineL_trial_neg {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 < u) (hU : u < 1) :
    lineL p u (trial p u) < 0 := by
  let d := 1-u
  let q := 1-h p d
  let Z := pureZ p
  let Q := pureQ p
  let heads := q*(∑' j : ℕ,max 0 (kernel p (1/u-1) (1+(j:ℝ)*q)))
  have hu₀ : 0 < u := by linarith
  have hd : 0 < d := by unfold d; linarith
  have hD : d < 1/3 := by unfold d; linarith
  have hp₀ : 0 ≤ p := by linarith
  have hq : 0 < q := by unfold q; have := h_le hP hd.le hD.le; linarith
  have hZ := momentZ hp hP
  have hQ := momentQ hp hP
  have hm := (line_head_M_bounds hp hP).1
  have hW : 0 ≤ W p Z-b*p*d := by
    have h₁ : b*p*d ≤ p/45 := by
      unfold b
      have hh := mul_le_mul_of_nonneg_right hD.le hp₀
      nlinarith only [hh]
    unfold W a Z
    linarith only [hZ.1,h₁,hp]
  have hb₁ := clipped_collect hp hP hu hU
  change heads ≤ W p Z-(h p d-(h p d)^2/4)*M p Z Q -
    d*(Z-(1-A)*p+a*(Q-p*(p+1))) + d^2*(tailCost p d-p*(1/25+2*d/5)) at hb₁
  have hb₂ := mul_le_mul_of_nonneg_right (step_decrease_lower hp hd hD) hm.le
  have hb₃ := mul_le_mul_of_nonneg_left (tailCost_le hp hP hd hD.le) (sq_nonneg d)
  have hc₁ : heads ≤ W p Z-(k p*d-K p d*d^2)*M p Z Q -
      d*(Z-(1-A)*p+a*(Q-p*(p+1)))+d^2*(C p d-p*(1/25+2*d/5)) := by
    linear_combination hb₁ + hb₂ + hb₃
  have hc₂ := mul_le_mul_of_nonneg_right (rpow_taylor_lower hp (by linarith : p≤2) hu₀ hU.le) hW
  have hc₃ := remainder_neg (Z := Z) (Q := Q) hp hP hd.le hD.le
    (by unfold Z; linarith only [hZ.2]) (by unfold Q; linarith only [hQ.1])
  have he : W p Z-(k p*d-K p d*d^2)*M p Z Q -
      d*(Z-(1-A)*p+a*(Q-p*(p+1)))+d^2*(C p d-p*(1/25+2*d/5)) -
      (1-p*d+p*(p-1)*d^2/2)*(W p Z-b*p*d) =
      d*(rem₀ p Z Q+d*rem₁ p d Z Q) := by
    unfold rem₀ rem₁ M W A
    ring
  have hh : heads < u^p*(W p Z-b*p*d) := by
    have ht := mul_neg_of_pos_of_neg hd hc₃
    change (1-p*d+p*(p-1)*d^2/2)*(W p Z-b*p*d) ≤ _ at hc₂
    linarith only [hc₁,hc₂,he,ht]
  have hscale : u^(p-1)*lineL p u (trial p u) =
      heads-u^p*(W p Z-b*p*d) := by
    unfold lineL
    change u^(p-1)*(u*(1+fixedA u*p-Z)+(u*q)*∑' j : ℕ,
      max 0 (lineG p u (u+(j:ℝ)*(u*q)))) = _
    have he₁ : u^(p-1)*u=u^p := by rw [Real.rpow_sub_one hu₀.ne']; field_simp
    have he₂ : W p Z-b*p*d=-(1+fixedA u*p-Z) := by unfold W a b d fixedA; ring
    rw [mul_add,← mul_assoc,he₁,he₂]
    unfold heads
    have hTail : u^(p-1)*((u*q)*(∑' j : ℕ,max 0 (lineG p u (u+(j:ℝ)*(u*q))))) =
        q*(∑' j : ℕ,u^p*max 0 (lineG p u (u+(j:ℝ)*(u*q)))) := by
      rw [tsum_mul_left]
      linear_combination (q*(∑' j : ℕ,max 0 (lineG p u (u+(j:ℝ)*(u*q)))))*he₁
    rw [hTail]
    have hterm (j : ℕ) : u^p*max 0 (lineG p u (u+(j:ℝ)*(u*q))) =
        max 0 (kernel p (1/u-1) (1+(j:ℝ)*q)) := by
      rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hu₀.le _),mul_zero,
        show u+(j:ℝ)*(u*q)=u*(1+(j:ℝ)*q) by ring,
        ← kernel_scale hu₀ (show 0 < 1+(j:ℝ)*q by positivity)]
    simp_rw [hterm]
    ring
  have hneg : u^(p-1)*lineL p u (trial p u) < 0 := by rw [hscale]; linarith only [hh]
  exact neg_of_mul_neg_right hneg (Real.rpow_nonneg hu₀.le _)

theorem line_trial_comparison {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 < u) (hU : u < 1) :
    trial p u ∈ Set.Icc (2*u-1) u ∧ lineQ p u (trial p u) ≤ 0 ∧ lineL p u (trial p u) < 0 :=
  ⟨trial_mem hp hP hu hU,lineQ_trial_nonpos hp hP hu hU,lineL_trial_neg hp hP hu hU⟩

end

end ACS12.Line

end LineComparison

section FixedMiddle

namespace ACS12

open GammaMeasure

theorem Configuration.rigidity_middle_analytic {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 1 ≤ p) (hP : p ≤ 7 / 4) : IsEqualMassRegular F := by
  apply F.fixed_rigidity_of_line hn hp hP
  intro u hu
  exact ⟨Line.trial p u, Line.line_trial_comparison hp hP hu.1 hu.2⟩

end ACS12

end FixedMiddle
