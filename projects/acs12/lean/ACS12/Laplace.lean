import ACS12.Returns
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.ComplexMGF

/-! Exponential and gamma integral identities for the joint law. -/

section NativeProbabilityCore

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open GammaMeasure (powerTail powerTail_pos powerTail_summable)
open GammaMixture (gammaProduct gammaTotal)

noncomputable def nativeZetaWeight (p : ℝ) (k : ℕ) : ℝ :=
  (1 + (k : ℝ)) ^ (-p) / powerTail p 1

noncomputable def nativeZetaMeasure (p : ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun k => ENNReal.ofReal (nativeZetaWeight p k))

private theorem nativeZetaWeight_nonneg {p : ℝ} (hp : 1 < p) (k : ℕ) :
    0 ≤ nativeZetaWeight p k := by
  unfold nativeZetaWeight
  exact div_nonneg (Real.rpow_nonneg (by positivity) _) (powerTail_pos hp (by decide)).le

theorem nativeZeta_probability {p : ℝ} (hp : 1 < p) : IsProbabilityMeasure (nativeZetaMeasure p) := by
  have hS : Summable (nativeZetaWeight p) := by
    have h := (powerTail_summable hp 1).div_const (powerTail p 1)
    unfold nativeZetaWeight
    simpa only [Nat.cast_one] using h
  constructor
  unfold nativeZetaMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (nativeZetaWeight_nonneg hp) hS]
  have hE : (∑' k : ℕ, nativeZetaWeight p k) = 1 := by
    unfold nativeZetaWeight
    rw [tsum_div_const]
    simpa only [powerTail,Nat.cast_one] using (div_self (powerTail_pos hp (show (0 : ℕ) < 1 by decide)).ne')
  rw [hE,ENNReal.ofReal_one]

theorem nativeZeta_integral_eq_tsum {p : ℝ} (hp : 1 < p) (f : ℕ → ℝ)
    (hF : Integrable f (nativeZetaMeasure p)) :
    (∫ k, f k ∂nativeZetaMeasure p) = ∑' k, nativeZetaWeight p k * f k := by
  rw [integral_countable hF]
  apply tsum_congr
  intro k
  unfold nativeZetaMeasure Measure.real
  rw [withDensity_apply _ (MeasurableSet.singleton k),lintegral_singleton,
    show (Measure.count : Measure ℕ) {k} = 1 by simp [Measure.count_apply],
    mul_one,ENNReal.toReal_ofReal (nativeZetaWeight_nonneg hp k),smul_eq_mul]

theorem nativeZeta_power {p r : ℝ} (hp : 1 < p) (hR : 1 < p - r) :
    Integrable (fun k : ℕ => (1 + (k : ℝ)) ^ r) (nativeZetaMeasure p) ∧
      (∫ k : ℕ, (1 + (k : ℝ)) ^ r ∂nativeZetaMeasure p) =
        powerTail (p - r) 1 / powerTail p 1 := by
  let f (k : ℕ) := (1 + (k : ℝ)) ^ r
  let w := nativeZetaWeight p
  have hM : Measurable (fun k => ENNReal.ofReal (w k)) := Measurable.of_discrete
  have hW (k : ℕ) : w k * f k = (1 + (k : ℝ)) ^ (-(p - r)) / powerTail p 1 := by
    unfold w f nativeZetaWeight
    rw [div_mul_eq_mul_div,← Real.rpow_add (by positivity)]
    congr 2
    ring
  have hS : Summable (fun k => w k * f k) := by
    simp_rw [hW]
    simpa only [Nat.cast_one] using (powerTail_summable hR 1).div_const (powerTail p 1)
  have hI : Integrable f (nativeZetaMeasure p) := by
    unfold nativeZetaMeasure
    apply (integrable_withDensity_iff hM (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply integrable_count_iff.mpr
    convert hS using 1
    funext k
    rw [ENNReal.toReal_ofReal (nativeZetaWeight_nonneg hp k),mul_comm (f k)]
    exact Real.norm_of_nonneg (mul_nonneg (nativeZetaWeight_nonneg hp k) (by unfold f; positivity))
  refine ⟨hI,?_⟩
  calc
    _ = ∑' k, w k * f k := nativeZeta_integral_eq_tsum hp f hI
    _ = _ := by
      simp_rw [hW]
      rw [tsum_div_const]
      simp only [powerTail,Nat.cast_one]

theorem gammaUnitIntegral {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) :
    (∫ g : ℝ, f g ∂gammaMeasure q 1) =
      ∫ g : ℝ in Ioi 0, ((Real.Gamma q)⁻¹ * g ^ (q - 1) * Real.exp (-g)) * f g := by
  have hM : Measurable (gammaPDF q 1) := (measurable_gammaPDFReal q 1).ennreal_ofReal
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hM (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f,
    ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    dsimp only
    rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg hq zero_lt_one g),smul_eq_mul]
    by_cases h : 0 ≤ g
    · simp [gammaPDFReal,h,indicator_of_mem,one_div]
    · simp [gammaPDFReal,h,indicator_of_notMem]

theorem gammaUnit_ae_pos (q : ℝ) : ∀ᵐ g : ℝ ∂gammaMeasure q 1, 0 < g := by
  unfold gammaMeasure
  apply (ae_withDensity_iff (measurable_gammaPDFReal q 1).ennreal_ofReal).mpr
  have hn : ∀ᵐ g : ℝ ∂volume, g ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with g hg hD
  by_contra! h
  exact hD (gammaPDF_of_neg (lt_of_le_of_ne h hg))

theorem gammaUnit_power {q r : ℝ} (hq : 0 < q) (hR : 0 < q + r) :
    Integrable (fun g : ℝ => g ^ r) (gammaMeasure q 1) ∧
      (∫ g : ℝ, g ^ r ∂gammaMeasure q 1) = Real.Gamma (q + r) / Real.Gamma q := by
  have hE : (∫ g : ℝ, g ^ r ∂gammaMeasure q 1) = Real.Gamma (q + r) / Real.Gamma q := by
    rw [gammaUnitIntegral hq]
    have hF (g : ℝ) (hg : 0 < g) :
        (Real.Gamma q)⁻¹ * g ^ (q - 1) * Real.exp (-g) * g ^ r =
          (Real.Gamma q)⁻¹ * (g ^ (q + r - 1) * Real.exp (-1 * g)) := by
      rw [show q + r - 1 = q - 1 + r by ring,Real.rpow_add hg,neg_one_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun g hg => hF g (mem_Ioi.mp hg)),integral_const_mul,
      GammaDeficit.gamma_exp_integral hR zero_lt_one,Real.one_rpow,mul_one,div_eq_mul_inv,mul_comm]
  exact ⟨Integrable.of_integral_ne_zero (hE ▸ (div_pos (Real.Gamma_pos_of_pos hR) (Real.Gamma_pos_of_pos hq)).ne'),hE⟩

end ACS12.NativeCells

end NativeProbabilityCore

section NativeJointGammaLaw

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter
open GammaMixture (gammaProduct gammaTotal)

abbrev BoseNoiseSample := ℕ × ℝ

noncomputable def boseNoiseMeasure : Measure BoseNoiseSample :=
  (nativeZetaMeasure 2).prod (gammaMeasure 1 1)

noncomputable def boseNoise (s : BoseNoiseSample) : ℝ :=
  s.2 / GammaMixture.gammaRate s.1

theorem boseNoise_probability : IsProbabilityMeasure boseNoiseMeasure := by
  letI := nativeZeta_probability (by norm_num : (1:ℝ)<2)
  letI := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  unfold boseNoiseMeasure
  infer_instance

theorem measurable_boseNoise : Measurable boseNoise := by
  unfold boseNoise
  exact measurable_snd.div ((Measurable.of_discrete (f := GammaMixture.gammaRate)).comp measurable_fst)

theorem boseNoise_ae_pos : ∀ᵐ s ∂boseNoiseMeasure, 0 < boseNoise s := by
  letI := nativeZeta_probability (by norm_num : (1:ℝ)<2)
  letI := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have h : ∀ᵐ s : BoseNoiseSample ∂boseNoiseMeasure, 0 < s.2 :=
    Measure.quasiMeasurePreserving_snd.ae (gammaUnit_ae_pos 1)
  exact h.mono fun s hs => div_pos hs (GammaMixture.gammaRate_pos s.1)

abbrev NativeJointSample := (ℕ → ℝ) × BoseNoiseSample

noncomputable def nativeJointMeasure (p : ℝ) : Measure NativeJointSample :=
  (gammaProduct p).prod boseNoiseMeasure

noncomputable def nativeJointEnergy (z : ℝ) (s : NativeJointSample) : ℝ :=
  gammaTotal s.1 + z*boseNoise s.2

theorem nativeJoint_probability {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (nativeJointMeasure p) := by
  letI := GammaMixture.gammaProduct_probability hp
  letI := boseNoise_probability
  unfold nativeJointMeasure
  infer_instance

theorem measurable_nativeJointEnergy (z : ℝ) : Measurable (nativeJointEnergy z) :=
  (GammaMixture.measurable_gammaTotal.comp measurable_fst).add
    ((measurable_boseNoise.comp measurable_snd).const_mul z)

theorem nativeJoint_coordinates_ae_pos {p : ℝ} (hp : 0 < p) :
    ∀ᵐ s ∂nativeJointMeasure p, 0 < gammaTotal s.1 ∧ 0 < boseNoise s.2 := by
  letI := GammaMixture.gammaProduct_probability hp
  letI := boseNoise_probability
  have hX : ∀ᵐ s : NativeJointSample ∂nativeJointMeasure p, 0 < gammaTotal s.1 :=
    Measure.quasiMeasurePreserving_fst.ae (GammaMixture.gammaProduct_ae_total_pos hp)
  have hχ : ∀ᵐ s : NativeJointSample ∂nativeJointMeasure p, 0 < boseNoise s.2 :=
    Measure.quasiMeasurePreserving_snd.ae boseNoise_ae_pos
  exact hX.and hχ

theorem nativeJointEnergy_ae_pos {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    ∀ᵐ s ∂nativeJointMeasure p, 0 < nativeJointEnergy z s :=
  (nativeJoint_coordinates_ae_pos hp).mono fun _s hs =>
    add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz hs.2.le)

theorem exponentialUnit_laplace {c : ℝ} (hc : 0 ≤ c) :
    (∫ e : ℝ, Real.exp (-c*e) ∂gammaMeasure 1 1) = 1/(1+c) := by
  rw [gammaUnitIntegral zero_lt_one]
  have hPoint (e : ℝ) (he : e ∈ Ioi (0:ℝ)) :
      (Real.Gamma 1)⁻¹*e^((1:ℝ)-1)*Real.exp (-e)*Real.exp (-c*e) =
        Real.exp (-(1+c)*e) := by
    norm_num only [Real.Gamma_one,inv_one,sub_self,Real.rpow_zero,mul_one,one_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hPoint,
    integral_exp_mul_Ioi (by linarith : -(1+c)<0)]
  simp only [mul_zero,Real.exp_zero]
  field_simp [show 1+c ≠ 0 by linarith,show -(1+c) ≠ 0 by linarith]

end ACS12.NativeCells

end NativeJointGammaLaw

section GammaDistributionCore

namespace ACS12.GammaDistribution
open MeasureTheory ProbabilityTheory Set Filter

theorem integral_gammaMeasure_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure a r) =
      ∫ x : ℝ in Ioi 0, (r^a/Real.Gamma a*x^(a-1)*Real.exp (-(r*x)))*f x := by
  have hM : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hM
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f,
    ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x),smul_eq_mul]
    by_cases hx : 0 ≤ x
    · simp [gammaPDFReal,hx,indicator_of_mem]
    · simp [gammaPDFReal,hx,indicator_of_notMem]

theorem gammaMeasure_exponential {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : c < r) :
    Integrable (fun x => Real.exp (c*x)) (gammaMeasure a r) ∧
      (∫ x, Real.exp (c*x) ∂gammaMeasure a r) = (r/(r-c))^a := by
  have hrc := sub_pos.mpr hc
  have hE : (∫ x, Real.exp (c*x) ∂gammaMeasure a r) = (r/(r-c))^a := by
    rw [integral_gammaMeasure_eq ha hr]
    have hPoint (x : ℝ) :
        (r^a/Real.Gamma a*x^(a-1)*Real.exp (-(r*x)))*Real.exp (c*x) =
          (r^a/Real.Gamma a)*(x^(a-1)*Real.exp (-(r-c)*x)) := by
      rw [mul_assoc (r^a/Real.Gamma a*x^(a-1)),← Real.exp_add]
      rw [show -(r*x)+c*x = -(r-c)*x by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hPoint x),integral_const_mul,
      GammaDeficit.gamma_exp_integral ha hrc,Real.div_rpow hr.le hrc.le,Real.rpow_neg hrc.le]
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
  exact ⟨Integrable.of_integral_ne_zero (hE ▸ (Real.rpow_pos_of_pos (div_pos hr hrc) a).ne'),hE⟩

end ACS12.GammaDistribution

end GammaDistributionCore

section GammaProductExponential

namespace ACS12.GammaMixture
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology

theorem gammaRate_zero_le (j : ℕ) : gammaRate 0 ≤ gammaRate j := by
  unfold gammaRate
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one]
  exact le_mul_of_one_le_right (sq_nonneg _)
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1:ℝ)≤(j:ℝ)+1))

noncomputable def gammaPartialTotal (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, ω j

theorem gammaPartial_exponential {a c : ℝ} (ha : 0 < a) (hc : c < gammaRate 0) (n : ℕ) :
    Integrable (fun ω => Real.exp (c*gammaPartialTotal n ω)) (gammaProduct a) ∧
      (∫ ω, Real.exp (c*gammaPartialTotal n ω) ∂gammaProduct a) =
        ∏ j ∈ range n, (gammaRate j/(gammaRate j-c))^a := by
  letI := gammaProduct_probability ha
  letI : ∀ j : ℕ, IsProbabilityMeasure (gammaMeasure a (gammaRate j)) :=
    fun j => isProbabilityMeasure_gammaMeasure ha (gammaRate_pos j)
  have hcj (j : ℕ) : c < gammaRate j := hc.trans_le (gammaRate_zero_le j)
  have hInd : iIndepFun (fun j (ω : ℕ → ℝ) => Real.exp (c*ω j)) (gammaProduct a) :=
    iIndepFun_infinitePi (P := fun j : ℕ => gammaMeasure a (gammaRate j))
      (X := fun (_ : ℕ) (x : ℝ) => Real.exp (c*x)) (fun _ => by fun_prop)
  have hfin := (hInd.restrict (range n)).integral_fun_prod_eq_prod_integral
    (fun j => by
      change AEStronglyMeasurable (fun ω : ℕ → ℝ => Real.exp (c*ω j)) (gammaProduct a)
      exact (by fun_prop : Measurable (fun ω : ℕ → ℝ => Real.exp (c*ω j))).aestronglyMeasurable)
  have hFactor (j : ℕ) :
      (∫ ω : ℕ → ℝ, Real.exp (c*ω j) ∂gammaProduct a) =
        (gammaRate j/(gammaRate j-c))^a := by
    have h := gammaProduct_coordinate ha j
    have he := integral_map (μ := gammaProduct a) h.measurable.aemeasurable
      (f := fun x : ℝ => Real.exp (c*x)) (by fun_prop)
    rw [h.map_eq] at he
    exact he.symm.trans (GammaDistribution.gammaMeasure_exponential ha (gammaRate_pos j) (hcj j)).2
  have hE : (∫ ω, Real.exp (c*gammaPartialTotal n ω) ∂gammaProduct a) =
      ∏ j ∈ range n, (gammaRate j/(gammaRate j-c))^a := by
    unfold gammaPartialTotal
    simp_rw [mul_sum,Real.exp_sum]
    have hl (ω : ℕ → ℝ) : (∏ j : range n, Real.exp (c*ω j)) = ∏ j ∈ range n, Real.exp (c*ω j) :=
      prod_coe_sort (range n) (fun j : ℕ => Real.exp (c*ω j))
    have hr : (∏ j : range n, ∫ ω : ℕ → ℝ, Real.exp (c*ω j) ∂gammaProduct a) =
        ∏ j ∈ range n, ∫ ω : ℕ → ℝ, Real.exp (c*ω j) ∂gammaProduct a :=
      prod_coe_sort (range n) (fun j : ℕ => ∫ ω : ℕ → ℝ, Real.exp (c*ω j) ∂gammaProduct a)
    simp only [Finset.restrict] at hfin
    simp_rw [hl,hr,hFactor] at hfin
    exact hfin
  have hPos : 0 < ∏ j ∈ range n, (gammaRate j/(gammaRate j-c))^a :=
    prod_pos fun j _ => Real.rpow_pos_of_pos (div_pos (gammaRate_pos j) (sub_pos.mpr (hcj j))) a
  exact ⟨Integrable.of_integral_ne_zero (hE ▸ hPos.ne'),hE⟩

end ACS12.GammaMixture

end GammaProductExponential

section GammaProductExponentialBound

namespace ACS12.GammaMixture
open MeasureTheory Set Filter Finset

theorem gammaRate_inverse_hasSum : HasSum (fun j : ℕ => 1/gammaRate j) (1/24) := by
  have hS : Summable (fun j : ℕ => 1/((j:ℝ)+1)^2) := by
    have h := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hZ := hasSum_zeta_two.summable.tsum_eq_zero_add
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_pow (by decide : (2:ℕ)≠0),
    div_zero,zero_add] at hZ
  rw [hasSum_zeta_two.tsum_eq] at hZ
  have hTerm (j : ℕ) : 1/gammaRate j = (1/(2*Real.pi)^2)*(1/((j:ℝ)+1)^2) := by
    unfold gammaRate
    field_simp [Real.pi_ne_zero,show (j:ℝ)+1≠0 by positivity]
  have hS' : Summable (fun j : ℕ => 1/gammaRate j) :=
    (hS.mul_left (1/(2*Real.pi)^2)).congr (fun j => (hTerm j).symm)
  have hT : (∑' j : ℕ, 1/gammaRate j) = 1/24 := by
    simp_rw [hTerm]
    rw [tsum_mul_left,← hZ]
    field_simp [Real.pi_ne_zero]
    ring
  exact hT ▸ hS'.hasSum

theorem gammaPartial_exponential_bound {a c : ℝ} (ha : 0 < a) (hc₀ : 0 ≤ c)
    (hc : c < gammaRate 0) (n : ℕ) :
    (∫ ω, Real.exp (c*gammaPartialTotal n ω) ∂gammaProduct a) ≤
      Real.exp ((a*(gammaRate 0/(gammaRate 0-c))*c)/24) := by
  let B := gammaRate 0/(gammaRate 0-c)
  let A := a*B*c
  have hB : 0 < B := div_pos (gammaRate_pos 0) (sub_pos.mpr hc)
  have hA : 0 ≤ A := mul_nonneg (mul_pos ha hB).le hc₀
  have hTerm (j : ℕ) :
      (gammaRate j/(gammaRate j-c))^a ≤ Real.exp (A*(1/gammaRate j)) := by
    let r := gammaRate j
    have hr : 0 < r := gammaRate_pos j
    have hcj : c < r := hc.trans_le (gammaRate_zero_le j)
    have hrc : 0 < r-c := sub_pos.mpr hcj
    have hRatio : r/(r-c) ≤ B := by
      apply (div_le_div_iff₀ hrc (sub_pos.mpr hc)).mpr
      have h := mul_nonneg hc₀ (sub_nonneg.mpr (gammaRate_zero_le j))
      unfold r
      nlinarith only [h]
    have hId : r/(r-c)-1 = (c/r)*(r/(r-c)) := by field_simp [hr.ne',hrc.ne']; ring
    have hLog := Real.log_le_sub_one_of_pos (div_pos hr hrc)
    rw [hId] at hLog
    have hL := hLog.trans (mul_le_mul_of_nonneg_left hRatio (div_nonneg hc₀ hr.le))
    rw [Real.rpow_def_of_pos (div_pos hr hrc)]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hL ha.le
    unfold A
    convert h using 1 <;> ring
  rw [(gammaPartial_exponential ha hc n).2]
  have hProd := prod_le_prod₀ (fun j (_ : j ∈ range n) => Real.rpow_nonneg
    (div_nonneg (gammaRate_pos j).le (sub_pos.mpr (hc.trans_le (gammaRate_zero_le j))).le) _)
    (fun j (_ : j ∈ range n) => hTerm j)
  rw [← Real.exp_sum,← mul_sum] at hProd
  have hSum : (∑ j ∈ range n, 1/gammaRate j) ≤ 1/24 := by
    rw [← gammaRate_inverse_hasSum.tsum_eq]
    exact gammaRate_inverse_hasSum.summable.sum_le_tsum (range n)
      (fun j _ => div_nonneg zero_le_one (gammaRate_pos j).le)
  exact hProd.trans (Real.exp_le_exp.mpr (by
    change A*(∑ j ∈ range n, 1/gammaRate j) ≤ A/24
    nlinarith only [mul_le_mul_of_nonneg_left hSum hA]))

end ACS12.GammaMixture

end GammaProductExponentialBound

section FiniteIntegralLimit

namespace ACS12
open MeasureTheory Filter

theorem integrable_of_ae_tendsto_bounded_integrals {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {C : ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hf : AEStronglyMeasurable f μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (nhds (f ω)))
    (hBound : ∀ n, (∫ ω, ‖F n ω‖ ∂μ) ≤ C) : Integrable f μ := by
  have hLim : (∫⁻ ω, ‖f ω‖ₑ ∂μ) ≤ liminf (fun n => ∫⁻ ω, ‖F n ω‖ₑ ∂μ) atTop := by
    have hEq : (fun ω => liminf (fun n => ‖F n ω‖ₑ) atTop) =ᵐ[μ] fun ω => ‖f ω‖ₑ :=
      hlim.mono fun ω hω => hω.enorm.liminf_eq
    rw [← lintegral_congr_ae hEq]
    exact lintegral_liminf_le' fun n => (hF n).aestronglyMeasurable.enorm
  have hB (n : ℕ) : (∫⁻ ω, ‖F n ω‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hF n)]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  have hEvent : ∀ᶠ n : ℕ in atTop, (∫⁻ ω, ‖F n ω‖ₑ ∂μ) ≤ ENNReal.ofReal C :=
    Eventually.of_forall hB
  have hL := liminf_le_of_frequently_le' hEvent.frequently
  exact ⟨hf,lt_of_le_of_lt (hLim.trans hL) ENNReal.ofReal_lt_top⟩

end ACS12

end FiniteIntegralLimit

section GammaTotalExponential

namespace ACS12.GammaMixture
open MeasureTheory Filter
open scoped Topology

theorem gammaTotal_exponential_integrable {a c : ℝ} (ha : 0 < a)
    (hc₀ : 0 ≤ c) (hc : c < gammaRate 0) :
    Integrable (fun ω => Real.exp (c*gammaTotal ω)) (gammaProduct a) := by
  let F (n : ℕ) (ω : ℕ → ℝ) := Real.exp (c*gammaPartialTotal n ω)
  have hF (n : ℕ) : Integrable (F n) (gammaProduct a) := (gammaPartial_exponential ha hc n).1
  have hf : Measurable (fun ω => Real.exp (c*gammaTotal ω)) :=
    (measurable_gammaTotal.const_mul c).exp
  have hlim : ∀ᵐ ω ∂gammaProduct a,
      Tendsto (fun n => F n ω) atTop (nhds (Real.exp (c*gammaTotal ω))) := by
    filter_upwards [gammaProduct_ae_hasSum ha] with ω hω
    exact (Real.continuous_exp.tendsto _).comp (hω.tendsto_sum_nat.const_mul c)
  have hBound (n : ℕ) :
      (∫ ω, ‖F n ω‖ ∂gammaProduct a) ≤ Real.exp ((a*(gammaRate 0/(gammaRate 0-c))*c)/24) := by
    have hEq : (∫ ω, ‖F n ω‖ ∂gammaProduct a) = ∫ ω, F n ω ∂gammaProduct a :=
      integral_congr_ae (Eventually.of_forall fun ω => Real.norm_of_nonneg (Real.exp_pos _).le)
    rw [hEq]
    exact gammaPartial_exponential_bound ha hc₀ hc n
  exact integrable_of_ae_tendsto_bounded_integrals hF hf.aestronglyMeasurable hlim hBound

end ACS12.GammaMixture

end GammaTotalExponential

section GammaProductAnalytic

namespace ACS12.GammaMixture
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

theorem gammaTotal_integrableExpSet {a c : ℝ} (ha : 0 < a) (hc : c < gammaRate 0) :
    c ∈ integrableExpSet gammaTotal (gammaProduct a) := by
  letI := gammaProduct_probability ha
  by_cases hc₀ : 0 ≤ c
  · exact gammaTotal_exponential_integrable ha hc₀ hc
  · apply (integrable_const (μ := gammaProduct a) (1:ℝ)).mono'
      ((measurable_gammaTotal.const_mul c).exp.aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hc₀) ENNReal.toReal_nonneg)

theorem gammaTotal_mgf_interior {a c : ℝ} (ha : 0 < a) (hc : c < gammaRate 0) :
    c ∈ interior (integrableExpSet gammaTotal (gammaProduct a)) := by
  have hSubset : Iio (gammaRate 0) ⊆ integrableExpSet gammaTotal (gammaProduct a) :=
    fun _ h => gammaTotal_integrableExpSet ha h
  exact interior_maximal hSubset isOpen_Iio hc

theorem gammaTotal_complexMGF_analytic {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < gammaRate 0) :
    AnalyticAt ℂ (complexMGF gammaTotal (gammaProduct a)) z :=
  analyticAt_complexMGF (gammaTotal_mgf_interior ha hz)

noncomputable def gammaLaplaceGerm (a : ℝ) (z : ℂ) : ℂ :=
  complexMGF gammaTotal (gammaProduct a) (-z)

theorem gammaLaplaceGerm_real {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    gammaLaplaceGerm a (t^2:ℝ) =
      (((t/(2*Real.sinh (t/2)))^a:ℝ):ℂ) := by
  unfold gammaLaplaceGerm
  rw [← Complex.ofReal_neg,complexMGF_ofReal]
  unfold mgf
  rw [gammaTotal_laplace ha ht]

end ACS12.GammaMixture

end GammaProductAnalytic

section NativeJointLaplace

namespace ACS12.NativeCells
open MeasureTheory ProbabilityTheory Set Filter
open GammaMixture (gammaProduct gammaTotal)

theorem boseNoise_laplace {c : ℝ} (hc : 0 ≤ c) :
    (∫ s, Real.exp (-c*boseNoise s) ∂boseNoiseMeasure) =
      ∑' k : ℕ, nativeZetaWeight 2 k/(1+c/GammaMixture.gammaRate k) := by
  let ν := nativeZetaMeasure 2
  let γ := gammaMeasure 1 1
  let F (s : BoseNoiseSample) := Real.exp (-c*boseNoise s)
  let G (k : ℕ) := 1/(1+c/GammaMixture.gammaRate k)
  letI := nativeZeta_probability (by norm_num : (1:ℝ)<2)
  letI := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hM : Measurable F := (measurable_boseNoise.const_mul (-c)).exp
  have hI : Integrable F (ν.prod γ) := by
    apply (integrable_const (μ := ν.prod γ) (1:ℝ)).mono' hM.aestronglyMeasurable
    exact boseNoise_ae_pos.mono fun s hs => by
      dsimp only [F]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hs.le)
  have hSlice (k : ℕ) : (∫ e, F (k,e) ∂γ) = G k := by
    have h := exponentialUnit_laplace (div_nonneg hc (GammaMixture.gammaRate_pos k).le)
    convert h using 1
    congr 1
    funext e
    unfold F boseNoise
    congr 1
    ring
  have hGI : Integrable G ν := by
    apply (integrable_const (μ := ν) (1:ℝ)).mono' (Measurable.of_discrete (f := G)).aestronglyMeasurable
    exact Eventually.of_forall fun k => by
      have hC := div_nonneg hc (GammaMixture.gammaRate_pos k).le
      unfold G
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith)
  change (∫ s, F s ∂ν.prod γ) = _
  rw [integral_prod F hI]
  simp_rw [hSlice]
  rw [nativeZeta_integral_eq_tsum (by norm_num : (1:ℝ)<2) G hGI]
  apply tsum_congr
  intro k
  unfold G
  ring

theorem nativeJoint_laplace {p t z : ℝ} (hp : 0 < p) (ht : 0 < t) (hz : 0 ≤ z) :
    (∫ s, Real.exp (-(t^2)*nativeJointEnergy z s) ∂nativeJointMeasure p) =
      (t/(2*Real.sinh (t/2)))^p *
        ∑' k : ℕ, nativeZetaWeight 2 k/(1+(t^2*z)/GammaMixture.gammaRate k) := by
  letI := GammaMixture.gammaProduct_probability hp
  letI := boseNoise_probability
  have hPoint : (fun s : NativeJointSample => Real.exp (-(t^2)*nativeJointEnergy z s)) =
      (fun s : NativeJointSample =>
        Real.exp (-(t^2)*gammaTotal s.1)*Real.exp (-(t^2*z)*boseNoise s.2)) := by
    funext s
    unfold nativeJointEnergy
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hPoint,nativeJointMeasure,
    integral_prod_mul (fun ω : ℕ → ℝ => Real.exp (-(t^2)*gammaTotal ω))
      (fun s : BoseNoiseSample => Real.exp (-(t^2*z)*boseNoise s)),
    GammaMixture.gammaTotal_laplace hp ht,
    boseNoise_laplace (mul_nonneg (sq_nonneg t) hz)]

theorem nativeJoint_laplace_product {p t z : ℝ} (hp : 0 < p) (ht : 0 < t) (hz : 0 ≤ z) :
    (∫ s, Real.exp (-(t^2)*nativeJointEnergy z s) ∂nativeJointMeasure p) =
      (t/(2*Real.sinh (t/2)))^p *
        ∫ s, Real.exp (-(t^2*z)*boseNoise s) ∂boseNoiseMeasure := by
  rw [nativeJoint_laplace hp ht hz,boseNoise_laplace (mul_nonneg (sq_nonneg t) hz)]

end ACS12.NativeCells

end NativeJointLaplace
