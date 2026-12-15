import ACS12.AnalyticLaw
import ACS12.Tilting

/-! The first-coordinate test and tangent at the mean. -/

section JointNativeTiltRatio

namespace ACS12.NativeCells
open MeasureTheory Set Filter
set_option backward.isDefEq.respectTransparency false

theorem jointNativeTilt_ratio {p z t : ℝ} (hp : 0 < p) (hz : 0 < z) (_ht : 0 < t) :
    (∫ s, (1+jointNativeVariable z s*(t^2-1))^((p-2)/2) ∂jointNativeTilt p z) =
      jointPowerRow p ((p-2)/2) (z*t^2)/jointPowerRow p ((p-2)/2) z := by
  let h := (p-2)/2
  let μ := nativeJointMeasure p
  let f := jointNativeTiltWeight p z
  let g (s : NativeJointSample) := h*Real.log (1+jointNativeVariable z s*(t^2-1))
  have hE (s : NativeJointSample) (hs : 0 < GammaMixture.gammaTotal s.1 ∧ 0 < boseNoise s.2) :
      1+jointNativeVariable z s*(t^2-1) =
        nativeJointEnergy (z*t^2) s/nativeJointEnergy z s := by
    have hY : 0 < nativeJointEnergy z s :=
      add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz.le hs.2.le)
    dsimp only [nativeJointEnergy] at hY
    unfold jointNativeVariable nativeJointEnergy
    field_simp [hY.ne']
    ring
  have hP (s : NativeJointSample) (hs : 0 < GammaMixture.gammaTotal s.1 ∧ 0 < boseNoise s.2) :
      0 < 1+jointNativeVariable z s*(t^2-1) := by
    rw [hE s hs]
    exact div_pos (add_pos_of_pos_of_nonneg hs.1 (mul_nonneg (mul_nonneg hz.le (sq_nonneg t)) hs.2.le))
      (add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz.le hs.2.le))
  have hG : (fun s => (1+jointNativeVariable z s*(t^2-1))^h) =ᵐ[jointNativeTilt p z]
      (fun s => Real.exp (g s)) := by
    filter_upwards [jointNativeTilt_coordinates_ae_pos (z:=z) hp] with s hs
    rw [Real.rpow_def_of_pos (hP s hs)]
    dsimp only [g]
    congr 1
    ring
  have hFG : (fun s => Real.exp ((f+g) s)) =ᵐ[μ]
      (fun s => nativeJointEnergy (z*t^2) s^h) := by
    filter_upwards [nativeJoint_coordinates_ae_pos hp] with s hs
    have hY : 0 < nativeJointEnergy z s :=
      add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hz.le hs.2.le)
    have hZ : 0 < nativeJointEnergy (z*t^2) s :=
      add_pos_of_pos_of_nonneg hs.1 (mul_nonneg (mul_nonneg hz.le (sq_nonneg t)) hs.2.le)
    simp only [Pi.add_apply,f,jointNativeTiltWeight,g,hE s hs,Real.log_div hZ.ne' hY.ne']
    rw [Real.rpow_def_of_pos hZ]
    dsimp only [h]
    congr 1
    ring
  change (∫ s, (1+jointNativeVariable z s*(t^2-1))^h ∂jointNativeTilt p z) = _
  rw [integral_congr_ae hG,jointNativeTilt,integral_exp_tilted f g,integral_congr_ae hFG,
    integral_congr_ae (jointNativeTilt_exp_eq hp hz.le)]
  rfl

theorem boseRow_pos_joint {p N : ℝ} (hp : 0 < p) (hN : 0 < N) : 0 < boseRow p N := by
  rw [boseRow_joint_all hp hN]
  exact mul_pos (mul_pos (sq_pos_of_pos hN) (nativeJointScale_pos hp))
    (jointPowerRow_pos hp (sq_nonneg N))

theorem boseRow_joint_tilt_ratio {p n t : ℝ} (hp : 0 < p) (hn : 0 < n) (ht : 0 < t) :
    boseRow p (n*t)/boseRow p n =
      t^2*∫ s, (1+jointNativeVariable (n^2) s*(t^2-1))^((p-2)/2) ∂jointNativeTilt p (n^2) := by
  have hC := nativeJointScale_pos hp
  have hn₂ := sq_pos_of_pos hn
  have hF := jointPowerRow_pos (q:=(p-2)/2) hp hn₂.le
  rw [boseRow_joint_all hp (mul_pos hn ht),boseRow_joint_all hp hn,
    jointNativeTilt_ratio hp hn₂ ht,mul_pow]
  change (n^2*t^2*nativeJointScale p*jointPowerRow p ((p-2)/2) (n^2*t^2))/
    (n^2*nativeJointScale p*jointPowerRow p ((p-2)/2) (n^2)) = _
  field_simp [hC.ne',hn₂.ne',hF.ne']

end ACS12.NativeCells

end JointNativeTiltRatio

section EntropyDef

namespace ACS12.Analytic

noncomputable section

def entropyBeta (p : ℝ) : ℝ := (p - 2) / 2
def entropyL (p : ℝ) : ℝ := 5 * (p + 1) / 6
def entropyC (p : ℝ) : ℝ := 6 / (5 * p - 1)
def entropyD (p : ℝ) : ℝ := 1 - entropyC p
def entropyWeight (p u : ℝ) : ℝ := entropyC p * u + entropyD p

def entropyCost (p u : ℝ) : ℝ :=
  (p - 1) * u * Real.log u - entropyBeta p * u * Real.log ((1 + u ^ 2) / 2) -
    (1 + entropyBeta p) * (u - 1)

def entropyPoint (p u : ℝ) : ℝ :=
  entropyCost p u + entropyWeight p u * Real.log u -
    entropyL p * entropyWeight p u * Real.log (entropyWeight p u) + entropyC p * (u - 1)

end

end ACS12.Analytic

end EntropyDef

section EntropyAverage

namespace ACS12.Analytic
open Finset

theorem entropy_density_pos {p x : ℝ} (hp : 2 ≤ p) (hx : 0 < x) :
    0 < entropyWeight p x := by
  have hd : 6 < 5*p-1 := by linarith
  have hpos : 0 < 5*p-1 := by linarith
  unfold entropyWeight entropyD entropyC
  exact add_pos (by positivity) (sub_pos.mpr ((div_lt_one hpos).mpr hd))

theorem entropy_average {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hU : (∑ i, u i) = n)
    (hpt : ∀ i, 0 ≤ entropyPoint p (u i)) :
    0 ≤ entropyL p * Real.log (avgPow u (1/entropyL p)) +
      (∑ i, entropyCost p (u i)) / (n:ℝ) := by
  let L := entropyL p
  let c := entropyC p
  let r := fun i => entropyWeight p (u i)
  let T := avgPow u (1/L)
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < L := by unfold L entropyL; linarith
  have hT : 0 < T := avgPow_pos hn hu _
  have hr (i : Fin n) : 0 < r i := entropy_density_pos hp (hu i)
  have hW : (∑ i, r i) = n := by
    simp only [r,entropyWeight,entropyD,sum_add_distrib,← mul_sum,hU,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hTsum : (∑ i, u i ^ (1/L) / T) = (n:ℝ) := by
    rw [← sum_div,div_eq_iff hT.ne']
    unfold T avgPow
    field_simp
  have hsum : (∑ i, (u i - 1)) = 0 := by
    simp only [sum_sub_distrib,hU,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self]
  have hterm (i : Fin n) :
      0 ≤ entropyCost p (u i) + c*(u i-1) + (L*Real.log T)*r i +
        L*(u i ^ (1/L) / T - r i) := by
    have hi := Real.rpow_pos_of_pos (hu i) (1/L)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hi (mul_pos (hr i) hT))
    rw [Real.log_div hi.ne' (mul_pos (hr i) hT).ne',Real.log_rpow (hu i),
      Real.log_mul (hr i).ne' hT.ne'] at hlog
    have hJ := mul_le_mul_of_nonneg_left hlog (mul_pos hL (hr i)).le
    rw [mul_sub,mul_sub,mul_one,show L*r i * (1/L * Real.log (u i)) = r i * Real.log (u i)
      by field_simp, show L*r i * (u i ^ (1/L) / (r i * T)) = L*(u i ^ (1/L) / T)
      by field_simp [(hr i).ne']] at hJ
    have hP : 0 ≤ entropyCost p (u i) + r i * Real.log (u i) -
      L*r i * Real.log (r i) + c*(u i-1) := hpt i
    linarith only [hP,hJ]
  have h := sum_nonneg (s:=univ) (fun i _ => hterm i)
  simp only [sum_add_distrib,← mul_sum,hsum,sum_sub_distrib,hW,hTsum,
    sub_self,mul_zero,add_zero] at h
  change 0 ≤ L * Real.log T + (∑ i, entropyCost p (u i)) / (n:ℝ)
  field_simp
  linarith only [h]

end ACS12.Analytic

end EntropyAverage

section TiltScalar

namespace ACS12.Analytic

private theorem log_part {t m β U : ℝ} (ht : 0 < t) (hm : 1/2 ≤ m) (hm₁ : m ≤ 1)
    (hb : 0 ≤ β) (hu : 0 < U) (hU : U ≤ (1-m+m*t^2)^β) :
    Real.log (U / ((1+t^2)/2)^β) ≤ β*(2*m-1)*(t-1) ∧
    1 - 1/U ≤ β*m*(t^2-1) := by
  let A := 1-m+m*t^2
  let B := (1+t^2)/2
  have hm₀ : 0 < m := by linarith
  have hA : 0 < A := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hm₁)
    (mul_pos hm₀ (sq_pos_of_pos ht))
  have hB : 0 < B := by unfold B;positivity
  have hlog := Real.log_le_log hu hU
  rw [Real.log_rpow hA] at hlog
  constructor
  · have hratio : A/B - 1 ≤ (2*m-1)*(t-1) := by
      rw [sub_le_iff_le_add,div_le_iff₀ hB]
      have hq := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*m-1) ht.le) (sq_nonneg (t-1))
      unfold A B
      linarith only [hq]
    have h := (Real.log_le_sub_one_of_pos (div_pos hA hB)).trans hratio
    rw [Real.log_div hA.ne' hB.ne'] at h
    rw [Real.log_div hu.ne' (Real.rpow_pos_of_pos hB β).ne',Real.log_rpow hB]
    linarith only [hlog,mul_le_mul_of_nonneg_left h hb]
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hi
    have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hA) hb
    unfold A at he
    rw [one_div]
    linarith only [hlog,hi,he]

private theorem reciprocal_step {t c U : ℝ} (ht : 0 < t) (hne : t ≠ 1)
    (hc : 0 ≤ c) (hu : 0 < U) (hi : 1-1/U ≤ c*(t^2-1)) :
    1 - 1/(t^2 * U) < 2*(1+c)*(t-1) := by
  have ht₂ := sq_pos_of_pos ht
  calc
    _ ≤ (1+c)*(1-1/t^2) := by
      rw [show 1-1/(t^2*U) = 1-1/t^2 + (1-1/U)/t^2 by field_simp;ring]
      have h := div_le_div_of_nonneg_right hi ht₂.le
      calc
        _ ≤ 1-1/t^2 + c*(t^2-1)/t^2 := add_le_add le_rfl h
        _ = _ := by field_simp
    _ < _ := by
      rw [show 2*(1+c)*(t-1) = (1+c)*(2*(t-1)) by ring]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      rw [sub_lt_comm, lt_div_iff₀ ht₂]
      linarith only [mul_pos (by positivity : 0 < 2*t+1)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

theorem subtract_constant {t m β U a b d : ℝ} (ht : 0 < t) (hne : t ≠ 1)
    (hm : 1/2 ≤ m) (hm₁ : m ≤ 1) (hb : 0 ≤ β) (hu : 0 < U) (hU : U ≤ (1-m+m*t^2)^β)
    (hd : 0 < d) (ha : d < a) (hb' : d < b) (he : b/a = t^2*U) :
    0 < (β*(2*m-1) + d/(a-d)*(2*(1+β*m)))*(t-1) -
      Real.log ((b-d)/((a-d)*(t^2*((1+t^2)/2)^β))) := by
  obtain ⟨hL,hI⟩ := log_part ht hm hm₁ hb hu hU
  have hA := sub_pos.mpr ha
  have hB := sub_pos.mpr hb'
  have hW := div_pos hd hA
  have hQ := reciprocal_step ht hne (mul_nonneg hb (by linarith : 0 ≤ m)) hu hI
  let T := ((1+t^2)/2)^β
  let V := (b-d)/((a-d)*(t^2*T))
  have hT : 0 < T := by unfold T; positivity
  have hV : 0 < V := div_pos hB (mul_pos hA (mul_pos (sq_pos_of_pos ht) hT))
  have hR := div_pos hu hT
  have hW' : V/(U/T) - 1 = d/(a-d)*(1-1/(t^2*U)) := by
    have ha₀ := hd.trans ha
    have hb₀ := hd.trans hb'
    rw [show V/(U/T) = (b-d)/(a-d)/(t^2*U) by unfold V; field_simp [hA.ne']]
    rw [← he]
    field_simp [hA.ne']
    ring
  have h := Real.log_le_sub_one_of_pos (div_pos hV hR)
  rw [Real.log_div hV.ne' hR.ne',hW'] at h
  have hfinal := h.trans_lt (mul_lt_mul_of_pos_left hQ hW)
  change Real.log (U/T) ≤ _ at hL
  change 0 < _ - Real.log V
  linarith only [hL,hfinal]

end ACS12.Analytic

end TiltScalar

section TiltTangent

namespace ACS12.Analytic
open MeasureTheory ACS12.NativeCells Set

noncomputable def tangentSlope (p n : ℝ) : ℝ :=
  let β := (p-2)/2
  let m := jointNativeMean p (n^2)
  let d := boseRow p 1
  β*(2*m-1) + d/(boseRow p n-d)*(2*(1+β*m))

theorem row_tangent {p n t : ℝ} (hp : 2 ≤ p) (hp₄ : p ≤ 4) (hn : 1 < n)
    (hm : 1/2 ≤ jointNativeMean p (n^2)) (ht : 1 < n*t) (hne : t ≠ 1) :
    0 < tangentSlope p n * (t-1) -
      Real.log (analyticRow p (n*t)/(analyticRow p n * (t^2*((1+t^2)/2)^((p-2)/2)))) := by
  let β := (p-2)/2
  let m := jointNativeMean p (n^2)
  let Y := jointNativeVariable (n^2)
  let μ := jointNativeTilt p (n^2)
  let U := ∫ s, (1+Y s*(t^2-1))^β ∂μ
  have hn₀ := zero_lt_one.trans hn
  have ht₀ := pos_of_mul_pos_right (zero_lt_one.trans ht) hn₀.le
  have hp₀ : 0 < p := by linarith
  have hn₂ := sq_pos_of_pos hn₀
  letI := jointNativeTilt_probability hp₀ hn₂.le
  have hY := (jointNativeVariable_ae_mem hp₀ hn₂).mono (fun _ hs => Ioo_subset_Icc_self hs)
  have hb : 0 ≤ β := by unfold β;linarith
  have hb₁ : β ≤ 1 := by unfold β;linarith
  have hr : boseRow p (n*t) / boseRow p n = t^2 * U := boseRow_joint_tilt_ratio hp₀ hn₀ ht₀
  have hu : 0 < U := pos_of_mul_pos_right (hr ▸ div_pos
    (boseRow_pos_joint hp₀ (zero_lt_one.trans ht)) (boseRow_pos_joint hp₀ hn₀)) (sq_nonneg t)
  have hJ : U ≤ (1-m+m*t^2)^β := by
    rcases hb.eq_or_lt with h|h
    · simp only [U,← h,Real.rpow_zero,integral_const,probReal_univ,one_smul,le_refl]
    · exact adaptedAnchor_Jensen (measurable_jointNativeVariable (n^2)) hY h hb₁
  have hD {a : ℝ} (ha : 1 < a) : boseRow p 1 < boseRow p a :=
    sub_pos.mp ((boseRow_sub_self hp₀ ha).symm ▸ analyticRow_pos hp₀ ha)
  rw [← boseRow_sub_self hp₀ ht,← boseRow_sub_self hp₀ hn]
  exact subtract_constant ht₀ hne hm (jointNativeMean_bounds hp₀ hn₂).2 hb hu hJ
    (boseRow_pos_joint hp₀ zero_lt_one) (hD hn) (hD ht) hr

end ACS12.Analytic

end TiltTangent

section TiltAverage

namespace ACS12.Analytic
open Finset ACS12.Pressure ACS12.NativeCells

private theorem log_shift {n p u : ℝ} (hp : 0 < p) (hn : 1 < n) (hu : 0 < u)
    (hx : 1 < n/u) :
    u * Real.log (u * (analyticRow p (n/u) / analyticRow p n)) + entropyCost p u =
      u * Real.log (analyticRow p (n*u⁻¹)/(analyticRow p n *
        ((u⁻¹)^2*((1+(u⁻¹)^2)/2)^((p-2)/2)))) + (1+entropyBeta p)*(1-u) := by
  have hS := analyticRow_pos hp hn
  have hX := analyticRow_pos hp hx
  have hU : 0 < (1+u^2)/2 := by positivity
  have hT : 0 < (1+(u⁻¹)^2)/2 := by positivity
  have hP := Real.rpow_pos_of_pos hT ((p-2)/2)
  have ht₂ := sq_pos_of_pos (inv_pos.mpr hu)
  have hId : (1+(u⁻¹)^2)/2 = ((1+u^2)/2) / u^2 := by field_simp;ring
  rw [← div_eq_mul_inv n u,Real.log_mul hu.ne' (div_pos hX hS).ne',Real.log_div hX.ne' hS.ne',
    Real.log_div hX.ne' (mul_pos hS (mul_pos ht₂ hP)).ne',
    Real.log_mul hS.ne' (mul_pos ht₂ hP).ne',Real.log_mul ht₂.ne' hP.ne',
    Real.log_rpow hT,Real.log_pow,Real.log_inv,hId,
    Real.log_div hU.ne' (sq_pos_of_pos hu).ne',Real.log_pow]
  unfold entropyCost entropyBeta
  ring

theorem average_cost_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) (hp₄ : p ≤ 4)
    (hhalf : 1/2 ≤ jointNativeMean p ((n:ℝ)^2))
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hne : ∃ i, relativeMass m i ≠ 1) :
    (∑ i, entropyCost p (relativeMass m i))/(n:ℝ) < nativeDeficit p m := by
  let u := relativeMass m
  let a := tangentSlope p (n:ℝ)
  let b := a + (1+entropyBeta p)
  let X (i : Fin n) := Real.log (u i * (analyticRow p ((n:ℝ)/u i) / analyticRow p (n:ℝ)))
  have hn₀ : 0 < n := by omega
  have hn₁ : 1 < (n:ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hN := zero_lt_one.trans hn₁
  have hp₀ : 0 < p := by linarith
  have hM := massTotal_pos hn₀ hm
  have hu (i : Fin n) : 0 < u i := div_pos (hm i) (div_pos hM hN)
  have hx (i : Fin n) : 1 < (n:ℝ)/u i := by
    rw [← trialCount_eq hn₀ hm i,massWeight,inv_div]
    exact (one_lt_div (hm i)).mpr (massTotal_gt_mass hn hm i)
  have hlt (i : Fin n) (hi : u i ≠ 1) :
      u i * X i + entropyCost p (u i) < b*(1-u i) := by
    have ht : 1 < (n:ℝ) * (u i)⁻¹ := by rw [← div_eq_mul_inv]; exact hx i
    have ht' : (u i)⁻¹ ≠ 1 := fun h => hi (inv_eq_one.mp h)
    have h := mul_lt_mul_of_pos_left (sub_pos.mp (row_tangent hp hp₄ hn₁ hhalf ht ht')) (hu i)
    unfold X
    rw [log_shift hp₀ hn₁ (hu i) (hx i)]
    refine (add_lt_add_left h _).trans_eq ?_
    unfold b a
    field_simp [(hu i).ne']
  have hle (i : Fin n) : u i * X i + entropyCost p (u i) ≤ b*(1-u i) := by
    by_cases hi : u i = 1
    · have hs := analyticRow_pos hp₀ hn₁
      unfold X entropyCost
      rw [hi,div_one,div_self hs.ne']
      norm_num
    exact (hlt i hi).le
  obtain ⟨j,hj⟩ := hne
  have hS := sum_lt_sum (s:=univ) (fun i _ => hle i) ⟨j,mem_univ j,hlt j hj⟩
  have h₀ : (∑ i, (1-u i)) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      relativeMass_sum hn₀ hm,sub_self]
  rw [sum_add_distrib,← mul_sum,h₀,mul_zero] at hS
  have hw (i : Fin n) : massWeight m i * X i = u i * X i / (n:ℝ) := by
    unfold u relativeMass meanMass massWeight
    field_simp [hM.ne']
  change (∑ i, entropyCost p (u i))/(n:ℝ) < -∑ i, massWeight m i * X i
  simp only [hw,← sum_div]
  rw [← neg_div,div_lt_div_iff_of_pos_right hN]
  linarith only [hS]

end ACS12.Analytic

end TiltAverage
