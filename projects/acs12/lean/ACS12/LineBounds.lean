import ACS12.Cancellation
import Mathlib.Analysis.Calculus.MeanValue

/-! Derivatives and moment bounds for the line comparison. -/

section LineAlgebra

namespace ACS12.Line

open Set
noncomputable section

def a : ℝ := 6 / 25
def b : ℝ := 1 / 15
def k (p : ℝ) : ℝ := 2 * p / 5
def h (p d : ℝ) : ℝ := k p * (1 - d) * d / (1 + d / 4)
def trial (p u : ℝ) : ℝ := u * (1 - h p (1 - u))
def K (p d : ℝ) : ℝ := p / 2 * (1 - d / 5) + p ^ 2 / 25 * (1 - d)
def M (p Z Q : ℝ) : ℝ := (1 + a) * Q - (1 + (p - 1) * Z) - p - a * p * (p + 2)
def W (p Z : ℝ) : ℝ := Z - 1 - a * p
def C (p d : ℝ) : ℝ := (1 - 4 * (p - 1) / 3) * (5 / 4)
  + (4 * (p - 1) / 3) * (85 / 1000 + 113 / 100 * d)

def rem₀ (p Z Q : ℝ) : ℝ := (p - 1) * Z - a * Q - k p * M p Z Q
def rem₁ (p d Z Q : ℝ) : ℝ :=
  K p d * M p Z Q - p * (1 / 25 + 2 * d / 5)
    - p * ((p - 1) * (W p Z - b * p * d) / 2 + b * p) + C p d

/-- Bound the cubic by a chord and the remaining term by its tangent at 7/4.
The tangent comparison below uses the exact quadratic remainders of the
products, so that the estimate does not require an expanded quartic. -/
private theorem endpoint_neg {p d : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7 / 4)
    (hd : 0 ≤ d) (hD : d ≤ 1 / 3) :
    let Z := 9 / 10 + 3 * p / 4
    let Q := p * (p + 1) + 3 / 10 + p / 10
    rem₀ p Z Q + d * rem₁ p d Z Q < 0 := by
  let r : ℝ := 7 / 4
  let Z (s : ℝ) := 9 / 10 + 3 * s / 4
  let Q (s : ℝ) := s * (s + 1) + 3 / 10 + s / 10
  let A (s : ℝ) := rem₀ s (Z s) (Q s)
  let B (s : ℝ) := rem₁ s d (Z s) (Q s)
  let e := r - p
  have he : 0 ≤ e := sub_nonneg.mpr hP
  have he' : e ≤ 3 / 4 := by unfold e r; linarith only [hp]
  have hA : A p < -(4 / 5) * e := by
    have hs : 4 / 5 ≤ 20317 / 20000 - 457 / 5000 * e - e ^ 2 / 10 := by
      nlinarith only [he,he']
    have h := mul_le_mul_of_nonneg_right hs he
    unfold A Z Q rem₀ k M a e r at *
    linarith only [h]
  let v := 51 / 100 - d / 15
  let c := (1 - d) / 25
  let m := M r (Z r) (Q r)
  let m' : ℝ := 609 / 1000
  let k' := (1 - d / 5) / 2 + 2 * r * c
  let slope := k' * m + K r d * m' - (1 / 25 + 2 * d / 5)
    - ((2 * r - 1) * (v * r - 1 / 10) + r * (r - 1) * v) / 2 - 2 * b * r
    + 4 / 3 * (85 / 1000 + 113 / 100 * d - 5 / 4)
  have hB : B r < 0 := by
    unfold B Z Q rem₁ K M W C a b r
    linarith only [hD]
  have hslope : -(9 / 4) ≤ slope := by
    unfold slope k' c v m m' K M a b Z Q r
    linarith only [hd]
  let remainder := c * m + (k' - c * e) * m' + K p d / 4
    - (v * (p + 2 * r - 1) / 2 + 1 / 60)
  have hK : K p d ≤ 1 := by
    have h1 := mul_nonneg hd (by linarith only [hp] : 0 ≤ p)
    have h2 := mul_nonneg hd (sq_nonneg p)
    unfold K
    nlinarith only [hp,hP,h1,h2]
  have hrem : remainder ≤ 0 := by
    have hv : 9 / 20 ≤ v := by unfold v; linarith only [hD]
    have hT := mul_le_mul_of_nonneg_right hv (show 0 ≤ p + 2 * r - 1 by
      unfold r; linarith only [hp])
    have hc : 0 ≤ c * e := mul_nonneg (by unfold c; linarith only [hD]) he
    have hR : c * m + k' * m' ≤ 3 / 25 / 5 + 4 / 9 := by
      unfold k' c m m' M a Z Q r
      linarith only [hd]
    unfold remainder m' at *
    unfold r at *
    linarith only [hc,hK,hR,hT,hp]
  have ht : B p = B r - slope * e + remainder * e ^ 2 := by
    unfold B rem₁ W C remainder slope v m m' k' c e Z Q K M r a b
    ring
  have hb : B p ≤ (9 / 4) * e := by
    rw [ht]
    linarith only [hB,mul_le_mul_of_nonneg_right hslope he,
      mul_nonpos_of_nonpos_of_nonneg hrem (sq_nonneg e)]
  change A p + d * B p < 0
  linarith only [hA,mul_le_mul_of_nonneg_left hb hd,mul_le_mul_of_nonneg_right hD he,he]

theorem remainder_neg {p d Z Q : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7 / 4)
    (hd : 0 ≤ d) (hD : d ≤ 1 / 3)
    (hZ : Z ≤ 9 / 10 + 3 * p / 4) (hQ : p * (p + 1) + 3 / 10 + p / 10 ≤ Q) :
    rem₀ p Z Q + d * rem₁ p d Z Q < 0 := by
  let ZZ : ℝ := 9 / 10 + 3 * p / 4
  let QQ : ℝ := p * (p + 1) + 3 / 10 + p / 10
  have hp₀ : 0 ≤ p := by linarith
  have hk : 0 ≤ k p := by unfold k; positivity
  have hK : K p d ≤ 3 / 2 * k p := by
    unfold K k
    have hd₁ := mul_nonneg hp₀ hd
    have hd₂ := mul_nonneg (sq_nonneg p) hd
    have hd₃ := mul_nonneg hp₀ (show 0 ≤ 7 / 4 - p by linarith)
    nlinarith only [hd₁, hd₂, hd₃, hp₀]
  have hdk : d * K p d ≤ k p / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hK hd
    have h2 := mul_le_mul_of_nonneg_right hD hk
    nlinarith only [h1, h2]
  have hdp := mul_le_mul_of_nonneg_right hD hp₀
  have hZc : 0 ≤ (p - 1) * (1 + k p - d * (K p d + p / 2)) := by
    apply mul_nonneg (sub_nonneg.mpr hp)
    linarith only [hdk, hdp, hP, hk]
  have hQc : 0 ≤ a + (1 + a) * (k p - d * K p d) := by
    have hh : 0 ≤ k p - d * K p d := by linarith
    unfold a
    positivity
  have hZ' : 0 ≤ ZZ - Z := sub_nonneg.mpr hZ
  have hQ' : 0 ≤ Q - QQ := sub_nonneg.mpr hQ
  have he : rem₀ p ZZ QQ + d * rem₁ p d ZZ QQ -
      (rem₀ p Z Q + d * rem₁ p d Z Q) =
      (p - 1) * (1 + k p - d * (K p d + p / 2)) * (ZZ - Z) +
      (a + (1 + a) * (k p - d * K p d)) * (Q - QQ) := by
    unfold rem₀ rem₁ M W
    ring
  have hle : rem₀ p Z Q + d * rem₁ p d Z Q ≤ rem₀ p ZZ QQ + d * rem₁ p d ZZ QQ := by
    apply sub_nonneg.mp
    rw [he]
    positivity
  apply hle.trans_lt
  exact endpoint_neg hp hP hd hD

end

end ACS12.Line

end LineAlgebra

section LineKernel

namespace ACS12.Line

open GammaMeasure Set
open scoped Interval

noncomputable section

def radial (p t : ℝ) : ℝ := t ^ (-p)
def slope (p t : ℝ) : ℝ := p * t ^ (-(p+1))
def curvature (p t : ℝ) : ℝ := p*(p+1)*t ^ (-(p+2))
def third (p t : ℝ) : ℝ := p*(p+1)*(p+2)*t ^ (-(p+3))
def fourth (p t : ℝ) : ℝ := p*(p+1)*(p+2)*(p+3)*t ^ (-(p+4))

def A : ℝ := a+b

def diff (f : ℝ → ℝ) (q t : ℝ) : ℝ := f t-f (t+q)
def kernel (p d t : ℝ) : ℝ :=
  slope p t-(a+A*d)*diff (slope p) (1+d) t-diff (radial p) (1+d) t

def loss (p d t : ℝ) : ℝ := kernel p 0 t-kernel p d t

def J (p t : ℝ) : ℝ :=
  A*slope p t+(1-A)*slope p (t+1)+a*curvature p (t+1)

def B (p t : ℝ) : ℝ :=
  ((1-2*A)*curvature p (t+1)+a*third p (t+1))/2

theorem radial_deriv {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (radial p) (-slope p t) t := by
  refine (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht.ne')).congr_deriv ?_
  unfold slope
  rw [show -p-1=-(p+1) by ring]
  ring

theorem slope_deriv {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (slope p) (-curvature p t) t := by
  refine ((Real.hasDerivAt_rpow_const (p := -(p+1)) (Or.inl ht.ne')).const_mul p).congr_deriv ?_
  unfold curvature
  rw [show -(p+1)-1=-(p+2) by ring]
  ring

theorem curvature_deriv {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (curvature p) (-third p t) t := by
  refine ((Real.hasDerivAt_rpow_const (p := -(p+2)) (Or.inl ht.ne')).const_mul (p*(p+1))).congr_deriv ?_
  unfold third
  rw [show -(p+2)-1=-(p+3) by ring]
  ring

theorem third_deriv {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (third p) (-fourth p t) t := by
  refine ((Real.hasDerivAt_rpow_const (p := -(p+3)) (Or.inl ht.ne')).const_mul (p*(p+1)*(p+2))).congr_deriv ?_
  unfold fourth
  rw [show -(p+3)-1=-(p+4) by ring]
  ring

theorem slope_antitone {p : ℝ} (hp : 0 ≤ p) : AntitoneOn (slope p) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun t ht => (slope_deriv ht).continuousAt.continuousWithinAt
  · exact fun t ht => (slope_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h0 : 0 < t := interior_subset ht
    rw [(slope_deriv h0).deriv]
    apply neg_nonpos.mpr
    unfold curvature
    positivity

theorem curvature_ratio {p t : ℝ} (ht : 0 < t) :
    curvature p t = (p+1)/t*slope p t := by
  unfold curvature slope
  rw [show -(p+2)=-(p+1)-1 by ring, Real.rpow_sub_one ht.ne']
  ring

theorem third_ratio {p t : ℝ} (ht : 0 < t) :
    third p t = (p+2)/t*curvature p t := by
  unfold curvature third
  rw [show -(p+3)=-(p+2)-1 by ring, Real.rpow_sub_one ht.ne']
  ring

private def loss₁ (p t d : ℝ) : ℝ :=
  A*slope p t+(1-A)*slope p (t+1+d)+(a+A*d)*curvature p (t+1+d)
private def loss₂ (p t d : ℝ) : ℝ :=
  (1-2*A)*curvature p (t+1+d)+(a+A*d)*third p (t+1+d)

private theorem loss_deriv {p t d : ℝ} (ht : 0 < t+1+d) :
    HasDerivAt (fun d => loss p d t) (loss₁ p t d) d := by
  have hd : HasDerivAt (fun x : ℝ => t+1+x) 1 d := (hasDerivAt_id d).const_add _
  have hs := (slope_deriv (p := p) ht).comp d hd
  have hk := (radial_deriv (p := p) ht).comp d hd
  have hA := ((hasDerivAt_id d).const_mul A).const_add a
  have hh := (hasDerivAt_const d (kernel p 0 t)).sub
    (((hasDerivAt_const d (slope p t)).sub
      (hA.mul ((hasDerivAt_const d (slope p t)).sub hs))).sub
      ((hasDerivAt_const d (radial p t)).sub hk))
  convert hh using 1
  · funext x
    simp only [loss, kernel, diff, id_eq, Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
    ring_nf
  · unfold loss₁
    simp only [Pi.sub_apply, Function.comp_apply, id_eq]
    ring

private theorem loss₁_deriv {p t d : ℝ} (ht : 0 < t+1+d) :
    HasDerivAt (loss₁ p t) (-loss₂ p t d) d := by
  have hd : HasDerivAt (fun x : ℝ => t+1+x) 1 d := (hasDerivAt_id d).const_add _
  have hs := ((slope_deriv (p := p) ht).comp d hd).const_mul (1-A)
  have hv := (curvature_deriv (p := p) ht).comp d hd
  have hA := ((hasDerivAt_id d).const_mul A).const_add a
  refine (((hasDerivAt_const d (A*slope p t)).add hs).add (hA.mul hv)).congr_deriv ?_
  unfold loss₂
  simp only [Function.comp_apply, id_eq]
  ring

private theorem loss₂_deriv {p t d : ℝ} (ht : 0 < t+1+d) :
    HasDerivAt (loss₂ p t)
      (-((1-3*A)*third p (t+1+d)+(a+A*d)*fourth p (t+1+d))) d := by
  have hd : HasDerivAt (fun x : ℝ => t+1+x) 1 d := (hasDerivAt_id d).const_add _
  have hs := ((curvature_deriv (p := p) ht).comp d hd).const_mul (1-2*A)
  have hv := (third_deriv (p := p) ht).comp d hd
  have hA := ((hasDerivAt_id d).const_mul A).const_add a
  refine (hs.add (hA.mul hv)).congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  ring

theorem loss_quadratic {p d t : ℝ} (hp : 0 ≤ p) (ht : 1 ≤ t) (hd : 0 ≤ d) :
    d*J p t-d^2*B p t ≤ loss p d t := by
  have hg (x : ℝ) (hx : 0 ≤ x) : 0 < t+1+x := by linarith
  have hA : 0 ≤ A := by norm_num [A,a,b]
  have ha : 0 ≤ a := by norm_num [a]
  have hA₃ : 0 ≤ 1-3*A := by norm_num [A,a,b]
  have hm₂ : AntitoneOn (loss₂ p t) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (loss₂_deriv (hg x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (loss₂_deriv (hg x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx₀ : 0 ≤ x := interior_subset hx
      rw [(loss₂_deriv (hg x hx₀)).deriv]
      apply neg_nonpos.mpr
      unfold third fourth
      positivity
  have hJ : loss₁ p t 0 = J p t := by unfold loss₁ J; simp
  have hB : loss₂ p t 0 = 2*B p t := by unfold loss₂ B; simp; ring
  let f (x : ℝ) := loss₁ p t x+2*B p t*x
  have hf (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (-loss₂ p t x+2*B p t) x := by
    refine ((loss₁_deriv (hg x hx)).add ((hasDerivAt_id x).const_mul (2*B p t))).congr_deriv ?_
    simp
  have hmf : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx₀ : 0 ≤ x := interior_subset hx
      rw [(hf x hx₀).deriv, ← hB]
      have hh := hm₂ (show 0 ∈ Ici (0:ℝ) by simp) (show x ∈ Ici (0:ℝ) from hx₀) hx₀
      linarith only [hh]
  let g (x : ℝ) := loss p x t-x*J p t+x^2*B p t
  have hD (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (f x-J p t) x := by
    refine (((loss_deriv (p := p) (hg x hx)).sub
      ((hasDerivAt_id x).mul_const (J p t))).add
      (((hasDerivAt_id x).pow 2).mul_const (B p t))).congr_deriv ?_
    unfold f
    simp only [id_eq]
    ring
  have hmg : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx₀ : 0 ≤ x := interior_subset hx
      rw [(hD x hx₀).deriv]
      have hh := hmf (show 0 ∈ Ici (0:ℝ) by simp) (show x ∈ Ici (0:ℝ) from hx₀) hx₀
      have h0 : f 0=J p t := by unfold f; rw [hJ]; ring
      rw [h0] at hh
      exact sub_nonneg.mpr hh
  have hh := hmg (show 0 ∈ Ici (0:ℝ) by simp) (show d ∈ Ici (0:ℝ) from hd) hd
  unfold g at hh
  simp only [loss, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
  unfold loss
  linarith only [hh]

theorem J_ge_slope {p t : ℝ} (hp : 0 ≤ p) (ht : 1 ≤ t) :
    slope p (t+1) ≤ J p t := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < t+1 := by linarith
  have hm := slope_antitone hp (show t ∈ Ioi (0:ℝ) from h0)
    (show t+1 ∈ Ioi (0:ℝ) from h1) (by linarith)
  have hA : 0 ≤ A := by norm_num [A,a,b]
  have ha : 0 ≤ a := by norm_num [a]
  have hK : 0 ≤ curvature p (t+1) := by unfold curvature; positivity
  unfold J
  linarith only [mul_le_mul_of_nonneg_left hm hA, mul_nonneg ha hK]

theorem B_le_J {p t : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) (ht : 1 ≤ t) :
    B p t ≤ 2/3*J p t := by
  have hp₀ : 0 ≤ p := by linarith
  have ht₀ : 0 < t+1 := by linarith
  have hs : 0 ≤ slope p (t+1) := by unfold slope; positivity
  have hR₁ : (p+1)/(t+1) ≤ 11/8 := by
    apply (div_le_iff₀ ht₀).mpr
    linarith
  have hR₂ : (p+2)/(t+1) ≤ 15/8 := by
    apply (div_le_iff₀ ht₀).mpr
    linarith
  have hK : curvature p (t+1) ≤ (11/8)*slope p (t+1) := by
    rw [curvature_ratio ht₀]
    exact mul_le_mul_of_nonneg_right hR₁ hs
  have hN : third p (t+1) ≤ (15/8)*(11/8)*slope p (t+1) := by
    rw [third_ratio ht₀]
    have hc : 0 ≤ curvature p (t+1) := by unfold curvature; positivity
    calc _ ≤ (15/8)*curvature p (t+1) := mul_le_mul_of_nonneg_right hR₂ hc
      _ ≤ _ := by nlinarith only [hK]
  have hJ := J_ge_slope hp₀ ht
  unfold B A a b
  linarith only [hK,hN,hJ,hs]

theorem kernel_change {p u t : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 ≤ u) (hU : u ≤ 1) (ht : 1 ≤ t) :
    (1-u)*J p t ≤ loss p (1/u-1) t := by
  have hu₀ : 0 < u := by linarith
  have hd : 0 ≤ 1/u-1 := sub_nonneg.mpr ((le_div_iff₀ hu₀).mpr (by simpa using hU))
  have hJ := J_ge_slope (show 0 ≤ p by linarith) ht
  have hs : 0 ≤ slope p (t+1) := by unfold slope; positivity
  have hB : B p t ≤ u*J p t :=
    (B_le_J hp hP ht).trans (mul_le_mul_of_nonneg_right hu (hs.trans hJ))
  have hT := mul_le_mul_of_nonneg_left hB (sq_nonneg (1/u-1))
  have hq := loss_quadratic (show 0 ≤ p by linarith) ht hd
  have he : 1/u-1-(1/u-1)^2*u=1-u := by field_simp [hu₀.ne']; ring
  calc _ = (1/u-1)*J p t-(1/u-1)^2*(u*J p t) := by rw [← he]; ring
    _ ≤ _ := by linarith only [hT,hq]

end

end ACS12.Line

end LineKernel

section LineTrialAlgebra

namespace ACS12.Line

open Set
open GammaMeasure

noncomputable section

def I (p : ℝ) : ℝ := 1 + (p-1)*pureZ p
def D (p : ℝ) : ℝ := pureQ p-(p-1)*pureZ p

theorem h_pos {p d : ℝ} (hp : 1 ≤ p) (hd : 0 < d) (hD : d < 1/3) :
    0 < h p d := by
  have hp₀ : 0 < p := by linarith
  have hu : 0 < 1-d := by linarith
  unfold h k
  positivity

theorem h_le {p d : ℝ} (hp : p ≤ 7/4) (hd : 0 ≤ d) (hD : d ≤ 1/3) :
    h p d ≤ 28/195 := by
  have hu : 0 ≤ 1-d := by linarith
  have hd1 : 0 < 1+d/4 := by positivity
  unfold h k
  apply (div_le_iff₀ hd1).mpr
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 2*p/5 ≤ 7/10 by linarith) hu) hd
  have h0 : 0 ≤ (1/3-d)*(28/65-7/10*d) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hh, h0]

theorem trial_mem {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 < u) (hU : u < 1) : trial p u ∈ Icc (2*u-1) u := by
  have hu₀ : 0 < u := by linarith
  have hd : 0 < 1-u := by linarith
  have hh := h_pos hp hd (by linarith)
  have hku : 0 ≤ k p * u := by unfold k; positivity
  have hku' : k p * u ≤ 7/10 := by
    apply (mul_le_of_le_one_right (show 0 ≤ k p by unfold k; positivity) hU.le).trans
    unfold k
    linarith
  have hh' : h p (1-u) ≤ 1-u := by
    unfold h
    rw [show 1-(1-u)=u by ring]
    apply (div_le_iff₀ (show 0 < 1+(1-u)/4 by positivity)).mpr
    have h1 := mul_le_mul_of_nonneg_right hku' hd.le
    have h2 := mul_nonneg hd.le (show 0 ≤ (1-u)/4 by positivity)
    nlinarith only [h1, h2, hd]
  have h3 := mul_le_of_le_one_left hh.le hU.le
  have h4 := mul_nonneg hu₀.le hh.le
  unfold trial
  exact ⟨by nlinarith only [hh', h3], by nlinarith only [h4]⟩

theorem I_gt_kD {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hZ : 9/10+71/100*p < pureZ p) (hQ : pureQ p-p*(p+1)<1/2) :
    k p * D p < I p := by
  have hp₀ : 0 < p := by linarith
  let z : ℝ := 9/10+71/100*p
  let Dplus : ℝ := p*(p+1)+1/2-(p-1)*z
  have hZD := mul_le_mul_of_nonneg_left hZ.le (sub_nonneg.mpr hp)
  have hD : D p < Dplus := by unfold D Dplus z at *; linarith only [hZD,hQ]
  have h0 := mul_lt_mul_of_pos_left hD (show 0 < k p by unfold k; positivity)
  have h1 : 0 ≤ -58*p^2+135*p-50 := by
    have h := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hP)
    nlinarith only [h, hp, hP]
  have h2 := mul_nonneg (sub_nonneg.mpr hp) h1
  have he : 1+(p-1)*z-k p*Dplus = (p-1)*(-58*p^2+135*p-50)/500 := by
    unfold Dplus z k
    ring
  change (p-1)*z ≤ (p-1)*pureZ p at hZD
  have he' : 0 ≤ 1+(p-1)*z-k p*Dplus := by rw [he]; positivity
  unfold I
  linarith only [h0, hZD, he']

theorem D_sub_lt {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hZ : 9/10+71/100*p < pureZ p) (hQ : pureQ p-p*(p+1)<1/2) :
    D p-(p+1) < 4/15*D p := by
  let z : ℝ := 9/10+71/100*p
  let Dplus : ℝ := p*(p+1)+1/2-(p-1)*z
  have hZD := mul_le_mul_of_nonneg_left hZ.le (sub_nonneg.mpr hp)
  have hD : D p < Dplus := by unfold D Dplus z at *; linarith only [hZD,hQ]
  have h0 : 0 < -319*p^2+609*p-40 := by
    have h := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hP)
    nlinarith only [h, hp, hP]
  have he : p+1-(11/15)*Dplus = (-319*p^2+609*p-40)/1500 := by
    unfold Dplus z
    ring
  linarith only [he, hD, h0]

private theorem trial_rational {d : ℝ} (hd : 0 < d) (hD : d < 1/3) :
    let H := h (7/4) d
    (1-d)*(1+(4/15)*(2*H)/(1-2*H)) ≤ (1+d/4)*(1-7*d/8) := by
  let H := h (7/4) d
  change (1-d)*(1+(4/15)*(2*H)/(1-2*H)) ≤ (1+d/4)*(1-7*d/8)
  have hA : 0 < 1+d/4 := by positivity
  have hE : 0 < 20-23*d+28*d^2 := by nlinarith only [hD,sq_nonneg d]
  have hF : 0 < 1-2*H := by have := h_le (p := 7/4) le_rfl hd.le hD.le; linarith
  have hJ : 0 < 4+211*d-140*d^2 := by
    have h0 := mul_le_mul_of_nonneg_right hD.le hd.le
    nlinarith only [hd,h0]
  have he : (1+d/4)*(1-7*d/8) - (1-d)*(1+(4/15)*(2*H)/(1-2*H)) =
      d*(21*d+4)*(4+211*d-140*d^2)/(480*(20-23*d+28*d^2)) := by
    have hh : H = (7/10)*(1-d)*d/(1+d/4) := by unfold H h k; ring
    rw [hh]
    have hT : 1-2*((7/10)*(1-d)*d/(1+d/4)) =
        (20-23*d+28*d^2)/(20*(1+d/4)) := by
      field_simp [hA.ne']
      ring
    rw [hT]
    field_simp [hA.ne', hE.ne', show 20 - d * 23 + d^2 * 28 ≠ 0 by
      convert hE.ne' using 1; ring]
    ring
  exact sub_nonneg.mp (by rw [he]; positivity)

theorem trial_step_bound {p d : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hd : 0 < d) (hD : d < 1/3) (hDν : 0 ≤ D p-(p+1))
    (hI : k p*D p < I p) (hB : D p-(p+1)<4/15*D p) :
    h p d * (p+1+(D p-(p+1))/(1-2*h p d)) ≤ I p * d * (1-p*d/2) := by
  have ht := h_pos hp hd hD
  have ht' := h_le hP hd.le hD.le
  have hDpos : 0 < D p := by linarith
  have hp₀ : 0 < p := by linarith
  have hk : 0 < k p := by unfold k; positivity
  have hIpos : 0 < I p := (mul_pos hk hDpos).trans hI
  let H := h (7/4) d
  have hH := h_le (p := 7/4) le_rfl hd.le hD.le
  have hs : 0 < 1-2*h p d := by linarith
  have hS : 0 < 1-2*H := by linarith only [hH]
  have hu : 0 < 1-d := by linarith
  have hA : 0 < 1+d/4 := by positivity
  have hh : h p d ≤ H := by
    unfold H h k
    apply div_le_div_of_nonneg_right _ hA.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu.le) hd.le
  have hRatio : (2*h p d)/(1-2*h p d) ≤ 2*H/(1-2*H) := by
    apply (div_le_div_iff₀ hs hS).mpr
    nlinarith only [hh]
  have hF : 0 ≤ 2*H/(1-2*H) := by
    have := ht.le.trans hh
    positivity
  have hCost : p+1+(D p-(p+1))/(1-2*h p d) ≤
      D p*(1+(4/15)*(2*H)/(1-2*H)) := by
    have he : p+1+(D p-(p+1))/(1-2*h p d) =
        D p+(D p-(p+1))*(2*h p d/(1-2*h p d)) := by
      field_simp [hs.ne']
      ring
    have hm := mul_le_mul hB.le hRatio (show 0 ≤ 2*h p d/(1-2*h p d) by positivity)
      (show 0 ≤ (4/15)*D p by positivity)
    rw [he]
    calc
      _ ≤ D p+(4/15)*D p*(2*H/(1-2*H)) := by simpa only [add_comm] using add_le_add_left hm (D p)
      _ = _ := by ring
  have hR : (1-d)*(1+(4/15)*(2*H)/(1-2*H)) ≤ (1+d/4)*(1-7*d/8) :=
    trial_rational hd hD
  have hT : h p d*(D p*(1+(4/15)*(2*H)/(1-2*H))) ≤
      k p*D p*d*(1-7*d/8) := by
    have hx := mul_le_mul_of_nonneg_left hR (show 0 ≤ k p*D p*d/(1+d/4) by positivity)
    unfold h
    convert hx using 1
    · ring
    · field_simp [hA.ne']
  have hL : 0 < 1-7*d/8 := by linarith
  have hRd : 1-7*d/8 ≤ 1-p*d/2 := by
    have hh := mul_le_mul_of_nonneg_right hP hd.le
    linarith only [hh]
  calc
    _ ≤ h p d*(D p*(1+(4/15)*(2*H)/(1-2*H))) := mul_le_mul_of_nonneg_left hCost ht.le
    _ ≤ k p*D p*d*(1-7*d/8) := hT
    _ ≤ I p*d*(1-7*d/8) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hI.le hd.le) hL.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hRd (by positivity)

end

end ACS12.Line

end LineTrialAlgebra

section LineKernelFirst

namespace ACS12.Line

open Set

noncomputable section

theorem pow_two_bracket {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ 3/4) :
    1 + 69/100*x + 23/100*x^2 + 5/100*x^3 ≤ (2:ℝ)^x ∧
      (2:ℝ)^x ≤ 1 + 11/12*x := by
  constructor
  · have ht := Real.sum_le_exp_of_nonneg (show 0 ≤ 69/100*x by positivity) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at ht
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ACS12.log_two_lower.le hx)
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ht, h, sq_nonneg x, show 0 ≤ x^3 by positivity]
  · have hend : (2:ℝ)^(3/4:ℝ) < 27/16 := by
      apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
        show (3/4:ℝ)*(↑(4:ℕ):ℝ)=(↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Real.log 2*(3/4)))
      (show 0 ≤ 1 - 4*x/3 by linarith) (show 0 ≤ 4*x/3 by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [show 4*x/3*(Real.log 2*(3/4))=Real.log 2*x by ring] at h
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at hend ⊢
    linarith only [h, mul_le_mul_of_nonneg_left hend.le hx]

private theorem two_rpow_bounds {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) :
    4*(1+69/100*(p-1)) ≤ (2:ℝ)^(p+1) ∧ (2:ℝ)^(p+1) ≤ 4*(1+11/12*(p-1)) := by
  have hx := sub_nonneg.mpr hp
  obtain ⟨hl,hu⟩ := pow_two_bracket hx (by linarith)
  rw [show p+1 = (p-1)+2 by ring, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_two]
  constructor
  · linarith only [hl, sq_nonneg (p-1), show 0 ≤ (p-1)^3 by positivity]
  · linarith only [hu]

private theorem B_one_lt {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) :
    B p 1 < (1/5)*J p 1 := by
  let n := p+1
  let X : ℝ := (2:ℝ)^n
  have hX : 0 < X := by unfold X; positivity
  have hL : 4*(1+69/100*(p-1)) ≤ X := (two_rpow_bounds hp hP).1
  have hp₀ : 0 < p := by linarith
  have ht : 0 ≤ p-1 := by linarith
  have hsq : (p-1)^2 ≤ 3/4*(p-1) := by
    have h := mul_le_mul_of_nonneg_right (show p-1 ≤ 3/4 by linarith) ht
    nlinarith only [h]
  have hA : 0 ≤ A := by norm_num [A,a,b]
  have hLM := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*A by positivity)
  have hTest : 5*n*(1-2*A+a*(n+1)/2) <
      4*(A*X+1-A+a*n/2) := by
    unfold n A a b at hLM ⊢
    nlinarith only [hLM,hsq,ht,hP]
  have hR : (2:ℝ)^(-(p+1)) = X⁻¹ := by unfold X n; rw [Real.rpow_neg (by norm_num)]
  have hJ : J p 1 = p*(A+(1-A+a*n/2)*X⁻¹) := by
    unfold J
    norm_num only [one_add_one_eq_two]
    rw [curvature_ratio (by norm_num : (0:ℝ)<2)]
    unfold slope
    rw [Real.one_rpow,hR]
    unfold n
    ring
  have hB : B p 1 = p*X⁻¹*(n/4)*(1-2*A+a*(n+1)/2) := by
    unfold B
    norm_num only [one_add_one_eq_two]
    rw [third_ratio (by norm_num : (0:ℝ)<2), curvature_ratio (by norm_num : (0:ℝ)<2)]
    unfold slope
    rw [hR]
    unfold n
    ring
  rw [hJ,hB]
  have hm := mul_lt_mul_of_pos_left hTest (show 0 < p*X⁻¹/20 by positivity)
  have he : X*X⁻¹=1 := mul_inv_cancel₀ hX.ne'
  linear_combination hm + (p*A/5)*he

private theorem J_one_lower {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) : 9/20*p < J p 1 := by
  have hp₀ : 0 < p := by linarith
  let n := p+1
  let X : ℝ := (2:ℝ)^(-n)
  have hJ : J p 1 = p*(A+(1-A+a*n/2)*X) := by
    unfold J
    norm_num only [one_add_one_eq_two]
    rw [curvature_ratio (by norm_num : (0:ℝ)<2)]
    unfold slope
    rw [Real.one_rpow]
    unfold n X
    ring
  rw [hJ]
  rw [mul_comm (9/20:ℝ) p]
  apply mul_lt_mul_of_pos_left _ hp₀
  have hX : (2:ℝ)^n ≤ 4*(1+11/12*(p-1)) := (two_rpow_bounds hp hP).2
  rw [show X = ((2:ℝ)^n)⁻¹ from Real.rpow_neg (by norm_num) n, ← div_eq_mul_inv,
    ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  unfold A a b
  unfold n at hX ⊢
  linarith only [hP,hX]

theorem first_gain {p u : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4)
    (hu : 2/3 < u) (hU : u < 1) :
    (1-u)*J p 1 + p*(1-u)^2*(1/25+2*(1-u)/5)
      ≤ (1-h p (1-u))*loss p (1/u-1) 1 := by
  let δ := 1-u
  let τ := 1-h p δ
  let H := h (7/4) δ
  have hp₀ : 0 < p := by linarith
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : δ < 1/3 := by unfold δ; linarith
  have hu₀ : 0 < u := by linarith
  have hA : 0 < 1+δ/4 := by positivity
  have hH : 0 ≤ H := (h_pos (by norm_num) hδ hδ').le
  have ht := h_pos hp hδ hδ'
  have hτ : 0 ≤ τ := by
    have hmax := h_le hP hδ.le hδ'.le
    unfold τ
    linarith
  have hH' : h p δ ≤ H := by
    unfold H h k
    have hh : 0 ≤ 1-δ := by linarith
    apply div_le_div_of_nonneg_right _ hA.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hh) hδ.le
  have hJ := J_one_lower hp hP
  have hJ₀ : 0 ≤ J p 1 := (mul_pos (by norm_num) hp₀).le.trans hJ.le
  have hB := B_one_lt hp hP
  have huv : 1/u-1=δ/u := by unfold δ; field_simp [hu₀.ne']
  have hq := loss_quadratic hp₀.le (show (1:ℝ)≤1 from le_rfl) (show 0≤1/u-1 by rw [huv]; positivity)
  rw [huv] at hq
  have hq' := mul_le_mul_of_nonneg_left hq hτ
  have hb := mul_le_mul_of_nonneg_left hB.le (show 0 ≤ τ*(δ/u)^2 by positivity)
  let R : ℝ := (1-H/δ-(1-H)/(5*u))/u
  have hc : 0 ≤ 1/δ-1/(5*u) := by
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity) hδ).mpr
    linarith
  have hRh : R ≤ (1-h p δ/δ-(1-h p δ)/(5*u))/u := by
    apply (div_le_div_iff_of_pos_right hu₀).mpr
    have hv := mul_le_mul_of_nonneg_right hH' hc
    unfold R at *
    linear_combination hv
  have hr : (1/25+2*δ/5) ≤ (9/20)*R := by
    have hE : R = (1-H/δ-(1-H)/(5*u))/u := rfl
    have hHd : H=(7/10)*(1-δ)*δ/(1+δ/4) := by unfold H h k; ring
    have hs : 0 ≤ 379-420*δ-200*δ^2 := by
      have hh := mul_le_mul_of_nonneg_right hδ'.le hδ.le
      nlinarith only [hh,hδ']
    have hh : ((9/20)*R-(1/25+2*δ/5))*(500*u^2*(4+δ)) =
        10+6*δ+δ^2*(379-420*δ-200*δ^2) := by
      rw [hE,hHd, show u=1-δ by unfold δ; ring]
      have hh : 0 < 1-δ := by linarith
      field_simp [hδ.ne',hh.ne',hA.ne']
      ring
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (show 0 < 500*u^2*(4+δ) by positivity)
    rw [hh]
    positivity
  have hR₀ : 0 ≤ R := by linarith only [hr,hδ]
  have hjr := mul_le_mul_of_nonneg_right hJ.le hR₀
  have hjr' := mul_le_mul_of_nonneg_left hRh hJ₀
  have hTermEstimate := mul_le_mul_of_nonneg_left hr (show 0 ≤ p*δ^2 by positivity)
  have hjr'' := mul_le_mul_of_nonneg_left (hjr.trans hjr') (sq_nonneg δ)
  have he : δ*J p 1+δ^2*(J p 1*((1-h p δ/δ-(1-h p δ)/(5*u))/u)) =
      τ*(δ/u*J p 1-(δ/u)^2*((1/5)*J p 1)) := by
    unfold τ
    field_simp [hδ.ne',hu₀.ne']
    have hsum : δ+u=1 := by unfold δ; ring
    linear_combination δ*J p 1*u*hsum
  change δ*J p 1+p*δ^2*(1/25+2*δ/5) ≤ τ*loss p (1/u-1) 1
  calc _ ≤ δ*J p 1+δ^2*(J p 1*((1-h p δ/δ-(1-h p δ)/(5*u))/u)) := by
        linarith only [hTermEstimate,hjr'']
    _ = _ := he
    _ ≤ _ := by rw [huv]; linarith only [hq',hb]

end

end ACS12.Line

end LineKernelFirst

section LineMoments

namespace ACS12.Line

open GammaMeasure
noncomputable section

/-- The same power and zeta bounds control both moments. -/
private def F (c p : ℝ) : ℝ := 1 + p/4 + c*p*(p+1)/48
private def H (c p : ℝ) : ℝ := p/2 + p*(p+1)/8 + c*p*(p+1)*(p+2)/96

private theorem z_bounds {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) :
    F (7/8) p < 2*(2:ℝ)^(p-1)*(pureZ p-p) ∧
      2*(2:ℝ)^(p-1)*(pureZ p-p) < F 1 p := by
  have hp₀ := zero_lt_one.trans_le hp
  have hz := zeta_bracket_scaled (s := p+1) (by linarith) (by linarith)
  have h : (2:ℝ)^(p+1) = 4*(2:ℝ)^(p-1) := by
    rw [show p+1 = p-1+2 by ring, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_two]
    ring
  have he (c : ℝ) : p/2 * zetaFactor c (p+1) = F c p := by
    unfold zetaFactor F
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [h] at hz
  unfold pureZ
  have hk : 0 < p/2 := by positivity
  constructor
  · linarith only [mul_lt_mul_of_pos_left hz.1 hk, he (7/8)]
  · linarith only [mul_lt_mul_of_pos_left hz.2 hk, he 1]

private theorem q_bounds {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) :
    H (7/8) p < 2*(2:ℝ)^(p-1)*(pureQ p-p*(p+1)) ∧
      2*(2:ℝ)^(p-1)*(pureQ p-p*(p+1)) < H 1 p := by
  have hp₀ := zero_lt_one.trans_le hp
  have hq := zeta_bracket_scaled (s := p+2) (by linarith) (by linarith)
  have h : (2:ℝ)^(p+2) = 8*(2:ℝ)^(p-1) := by
    rw [show p+2 = p-1+3 by ring, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_ofNat]
    ring
  have he (c : ℝ) : p*(p+1)/4 * zetaFactor c (p+2) = H c p := by
    unfold zetaFactor H
    rw [show p+2-1=p+1 by ring]
    field_simp
    ring
  rw [h] at hq
  unfold pureQ
  have hk : 0 < p*(p+1)/4 := by positivity
  constructor
  · linarith only [mul_lt_mul_of_pos_left hq.1 hk, he (7/8)]
  · linarith only [mul_lt_mul_of_pos_left hq.2 hk, he 1]

theorem momentZ {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) :
    9/10 + 71/100*p < pureZ p ∧ pureZ p < 9/10 + 3/4*p := by
  let x := p - 1
  have hx : 0 ≤ x := sub_nonneg.mpr hp
  have hX : x ≤ 3/4 := by unfold x; linarith
  obtain ⟨hl,hu⟩ := pow_two_bracket hx hX
  obtain ⟨hL,hU⟩ := z_bounds hp hP
  have hw : 0 < 2*(2:ℝ)^(p-1) := by positivity
  constructor
  · have hq : 2*(1+11/12*x)*(9/10-29/100*p) < F (7/8) p := by
      unfold F x
      linarith only [sq_nonneg (5*(p-1)-1),hP]
    have hr := mul_le_mul_of_nonneg_right hu (show 0 ≤ 9/10-29/100*p by linarith)
    apply lt_of_mul_lt_mul_left _ hw.le
    dsimp only [x] at hr hq
    linarith only [hL,hq,hr]
  · have hq : F 1 p < 2*(1+69/100*x+23/100*x^2+5/100*x^3)*(9/10-p/4) := by
      have h₂ := mul_le_mul_of_nonneg_right hX hx
      have h₃ := mul_le_mul_of_nonneg_right hX (sq_nonneg x)
      have h₄ := mul_le_mul_of_nonneg_right hX (show 0 ≤ x^3 by positivity)
      unfold F
      rw [show p=x+1 by unfold x; ring]
      linarith only [hx,hX,h₂,h₃,h₄]
    have hr := mul_le_mul_of_nonneg_right hl (show 0 ≤ 9/10-p/4 by linarith)
    apply lt_of_mul_lt_mul_left _ hw.le
    dsimp only [x] at hr hq
    linarith only [hU,hq,hr]

theorem momentQ {p : ℝ} (hp : 1 ≤ p) (hP : p ≤ 7/4) :
    3/10+p/10 < pureQ p-p*(p+1) ∧ pureQ p-p*(p+1) < 1/2 := by
  let x := p - 1
  have hx : 0 ≤ x := sub_nonneg.mpr hp
  have hX : x ≤ 3/4 := by unfold x; linarith
  obtain ⟨hl,hu⟩ := pow_two_bracket hx hX
  obtain ⟨hL,hU⟩ := q_bounds hp hP
  have hw : 0 < 2*(2:ℝ)^(p-1) := by positivity
  constructor
  · have hq : 2*(1+11/12*x)*(3/10+p/10) < H (7/8) p := by
      unfold H
      rw [show p=x+1 by unfold x; ring]
      linarith only [hx,mul_le_mul_of_nonneg_right hX hx,show 0 ≤ x^3 by positivity]
    have hr := mul_le_mul_of_nonneg_right hu (show 0 ≤ 3/10+p/10 by linarith)
    apply lt_of_mul_lt_mul_left _ hw.le
    dsimp only [x] at hr hq
    linarith only [hL,hq,hr]
  · have hq : H 1 p < 1+69/100*x+23/100*x^2+5/100*x^3 := by
      unfold H
      rw [show p=x+1 by unfold x; ring]
      linarith only [hX,sq_nonneg (x-3/4),mul_nonneg hx (sq_nonneg (x-3/4))]
    apply lt_of_mul_lt_mul_left _ hw.le
    dsimp only [x] at hl hq
    linarith only [hU,hq,hl]

end
end ACS12.Line

end LineMoments
