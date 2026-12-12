import Mathlib.Topology.MetricSpace.Sequences
import ACS4.ComparableConeOrbit
import ACS4.Assembly
import ACS4.BMarkSymmetry
import ACS4.LaunchBounds

/-!
# Assembly of the comparable-gap exclusion from the radial limit

Along a sequence of counterexamples (`ε → 0`, comparable gaps) the unit-sum launch data
have a convergent subsequence.  If the limiting transverse velocity is nonzero, the cone orbit
(`comparable_cone_orbit`) applies to one of the four conj/reverse variants; if it is zero, the
remaining radial case `ComparableRadialExclusion` is assumed.
-/

noncomputable section
namespace ACS4
open Filter Topology

/-- Radial limit (zero limiting transverse velocity) of the comparable-gap case. Stated, not proved here. -/
def ComparableRadialExclusion : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∀ x₀ y₀ A B : ℝ, 0 < x₀ → 0 < y₀ → x₀ + y₀ = 1 →
    a*(A^2/2 - 1/x₀) + c*(B^2/2 - 1/y₀) ≤ 0 →
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb x y : ℝ), 0 < x → 0 < y →
      o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) →
      o.BWing t₀ t₂ → o.reverse.BWing (-t₀) (-tb) →
      (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 →
      dist ((bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
             bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1) : HState)
        (-(x₀ : ℂ), (A : ℂ), (y₀ : ℂ), (B : ℂ)) < δ → False

/-! ## The scaled state and its symmetries -/

/-- The unit-sum scaled state at the B mark (relative coordinates). -/
def cState {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : HState :=
  (bmq o t₀ x y 0 0 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 0 - bmv o t₀ x y 0 1,
   bmq o t₀ x y 0 2 - bmq o t₀ x y 0 1, bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1)

theorem cState_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    cState o.conj t₀ x y =
      (star (cState o t₀ x y).1, star (cState o t₀ x y).2.1, star (cState o t₀ x y).2.2.1,
        star (cState o t₀ x y).2.2.2) := by
  unfold cState bmq bmv
  simp [conj_q_apply, conj_v_apply, star_sub]

theorem cState_reverse {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    cState o.reverse (-t₀) x y =
      ((cState o t₀ x y).1, -(cState o t₀ x y).2.1, (cState o t₀ x y).2.2.1,
        -(cState o t₀ x y).2.2.2) := by
  unfold cState bmq bmv
  simp [Orbit.reverse_q_neg, Orbit.reverse_v_neg]
  constructor <;> ring

/-- The velocity difference of bodies 2 and 1 in the scaled state. -/
def cdv {m : Mass} (o : Orbit m) (t₀ x y : ℝ) : ℂ :=
  bmv o t₀ x y 0 2 - bmv o t₀ x y 0 1

theorem cState_normal {m : Mass} (o : Orbit m) {t₀ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    cState o t₀ x y = (-(bmSigma x y : ℂ), bmdu o t₀ x y, ((1 - bmSigma x y : ℝ) : ℂ),
      cdv o t₀ x y) := by
  have hly : bmLam x y * y = 1 - bmSigma x y := by
    have : (x + y) ≠ 0 := by positivity
    unfold bmLam bmSigma; field_simp; ring
  unfold cState cdv
  rw [bmq_zero_diff0 o hx hy h0, bmq_zero_diff2 o h2, hly]
  rfl

/-- Data of a normalized orbit with a forward wing. -/
def CGood (a c ε σ : ℝ) (u w : ℂ) : Prop :=
  ∃ (o : Orbit (dominantMass a c ε)) (t₀ t₂ x y : ℝ), 0 < x ∧ 0 < y ∧
    o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) ∧ o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) ∧ o.BWing t₀ t₂ ∧
    cState o t₀ x y = (-(σ : ℂ), u, ((1 - σ : ℝ) : ℂ), w)

/-- Data of a normalized orbit with both wings. -/
def CFull (a c ε σ : ℝ) (u w : ℂ) : Prop :=
  ∃ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb x y : ℝ), 0 < x ∧ 0 < y ∧
    o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ) ∧ o.q t₀ 2 - o.q t₀ 1 = (y : ℂ) ∧ o.BWing t₀ t₂ ∧
    o.reverse.BWing (-t₀) (-tb) ∧ (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 ∧
    cState o t₀ x y = (-(σ : ℂ), u, ((1 - σ : ℝ) : ℂ), w)

theorem CFull.good {a c ε σ : ℝ} {u w : ℂ} (h : CFull a c ε σ u w) : CGood a c ε σ u w := by
  obtain ⟨o, t₀, t₂, tb, x, y, hx, hy, h0, h2, hw, -, -, hS⟩ := h
  exact ⟨o, t₀, t₂, x, y, hx, hy, h0, h2, hw, hS⟩

theorem CFull.rev {a c ε σ : ℝ} {u w : ℂ} (h : CFull a c ε σ u w) :
    CGood a c ε σ (-u) (-w) := by
  obtain ⟨o, t₀, t₂, tb, x, y, hx, hy, h0, h2, hw, hr, -, hS⟩ := h
  refine ⟨o.reverse, -t₀, -tb, x, y, hx, hy, (o.reverse_q_diff_real h0 h2).1,
    (o.reverse_q_diff_real h0 h2).2, hr, ?_⟩
  rw [cState_reverse, hS]

theorem CGood.conj {a c ε σ : ℝ} {u w : ℂ} (h : CGood a c ε σ u w) :
    CGood a c ε σ (star u) (star w) := by
  obtain ⟨o, t₀, t₂, x, y, hx, hy, h0, h2, hw, hS⟩ := h
  refine ⟨o.conj, t₀, t₂, x, y, hx, hy, (o.conj_q_diff_real h0 h2).1,
    (o.conj_q_diff_real h0 h2).2, hw.conj, ?_⟩
  rw [cState_conj, hS]
  simp [Complex.conj_ofReal]

/-! ## The cone case along a sequence -/

theorem nsq_mk (u v : ℝ) : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem good_cplx (a c x₀ y₀ A B p : ℝ)
    (hgood : (A^2+p^2)/2 - 1/x₀ < 0 ∨ (B^2+(a*x₀/(c*y₀)*p)^2)/2 - 1/y₀ < 0 ∨
      ((A^2+p^2)/2 - 1/x₀ = 0 ∧ 0 ≤ A) ∨ ((B^2+(a*x₀/(c*y₀)*p)^2)/2 - 1/y₀ = 0 ∧ B ≤ 0)) :
    ‖(A : ℂ) + p * Complex.I‖^2/2 - 1/x₀ < 0 ∨
    ‖(B : ℂ) + (a*x₀/(c*y₀)) * p * Complex.I‖^2/2 - 1/y₀ < 0 ∨
    (‖(A : ℂ) + p * Complex.I‖^2/2 - 1/x₀ = 0 ∧ 0 ≤ A) ∨
    (‖(B : ℂ) + (a*x₀/(c*y₀)) * p * Complex.I‖^2/2 - 1/y₀ = 0 ∧ B ≤ 0) := by
  have n1 : ‖(A : ℂ) + p * Complex.I‖ ^ 2 = A ^ 2 + p ^ 2 := nsq_mk A p
  have e : ((a : ℂ) * x₀ / (c * y₀)) * p = ((a*x₀/(c*y₀)*p : ℝ) : ℂ) := by push_cast; ring
  have n2 : ‖(B : ℂ) + (a*x₀/(c*y₀)) * p * Complex.I‖ ^ 2 = B ^ 2 + (a*x₀/(c*y₀)*p) ^ 2 := by
    rw [e]; exact nsq_mk B _
  rw [n1, n2]
  exact hgood

/-- The energy condition of `comparable_cone_orbit`, in real form. -/
def GoodC (a c x₀ A B P : ℝ) : Prop :=
  (A^2+P^2)/2 - 1/x₀ < 0 ∨ (B^2+(a*x₀/(c*(1-x₀))*P)^2)/2 - 1/(1-x₀) < 0 ∨
    ((A^2+P^2)/2 - 1/x₀ = 0 ∧ 0 ≤ A) ∨
    ((B^2+(a*x₀/(c*(1-x₀))*P)^2)/2 - 1/(1-x₀) = 0 ∧ B ≤ 0)

theorem cone_seq (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (x₀ A B P : ℝ)
    (hx₀ : 0 < x₀) (hx₁ : x₀ < 1) (hP : 0 < P)
    (hgood : GoodC a c x₀ A B P)
    (ε σ : ℕ → ℝ) (u w : ℕ → ℂ) (hε0 : ∀ j, 0 < ε j) (hεt : Tendsto ε atTop (𝓝 0))
    (hσt : Tendsto σ atTop (𝓝 x₀)) (hu : Tendsto u atTop (𝓝 ((A : ℂ) + (P : ℂ) * Complex.I)))
    (hw : Tendsto w atTop (𝓝 ((B : ℂ) + ((a*x₀/(c*(1-x₀))*P : ℝ) : ℂ) * Complex.I)))
    (hex : ∀ j, CGood a c (ε j) (σ j) (u j) (w j)) : False := by
  obtain ⟨δ, hδ, hcone⟩ := comparable_cone_orbit a c ha hc x₀ (1-x₀) A B P hx₀ (by linarith) hP
    (good_cplx a c x₀ (1-x₀) A B P hgood)
  have hT : Tendsto (fun j => ((-(σ j : ℂ), u j, ((1 - σ j : ℝ) : ℂ), w j) : HState)) atTop
      (𝓝 (-(x₀ : ℂ), (A : ℂ) + (P : ℂ) * Complex.I, ((1 - x₀ : ℝ) : ℂ),
        (B : ℂ) + ((a*x₀/(c*(1-x₀))*P : ℝ) : ℂ) * Complex.I)) := by
    have h1 : Tendsto (fun j => ((σ j : ℝ) : ℂ)) atTop (𝓝 (x₀ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hσt
    have h3 : Tendsto (fun j => (((1 - σ j : ℝ)) : ℂ)) atTop (𝓝 ((1 - x₀ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hσt.const_sub 1)
    exact h1.neg.prodMk_nhds (hu.prodMk_nhds (h3.prodMk_nhds hw))
  have hev := (Metric.tendsto_nhds.1 hT) δ hδ
  have hev2 : ∀ᶠ j in atTop, ε j < δ := (tendsto_order.1 hεt).2 _ hδ
  obtain ⟨j, hj1, hj2⟩ := (hev.and hev2).exists
  obtain ⟨o, t₀, t₂, x, y, hx, hy, h0, h2, hw', hS⟩ := hex j
  refine hcone (ε j) (hε0 j) hj2 o t₀ t₂ x y hx hy h0 h2 hw' ?_
  have : cState o t₀ x y = (-(σ j : ℂ), u j, ((1 - σ j : ℝ) : ℂ), w j) := hS
  unfold cState at this
  rw [this]
  push_cast at hj1 ⊢
  exact hj1

/-! ## Facts at the B mark -/

/-- The slope `Im(dY)/Im(du)` of the scaled state. -/
def Kf (a c ε σ : ℝ) : ℝ :=
  a*(1+ε*a+ε*c)*σ/(c*(1+ε*a)^2*((1-σ) + ε*a/(ε*a+1)*σ))

/-- The slope `Im(dv)/Im(du)` of the scaled state. -/
def Sf (a c ε σ : ℝ) : ℝ := ε*a/(ε*a+1) + Kf a c ε σ

/-- The energy of the scaled state divided by `ε`. -/
def Fe (a c ε σ ua up vb : ℝ) : ℝ :=
  a/(1+ε*a)*((ua^2+up^2)/2) - a/σ +
    c*(1+ε*a)/(1+ε*a+ε*c)*(((vb - ε*a/(ε*a+1)*ua)^2 + (Kf a c ε σ*up)^2)/2) - c/(1-σ) - ε*a*c

theorem orbit_facts (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {t₀ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h0 : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (h2 : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    (hw : o.BWing t₀ t₂) (hd : (o.v t₀ 0 - o.v t₀ 1).im ≠ 0) :
    (cdv o t₀ x y).im = Sf a c ε (bmSigma x y) * (bmdu o t₀ x y).im ∧
    Fe a c ε (bmSigma x y) (bmdu o t₀ x y).re (bmdu o t₀ x y).im (cdv o t₀ x y).re ≤ 0 := by
  have hm := dominantMass_positive a c ε ha hc he
  have hdom : t₀ ∈ o.domain := hw.2.1 ⟨le_rfl, hw.1.le⟩
  have hP : bmP o t₀ x y ≠ 0 := fun h => hd ((bmP_eq_zero_iff o t₀ hx hy).1 h)
  have hs0 := bmSigma_pos hx hy
  have hs1 := bmSigma_lt_one hx hy
  have hκ := (bmKappa_pos hx hy).ne'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = bmSigma x y := ⟨_, rfl⟩
  rw [← hσ] at hs0 hs1
  have hdu : (bmdu o t₀ x y).im ≠ 0 := by
    intro h; apply hP; unfold bmP; rw [h, mul_zero]
  have hea : 0 < ε * a := by positivity
  have hY : bmY (dominantMass a c ε) x y = (1 - σ) + ε*a/(ε*a+1)*σ := by
    have : x + y ≠ 0 := by positivity
    rw [hσ]; unfold bmY bmAlpha bmSigma
    rw [dominant_apply0, dominant_apply1]
    field_simp; ring
  have hYpos := bmY_pos hm hx hy
  have hα : bmAlpha (dominantMass a c ε) = ε*a/(ε*a+1) := by
    unfold bmAlpha; rw [dominant_apply0, dominant_apply1]
  have hdYim : (bmdY o t₀ x y).im = (cdv o t₀ x y).im - ε*a/(ε*a+1) * (bmdu o t₀ x y).im := by
    unfold bmdY cdv
    rw [hα, Complex.sub_im, Complex.im_ofReal_mul]
  have hdYre : (bmdY o t₀ x y).re = (cdv o t₀ x y).re - ε*a/(ε*a+1) * (bmdu o t₀ x y).re := by
    unfold bmdY cdv
    rw [hα, Complex.sub_re, Complex.re_ofReal_mul]
  have hk := bm_slope hm o hdom hx hy h0 h2 hP
  rw [dominant_apply0, dominant_apply1, dominant_apply2, ← hσ] at hk
  rw [slope_alg a c ε σ _ ha.ne' hc.ne' he.ne' (hYpos.ne') (by positivity)] at hk
  have e1 : bmk o t₀ x y = σ * ((cdv o t₀ x y).im - ε*a/(ε*a+1) * (bmdu o t₀ x y).im) /
      (bmdu o t₀ x y).im := by
    unfold bmk bmP
    rw [hdYim, ← hσ]
    unfold bmdu at hdu ⊢
    have : σ ≠ 0 := hs0.ne'
    field_simp
  have hY' : 0 < (1 - σ) + ε*a/(ε*a+1)*σ := by rw [← hY]; exact hYpos
  have e2 : bmk o t₀ x y = σ * Kf a c ε σ := by
    rw [hk, hY]
    unfold Kf
    have : 1 + ε * a ≠ 0 := by positivity
    have : (1 - σ) + ε*a/(ε*a+1)*σ ≠ 0 := hY'.ne'
    field_simp
  have hz : (cdv o t₀ x y).im - ε*a/(ε*a+1) * (bmdu o t₀ x y).im =
      Kf a c ε σ * (bmdu o t₀ x y).im := by
    rw [e2, eq_div_iff hdu] at e1
    have : σ ≠ 0 := hs0.ne'
    apply mul_left_cancel₀ this
    linarith
  refine ⟨?_, ?_⟩
  · unfold Sf; rw [← hσ]; linarith
  · obtain ⟨hu1, hu2, hu3⟩ := bm_unit_norms o hx hy h0 h2
    have hen := bm_energy_nonpos o hdom hx hy
    have hsp := energy_split (dominantMass a c ε) hm (bmq o t₀ x y 0) (bmv o t₀ x y 0)
      (bm_zeroMomentum o hdom x y)
    rw [hu1, hu2, hu3] at hsp
    rw [hsp] at hen
    rw [← hσ] at hen
    have hen2 : dominantMass a c ε 0 * dominantMass a c ε 1 /
          (dominantMass a c ε 0 + dominantMass a c ε 1) * ‖bmdu o t₀ x y‖ ^ 2 / 2 -
        dominantMass a c ε 0 * dominantMass a c ε 1 / σ +
      (dominantMass a c ε 2 * (dominantMass a c ε 0 + dominantMass a c ε 1) /
          (dominantMass a c ε 0 + dominantMass a c ε 1 + dominantMass a c ε 2) *
            ‖bmdY o t₀ x y‖ ^ 2 / 2 -
        dominantMass a c ε 1 * dominantMass a c ε 2 / (1 - σ) -
        dominantMass a c ε 0 * dominantMass a c ε 2 / (σ + (1 - σ))) ≤ 0 := hen
    have hnU : ‖bmdu o t₀ x y‖ ^ 2 = (bmdu o t₀ x y).re ^ 2 + (bmdu o t₀ x y).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnY : ‖bmdY o t₀ x y‖ ^ 2 =
        ((cdv o t₀ x y).re - ε*a/(ε*a+1) * (bmdu o t₀ x y).re) ^ 2 +
          (Kf a c ε σ * (bmdu o t₀ x y).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hdYre, hdYim, hz]; ring
    rw [hnU, hnY, dominant_apply0, dominant_apply1, dominant_apply2] at hen2
    have hE : ε * Fe a c ε σ (bmdu o t₀ x y).re (bmdu o t₀ x y).im (cdv o t₀ x y).re =
        ε * a * 1 / (ε * a + 1) * ((bmdu o t₀ x y).re ^ 2 + (bmdu o t₀ x y).im ^ 2) / 2 -
        ε * a * 1 / σ +
      (ε * c * (ε * a + 1) / (ε * a + 1 + ε * c) *
          (((cdv o t₀ x y).re - ε*a/(ε*a+1) * (bmdu o t₀ x y).re) ^ 2 +
            (Kf a c ε σ * (bmdu o t₀ x y).im) ^ 2) / 2 -
        1 * (ε * c) / (1 - σ) - ε * a * (ε * c) / (σ + (1 - σ))) := by
      have h1 : ε * a + 1 ≠ 0 := by positivity
      have h2 : 1 + ε * a ≠ 0 := by positivity
      have h3 : ε * a + 1 + ε * c ≠ 0 := by positivity
      have h4 : 1 + ε * a + ε * c ≠ 0 := by positivity
      have h5 : σ ≠ 0 := hs0.ne'
      have h6 : 1 - σ ≠ 0 := by linarith
      have h7 : σ + (1 - σ) = 1 := by ring
      rw [h7]
      unfold Fe
      field_simp
      ring
    rw [← hσ]
    by_contra hpos
    push_neg at hpos
    have := mul_pos he hpos
    linarith

theorem CFull.facts {a c ε σ : ℝ} {u w : ℂ} (ha : 0 < a) (hc : 0 < c) (he : 0 < ε)
    (h : CFull a c ε σ u w) :
    0 < σ ∧ σ < 1 ∧ w.im = Sf a c ε σ * u.im ∧ Fe a c ε σ u.re u.im w.re ≤ 0 := by
  obtain ⟨o, t₀, t₂, tb, x, y, hx, hy, h0, h2, hw, -, hd, hS⟩ := h
  rw [cState_normal o hx hy h0 h2] at hS
  simp only [Prod.mk.injEq, neg_inj, Complex.ofReal_inj] at hS
  obtain ⟨hσ, hu, -, hv⟩ := hS
  obtain ⟨f1, f2⟩ := orbit_facts a c ε ha hc he o hx hy h0 h2 hw hd
  rw [hu, hv, hσ] at f1 f2
  exact ⟨hσ ▸ bmSigma_pos hx hy, hσ ▸ bmSigma_lt_one hx hy, f1, f2⟩

/-- Explicit bounds for the scaled velocities. -/
theorem Fe_bound (a c ε σ ua up vb m : ℝ) (ha : 0 < a) (hc : 0 < c) (he : 0 < ε) (he1 : ε < 1)
    (hm : 0 < m) (hσ1 : m ≤ σ) (hσ2 : σ ≤ 1 - m)
    (hF : Fe a c ε σ ua up vb ≤ 0) :
    ua ^ 2 + up ^ 2 ≤ 2 * ((a + c) / m + a * c) * (1 + a) / a ∧
    vb ^ 2 ≤ 4 * ((a + c) / m + a * c) * (1 + c) / c +
      2 * (2 * ((a + c) / m + a * c) * (1 + a) / a) := by
  obtain ⟨R, hR⟩ : ∃ R, R = (a + c) / m + a * c := ⟨_, rfl⟩
  rw [← hR]
  have hσ0 : 0 < σ := lt_of_lt_of_le hm hσ1
  have hσ' : m ≤ 1 - σ := by linarith
  have hσ'0 : 0 < 1 - σ := lt_of_lt_of_le hm hσ'
  obtain ⟨α, hα⟩ : ∃ α, α = ε * a / (ε * a + 1) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one (by positivity)]; linarith
  obtain ⟨U, hU⟩ : ∃ U, U = (ua ^ 2 + up ^ 2) / 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((vb - α * ua) ^ 2 + (Kf a c ε σ * up) ^ 2) / 2 := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hF' : a / (1 + ε * a) * U - a / σ + c * (1 + ε * a) / (1 + ε * a + ε * c) * W - c / (1 - σ)
      - ε * a * c ≤ 0 := by
    unfold Fe at hF; rw [← hα, ← hU, ← hW] at hF; exact hF
  have c1 : 0 ≤ a / (1 + ε * a) * U := by positivity
  have c2 : 0 ≤ c * (1 + ε * a) / (1 + ε * a + ε * c) * W := by positivity
  have r1 : a / σ ≤ a / m := div_le_div_of_nonneg_left ha.le hm hσ1
  have r2 : c / (1 - σ) ≤ c / m := div_le_div_of_nonneg_left hc.le hm hσ'
  have r3 : ε * a * c ≤ a * c := by nlinarith [mul_pos ha hc]
  have hRsum : a / m + c / m = (a + c) / m := by ring
  have hRσ : a / σ + c / (1 - σ) + ε * a * c ≤ R := by rw [hR, ← hRsum]; linarith
  have hT1 : a / (1 + ε * a) * U ≤ R := by linarith
  have hT2 : c * (1 + ε * a) / (1 + ε * a + ε * c) * W ≤ R := by linarith
  have k1 : a / (1 + a) ≤ a / (1 + ε * a) :=
    div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith [mul_pos ha he])
  have k2 : c / (1 + c) ≤ c * (1 + ε * a) / (1 + ε * a + ε * c) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos ha he, mul_pos hc he, mul_pos (mul_pos ha hc) he]
  have hU1 : U ≤ R * (1 + a) / a := by
    rw [le_div_iff₀ ha]
    have := mul_le_mul_of_nonneg_right k1 hU0
    have h2 : a / (1 + a) * U ≤ R := le_trans this hT1
    have h3 : a / (1 + a) * U * (1 + a) = a * U := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 + a)]
  have hW1 : W ≤ R * (1 + c) / c := by
    rw [le_div_iff₀ hc]
    have := mul_le_mul_of_nonneg_right k2 hW0
    have h2 : c / (1 + c) * W ≤ R := le_trans this hT2
    have h3 : c / (1 + c) * W * (1 + c) = c * W := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 + c)]
  refine ⟨?_, ?_⟩
  · have : ua ^ 2 + up ^ 2 = 2 * U := by rw [hU]; ring
    rw [this]
    have e : 2 * R * (1 + a) / a = 2 * (R * (1 + a) / a) := by ring
    rw [e]; linarith
  · have h1 : (vb - α * ua) ^ 2 ≤ 2 * W := by
      rw [hW]; nlinarith [sq_nonneg (Kf a c ε σ * up)]
    have h2 : (α * ua) ^ 2 ≤ ua ^ 2 := by
      rw [mul_pow]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hα2 (sq_nonneg ua)]
    have h3 : vb ^ 2 ≤ 2 * (vb - α * ua) ^ 2 + 2 * (α * ua) ^ 2 := by
      have := sq_nonneg (vb - 2 * α * ua)
      have e : 2 * (vb - α * ua) ^ 2 + 2 * (α * ua) ^ 2 - vb ^ 2 = (vb - 2 * α * ua) ^ 2 := by
        ring
      linarith
    have h4 : ua ^ 2 ≤ 2 * U := by rw [hU]; linarith [sq_nonneg up]
    have e : 4 * R * (1 + c) / c = 4 * (R * (1 + c) / c) := by ring
    have e' : 2 * R * (1 + a) / a = 2 * (R * (1 + a) / a) := by ring
    rw [e, e']
    linarith

theorem good_pick (a c x₀ A B P : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hE : a*((A^2+P^2)/2 - 1/x₀) + c*((B^2+(a*x₀/(c*(1-x₀))*P)^2)/2 - 1/(1-x₀)) ≤ 0) :
    GoodC a c x₀ A B P ∨ GoodC a c x₀ (-A) (-B) P := by
  unfold GoodC
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = (A^2+P^2)/2 - 1/x₀ := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = (B^2+(a*x₀/(c*(1-x₀))*P)^2)/2 - 1/(1-x₀) := ⟨_, rfl⟩
  have hE1' : ((-A)^2+P^2)/2 - 1/x₀ = E1 := by rw [hE1]; ring
  have hE2' : ((-B)^2+(a*x₀/(c*(1-x₀))*P)^2)/2 - 1/(1-x₀) = E2 := by rw [hE2]; ring
  rw [hE1', hE2']
  rw [← hE1, ← hE2] at hE ⊢
  rcases lt_or_ge E1 0 with h1 | h1
  · exact Or.inl (Or.inl h1)
  rcases lt_or_ge E2 0 with h2 | h2
  · exact Or.inl (Or.inr (Or.inl h2))
  have z1 : E1 = 0 := by nlinarith [mul_nonneg ha.le h1, mul_nonneg hc.le h2]
  have z2 : E2 = 0 := by nlinarith [mul_nonneg ha.le h1, mul_nonneg hc.le h2]
  rcases le_or_gt 0 A with hA | hA
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨z1, hA⟩)))
  rcases le_or_gt B 0 with hB | hB
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨z2, hB⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z1, by linarith⟩)))

theorem lim_star (A r : ℝ) :
    star ((A : ℂ) + (r : ℂ) * Complex.I) = (A : ℂ) + ((-r : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem lim_neg (A r : ℝ) :
    -((A : ℂ) + (r : ℂ) * Complex.I) = ((-A : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem lim_star_neg (A r : ℝ) :
    star (-((A : ℂ) + (r : ℂ) * Complex.I)) = ((-A : ℝ) : ℂ) + (r : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem Sf_zero (a c x₀ : ℝ) :
    Sf a c 0 x₀ = a * x₀ / (c * (1 - x₀)) := by
  unfold Sf Kf
  simp

theorem Fe_zero (a c x₀ A P B : ℝ) (hc : c ≠ 0) (hx : x₀ ≠ 0) (hx' : 1 - x₀ ≠ 0) :
    Fe a c 0 x₀ A P B =
      a*((A^2+P^2)/2 - 1/x₀) + c*((B^2+(a*x₀/(c*(1-x₀))*P)^2)/2 - 1/(1-x₀)) := by
  unfold Fe Kf
  simp
  field_simp
  ring

theorem Kf_cont (a c x₀ : ℝ) (hc : c ≠ 0) (hx1 : x₀ ≠ 1) :
    ContinuousAt (fun p : ℝ × ℝ => Kf a c p.1 p.2) (0, x₀) := by
  unfold Kf
  have h1 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  fun_prop (disch := first | (simp [hc, h1]; done) | (norm_num; done))

theorem Sf_cont (a c x₀ : ℝ) (hc : c ≠ 0) (hx1 : x₀ ≠ 1) :
    ContinuousAt (fun p : ℝ × ℝ => Sf a c p.1 p.2) (0, x₀) := by
  have hK := Kf_cont a c x₀ hc hx1
  unfold Sf
  fun_prop (disch := first | (simp; done) | (norm_num; done))

/-- `Fe` with the slope `Kf` as a free variable. -/
def Fe' (a c ε σ ua up vb K : ℝ) : ℝ :=
  a/(1+ε*a)*((ua^2+up^2)/2) - a/σ +
    c*(1+ε*a)/(1+ε*a+ε*c)*(((vb - ε*a/(ε*a+1)*ua)^2 + (K*up)^2)/2) - c/(1-σ) - ε*a*c

theorem Fe_eq (a c ε σ ua up vb : ℝ) :
    Fe a c ε σ ua up vb = Fe' a c ε σ ua up vb (Kf a c ε σ) := rfl

theorem Fe'_cont (a c x₀ A P B K : ℝ) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      Fe' a c q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) (0, x₀, A, P, B, K) := by
  have h1 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  unfold Fe'
  fun_prop (disch := first | (simp [hx0, h1]; done) | (norm_num; done))

theorem Fe_cont (a c x₀ A P B : ℝ) (hc : c ≠ 0) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      Fe a c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (0, x₀, A, P, B) := by
  have hK : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => Kf a c p.1 p.2.1) (0, x₀, A, P, B) :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => Kf a c p.1 p.2)
      (f := fun p : ℝ × ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1)) (x := (0, x₀, A, P, B))
      (Kf_cont a c x₀ hc hx1) (Continuous.continuousAt (by fun_prop))
  have hG := Fe'_cont a c x₀ A P B (Kf a c 0 x₀) hx0 hx1
  have hmap : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, Kf a c p.1 p.2.1)) (0, x₀, A, P, B) := by
    refine ContinuousAt.prodMk (Continuous.continuousAt (by fun_prop))
      (ContinuousAt.prodMk (Continuous.continuousAt (by fun_prop))
      (ContinuousAt.prodMk (Continuous.continuousAt (by fun_prop))
      (ContinuousAt.prodMk (Continuous.continuousAt (by fun_prop))
      (ContinuousAt.prodMk (Continuous.continuousAt (by fun_prop)) hK))))
  exact ContinuousAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      Fe' a c q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
    (f := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, Kf a c p.1 p.2.1))
    (x := (0, x₀, A, P, B)) hG hmap

theorem radial_seq (h : ComparableRadialExclusion) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (m : ℝ) (hm : 0 < m) (ε σ : ℕ → ℝ) (u w : ℕ → ℂ)
    (hε0 : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n < 1 / ((n : ℝ) + 1))
    (hσ : ∀ n, m ≤ σ n ∧ σ n ≤ 1 - m)
    (hF : ∀ n, CFull a c (ε n) (σ n) (u n) (w n)) : False := by
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hεt : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n => (hε0 n).le) (fun n => (hε1 n).le) hlim0
  have hεlt : ∀ n, ε n < 1 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [hε1 n]
  have hfacts := fun n => (hF n).facts ha hc (hε0 n)
  obtain ⟨R, hR⟩ : ∃ R, R = (a + c) / m + a * c := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = 2 * R * (1 + a) / a := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2, B2 = 4 * R * (1 + c) / c + 2 * B1 := ⟨_, rfl⟩
  have hB10 : 0 < B1 := by rw [hB1]; positivity
  have hB20 : 0 < B2 := by rw [hB2]; positivity
  have hbd : ∀ n, (u n).re ^ 2 + (u n).im ^ 2 ≤ B1 ∧ (w n).re ^ 2 ≤ B2 := by
    intro n
    have := Fe_bound a c (ε n) (σ n) (u n).re (u n).im (w n).re m ha hc (hε0 n) (hεlt n) hm
      (hσ n).1 (hσ n).2 (hfacts n).2.2.2
    rw [← hR] at this
    rw [hB1, hB2, hB1]
    exact this
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + B1 + B2 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hsq : ∀ z : ℝ, z ^ 2 ≤ B1 + B2 → |z| ≤ L := by
    intro z hz
    apply abs_le_of_sq_le_sq _ (by linarith)
    nlinarith
  have hmem : ∀ n, (σ n, (u n).re, (u n).im, (w n).re) ∈
      Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) L := by
    intro n
    have hu := (hbd n).1
    have hw := (hbd n).2
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm (hσ n).1)]
      linarith [(hσ n).2]
    · rw [Real.norm_eq_abs]; exact hsq _ (by nlinarith [sq_nonneg (u n).im])
    · rw [Real.norm_eq_abs]; exact hsq _ (by nlinarith [sq_nonneg (u n).re])
    · rw [Real.norm_eq_abs]; exact hsq _ (by linarith)
  obtain ⟨⟨x₀, A, Ps, B⟩, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hσφ : Tendsto (fun n => σ (φ n)) atTop (𝓝 x₀) :=
    ((continuous_fst.tendsto _).comp hlim)
  have hAφ : Tendsto (fun n => (u (φ n)).re) atTop (𝓝 A) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hPφ : Tendsto (fun n => (u (φ n)).im) atTop (𝓝 Ps) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hBφ : Tendsto (fun n => (w (φ n)).re) atTop (𝓝 B) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hεφ : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := hεt.comp hφt
  have hx₀1 : m ≤ x₀ := ge_of_tendsto' hσφ (fun n => (hσ (φ n)).1)
  have hx₀2 : x₀ ≤ 1 - m := le_of_tendsto' hσφ (fun n => (hσ (φ n)).2)
  have hx₀ : 0 < x₀ := lt_of_lt_of_le hm hx₀1
  have hx₁ : 0 < 1 - x₀ := by linarith
  have hx0 : x₀ ≠ 0 := hx₀.ne'
  have hx1 : 1 - x₀ ≠ 0 := hx₁.ne'
  have hx1' : x₀ ≠ 1 := fun h => hx1 (by rw [h]; ring)
  have ha0 : a ≠ 0 := ha.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hT5 : Tendsto (fun n => (ε (φ n), σ (φ n), (u (φ n)).re, (u (φ n)).im, (w (φ n)).re))
      atTop (𝓝 (0, x₀, A, Ps, B)) :=
    hεφ.prodMk_nhds (hσφ.prodMk_nhds (hAφ.prodMk_nhds (hPφ.prodMk_nhds hBφ)))
  have hFt := (Fe_cont a c x₀ A Ps B hc0 hx0 hx1').tendsto.comp hT5
  have henergy : a*((A^2+Ps^2)/2 - 1/x₀) +
      c*((B^2+(a*x₀/(c*(1-x₀))*Ps)^2)/2 - 1/(1-x₀)) ≤ 0 := by
    rw [← Fe_zero a c x₀ A Ps B hc0 hx0 hx1]
    have hle := le_of_tendsto' hFt (fun n => (hfacts (φ n)).2.2.2)
    exact hle
  have hSt : Tendsto (fun n => Sf a c (ε (φ n)) (σ (φ n))) atTop (𝓝 (a*x₀/(c*(1-x₀)))) := by
    have := (Sf_cont a c x₀ hc0 hx1').tendsto.comp (hεφ.prodMk_nhds hσφ)
    have hh : Tendsto (fun n => Sf a c (ε (φ n)) (σ (φ n))) atTop (𝓝 (Sf a c 0 x₀)) := this
    rw [Sf_zero] at hh
    exact hh
  have hu : Tendsto (fun n => u (φ n)) atTop (𝓝 ((A : ℂ) + (Ps : ℂ) * Complex.I)) := by
    have e : ∀ n, ((u (φ n)).re : ℂ) + ((u (φ n)).im : ℂ) * Complex.I = u (φ n) := fun n => by
      apply Complex.ext <;> simp
    exact Tendsto.congr e (((Complex.continuous_ofReal.tendsto _).comp hAφ).add
      (((Complex.continuous_ofReal.tendsto _).comp hPφ).mul_const Complex.I))
  have hw : Tendsto (fun n => w (φ n)) atTop
      (𝓝 ((B : ℂ) + ((a*x₀/(c*(1-x₀))*Ps : ℝ) : ℂ) * Complex.I)) := by
    have e : ∀ n, ((w (φ n)).re : ℂ) + ((Sf a c (ε (φ n)) (σ (φ n)) * (u (φ n)).im : ℝ) : ℂ) *
        Complex.I = w (φ n) := fun n => by
      apply Complex.ext
      · simp
      · simp [← (hfacts (φ n)).2.2.1]
    exact Tendsto.congr e (((Complex.continuous_ofReal.tendsto _).comp hBφ).add
      (((Complex.continuous_ofReal.tendsto _).comp (hSt.mul hPφ)).mul_const Complex.I))
  have hεφ0 : ∀ n, 0 < ε (φ n) := fun n => hε0 _
  have hσc : ∀ n, 0 < σ (φ n) ∧ σ (φ n) < 1 := fun n => ⟨(hfacts _).1, (hfacts _).2.1⟩
  have e0 : ∀ r : ℝ, a*x₀/(c*(1-x₀))*(-r) = -(a*x₀/(c*(1-x₀))*r) := fun r => mul_neg _ _
  rcases lt_trichotomy Ps 0 with hneg | hzero | hpos
  · have hE' : a*((A^2+(-Ps)^2)/2 - 1/x₀) +
        c*((B^2+(a*x₀/(c*(1-x₀))*(-Ps))^2)/2 - 1/(1-x₀)) ≤ 0 := by
      have e1 : (-Ps)^2 = Ps^2 := neg_sq Ps
      have e2 : (a*x₀/(c*(1-x₀))*(-Ps))^2 = (a*x₀/(c*(1-x₀))*Ps)^2 := by ring
      rw [e1, e2]; exact henergy
    rcases good_pick a c x₀ A B (-Ps) ha hc hE' with hg | hg
    · refine cone_seq a c ha hc x₀ A B (-Ps) hx₀ (by linarith) (neg_pos.2 hneg) hg
        (fun n => ε (φ n)) (fun n => σ (φ n)) (fun n => star (u (φ n)))
        (fun n => star (w (φ n))) hεφ0 hεφ hσφ ?_ ?_ (fun n => (hF (φ n)).good.conj)
      · rw [← lim_star]; exact hu.star
      · rw [e0, ← lim_star]; exact hw.star
    · refine cone_seq a c ha hc x₀ (-A) (-B) (-Ps) hx₀ (by linarith) (neg_pos.2 hneg) hg
        (fun n => ε (φ n)) (fun n => σ (φ n)) (fun n => -u (φ n))
        (fun n => -w (φ n)) hεφ0 hεφ hσφ ?_ ?_ (fun n => (hF (φ n)).rev)
      · rw [← lim_neg]; exact hu.neg
      · rw [e0, ← lim_neg]; exact hw.neg
  · subst hzero
    have hE0 : a*(A^2/2 - 1/x₀) + c*(B^2/2 - 1/(1-x₀)) ≤ 0 := by simpa using henergy
    obtain ⟨δ, hδ, hex⟩ := h a c ha hc x₀ (1-x₀) A B hx₀ hx₁ (by ring) hE0
    have hu0 : Tendsto (fun n => u (φ n)) atTop (𝓝 (A : ℂ)) := by simpa using hu
    have hw0 : Tendsto (fun n => w (φ n)) atTop (𝓝 (B : ℂ)) := by simpa using hw
    have hT : Tendsto (fun n => ((-(σ (φ n) : ℂ), u (φ n), ((1 - σ (φ n) : ℝ) : ℂ), w (φ n)) :
        HState)) atTop (𝓝 (-(x₀ : ℂ), (A : ℂ), ((1 - x₀ : ℝ) : ℂ), (B : ℂ))) := by
      have h1 : Tendsto (fun j => ((σ (φ j) : ℝ) : ℂ)) atTop (𝓝 (x₀ : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp hσφ
      have h3 : Tendsto (fun j => (((1 - σ (φ j) : ℝ)) : ℂ)) atTop (𝓝 ((1 - x₀ : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (hσφ.const_sub 1)
      exact h1.neg.prodMk_nhds (hu0.prodMk_nhds (h3.prodMk_nhds hw0))
    have hev := (Metric.tendsto_nhds.1 hT) δ hδ
    have hev2 : ∀ᶠ j in atTop, ε (φ j) < δ := (tendsto_order.1 hεφ).2 _ hδ
    obtain ⟨j, hj1, hj2⟩ := (hev.and hev2).exists
    obtain ⟨o, t₀, t₂, tb, x, y, hx, hy, h0, h2, hw', hr, hd, hS⟩ := hF (φ j)
    refine hex (ε (φ j)) (hε0 _) hj2 o t₀ t₂ tb x y hx hy h0 h2 hw' hr hd ?_
    have hS' : cState o t₀ x y = (-(σ (φ j) : ℂ), u (φ j), ((1 - σ (φ j) : ℝ) : ℂ), w (φ j)) :=
      hS
    unfold cState at hS'
    rw [hS']
    exact hj1
  · rcases good_pick a c x₀ A B Ps ha hc henergy with hg | hg
    · refine cone_seq a c ha hc x₀ A B Ps hx₀ (by linarith) hpos hg
        (fun n => ε (φ n)) (fun n => σ (φ n)) (fun n => u (φ n))
        (fun n => w (φ n)) hεφ0 hεφ hσφ hu hw (fun n => (hF (φ n)).good)
    · refine cone_seq a c ha hc x₀ (-A) (-B) Ps hx₀ (by linarith) hpos hg
        (fun n => ε (φ n)) (fun n => σ (φ n)) (fun n => star (-u (φ n)))
        (fun n => star (-w (φ n))) hεφ0 hεφ hσφ ?_ ?_ (fun n => (hF (φ n)).rev.conj)
      · rw [← lim_star_neg]; exact hu.neg.star
      · rw [← lim_star_neg]; exact hw.neg.star

/-- The radial limit implies the comparable-gap exclusion. -/
theorem comparableGapExclusion_of_radial (h : ComparableRadialExclusion) :
    ComparableGapExclusion := by
  intro a c ha hc γ hγ
  by_contra hcon
  have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧
      ∃ (o : Orbit (dominantMass a c ε)) (t₀ t₂ tb : ℝ), o.BWing t₀ t₂ ∧
        o.reverse.BWing (-t₀) (-tb) ∧
        γ*‖o.q t₀ 2-o.q t₀ 1‖ ≤ ‖o.q t₀ 0-o.q t₀ 1‖ ∧
        γ*‖o.q t₀ 0-o.q t₀ 1‖ ≤ ‖o.q t₀ 2-o.q t₀ 1‖ := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro ε hε hlt o t₀ t₂ tb hw hr c1 c2
    exact hn ⟨ε, hε, hlt, o, t₀, t₂, tb, hw, hr, c1, c2⟩
  choose ε hε0 hε1 o t₀ t₂ tb hw hr c1 c2 using hseq
  have hnorm : ∀ n, ∃ (o' : Orbit (dominantMass a c (ε n))) (x y : ℝ), 0 < x ∧ 0 < y ∧
      o'.q (t₀ n) 0 - o'.q (t₀ n) 1 = -(x : ℂ) ∧ o'.q (t₀ n) 2 - o'.q (t₀ n) 1 = (y : ℂ) ∧
      o'.BWing (t₀ n) (t₂ n) ∧ o'.reverse.BWing (-t₀ n) (-tb n) ∧
      γ * y ≤ x ∧ γ * x ≤ y := by
    intro n
    obtain ⟨o', x, y, hx, hy, h0, h2, hw', hr', hnx, hny⟩ :=
      normalize_wings (o n) (hw n) (hr n)
    exact ⟨o', x, y, hx, hy, h0, h2, hw', hr', by rw [← hnx, ← hny]; exact c1 n,
      by rw [← hnx, ← hny]; exact c2 n⟩
  choose ob x y hx hy h0 h2 hwb hrb hc1 hc2 using hnorm
  have hm : ∀ n, PositiveMass (dominantMass a c (ε n)) :=
    fun n => dominantMass_positive a c (ε n) ha hc (hε0 n)
  have hdom : ∀ n, t₀ n ∈ (ob n).domain := fun n => (hwb n).2.1 ⟨le_rfl, (hwb n).1.le⟩
  have hne : ∀ n, ((ob n).v (t₀ n) 0 - (ob n).v (t₀ n) 1).im ≠ 0 := by
    intro n
    obtain ⟨d, hd0, hd⟩ := (hwb n).2.2.2.2.1
    exact Orbit.transverse_inner_velocity_im_ne (hm n) (ob n) (hdom n) (hx n) (hy n)
      (h0 n) (h2 n) hd hd0
  have hγ1 : 0 < 1 + γ := by linarith
  refine radial_seq h a c ha hc (γ / (1 + γ)) (by positivity) ε
    (fun n => bmSigma (x n) (y n)) (fun n => bmdu (ob n) (t₀ n) (x n) (y n))
    (fun n => cdv (ob n) (t₀ n) (x n) (y n)) hε0 hε1 ?_ ?_
  · intro n
    have hxy : 0 < x n + y n := by linarith [hx n, hy n]
    unfold bmSigma
    constructor
    · rw [le_div_iff₀ hxy, div_mul_eq_mul_div, div_le_iff₀ hγ1]
      nlinarith [hc1 n]
    · have e : 1 - γ / (1 + γ) = 1 / (1 + γ) := by field_simp; ring
      rw [e, div_le_div_iff₀ hxy hγ1]
      nlinarith [hc2 n]
  · intro n
    exact ⟨ob n, t₀ n, t₂ n, tb n, x n, y n, hx n, hy n, h0 n, h2 n, hwb n, hrb n, hne n,
      cState_normal (ob n) (hx n) (hy n) (h0 n) (h2 n)⟩

/-- The radial limit implies the negative answer to universal P₃. -/
theorem not_universal_three_of_radial (h : ComparableRadialExclusion) :
    ¬ UniversalWords 3 :=
  not_universal_three_of_comparable (comparableGapExclusion_of_radial h)

end ACS4
