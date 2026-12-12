import ACS4.SingularConeWing
import ACS4.BMarkData
import ACS4.ConeWing

/-!
# Singular-gap wings for orbits in B-mark normal form

An orbit with a body-1-middle syzygy at `t₀`, rotated so that the two
differences from body 1 are `-x` and `y`, is rescaled to unit adjacent sum
(`BMarkData.lean`). Its regularized launch parameters are then compared with
a zero-scale reference with nonnegative radial launch `A` and
* transverse parameter `0` (`singular_radial_orbit`), or
* transverse parameter `P₀ > 0` (`singular_cone_orbit`).
In both cases, when the launch is close enough to the reference, the next
syzygy after `t₀` does not have body 1 in the middle.
-/

noncomputable section
namespace ACS4
open Filter Topology

theorem mass_vec_eq (m : Mass) : (![m 0, m 1, m 2] : Mass) = m := by
  funext i
  fin_cases i <;> rfl

theorem bm_time_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t₀ t : ℝ) :
    t₀+((t-t₀)*bmKapLam x y)/bmKapLam x y = t := by
  have h := (bmKapLam_pos hx hy).ne'
  field_simp
  ring

/-- The rescaled trajectory satisfies every trajectory hypothesis of the
wing theorems on `[0, s₂]`, `s₂ = (t₂ - t₀) * bmKapLam x y`. -/
theorem bm_wing_hypotheses {m : Mass} (o : Orbit m) {t₀ t₂ x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : t₀ < t₂)
    (hdom : Set.Icc t₀ t₂ ⊆ o.domain)
    (harea : ∀ t ∈ Set.Ioo t₀ t₂, area (o.q t) ≠ 0) (hzero : area (o.q t₂) = 0) :
    0 < (t₂-t₀)*bmKapLam x y ∧
    (∀ s ∈ Set.Icc 0 ((t₂-t₀)*bmKapLam x y), ∀ i : Body,
      HasDerivAt (fun r => bmq o t₀ x y r i) (bmv o t₀ x y s i) s ∧
      HasDerivAt (fun r => bmv o t₀ x y r i)
        (force (![m 0, m 1, m 2] : Mass) (bmq o t₀ x y s) i) s) ∧
    (∀ s ∈ Set.Icc 0 ((t₂-t₀)*bmKapLam x y), CollisionFree (bmq o t₀ x y s)) ∧
    (∀ s ∈ Set.Ioo 0 ((t₂-t₀)*bmKapLam x y), area (bmq o t₀ x y s) ≠ 0) ∧
    area (bmq o t₀ x y ((t₂-t₀)*bmKapLam x y)) = 0 := by
  have hk := bmKapLam_pos hx hy
  have hl := bmLam_pos hx hy
  have hmem : ∀ s ∈ Set.Icc 0 ((t₂-t₀)*bmKapLam x y), t₀+s/bmKapLam x y ∈ Set.Icc t₀ t₂ := by
    intro s hs
    constructor
    · have := div_nonneg hs.1 hk.le
      linarith
    · have h := div_le_div_of_nonneg_right hs.2 hk.le
      rw [mul_div_assoc,div_self hk.ne',mul_one] at h
      linarith
  have hmemo : ∀ s ∈ Set.Ioo 0 ((t₂-t₀)*bmKapLam x y), t₀+s/bmKapLam x y ∈ Set.Ioo t₀ t₂ := by
    intro s hs
    constructor
    · have := div_pos hs.1 hk
      linarith
    · have h := div_lt_div_of_pos_right hs.2 hk
      rw [mul_div_assoc,div_self hk.ne',mul_one] at h
      linarith
  refine ⟨mul_pos (by linarith) hk,?_,?_,?_,?_⟩
  · intro s hs i
    rw [mass_vec_eq]
    exact bm_newton o t₀ x y hx hy s (hdom (hmem s hs)) i
  · intro s hs
    exact bm_collisionFree o t₀ x y hx hy s (hdom (hmem s hs))
  · intro s hs
    rw [bm_area]
    exact mul_ne_zero (pow_ne_zero 2 hl.ne') (harea _ (hmemo s hs))
  · rw [bm_area,bm_time_inv hx hy,hzero,mul_zero]

/-- **Radial singular wing for orbits.** -/
theorem singular_radial_orbit (A : ℝ) (hA : 0 ≤ A) (henergy : A^2/2 ≤ 1) :
    ∃ κ₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : Mass), PositiveMass m →
      ∀ (o : Orbit m) (t₀ t₂ x y : ℝ), 0 < x → 0 < y → t₀ < t₂ →
      o.q t₀ 0-o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2-o.q t₀ 1 = (y : ℂ) →
      Set.Icc t₀ t₂ ⊆ o.domain → (∀ t ∈ Set.Ioo t₀ t₂, area (o.q t) ≠ 0) →
      area (o.q t₂) = 0 → bmP o t₀ x y ≠ 0 → |bmk o t₀ x y| ≤ κ₀ →
      lcAugmentedLaunch (m 0,m 1,m 2,bmSigma x y) (bmA o t₀ x y) (bmY m x y)
          (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,0) A 1 0 0 0) δ →
      lcAugmentedLaunch (m 0,m 1,m 2,bmSigma x y) (bmA o t₀ x y) (bmY m x y)
          (bmB o t₀ x y) (bmk o t₀ x y) (-bmP o t₀ x y) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,0) A 1 0 0 0) δ →
      ¬ Middle (o.q t₂) 1 := by
  obtain ⟨κ₀,hκ₀,δ,hδ,hwing⟩ := singular_radial_wing 0 1 0 A 1 hA one_pos (by norm_num)
    (by simpa using henergy)
  refine ⟨κ₀,hκ₀,δ,hδ,?_⟩
  intro m hm o t₀ t₂ x y hx hy ht h0 h2 hdom harea hzero hP hk hp hn
  have ht₀ : t₀ ∈ o.domain := hdom ⟨le_rfl,ht.le⟩
  have hσ := bmSigma_pos hx hy
  have hα : 0 ≤ m 0/(m 0+m 1) := div_nonneg (hm 0).le (add_pos (hm 0) (hm 1)).le
  have hab : m 0+m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have hM : m 0+m 1+m 2 ≠ 0 := (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
  obtain ⟨hs₂,hnewton,hcf,harea',hzero'⟩ := bm_wing_hypotheses o hx hy ht hdom harea hzero
  have hmid := hwing (m 0) (m 1) (m 2) (bmSigma x y) (bmA o t₀ x y) (bmY m x y)
    (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) hσ hα hab hM hP hk hp hn
    (bmq o t₀ x y) (bmv o t₀ x y) 0 ((t₂-t₀)*bmKapLam x y) hs₂ hnewton hcf
    (bm_position_data hm o ht₀ hx hy h0 h2)
    (by simpa only [bmKappa] using bm_velocity_data hm o ht₀ hx hy hP)
    harea' hzero'
  rw [bm_middle_iff o t₀ x y hx hy,bm_time_inv hx hy] at hmid
  exact hmid

/-- **Nonradial singular wing for orbits**, through the nearest-pair cone. -/
theorem singular_cone_orbit (A P₀ : ℝ) (hA : 0 ≤ A) (hP₀ : 0 < P₀)
    (hE : (A^2+P₀^2)/2 ≤ 1) :
    ∃ δ > (0 : ℝ), ∀ (m : Mass), PositiveMass m →
      m 0/(m 0+m 1) ≤ 1/4 → m 2/(m 2+m 1) ≤ 1/4 →
      ∀ (o : Orbit m) (t₀ t₂ x y : ℝ), 0 < x → 0 < y → t₀ < t₂ →
      o.q t₀ 0-o.q t₀ 1 = -(x : ℂ) → o.q t₀ 2-o.q t₀ 1 = (y : ℂ) →
      Set.Icc t₀ t₂ ⊆ o.domain → (∀ t ∈ Set.Ioo t₀ t₂, area (o.q t) ≠ 0) →
      area (o.q t₂) = 0 → bmP o t₀ x y ≠ 0 →
      lcAugmentedLaunch (m 0,m 1,m 2,bmSigma x y) (bmA o t₀ x y) (bmY m x y)
          (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) ∈
        Metric.ball (lcAugmentedLaunch (0,1,0,0) A 1 0 0 P₀) δ →
      ¬ Middle (o.q t₂) 1 := by
  obtain ⟨δ,hδ,hwing⟩ := singular_nonradial_wing 0 1 0 A 1 P₀ hA one_pos hP₀ (by norm_num)
    (by simpa using hE)
  refine ⟨δ,hδ,?_⟩
  intro m hm ha4 hc4 o t₀ t₂ x y hx hy ht h0 h2 hdom harea hzero hP hp
  have ht₀ : t₀ ∈ o.domain := hdom ⟨le_rfl,ht.le⟩
  have hσ := bmSigma_pos hx hy
  have hα : 0 ≤ m 0/(m 0+m 1) := div_nonneg (hm 0).le (add_pos (hm 0) (hm 1)).le
  have hab : m 0+m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have hM : m 0+m 1+m 2 ≠ 0 := (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
  have hk := bmKapLam_pos hx hy
  have hl := bmLam_pos hx hy
  obtain ⟨hs₂,hnewton,hcf,harea',hzero'⟩ := bm_wing_hypotheses o hx hy ht hdom harea hzero
  obtain ⟨th,hth,hnear,hcross,hsep,hang,hmag⟩ := hwing (m 0) (m 1) (m 2) (bmSigma x y)
    (bmA o t₀ x y) (bmY m x y) (bmB o t₀ x y) (bmk o t₀ x y) (bmP o t₀ x y) hσ hα ha4 hab hM hp
    (bmq o t₀ x y) (bmv o t₀ x y) 0 ((t₂-t₀)*bmKapLam x y) hs₂ hnewton hcf
    (bm_position_data hm o ht₀ hx hy h0 h2)
    (by simpa only [bmKappa] using bm_velocity_data hm o ht₀ hx hy hP)
    harea' hzero'
  -- the cone launch time of the orbit
  set s := t₀+th/bmKapLam x y with hsdef
  have hs : s ∈ Set.Ioo t₀ t₂ := by
    constructor
    · have := div_pos hth.1 hk
      linarith
    · have h := div_lt_div_of_pos_right hth.2 hk
      rw [mul_div_assoc,div_self hk.ne',mul_one] at h
      linarith
  have hq : ∀ i, bmq o t₀ x y th i = bmLam x y • o.q s i := fun i => rfl
  have hv : ∀ i, bmv o t₀ x y th i = (bmLam x y/bmKapLam x y) • o.v s i := fun i => rfl
  have hu : bmq o t₀ x y th 0-bmq o t₀ x y th 1 = bmLam x y • (o.q s 0-o.q s 1) := by
    rw [hq,hq,smul_sub]
  have hw : bmq o t₀ x y th 2-bmq o t₀ x y th 1 = bmLam x y • (o.q s 2-o.q s 1) := by
    rw [hq,hq,smul_sub]
  have hdu : bmv o t₀ x y th 0-bmv o t₀ x y th 1 =
      (bmLam x y/bmKapLam x y) • (o.v s 0-o.v s 1) := by
    rw [hv,hv,smul_sub]
  rw [hu,hw] at hnear hcross hsep hmag
  rw [hu,hdu] at hang
  have hlk : 0 < bmLam x y/bmKapLam x y := div_pos hl hk
  apply o.cone_launch_excludes_next_B hm ha4 hc4 hs.2
    (fun t ht' => hdom ⟨hs.1.le.trans ht'.1,ht'.2⟩)
    (fun t ht' => harea t ⟨hs.1.trans_le ht'.1,ht'.2⟩)
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hl] at hnear
    exact (lt_of_mul_lt_mul_left hnear hl.le).le
  · rw [cross_smul] at hcross
    exact neg_of_mul_neg_right hcross (mul_pos hl hl).le
  · rwa [separationAngle_smul hl] at hsep
  · rw [cross_smul] at hang
    exact neg_of_mul_neg_right hang (mul_pos hl hlk).le
  · rwa [jacobiMagnitude_smul hl] at hmag

end ACS4
