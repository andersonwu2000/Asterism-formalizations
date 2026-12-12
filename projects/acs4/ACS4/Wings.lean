import ACS4.OrbitTransform
import ACS4.RadialReference

noncomputable section
namespace ACS4

/-- A forward wing: a transverse body-1-middle syzygy at t₀ whose next syzygy t₂ also has body 1 in the middle. -/
def Orbit.BWing {m : Mass} (o : Orbit m) (t₀ t₂ : ℝ) : Prop :=
  t₀ < t₂ ∧ Set.Icc t₀ t₂ ⊆ o.domain ∧ Middle (o.q t₀) 1 ∧ area (o.q t₀) = 0 ∧
  (∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => area (o.q t)) d t₀) ∧
  (∀ t ∈ Set.Ioo t₀ t₂, area (o.q t) ≠ 0) ∧ area (o.q t₂) = 0 ∧ Middle (o.q t₂) 1

/-! ## Goal 1: extraction from the word `bbb` -/

theorem Realizes.bbb_wings {m : Mass} {o : Orbit m}
    (h : Realizes o (fun _ : Fin 3 => (1 : Body))) :
    ∃ t₀ t₂ tb : ℝ, o.BWing t₀ t₂ ∧ o.reverse.BWing (-t₀) (-tb) := by
  obtain ⟨lo, hi, hlt, hsub, hlo, hhi, times, hmono, hb, hz, hm, hd⟩ := h
  have h01 : times 0 < times 1 := hmono (by decide)
  have h12 : times 1 < times 2 := hmono (by decide)
  have mem : ∀ i, times i ∈ Set.Icc lo hi := fun i => ⟨(hb i).1.le, (hb i).2.le⟩
  have zer : ∀ i, area (o.q (times i)) = 0 := fun i => (hz _ (mem i)).2 ⟨i, rfl⟩
  have noz : ∀ t ∈ Set.Icc lo hi, area (o.q t) = 0 → ∃ i, times i = t :=
    fun t ht h0 => (hz t ht).1 h0
  refine ⟨times 1, times 2, times 0, ?_, ?_⟩
  · refine ⟨h12, fun t ht => hsub ⟨by linarith [(hb 1).1, ht.1], by linarith [(hb 2).2, ht.2]⟩,
      hm 1, zer 1, hd 1, ?_, zer 2, hm 2⟩
    intro t ht h0
    obtain ⟨i, hi⟩ := noz t ⟨by linarith [(hb 1).1, ht.1], by linarith [(hb 2).2, ht.2]⟩ h0
    have h1 : times 1 < times i := by rw [hi]; exact ht.1
    have h2 : times i < times 2 := by rw [hi]; exact ht.2
    fin_cases i <;> simp at h1 h2 <;> linarith
  · refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      show -t ∈ o.domain
      exact hsub ⟨by linarith [(hb 0).1, ht.2], by linarith [(hb 1).2, ht.1]⟩
    · show Middle (o.q (-(-times 1))) 1
      rw [neg_neg]; exact hm 1
    · show area (o.q (-(-times 1))) = 0
      rw [neg_neg]; exact zer 1
    · obtain ⟨d, hd0, hd'⟩ := hd 1
      refine ⟨-d, neg_ne_zero.2 hd0, ?_⟩
      have h2 : HasDerivAt (fun t => area (o.q t)) d (-(-times 1)) := by
        rw [neg_neg]; exact hd'
      exact hasDerivAt_comp_neg_of h2
    · intro t ht h0
      have hmem : -t ∈ Set.Icc lo hi :=
        ⟨by linarith [(hb 0).1, ht.2], by linarith [(hb 1).2, ht.1]⟩
      obtain ⟨i, hi⟩ := noz (-t) hmem h0
      have h1 : times 0 < times i := by rw [hi]; linarith [ht.2]
      have h2 : times i < times 1 := by rw [hi]; linarith [ht.1]
      fin_cases i <;> simp at h1 h2 <;> linarith
    · show area (o.q (-(-times 0))) = 0
      rw [neg_neg]; exact zer 0
    · show Middle (o.q (-(-times 0))) 1
      rw [neg_neg]; exact hm 0

/-! ## Goal 2: invariance under rotation and conjugation -/

theorem Orbit.BWing.rotate {m : Mass} {o : Orbit m} {t₀ t₂ : ℝ} (h : o.BWing t₀ t₂)
    (ω : ℂ) (hω : ‖ω‖ = 1) : (o.rotate ω hω).BWing t₀ t₂ := by
  have hω0 : ω ≠ 0 := by intro h; rw [h] at hω; simp at hω
  obtain ⟨hlt, hsub, hm, ha, hd, hnz, ha2, hm2⟩ := h
  have hq : ∀ t, area ((o.rotate ω hω).q t) = area (o.q t) := fun t => area_rotate ω hω _
  have hmid : ∀ t, Middle ((o.rotate ω hω).q t) 1 ↔ Middle (o.q t) 1 :=
    fun t => middle_rotate_iff ω hω0 _ 1
  refine ⟨hlt, hsub, (hmid _).2 hm, by rw [hq]; exact ha, ?_, ?_, by rw [hq]; exact ha2,
    (hmid _).2 hm2⟩
  · obtain ⟨d, hd0, hd'⟩ := hd
    exact ⟨d, hd0, by
      have : (fun t => area ((o.rotate ω hω).q t)) = fun t => area (o.q t) := funext hq
      rw [this]; exact hd'⟩
  · intro t ht; rw [hq]; exact hnz t ht

theorem Orbit.BWing.conj {m : Mass} {o : Orbit m} {t₀ t₂ : ℝ} (h : o.BWing t₀ t₂) :
    o.conj.BWing t₀ t₂ := by
  obtain ⟨hlt, hsub, hm, ha, hd, hnz, ha2, hm2⟩ := h
  have hq : ∀ t, area (o.conj.q t) = -area (o.q t) := fun t => area_star _
  have hmid : ∀ t, Middle (o.conj.q t) 1 ↔ Middle (o.q t) 1 :=
    fun t => middle_star_iff _ 1
  refine ⟨hlt, hsub, (hmid _).2 hm, by rw [hq, ha, neg_zero], ?_, ?_,
    by rw [hq, ha2, neg_zero], (hmid _).2 hm2⟩
  · obtain ⟨d, hd0, hd'⟩ := hd
    exact ⟨-d, neg_ne_zero.2 hd0, by
      have : (fun t => area (o.conj.q t)) = fun t => -area (o.q t) := funext hq
      rw [this]; exact hd'.neg⟩
  · intro t ht h0; rw [hq] at h0; exact hnz t ht (neg_eq_zero.1 h0)

/-! ## Goal 3: a transverse crossing has nonzero transverse inner velocity -/

theorem Orbit.area_hasDerivAt_formula {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain) :
    HasDerivAt (fun s => area (o.q s))
      (((o.v t 1).re - (o.v t 0).re) * ((o.q t 2).im - (o.q t 0).im) +
        ((o.q t 1).re - (o.q t 0).re) * ((o.v t 2).im - (o.v t 0).im) -
       (((o.v t 1).im - (o.v t 0).im) * ((o.q t 2).re - (o.q t 0).re) +
        ((o.q t 1).im - (o.q t 0).im) * ((o.v t 2).re - (o.v t 0).re))) t := by
  have hre : ∀ i, HasDerivAt (fun s => (o.q s i).re) (o.v t i).re t := fun i =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (o.position_deriv t ht i)
  have him : ∀ i, HasDerivAt (fun s => (o.q s i).im) (o.v t i).im t := fun i =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (o.position_deriv t ht i)
  have h := (((hre 1).sub (hre 0)).mul ((him 2).sub (him 0))).sub
    (((him 1).sub (him 0)).mul ((hre 2).sub (hre 0)))
  have hf : (fun s => area (o.q s)) = fun s =>
      ((o.q s 1).re - (o.q s 0).re) * ((o.q s 2).im - (o.q s 0).im) -
      ((o.q s 1).im - (o.q s 0).im) * ((o.q s 2).re - (o.q s 0).re) := by
    funext s; simp [area, Complex.mul_im]; ring
  rw [hf]
  exact h

theorem Orbit.transverse_inner_velocity_im_ne {m : Mass} (hm : PositiveMass m) (o : Orbit m)
    {t₀ : ℝ} (ht : t₀ ∈ o.domain) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) (hw : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ))
    {d : ℝ} (hd : HasDerivAt (fun t => area (o.q t)) d t₀) (hd0 : d ≠ 0) :
    (o.v t₀ 0 - o.v t₀ 1).im ≠ 0 := by
  intro hdu
  have hF := (o.area_hasDerivAt_formula ht).unique hd
  -- real and imaginary parts of the position differences
  have e1 := congrArg Complex.re hu
  have e2 := congrArg Complex.im hu
  have e3 := congrArg Complex.re hw
  have e4 := congrArg Complex.im hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero] at e1 e2 e3 e4
  have pa : 0 < m 0 := hm 0
  have pb : 0 < m 1 := hm 1
  have pc : 0 < m 2 := hm 2
  have hab : m 0 + m 1 ≠ 0 := by positivity
  have hM : m 0 + m 1 + m 2 ≠ 0 := by positivity
  have hmeq : m = (![m 0, m 1, m 2] : Mass) := by
    funext i; fin_cases i <;> simp
  have hq := centeredRelativeState_recover m (o.q t₀) hM (o.centered t₀ ht)
  have hv := centeredRelativeState_recover m (o.v t₀) hM (o.zeroMomentum t₀ ht)
  have hqj : o.q t₀ = jacobiPositions (m 0) (m 1) (m 2) (o.q t₀ 0 - o.q t₀ 1)
      ((o.q t₀ 2 - o.q t₀ 1) - (m 0 / (m 0 + m 1)) • (o.q t₀ 0 - o.q t₀ 1)) := by
    unfold jacobiPositions
    rw [sub_add_cancel]; exact hq.symm
  have hvj : o.v t₀ = jacobiPositions (m 0) (m 1) (m 2) (o.v t₀ 0 - o.v t₀ 1)
      ((o.v t₀ 2 - o.v t₀ 1) - (m 0 / (m 0 + m 1)) • (o.v t₀ 0 - o.v t₀ 1)) := by
    unfold jacobiPositions
    rw [sub_add_cancel]; exact hv.symm
  have hL := o.zeroAngular t₀ ht
  rw [hqj, hvj] at hL
  have hJ := jacobiPositions_angularMomentum (m 0) (m 1) (m 2)
    (o.q t₀ 0 - o.q t₀ 1) ((o.q t₀ 2 - o.q t₀ 1) - (m 0 / (m 0 + m 1)) • (o.q t₀ 0 - o.q t₀ 1))
    (o.v t₀ 0 - o.v t₀ 1) ((o.v t₀ 2 - o.v t₀ 1) - (m 0 / (m 0 + m 1)) • (o.v t₀ 0 - o.v t₀ 1))
    hab hM
  rw [← hmeq] at hJ
  rw [hJ] at hL
  generalize hα : m 0 / (m 0 + m 1) = α at hL
  rw [hu, hw] at hL
  have hdw : (o.v t₀ 2 - o.v t₀ 1).im = 0 := by
    have hdu' : (o.v t₀ 0).im - (o.v t₀ 1).im = 0 := by simpa [Complex.sub_im] using hdu
    have hpos : 0 < (m 2 * (m 0 + m 1) / (m 0 + m 1 + m 2)) := by positivity
    have hY : 0 < y + α * x := by
      have : 0 < α := by rw [← hα]; positivity
      positivity
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.smul_re,
      Complex.smul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul] at hL
    have h2 : (m 2 * (m 0 + m 1) / (m 0 + m 1 + m 2)) * ((y + α * x) *
        ((o.v t₀ 2).im - (o.v t₀ 1).im)) = 0 := by
      have e : (o.v t₀ 0).im = (o.v t₀ 1).im := by linarith
      rw [← hL]
      simp only [e, sub_self]
      nlinarith [hdu']
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpos.ne'
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hY.ne'
      · simpa [Complex.sub_im] using h
  apply hd0
  rw [← hF]
  have hdu' : (o.v t₀ 0).im = (o.v t₀ 1).im := by
    have := hdu; simp only [Complex.sub_im] at this; linarith
  have hdw' : (o.v t₀ 2).im = (o.v t₀ 1).im := by
    have := hdw; simp only [Complex.sub_im] at this; linarith
  have g0 : (o.q t₀ 0).im = (o.q t₀ 1).im := by linarith
  have g2 : (o.q t₀ 2).im = (o.q t₀ 1).im := by linarith
  have g1 : (o.q t₀ 1).re - (o.q t₀ 0).re = x := by linarith
  have g3 : (o.q t₀ 2).re - (o.q t₀ 0).re = x + y := by linarith
  rw [g0, g2, g1, g3, hdu', hdw']
  ring

/-! ## Goal 4: conjugation and reversal of the normal form -/

theorem Orbit.conj_v_diff_im {m : Mass} (o : Orbit m) (t : ℝ) :
    (o.conj.v t 0 - o.conj.v t 1).im = -(o.v t 0 - o.v t 1).im := by
  show (star (o.v t 0) - star (o.v t 1)).im = _
  simp
  ring

theorem Orbit.conj_q_diff_real {m : Mass} (o : Orbit m) {t : ℝ} {x y : ℝ}
    (hu : o.q t 0 - o.q t 1 = -(x : ℂ)) (hw : o.q t 2 - o.q t 1 = (y : ℂ)) :
    o.conj.q t 0 - o.conj.q t 1 = -(x : ℂ) ∧ o.conj.q t 2 - o.conj.q t 1 = (y : ℂ) := by
  constructor
  · show star (o.q t 0) - star (o.q t 1) = _
    rw [← star_sub, hu]; simp
  · show star (o.q t 2) - star (o.q t 1) = _
    rw [← star_sub, hw]; simp

theorem Orbit.reverse_q_neg {m : Mass} (o : Orbit m) (t : ℝ) : o.reverse.q (-t) = o.q t := by
  show o.q (-(-t)) = _
  rw [neg_neg]

theorem Orbit.reverse_v_neg {m : Mass} (o : Orbit m) (t : ℝ) (i : Body) :
    o.reverse.v (-t) i = -o.v t i := by
  show -o.v (-(-t)) i = _
  rw [neg_neg]

theorem Orbit.reverse_v_diff {m : Mass} (o : Orbit m) (t : ℝ) (i j : Body) :
    o.reverse.v (-t) i - o.reverse.v (-t) j = -(o.v t i - o.v t j) := by
  rw [o.reverse_v_neg, o.reverse_v_neg]; ring

theorem Orbit.reverse_v_diff_im {m : Mass} (o : Orbit m) (t : ℝ) :
    (o.reverse.v (-t) 0 - o.reverse.v (-t) 1).im = -(o.v t 0 - o.v t 1).im := by
  rw [o.reverse_v_diff]; simp

theorem Orbit.reverse_q_diff_real {m : Mass} (o : Orbit m) {t : ℝ} {x y : ℝ}
    (hu : o.q t 0 - o.q t 1 = -(x : ℂ)) (hw : o.q t 2 - o.q t 1 = (y : ℂ)) :
    o.reverse.q (-t) 0 - o.reverse.q (-t) 1 = -(x : ℂ) ∧
      o.reverse.q (-t) 2 - o.reverse.q (-t) 1 = (y : ℂ) := by
  rw [o.reverse_q_neg]; exact ⟨hu, hw⟩

end ACS4
