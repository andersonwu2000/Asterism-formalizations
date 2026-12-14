import ACS4.OrbitTransform
import ACS4.NewtonUnique

/-!
# ACS Problem 4: the negative answer (Lemma 4.1, Definition 4.2, Theorem 4.3)

From `DominantMiddleExclusion` (the word `111` is not realized by an energy `-1` orbit on a
compact interval) we derive that, at masses `dominantMass a c ε`
with `ε` small, no negative-energy orbit realizes a syzygy sequence containing three
consecutive letters `1`, whether the sequence is bi-infinite, periodic, or finite
(with or without the equilateral total collision at both ends).

Contents:
* transversality lemma: a double zero of `area` forces the orbit to be collinear
  on every open time interval inside the domain that contains it;
* core lemma: three consecutive isolated syzygies with middle body `1` give `Realizes`;
* `NegOrbit` (any negative energy) and its Newton-similarity normalization to `Orbit`;
* the three realization notions and the three negative theorems.
-/

noncomputable section
namespace ACS4.Short
open Filter Topology Set

theorem sh_angularMomentum_smul (m : Mass) (c d : ℝ) (q v : State) :
    angularMomentum m (c • q) (d • v) = c * d * angularMomentum m q v := by
  unfold angularMomentum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, star_smul, smul_mul_smul_comm, Complex.smul_im, smul_eq_mul, star_trivial]
  ring

theorem sh_energy_smul (m : Mass) (c d : ℝ) (hc : 0 < c) (hd : d ^ 2 = c⁻¹) (q v : State) :
    energy m (c • q) (d • v) = c⁻¹ * energy m q v := by
  unfold energy
  have hk : (∑ i : Body, m i * ‖(d • v) i‖ ^ 2) / 2 =
      c⁻¹ * ((∑ i : Body, m i * ‖v i‖ ^ 2) / 2) := by
    rw [← hd, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hp : (∑ i : Body, ∑ j : Body, if i < j then m i * m j / ‖(c • q) j - (c • q) i‖ else 0) =
      c⁻¹ * ∑ i : Body, ∑ j : Body, if i < j then m i * m j / ‖q j - q i‖ else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      rw [div_mul_eq_div_div, inv_mul_eq_div]
      ring
    · simp
  rw [hk, hp]; ring




/-! ## Transversality -/

theorem area_eq_re_im (q : State) :
    area q = (q 1 - q 0).re * (q 2 - q 0).im - (q 1 - q 0).im * (q 2 - q 0).re := by
  simp [area, Complex.mul_im]
  ring

/-- Pure real algebra behind the transversality lemma. -/
theorem real_aux {m0 m1 m2 x0 x1 x2 b0 b1 b2 : ℝ} (h0 : 0 < m0) (h1 : 0 < m1) (h2 : 0 < m2)
    (hx : x1 ≠ x0)
    (hcm : m0 * x0 + m1 * x1 + m2 * x2 = 0)
    (hmom : m0 * b0 + m1 * b1 + m2 * b2 = 0)
    (hang : m0 * (x0 * b0) + m1 * (x1 * b1) + m2 * (x2 * b2) = 0)
    (hA : (x1 - x0) * (b2 - b0) = (x2 - x0) * (b1 - b0)) :
    b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
  have hX : x1 - x0 ≠ 0 := sub_ne_zero.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, b1 - b0 = β * (x1 - x0) := ⟨(b1 - b0) / (x1 - x0), by field_simp⟩
  have hb2 : b2 - b0 = β * (x2 - x0) := by
    apply mul_left_cancel₀ hX
    rw [hA, hβ]; ring
  have hM : 0 < m0 + m1 + m2 := by positivity
  have e1 : b1 = b0 + β * (x1 - x0) := by linarith
  have e2 : b2 = b0 + β * (x2 - x0) := by linarith
  have hb0 : b0 = β * x0 := by
    have : (m0 + m1 + m2) * (b0 - β * x0) = 0 := by
      rw [e1, e2] at hmom
      linear_combination hmom - β * hcm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hM.ne'
    · linarith
  have f0 : b0 = β * x0 := hb0
  have f1 : b1 = β * x1 := by rw [e1, hb0]; ring
  have f2 : b2 = β * x2 := by rw [e2, hb0]; ring
  have hS : 0 < m0 * x0 ^ 2 + m1 * x1 ^ 2 + m2 * x2 ^ 2 := by
    have n0 := mul_nonneg h0.le (sq_nonneg x0)
    have n1 := mul_nonneg h1.le (sq_nonneg x1)
    have n2 := mul_nonneg h2.le (sq_nonneg x2)
    by_cases hx0 : x0 = 0
    · have hx1 : x1 ≠ 0 := by rwa [hx0] at hx
      have : 0 < m1 * x1 ^ 2 := by positivity
      linarith
    · have : 0 < m0 * x0 ^ 2 := by positivity
      linarith
  have hβ0 : β = 0 := by
    have : β * (m0 * x0 ^ 2 + m1 * x1 ^ 2 + m2 * x2 ^ 2) = 0 := by
      rw [f0, f1, f2] at hang
      linear_combination hang
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hS.ne'
  refine ⟨?_, ?_, ?_⟩ <;> simp [f0, f1, f2, hβ0]

/-- Collinear and centred: some unit rotation makes all positions real. -/
theorem exists_real_frame {m : Mass} (hm : PositiveMass m) {q : State}
    (hq : CollisionFree q) (ha : area q = 0) (hc : ∑ i : Body, m i • q i = 0) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ i, (ω * q i).im = 0 := by
  set d : ℂ := q 1 - q 0 with hd
  have hd0 : d ≠ 0 := fun h => absurd (hq (sub_eq_zero.1 h)) (by decide)
  have hr : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set S : Body → ℝ := fun i => (star d * q i).im with hS
  have hS1 : S 1 = S 0 := by
    have : q 1 = q 0 + d := by rw [hd]; ring
    have e : star d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    simp only [hS, this, mul_add, Complex.add_im, e, Complex.ofReal_im, add_zero]
  have hS2 : S 2 = S 0 := by
    have h2 : (star d * (q 2 - q 0)).im = 0 := by
      have := ha; unfold area at this; rw [← hd] at this; exact this
    simp only [mul_sub, Complex.sub_im] at h2
    simp only [hS]; linarith
  have hsum : m 0 * S 0 + m 1 * S 1 + m 2 * S 2 = 0 := by
    have key : ∀ i, (star d * (m i • q i)).im = m i * S i := by
      intro i
      rw [Complex.real_smul, show star d * ((m i : ℂ) * q i) = (m i : ℂ) * (star d * q i) by ring,
        Complex.im_ofReal_mul]
    have := congrArg (fun z => (star d * z).im) hc
    simp only [Fin.sum_univ_three, mul_add, Complex.add_im, key, mul_zero, Complex.zero_im] at this
    exact this
  have hS0 : S 0 = 0 := by
    rw [hS1, hS2] at hsum
    have hM : 0 < m 0 + m 1 + m 2 := by have := hm 0; have := hm 1; have := hm 2; positivity
    have : (m 0 + m 1 + m 2) * S 0 = 0 := by linear_combination hsum
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hM.ne'
    · exact h
  have hSall : ∀ i, S i = 0 := by
    intro i; fin_cases i
    · exact hS0
    · exact hS1.trans hS0
    · exact hS2.trans hS0
  refine ⟨((‖d‖⁻¹ : ℝ) : ℂ) * star d, ?_, ?_⟩
  · rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
      inv_mul_cancel₀ hr.ne']
  · intro i
    rw [mul_assoc, Complex.im_ofReal_mul]
    have := hSall i
    simp only [hS] at this
    rw [this, mul_zero]

theorem _root_.ACS4.Orbit.sh_phase_deriv {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain) :
    HasDerivAt (fun s => (o.q s, o.v s)) (phaseField m (o.q t, o.v t)) t :=
  HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => o.position_deriv t ht i)
    (hasDerivAt_pi.2 fun i => o.velocity_deriv t ht i)

/-- Two orbits with the same state at one time agree on any open interval in both domains. -/
theorem _root_.ACS4.Orbit.sh_eq_of_eq_at {m : Mass} (o o' : Orbit m) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (h : Ioo a b ⊆ o.domain) (h' : Ioo a b ⊆ o'.domain)
    (hq : o.q t₀ = o'.q t₀) (hv : o.v t₀ = o'.v t₀) :
    ∀ t ∈ Ioo a b, o.q t = o'.q t ∧ o.v t = o'.v t := by
  have hz := ode_unique_interior (phaseField m) (fun s => (o.q s, o.v s))
    (fun s => (o'.q s, o'.v s)) ht₀
    (fun t ht => contDiffAt_phaseField m (o.noCollision t (h ht)))
    (fun t ht => o.sh_phase_deriv (h ht)) (fun t ht => o'.sh_phase_deriv (h' ht))
    (by simp [hq, hv])
  intro t ht
  have := hz ht
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem _root_.ACS4.Orbit.sh_hasDerivAt_area {m : Mass} (o : Orbit m) {t : ℝ} (ht : t ∈ o.domain) :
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
    funext s; simp [area_eq_re_im]
  rw [hf]
  exact h.congr_deriv (by simp only [Pi.sub_apply])

/-- If all bodies are on the real axis and the area has a critical point, the velocities are real. -/
theorem _root_.ACS4.Orbit.sh_velocity_real_of_stationary {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    {t : ℝ} (ht : t ∈ o.domain) (hq : ∀ i, (o.q t i).im = 0)
    (hd : HasDerivAt (fun s => area (o.q s)) 0 t) : ∀ i, (o.v t i).im = 0 := by
  have h := (o.sh_hasDerivAt_area ht).unique hd
  rw [hq 0, hq 1, hq 2] at h
  have hx : (o.q t 1).re ≠ (o.q t 0).re := by
    intro h'
    have : o.q t 1 = o.q t 0 := Complex.ext h' (by rw [hq 1, hq 0])
    exact absurd (o.noCollision t ht this) (by decide)
  have hcm : m 0 * (o.q t 0).re + m 1 * (o.q t 1).re + m 2 * (o.q t 2).re = 0 := by
    have := congrArg Complex.re (o.centered t ht)
    simpa [Fin.sum_univ_three] using this
  have hmom : m 0 * (o.v t 0).im + m 1 * (o.v t 1).im + m 2 * (o.v t 2).im = 0 := by
    have := congrArg Complex.im (o.zeroMomentum t ht)
    simpa [Fin.sum_univ_three] using this
  have hang : m 0 * ((o.q t 0).re * (o.v t 0).im) + m 1 * ((o.q t 1).re * (o.v t 1).im) +
      m 2 * ((o.q t 2).re * (o.v t 2).im) = 0 := by
    have := o.zeroAngular t ht
    simp [angularMomentum, Fin.sum_univ_three, Complex.mul_im, hq] at this
    linarith
  have := real_aux (hm 0) (hm 1) (hm 2) hx hcm hmom hang (by linear_combination h)
  intro i; fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

theorem _root_.ACS4.Orbit.sh_real_on_interval {m : Mass} (o : Orbit m) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hsub : Ioo a b ⊆ o.domain) (hq : ∀ i, (o.q t i).im = 0) (hv : ∀ i, (o.v t i).im = 0) :
    ∀ s ∈ Ioo a b, ∀ i, (o.q s i).im = 0 := by
  have hreal : ∀ f : State, (∀ i, (f i).im = 0) → (fun i => star (f i)) = f := by
    intro f hf; funext i
    exact Complex.conj_eq_iff_im.2 (hf i)
  have := o.sh_eq_of_eq_at o.conj ht hsub hsub (by exact (hreal _ hq).symm) (by exact (hreal _ hv).symm)
  intro s hs i
  have h1 := congrFun (this s hs).1 i
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- **Transversality lemma.** A critical zero of the area on a zero-angular-momentum centred orbit
makes the orbit collinear throughout any open interval of the domain containing it. -/
theorem _root_.ACS4.Orbit.sh_area_zero_of_stationary {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    {a b t : ℝ} (ht : t ∈ Ioo a b) (hsub : Ioo a b ⊆ o.domain)
    (hz : area (o.q t) = 0) (hd : HasDerivAt (fun s => area (o.q s)) 0 t) :
    ∀ s ∈ Ioo a b, area (o.q s) = 0 := by
  obtain ⟨ω, hω, hreal⟩ := exists_real_frame hm (o.noCollision t (hsub ht)) hz
    (o.centered t (hsub ht))
  let o' := o.rotate ω hω
  have harea : ∀ s, area (o'.q s) = area (o.q s) := fun s => area_rotate ω hω _
  have hd' : HasDerivAt (fun s => area (o'.q s)) 0 t := by
    have : (fun s => area (o'.q s)) = fun s => area (o.q s) := funext harea
    rw [this]; exact hd
  have hq' : ∀ i, (o'.q t i).im = 0 := hreal
  have hv' := o'.sh_velocity_real_of_stationary hm (hsub ht) hq' hd'
  have hr := o'.sh_real_on_interval ht (fun x hx => hsub hx) hq' hv'
  intro s hs
  rw [← harea, area_eq_re_im]
  have h0 := hr s hs 0
  have h1 := hr s hs 1
  have h2 := hr s hs 2
  simp only [Complex.sub_im, h0, h1, h2, mul_zero, zero_mul, sub_self]

/-! ## Core lemma: three isolated syzygies with middle body `1` -/

/-- A zero of the area inside an open interval of the domain that also contains a non-zero of
the area is transversal. -/
theorem _root_.ACS4.Orbit.sh_transversal_of_nonzero {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    {a b lo t : ℝ} (hsub : Ioo a b ⊆ o.domain) (hlo : lo ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hlo0 : area (o.q lo) ≠ 0) (hz : area (o.q t) = 0) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun s => area (o.q s)) d t := by
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun s => area (o.q s)) d t :=
    ⟨_, o.sh_hasDerivAt_area (hsub ht)⟩
  refine ⟨d, fun h0 => ?_, hd⟩
  subst h0
  exact hlo0 (o.sh_area_zero_of_stationary hm ht hsub hz hd lo hlo)

/-- Three isolated syzygies with middle body `1`, with no other syzygy between `L` and `U`,
give `Realizes` of the raw word `111`. -/
theorem _root_.ACS4.Orbit.sh_realizes_three_ones {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    {a b L U t1 t2 t3 : ℝ} (hsub : Ioo a b ⊆ o.domain) (haL : a ≤ L) (hL : L < t1)
    (h12 : t1 < t2) (h23 : t2 < t3) (h3U : t3 < U) (hUb : U ≤ b)
    (z1 : area (o.q t1) = 0) (z2 : area (o.q t2) = 0) (z3 : area (o.q t3) = 0)
    (gap : ∀ t ∈ Ioo L U, t ≠ t1 → t ≠ t2 → t ≠ t3 → area (o.q t) ≠ 0)
    (m1 : Middle (o.q t1) 1) (m2 : Middle (o.q t2) 1) (m3 : Middle (o.q t3) 1) :
    Realizes o (fun _ : Fin 3 => (1 : Body)) := by
  set lo := (L + t1) / 2 with hlo
  set hi := (t3 + U) / 2 with hhi
  have hlo1 : L < lo := by rw [hlo]; linarith
  have hlo2 : lo < t1 := by rw [hlo]; linarith
  have hhi1 : t3 < hi := by rw [hhi]; linarith
  have hhi2 : hi < U := by rw [hhi]; linarith
  have hIoo : ∀ t, lo ≤ t → t ≤ hi → t ∈ Ioo L U := fun t h1 h2 => ⟨by linarith, by linarith⟩
  have hab : ∀ t ∈ Ioo L U, t ∈ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlo0 : area (o.q lo) ≠ 0 :=
    gap lo ⟨hlo1, by linarith⟩ (by linarith) (by linarith) (by linarith)
  have hhi0 : area (o.q hi) ≠ 0 :=
    gap hi ⟨by linarith, hhi2⟩ (by linarith) (by linarith) (by linarith)
  have hloab : lo ∈ Ioo a b := hab lo ⟨hlo1, by linarith⟩
  have tr : ∀ t, t ∈ Ioo L U → area (o.q t) = 0 →
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun s => area (o.q s)) d t :=
    fun t ht hz => o.sh_transversal_of_nonzero hm hsub hloab (hab t ht) hlo0 hz
  refine ⟨lo, hi, by linarith, ?_, hlo0, hhi0, ![t1, t2, t3], ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact hsub (hab t (hIoo t ht.1 ht.2))
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · intro t ht
    constructor
    · intro hz
      by_contra hne
      exact gap t (hIoo t ht.1 ht.2) (fun h => hne ⟨0, by simp [h]⟩)
        (fun h => hne ⟨1, by simp [h]⟩) (fun h => hne ⟨2, by simp [h]⟩) hz
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · intro i
    fin_cases i
    · exact tr t1 ⟨hL, by linarith⟩ z1
    · exact tr t2 ⟨by linarith, by linarith⟩ z2
    · exact tr t3 ⟨by linarith, h3U⟩ z3

/-- **Window exclusion at energy `-1`.**  For `a, c > 0` there is `ε₀ > 0` such that for
`0 < ε < ε₀` no orbit at masses `dominantMass a c ε` has three consecutive isolated
syzygies, all with middle body `1`. -/
theorem three_ones_window_false (hDME : DominantMiddleExclusion) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (o : Orbit (dominantMass a c ε)) {a' b' L U t1 t2 t3 : ℝ},
        Ioo a' b' ⊆ o.domain → a' ≤ L → L < t1 → t1 < t2 → t2 < t3 → t3 < U → U ≤ b' →
        area (o.q t1) = 0 → area (o.q t2) = 0 → area (o.q t3) = 0 →
        (∀ t ∈ Ioo L U, t ≠ t1 → t ≠ t2 → t ≠ t3 → area (o.q t) ≠ 0) →
        Middle (o.q t1) 1 → Middle (o.q t2) 1 → Middle (o.q t3) 1 → False := by
  obtain ⟨ε₀, h0, hex⟩ := hDME a c ha hc
  refine ⟨ε₀, h0, fun ε hε hεε o a' b' L U t1 t2 t3 hsub haL hL h12 h23 h3U hUb z1 z2 z3 gap
    m1 m2 m3 => ?_⟩
  exact hex ε hε hεε ⟨o, o.sh_realizes_three_ones (dominantMass_positive a c ε ha hc hε)
    hsub haL hL h12 h23 h3U hUb z1 z2 z3 gap m1 m2 m3⟩

/-! ## Arbitrary negative energy -/

/-- A Newtonian solution on an open time domain, exactly as `Orbit` except that the (constant)
energy is any negative number instead of `-1`. -/
structure NegOrbit (m : Mass) where
  domain : Set ℝ
  isOpen_domain : IsOpen domain
  q : ℝ → State
  v : ℝ → State
  noCollision : ∀ t ∈ domain, CollisionFree (q t)
  position_deriv : ∀ t ∈ domain, ∀ i, HasDerivAt (fun s => q s i) (v t i) t
  velocity_deriv : ∀ t ∈ domain, ∀ i,
    HasDerivAt (fun s => v s i) (force m (q t) i) t
  centered : ∀ t ∈ domain, ∑ i : Body, (m i) • q t i = 0
  zeroMomentum : ∀ t ∈ domain, ∑ i : Body, (m i) • v t i = 0
  zeroAngular : ∀ t ∈ domain, angularMomentum m (q t) (v t) = 0
  negativeEnergy : ∃ E : ℝ, E < 0 ∧ ∀ t ∈ domain, energy m (q t) (v t) = E

/-- Every energy `-1` orbit is a negative-energy orbit. -/
def _root_.ACS4.Orbit.sh_toNeg {m : Mass} (o : Orbit m) : NegOrbit m where
  domain := o.domain
  isOpen_domain := o.isOpen_domain
  q := o.q
  v := o.v
  noCollision := o.noCollision
  position_deriv := o.position_deriv
  velocity_deriv := o.velocity_deriv
  centered := o.centered
  zeroMomentum := o.zeroMomentum
  zeroAngular := o.zeroAngular
  negativeEnergy := ⟨-1, by norm_num, o.negativeEnergy⟩

/-- Newton similarity normalizes the energy of a `NegOrbit` to `-1`: time is stretched by
`κ = λ√λ`, `λ = -E`, and positions are multiplied by `λ`. -/
theorem NegOrbit.exists_normalized {m : Mass} (o : NegOrbit m) :
    ∃ (o₁ : Orbit m) (κ lam : ℝ), 0 < κ ∧ 0 < lam ∧
      (∀ t, t ∈ o₁.domain ↔ t / κ ∈ o.domain) ∧ (∀ t, o₁.q t = lam • o.q (t / κ)) := by
  obtain ⟨E, hE, hEq⟩ := o.negativeEnergy
  set lam : ℝ := -E with hlam
  have hl : 0 < lam := by rw [hlam]; linarith
  set κ := simKappa lam with hκ
  have hκ0 : 0 < κ := simKappa_pos hl
  have hκ2 : κ ^ 2 = lam ^ 3 := simKappa_sq hl
  have hdsq : (lam / κ) ^ 2 = lam⁻¹ := by
    rw [div_pow, hκ2]; field_simp
  have hnewton := fun t (ht : t / κ ∈ o.domain) i =>
    newton_similarity m hl o.q o.v o.domain
      (fun t ht i => ⟨o.position_deriv t ht i, o.velocity_deriv t ht i⟩) t ht i
  refine ⟨{
    domain := {t | t / κ ∈ o.domain}
    isOpen_domain := o.isOpen_domain.preimage (continuous_id.div_const κ)
    q := fun t => lam • o.q (t / κ)
    v := fun t => (lam / κ) • o.v (t / κ)
    noCollision := fun t ht =>
      (collisionFree_smul_iff lam hl.ne' _).2 (o.noCollision _ ht)
    position_deriv := fun t ht i => (hnewton t ht i).1
    velocity_deriv := fun t ht i => (hnewton t ht i).2
    centered := ?_
    zeroMomentum := ?_
    zeroAngular := ?_
    negativeEnergy := ?_ }, κ, lam, hκ0, hl, fun t => Iff.rfl, fun t => rfl⟩
  · intro t ht
    have : ∑ i : Body, m i • (lam • o.q (t / κ)) i = lam • ∑ i : Body, m i • o.q (t / κ) i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply]; exact smul_comm _ _ _)
    show ∑ i : Body, m i • (lam • o.q (t / κ)) i = 0
    rw [this, o.centered _ ht, smul_zero]
  · intro t ht
    have : ∑ i : Body, m i • ((lam / κ) • o.v (t / κ)) i =
        (lam / κ) • ∑ i : Body, m i • o.v (t / κ) i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply]; exact smul_comm _ _ _)
    show ∑ i : Body, m i • ((lam / κ) • o.v (t / κ)) i = 0
    rw [this, o.zeroMomentum _ ht, smul_zero]
  · intro t ht
    show angularMomentum m (lam • o.q (t / κ)) ((lam / κ) • o.v (t / κ)) = 0
    rw [sh_angularMomentum_smul, o.zeroAngular _ ht, mul_zero]
  · intro t ht
    show energy m (lam • o.q (t / κ)) ((lam / κ) • o.v (t / κ)) = -1
    rw [sh_energy_smul m _ _ hl hdsq, hEq _ ht, hlam]
    have hE0 : E ≠ 0 := hE.ne
    field_simp

/-- Rescaling to energy `-1`: if no solution of energy `-1` at the masses `m` has three
consecutive isolated syzygies with middle body `1`, then no solution of negative energy has. -/
theorem window_false_neg_of_orbit {m : Mass}
    (hW : ∀ (o : Orbit m) {a' b' L U t1 t2 t3 : ℝ},
      Ioo a' b' ⊆ o.domain → a' ≤ L → L < t1 → t1 < t2 → t2 < t3 → t3 < U → U ≤ b' →
      area (o.q t1) = 0 → area (o.q t2) = 0 → area (o.q t3) = 0 →
      (∀ t ∈ Ioo L U, t ≠ t1 → t ≠ t2 → t ≠ t3 → area (o.q t) ≠ 0) →
      Middle (o.q t1) 1 → Middle (o.q t2) 1 → Middle (o.q t3) 1 → False)
    (o : NegOrbit m) {a' b' L U t1 t2 t3 : ℝ}
    (hsub : Ioo a' b' ⊆ o.domain) (haL : a' ≤ L) (hL : L < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (h3U : t3 < U) (hUb : U ≤ b')
    (z1 : area (o.q t1) = 0) (z2 : area (o.q t2) = 0) (z3 : area (o.q t3) = 0)
    (gap : ∀ t ∈ Ioo L U, t ≠ t1 → t ≠ t2 → t ≠ t3 → area (o.q t) ≠ 0)
    (m1 : Middle (o.q t1) 1) (m2 : Middle (o.q t2) 1) (m3 : Middle (o.q t3) 1) : False := by
  obtain ⟨o₁, κ, lam, hκ, hl, hdom, hq⟩ := o.exists_normalized
  have hmem : ∀ t, κ * t ∈ o₁.domain ↔ t ∈ o.domain := by
    intro t; rw [hdom, mul_div_cancel_left₀ _ hκ.ne']
  have har : ∀ t, area (o₁.q (κ * t)) = lam ^ 2 * area (o.q t) := by
    intro t; rw [hq, mul_div_cancel_left₀ _ hκ.ne']; exact area_smul _ _
  have hmd : ∀ t j, Middle (o₁.q (κ * t)) j ↔ Middle (o.q t) j := by
    intro t j; rw [hq, mul_div_cancel_left₀ _ hκ.ne']; exact middle_smul_iff _ hl.ne' _ _
  refine hW o₁ (a' := κ * a') (b' := κ * b') (L := κ * L) (U := κ * U)
    (t1 := κ * t1) (t2 := κ * t2) (t3 := κ * t3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hs' : s / κ ∈ Ioo a' b' :=
      ⟨by rw [lt_div_iff₀ hκ]; linarith [hs.1], by rw [div_lt_iff₀ hκ]; linarith [hs.2]⟩
    rw [hdom]; exact hsub hs'
  · exact mul_le_mul_of_nonneg_left haL hκ.le
  · exact mul_lt_mul_of_pos_left hL hκ
  · exact mul_lt_mul_of_pos_left h12 hκ
  · exact mul_lt_mul_of_pos_left h23 hκ
  · exact mul_lt_mul_of_pos_left h3U hκ
  · exact mul_le_mul_of_nonneg_left hUb hκ.le
  · rw [har, z1, mul_zero]
  · rw [har, z2, mul_zero]
  · rw [har, z3, mul_zero]
  · intro t ht n1 n2 n3
    have e : t = κ * (t / κ) := by field_simp
    rw [e, har]
    have hi : t / κ ∈ Ioo L U :=
      ⟨by rw [lt_div_iff₀ hκ]; linarith [ht.1], by rw [div_lt_iff₀ hκ]; linarith [ht.2]⟩
    refine mul_ne_zero (pow_ne_zero 2 hl.ne') (gap _ hi ?_ ?_ ?_)
    · intro h; apply n1; rw [e, h]
    · intro h; apply n2; rw [e, h]
    · intro h; apply n3; rw [e, h]
  · exact (hmd t1 1).2 m1
  · exact (hmd t2 1).2 m2
  · exact (hmd t3 1).2 m3

/-- The window exclusion for arbitrary negative energy. -/
theorem three_ones_window_false_neg (hDME : DominantMiddleExclusion) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (o : NegOrbit (dominantMass a c ε)) {a' b' L U t1 t2 t3 : ℝ},
        Ioo a' b' ⊆ o.domain → a' ≤ L → L < t1 → t1 < t2 → t2 < t3 → t3 < U → U ≤ b' →
        area (o.q t1) = 0 → area (o.q t2) = 0 → area (o.q t3) = 0 →
        (∀ t ∈ Ioo L U, t ≠ t1 → t ≠ t2 → t ≠ t3 → area (o.q t) ≠ 0) →
        Middle (o.q t1) 1 → Middle (o.q t2) 1 → Middle (o.q t3) 1 → False := by
  obtain ⟨ε₀, h0, hex⟩ := three_ones_window_false hDME ha hc
  exact ⟨ε₀, h0, fun ε hε hεε => window_false_neg_of_orbit (hex ε hε hεε)⟩

/-! ## The three realization notions -/

/-- `w : ℤ → Body` is the bi-infinite syzygy sequence of `o`: the orbit is defined for all time
and its collinear instants are exactly `times k` (strictly increasing, indexed by `ℤ`), with
middle body `w k` at `times k`.  Raw word; transversality is not required. -/
def RealizesBiInfinite {m : Mass} (o : NegOrbit m) (w : ℤ → Body) : Prop :=
  o.domain = Set.univ ∧
    ∃ times : ℤ → ℝ, StrictMono times ∧
      (∀ t, area (o.q t) = 0 ↔ ∃ k, times k = t) ∧
      ∀ k, Middle (o.q (times k)) (w k)

/-- A periodic syzygy sequence realized by a solution periodic up to a rotation
(`ω = 1` is ordinary periodicity). -/
def RealizesPeriodic {m : Mass} (o : NegOrbit m) (w : ℤ → Body) : Prop :=
  RealizesBiInfinite o w ∧ (∃ p : ℤ, 0 < p ∧ ∀ k, w (k + p) = w k) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ∀ t, o.q (t + T) = ω • o.q t ∧ o.v (t + T) = ω • o.v t

/-- On the open interval `(a, b)`, contained in the domain, the collinear instants of `o` are
exactly `times i` (strictly increasing, indexed by `Fin n`), with middle body `w i`.
Raw word; transversality is not required. -/
def RealizesFiniteOn {m : Mass} (o : NegOrbit m) {n : ℕ} (w : Fin n → Body) (a b : ℝ) : Prop :=
  a < b ∧ Ioo a b ⊆ o.domain ∧
    ∃ times : Fin n → ℝ, StrictMono times ∧ (∀ i, times i ∈ Ioo a b) ∧
      (∀ t ∈ Ioo a b, area (o.q t) = 0 ↔ ∃ i, times i = t) ∧
      ∀ i, Middle (o.q (times i)) (w i)

/-- As `t → b` from the left, all bodies tend to the origin (the centre of mass) and the three
cyclic ratios of mutual distances tend to `1` (equilateral total collision at the right end). -/
def EquilateralTotalCollisionAt {m : Mass} (o : NegOrbit m) (b : ℝ) : Prop :=
  (∀ i, Tendsto (fun t => o.q t i) (𝓝[<] b) (𝓝 0)) ∧
  Tendsto (fun t => ‖o.q t 0 - o.q t 1‖ / ‖o.q t 1 - o.q t 2‖) (𝓝[<] b) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 1 - o.q t 2‖ / ‖o.q t 2 - o.q t 0‖) (𝓝[<] b) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 2 - o.q t 0‖ / ‖o.q t 0 - o.q t 1‖) (𝓝[<] b) (𝓝 1)

/-- The same at the left end, as `t → a` from the right. -/
def EquilateralTotalCollisionAtLeft {m : Mass} (o : NegOrbit m) (a : ℝ) : Prop :=
  (∀ i, Tendsto (fun t => o.q t i) (𝓝[>] a) (𝓝 0)) ∧
  Tendsto (fun t => ‖o.q t 0 - o.q t 1‖ / ‖o.q t 1 - o.q t 2‖) (𝓝[>] a) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 1 - o.q t 2‖ / ‖o.q t 2 - o.q t 0‖) (𝓝[>] a) (𝓝 1) ∧
  Tendsto (fun t => ‖o.q t 2 - o.q t 0‖ / ‖o.q t 0 - o.q t 1‖) (𝓝[>] a) (𝓝 1)

/-- A finite syzygy sequence realized by a solution asymptotic to an equilateral total
collision in both time directions, the sequence being the syzygies in between. -/
def RealizesFiniteACS {m : Mass} (o : NegOrbit m) {n : ℕ} (w : Fin n → Body) : Prop :=
  ∃ a b : ℝ, RealizesFiniteOn o w a b ∧ EquilateralTotalCollisionAtLeft o a ∧
    EquilateralTotalCollisionAt o b

/-! ## The negative theorems -/

/-- Bi-infinite form: no word with three consecutive `1`s is realized. -/
theorem acs4_bi_infinite_negative (hDME : DominantMiddleExclusion) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (o : NegOrbit (dominantMass a c ε)) (w : ℤ → Body),
        (∃ k : ℤ, w k = 1 ∧ w (k + 1) = 1 ∧ w (k + 2) = 1) → ¬ RealizesBiInfinite o w := by
  obtain ⟨ε₀, h0, hex⟩ := three_ones_window_false_neg hDME ha hc
  refine ⟨ε₀, h0, fun ε hε hεε o w ⟨k, hk0, hk1, hk2⟩ ⟨hdom, times, hmono, hz, hmid⟩ => ?_⟩
  have lt : ∀ i j : ℤ, i < j → times i < times j := fun i j h => hmono h
  refine hex ε hε hεε o (a' := times (k - 1)) (b' := times (k + 3)) (L := times (k - 1))
    (U := times (k + 3)) (t1 := times k) (t2 := times (k + 1)) (t3 := times (k + 2))
    (by rw [hdom]; exact Set.subset_univ _) le_rfl (lt _ _ (by omega)) (lt _ _ (by omega))
    (lt _ _ (by omega)) (lt _ _ (by omega)) le_rfl
    ((hz _).2 ⟨k, rfl⟩) ((hz _).2 ⟨k + 1, rfl⟩) ((hz _).2 ⟨k + 2, rfl⟩) ?_ ?_ ?_ ?_
  · intro t ht n1 n2 n3 h0
    obtain ⟨j, rfl⟩ := (hz t).1 h0
    have h1 := hmono.lt_iff_lt.1 ht.1
    have h2 := hmono.lt_iff_lt.1 ht.2
    have : j = k ∨ j = k + 1 ∨ j = k + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact n1 rfl
    · exact n2 rfl
    · exact n3 rfl
  · simpa [hk0] using hmid k
  · simpa [hk1] using hmid (k + 1)
  · simpa [hk2] using hmid (k + 2)

/-- Periodic form: no periodic word with three consecutive `1`s is realized. -/
theorem acs4_periodic_negative (hDME : DominantMiddleExclusion) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (o : NegOrbit (dominantMass a c ε)) (w : ℤ → Body),
        (∃ k : ℤ, w k = 1 ∧ w (k + 1) = 1 ∧ w (k + 2) = 1) → ¬ RealizesPeriodic o w := by
  obtain ⟨ε₀, h0, hex⟩ := acs4_bi_infinite_negative hDME ha hc
  exact ⟨ε₀, h0, fun ε hε hεε o w hw hp => hex ε hε hεε o w hw hp.1⟩

/-- Finite form on an interval: no finite word with three consecutive `1`s is realized on any
interval `(a, b)` (no collision hypothesis at all). -/
theorem acs4_finite_negative (hDME : DominantMiddleExclusion) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (o : NegOrbit (dominantMass a c ε)) {n : ℕ} (w : Fin n → Body),
        (∃ (k : ℕ) (h : k + 2 < n), w ⟨k, by omega⟩ = 1 ∧ w ⟨k + 1, by omega⟩ = 1 ∧
          w ⟨k + 2, h⟩ = 1) → ∀ a' b' : ℝ, ¬ RealizesFiniteOn o w a' b' := by
  obtain ⟨ε₀, h0, hex⟩ := three_ones_window_false_neg hDME ha hc
  refine ⟨ε₀, h0, fun ε hε hεε o n w ⟨k, hk, hk0, hk1, hk2⟩ a' b'
    ⟨hab, hsub, times, hmono, hmem, hz, hmid⟩ => ?_⟩
  let i0 : Fin n := ⟨k, by omega⟩
  let i1 : Fin n := ⟨k + 1, by omega⟩
  let i2 : Fin n := ⟨k + 2, hk⟩
  have lt : ∀ i j : Fin n, i < j → times i < times j := fun i j h => hmono h
  have le : ∀ i j : Fin n, i ≤ j → times i ≤ times j := fun i j h => hmono.monotone h
  -- the neighbours
  obtain ⟨L, haL, hL, hLgap⟩ : ∃ L, a' ≤ L ∧ L < times i0 ∧
      ∀ j : Fin n, times j < times i0 → times j ≤ L := by
    by_cases h : 0 < k
    · refine ⟨times ⟨k - 1, by omega⟩, (hmem _).1.le, lt _ _ (by simp [Fin.lt_def, i0]; omega), ?_⟩
      intro j hj
      apply le
      have : j < i0 := by
        by_contra hh; exact absurd (le _ _ (not_lt.1 hh)) (not_le.2 hj)
      simp only [Fin.le_def, Fin.lt_def, i0] at this ⊢
      omega
    · refine ⟨a', le_rfl, (hmem i0).1, ?_⟩
      intro j hj
      exfalso
      have : j < i0 := by
        by_contra hh; exact absurd (le _ _ (not_lt.1 hh)) (not_le.2 hj)
      simp only [Fin.lt_def, i0] at this
      omega
  obtain ⟨U, hU, hUb, hUgap⟩ : ∃ U, times i2 < U ∧ U ≤ b' ∧
      ∀ j : Fin n, times i2 < times j → U ≤ times j := by
    by_cases h : k + 3 < n
    · refine ⟨times ⟨k + 3, h⟩, lt _ _ (by simp [Fin.lt_def, i2]), (hmem _).2.le, ?_⟩
      intro j hj
      apply le
      have : i2 < j := by
        by_contra hh; exact absurd (le _ _ (not_lt.1 hh)) (not_le.2 hj)
      simp only [Fin.le_def, Fin.lt_def, i2] at this ⊢
      omega
    · refine ⟨b', (hmem i2).2, le_rfl, ?_⟩
      intro j hj
      exfalso
      have : i2 < j := by
        by_contra hh; exact absurd (le _ _ (not_lt.1 hh)) (not_le.2 hj)
      simp only [Fin.lt_def, i2] at this
      have := j.2
      omega
  refine hex ε hε hεε o (a' := a') (b' := b') (L := L) (U := U) (t1 := times i0)
    (t2 := times i1) (t3 := times i2) hsub haL hL (lt _ _ (by simp [Fin.lt_def, i0, i1]))
    (lt _ _ (by simp [Fin.lt_def, i1, i2])) hU hUb
    ((hz _ (hmem _)).2 ⟨i0, rfl⟩) ((hz _ (hmem _)).2 ⟨i1, rfl⟩) ((hz _ (hmem _)).2 ⟨i2, rfl⟩)
    ?_ ?_ ?_ ?_
  · intro t ht n1 n2 n3 h0
    have htab : t ∈ Ioo a' b' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨j, rfl⟩ := (hz t htab).1 h0
    have h1 : ¬ times j ≤ L := not_le.2 ht.1
    have h2 : ¬ U ≤ times j := not_le.2 ht.2
    have hj1 : ¬ times j < times i0 := fun h => h1 (hLgap j h)
    have hj2 : ¬ times i2 < times j := fun h => h2 (hUgap j h)
    have hj1' : ¬ j < i0 := fun h => hj1 (lt _ _ h)
    have hj2' : ¬ i2 < j := fun h => hj2 (lt _ _ h)
    simp only [Fin.lt_def, not_lt, i0, i2] at hj1' hj2'
    have hjc : j = i0 ∨ j = i1 ∨ j = i2 := by
      simp only [Fin.ext_iff, i0, i1, i2]; omega
    rcases hjc with rfl | rfl | rfl
    · exact n1 rfl
    · exact n2 rfl
    · exact n3 rfl
  · have e : w i0 = 1 := hk0
    rw [← e]; exact hmid i0
  · have e : w i1 = 1 := hk1
    rw [← e]; exact hmid i1
  · have e : w i2 = 1 := hk2
    rw [← e]; exact hmid i2

/-- ACS form: no finite word with three consecutive `1`s is realized by a solution asymptotic
to an equilateral total collision in both time directions. -/
theorem acs4_finite_acs_negative (hDME : DominantMiddleExclusion) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (o : NegOrbit (dominantMass a c ε)) {n : ℕ} (w : Fin n → Body),
        (∃ (k : ℕ) (h : k + 2 < n), w ⟨k, by omega⟩ = 1 ∧ w ⟨k + 1, by omega⟩ = 1 ∧
          w ⟨k + 2, h⟩ = 1) → ¬ RealizesFiniteACS o w := by
  obtain ⟨ε₀, h0, hex⟩ := acs4_finite_negative hDME ha hc
  exact ⟨ε₀, h0, fun ε hε hεε o n w hw ⟨a', b', hf, _, _⟩ => hex ε hε hεε o w hw a' b' hf⟩

/-- **Negative answer to ACS Problem 4.**  None of the three universal statements holds:
(i) not every bi-infinite syzygy sequence is realized by a collision-free solution
(negative energy, zero angular momentum, any positive masses);
(ii) not every periodic sequence is realized by a periodic solution;
(iii) not every finite sequence is realized by a solution asymptotic to an equilateral
total collision in both time directions. -/
theorem acs4_negative_answer (hDME : DominantMiddleExclusion) :
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, ∃ o : NegOrbit m, RealizesBiInfinite o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, (∃ p : ℤ, 0 < p ∧ ∀ k, w (k + p) = w k) →
      ∃ o : NegOrbit m, RealizesPeriodic o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ (n : ℕ) (w : Fin n → Body),
      ∃ o : NegOrbit m, RealizesFiniteACS o w) := by
  obtain ⟨ε₀, h0, hbi⟩ := acs4_bi_infinite_negative hDME (a := 1) (c := 1) one_pos one_pos
  obtain ⟨ε₁, h1, hpe⟩ := acs4_periodic_negative hDME (a := 1) (c := 1) one_pos one_pos
  obtain ⟨ε₂, h2, hfi⟩ := acs4_finite_acs_negative hDME (a := 1) (c := 1) one_pos one_pos
  have hpos : ∀ ε : ℝ, 0 < ε → PositiveMass (dominantMass 1 1 ε) :=
    fun ε hε => dominantMass_positive 1 1 ε one_pos one_pos hε
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨o, ho⟩ := h _ (hpos (ε₀ / 2) (by positivity)) (fun _ => 1)
    exact hbi (ε₀ / 2) (by positivity) (by linarith) o (fun _ => 1) ⟨0, rfl, rfl, rfl⟩ ho
  · obtain ⟨o, ho⟩ := h _ (hpos (ε₁ / 2) (by positivity)) (fun _ => 1) ⟨1, one_pos, fun _ => rfl⟩
    exact hpe (ε₁ / 2) (by positivity) (by linarith) o (fun _ => 1) ⟨0, rfl, rfl, rfl⟩ ho
  · obtain ⟨o, ho⟩ := h _ (hpos (ε₂ / 2) (by positivity)) 3 (fun _ => 1)
    exact hfi (ε₂ / 2) (by positivity) (by linarith) o (fun _ : Fin 3 => 1)
      ⟨0, by norm_num, rfl, rfl, rfl⟩ ho

end ACS4.Short
